import OrientationPapers.GenericChartPoint
import OrientationPapers.FanExpansionMap
import OrientationPapers.EmptyTriangulation

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.OrientedMinors

private def wordsAt (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | j+1 => (List.finRange n).flatMap fun a => (wordsAt n j).map (List.cons a)

private theorem wordsAt_complete (w : List (Fin n)) : w∈wordsAt n w.length := by
  induction w with
  | nil => simp [wordsAt]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,Papers.Graph.fin_mem n a,List.mem_map.mpr ⟨w,ih,rfl⟩⟩

def shortWords (n k : Nat) : List (List (Fin n)) := (List.range k).flatMap (wordsAt n)

private theorem wordsAt_size {w : List (Fin n)} {j : Nat} (h : w∈wordsAt n j) : w.length=j := by
  induction j generalizing w with
  | zero => simp [wordsAt] at h; simp [h]
  | succ j ih =>
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    simp [ih ht]

theorem shortWords_spec (n k : Nat) (w : List (Fin n)) :
    w∈shortWords n k ↔ w.length<k := by
  constructor
  · intro h
    obtain ⟨j,hj,hw⟩ := List.mem_flatMap.mp h
    exact (wordsAt_size hw) ▸ List.mem_range.mp hj
  · intro h
    exact List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr h,wordsAt_complete w⟩

theorem generic_chart_point (C : Fin n → Nat → Int) (B : List (Fin n))
    (nd : B.Nodup) (ind : Papers.RadonSupport.Independent B C B) :
    ∃ x, Supported B x ∧ (∀ i∈B, 0<x i) ∧
      ∀ T : List (Fin n), T.length<B.length → (∀ j∈T, InRationalSpan C B (C j)) →
        ¬ InRationalSpan C T (evaluation B C x) := by
  classical
  let good (T : List (Fin n)) : Prop := ∀ j∈T, InRationalSpan C B (C j)
  let short := (shortWords n B.length).filter fun T => decide (good T)
  obtain ⟨x,xs,xp,avoid⟩ := generic_positive_in_chart C B nd ind short (fun T ht =>
    ⟨(shortWords_spec _ _ _).mp (List.mem_filter.mp ht).1,by simpa using (List.mem_filter.mp ht).2⟩)
  exact ⟨x,xs,xp,fun T hSize hGood => avoid T
    (List.mem_filter.mpr ⟨(shortWords_spec _ _ _).mpr hSize,by simp [good,hGood]⟩)⟩

private theorem filter_two_zeros {E : Type} (U : List E) (x : E → Int) (a b : E)
    (ha : a∈U) (hb : b∈U) (ne : a≠b) (xa : x a=0) (xb : x b=0) :
    (U.filter fun i => decide (x i≠0)).length+1<U.length := by
  induction U with
  | nil => simp at ha
  | cons j U ih =>
    by_cases hj : x j=0
    · have one : ∃ i∈U, x i=0 := by
        rcases List.mem_cons.mp ha with eq | tail
        · have h := (List.mem_cons.mp hb).resolve_left (fun e => ne (eq.trans e.symm))
          exact ⟨b,h,xb⟩
        · exact ⟨a,tail,xa⟩
      obtain ⟨i,hi,zi⟩ := one
      have smaller := filter_strict hi zi
      simp only [List.filter_cons,hj,ne_eq,not_true_eq_false,decide_false,if_false,List.length_cons]
      omega
    · have ea : a≠j := fun h => hj (h ▸ xa)
      have eb : b≠j := fun h => hj (h ▸ xb)
      have h := ih ((List.mem_cons.mp ha).resolve_left ea) ((List.mem_cons.mp hb).resolve_left eb)
      simp [List.filter_cons,hj]
      omega

theorem fiber_supported_span {E : Type} [DecidableEq E] (C : E → Nat → Int) (q : Nat → Int)
    (U : List E) (d : Int) (x : E → Int) (nd : U.Nodup) (fiber : InFiber U C q d x) :
    InRationalSpan C (U.filter fun i => decide (x i≠0)) q := by
  let S := U.filter fun i => decide (x i≠0)
  have xs := supported_filter fiber.2.1
  refine ⟨d,Int.ne_of_gt fiber.1,x,xs,?_⟩
  intro k
  exact (evaluation_extend_supported S U C x (nd.filter _) nd xs
    (fun i hi => (List.mem_filter.mp hi).1) k).trans (fiber.2.2.2 k)

/-- A generic chart point cannot have two zero coordinates in a
representation by one more column than the chart rank. -/
theorem generic_chart_fiber {E : Type} [DecidableEq E] (C : E → Nat → Int) (B : List E)
    (q : Nat → Int)
    (away : ∀ T : List E, T.length<B.length → (∀ i∈T, InRationalSpan C B (C i)) →
      ¬ InRationalSpan C T q)
    (U : List E) (nd : U.Nodup) (size : U.length=B.length+1)
    (inside : ∀ i∈U, InRationalSpan C B (C i)) : FiberGeneric U C q := by
  intro d x h a ha b hb xa xb
  by_contra ne
  have s := filter_two_zeros U x a b ha hb ne xa xb
  rw [size] at s
  exact away _ (by omega) (fun i hi => inside i (List.mem_filter.mp hi).1)
    (fiber_supported_span C q U d x nd h)

theorem sorted_words_eq (B V : List (Fin n))
    (bSorted : B.Pairwise (·<·)) (vSorted : V.Pairwise (·<·))
    (same : ∀ j, j∈B ↔ j∈V) : B=V := by
  induction B generalizing V with
  | nil => cases V with
    | nil => rfl
    | cons j V => exact False.elim ((same j).mpr List.mem_cons_self)
  | cons a B ih =>
    cases V with
    | nil => exact False.elim ((same a).mp List.mem_cons_self)
    | cons b V =>
      obtain ⟨aMin,at⟩ := List.pairwise_cons.mp bSorted
      obtain ⟨bMin,bt⟩ := List.pairwise_cons.mp vSorted
      have le₀ : a≤b := ((List.mem_cons.mp ((same b).mpr List.mem_cons_self))).elim
        (fun h => h.symm.le) (fun h => (aMin b h).le)
      have le₁ : b≤a := ((List.mem_cons.mp ((same a).mp List.mem_cons_self))).elim
        (fun h => h.symm.le) (fun h => (bMin a h).le)
      obtain rfl : a=b := le_antisymm le₀ le₁
      refine congrArg (List.cons a) (ih V at bt ?_)
      intro j
      by_cases e : j=a
      · subst j
        exact ⟨fun h => False.elim (lt_irrefl _ (aMin a h)),fun h => False.elim (lt_irrefl _ (bMin a h))⟩
      · simpa [List.mem_cons,e] using same j

/-- Private tests for the faces of a section triangulation now
come from actual integral cone points and the face intersection
axiom. No independence of the indicator functions is assumed. -/
theorem fan_face_private_evaluation (C : Fin n → Nat → Int)
    (T : SectionTriangulation (List.finRange n) C)
    (positive : ∃ k, ∀ i, 0<C i k) (fan : List (List (Fin n)))
    (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·)) (B : List (Fin n)) (hB : B∈fan) :
    ∃ f : List (Fin n) → Int, Descends (circuitWord (integralSpanRules C)) f ∧ f B≠0 ∧
      ∀ U∈fan, U≠B → f U=0 := by
  classical
  obtain ⟨faceB,sortB⟩ := faces B hB
  have nd := T.distinct B faceB
  have independent : Papers.RadonSupport.Independent B C B := by
    intro x xs xn
    exact T.independent B faceB x xs (fun k =>
      (evaluation_extend_supported B (List.finRange n) C x nd (Papers.Graph.fin_nd n) xs
        (T.inside B faceB) k).symm.trans (xn k))
  obtain ⟨rows,_,size,_,minor,detect⟩ := independent_coordinate_minor B C nd independent
  obtain ⟨x,xs,xp,avoid⟩ := generic_chart_point C B nd independent
  let q := evaluation B C x
  let f := chartConeValue C B rows q
  refine ⟨f,?_ ,?_ ,?_⟩
  · apply chartConeValue_descends C B rows q _ _ positive detect
    · exact fun U h uND => integral_circuit_strict C U uND h
    · intro U uND rank inChart
      apply generic_chart_fiber C B q avoid U uND _ inChart
      simpa only [size] using rank
  · have interior : InGeneratedCone C q B := by
      refine ⟨1,x,by decide,xs,?_ ,by intro k; simp [q]⟩
      intro i
      by_cases h : i∈B
      · exact (xp i h).le
      · rw [xs i h]
    rw [show f B=orientedConeValue C rows q B from if_pos ⟨size.symm,fun i hi => span_column C B nd i hi⟩,
      orientedConeValue,if_pos interior]
    intro zero
    unfold orientationSign at zero
    split at zero
    · contradiction
    · split at zero
      · contradiction
      · apply minor; omega
  · intro U hU neq
    obtain ⟨faceU,sortU⟩ := faces U hU
    by_cases inChart : U.length=rows.length ∧ ∀ j∈U, InRationalSpan C B (C j)
    · rw [show f U=orientedConeValue C rows q U from if_pos inChart,orientedConeValue]
      refine if_neg ?_
      rintro ⟨d,u,h⟩
      have yNonneg (i : Fin n) : 0≤x i := by
        by_cases hi : i∈B
        · exact (xp i hi).le
        · rw [xs i hi]
      let y := fun j => d*x j
      have yS : Supported B y := by intro i hi; simp [y,xs i hi]
      have tND := T.distinct U faceU
      have yEq (k : Nat) : evaluation (List.finRange n) C y k=evaluation (List.finRange n) C u k := by
        rw [scale_evaluation,← evaluation_extend_supported B (List.finRange n) C x nd
          (Papers.Graph.fin_nd n) xs (T.inside B faceB),← evaluation_extend_supported U (List.finRange n) C
          u tND (Papers.Graph.fin_nd n) h.2.1 (T.inside U faceU),h.2.2.2]
      have yU := T.intersection B U faceB faceU y u yS h.2.1 (fun i => Int.mul_nonneg h.1.le (yNonneg i))
        h.2.2.1 yEq
      have Bsub (j : Fin n) (bj : j∈B) : j∈U := by
        by_contra no
        have val := congrFun yU j
        rw [h.2.1 j no] at val
        exact Int.ne_of_gt (Int.mul_pos h.1 (xp j bj)) val
      have Usub (j : Fin n) (uj : j∈U) : j∈B := by
        by_contra no
        have zero : u j=0 := (congrFun yU j).symm.trans (by simp [y,xs j no])
        have small := filter_strict uj zero
        rw [inChart.1,size] at small
        exact avoid _ small (fun i hi => inChart.2 i (List.mem_filter.mp hi).1)
          (fiber_supported_span C q U d u tND h)
      exact neq (sorted_words_eq U B sortU sortB (fun i => ⟨Usub i,Bsub i⟩))
    · exact if_neg inChart

/-- The geometric change of coordinates is injective on the actual
fan. Its column independence comes from the private chart points. -/
theorem actual_fan_expansion_injective (C : Fin n → Nat → Int)
    (T : SectionTriangulation (List.finRange n) C) (positive : ∃ k, ∀ i, 0<C i k)
    (fan nbc : List (List (Fin n))) (fanND : fan.Nodup) (nbcND : nbc.Nodup)
    (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·))
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ U∈fan, SameClass (circuitWord (integralSpanRules C)) [(1,U)] (expansion U))
    (supported : ∀ U∈fan, ∀ z∈expansion U, z.2∈nbc)
    (coeffs : List (Fin n) → Int)
    (zero : ∀ V∈nbc, (fan.map fun U => expansionMatrix expansion V U*coeffs U).sum=0) :
    ∀ U∈fan, coeffs U=0 :=
  fan_expansion_injective _ fan nbc fanND nbcND expansion valid supported
    (fun U hu => fan_face_private_evaluation C T positive fan faces U hu) coeffs zero

end Papers.ConeIndicators
