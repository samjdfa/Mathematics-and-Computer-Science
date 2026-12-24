import OrientationPapers.GeometricEvaluation
import OrientationPapers.CoordinateSelection

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.ExteriorBoundary Papers.OrientedMinors

variable {E : Type} [DecidableEq E]

def InRationalSpan (C : E → Nat → Int) (B : List E) (q : Nat → Int) : Prop :=
  ∃ d : Int, d≠0 ∧ ∃ x : E → Int, Supported B x ∧ ∀ k, evaluation B C x k=d*q k

section SpanAlgebra

variable (C : E → Nat → Int) (B : List E)

theorem span_zero : InRationalSpan C B (fun _ => 0) := by
  refine ⟨1,by decide,fun _ => 0,fun _ _ => rfl,?_⟩
  intro k
  induction B with
  | nil => rfl
  | cons a B ih => simp [evaluation,ih]

theorem span_column (nd : B.Nodup) (e : E) (he : e∈B) : InRationalSpan C B (C e) := by
  refine ⟨1,by decide,delta e 1,?_ ,evaluation_single B nd C e he 1⟩
  intro i hi
  have ne : i≠e := fun h => hi (h.symm ▸ he)
  simp [delta,ne]

theorem span_combine {u v : Nat → Int} (hu : InRationalSpan C B u) (hv : InRationalSpan C B v)
    (a b : Int) : InRationalSpan C B (fun k => a*u k-b*v k) := by
  obtain ⟨du,du0,x,sx,xu⟩ := hu
  obtain ⟨dv,dv0,y,sy,yv⟩ := hv
  refine ⟨du*dv,fun h => (Int.mul_eq_zero.mp h).elim du0 dv0,
    fun i => (a*dv)*x i-(b*du)*y i,?_ ,?_⟩
  · intro i hi
    simp [sx i hi,sy i hi]
  · intro k
    rw [evaluation_combine,xu,yv,Int.mul_sub]
    congr 1 <;> ac_rfl

theorem span_add {u v : Nat → Int} (hu : InRationalSpan C B u) (hv : InRationalSpan C B v) :
    InRationalSpan C B (fun k => u k+v k) := by
  simpa only [Int.one_mul,Int.neg_mul,Int.sub_neg_eq_add] using span_combine C B hu hv 1 (-1)

theorem span_smul {u : Nat → Int} (hu : InRationalSpan C B u) (a : Int) :
    InRationalSpan C B (fun k => a*u k) := by
  simpa only [Int.zero_mul,Int.sub_zero] using span_combine C B hu (span_zero C B) a 0

theorem span_of_nonzero_multiple {u : Nat → Int} (a : Int) (ha : a≠0)
    (h : InRationalSpan C B (fun k => a*u k)) : InRationalSpan C B u := by
  obtain ⟨d,hd,x,sx,eq⟩ := h
  exact ⟨d*a,fun h => (Int.mul_eq_zero.mp h).elim hd ha,x,sx,fun k => by
    rw [eq k,Int.mul_assoc]⟩

theorem span_evaluation (U : List E) (inside : ∀ i∈U, InRationalSpan C B (C i)) (v : E → Int) :
    InRationalSpan C B (evaluation U C v) := by
  induction U with
  | nil => exact span_zero C B
  | cons a U ih =>
    exact span_add C B (span_smul C B (inside a List.mem_cons_self) (v a))
      (ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)))

/-- In a coordinate chart determined by independent columns, a
span element is zero whenever all its projected row entries vanish. -/
theorem span_detected_on_rows (rows : List Nat)
    (detect : ∀ w, Supported B w → (∀ k∈rows, evaluation B C w k=0) → ∀ i, w i=0)
    {q : Nat → Int} (spanQ : InRationalSpan C B q) (proj : ∀ k∈rows, q k=0) : ∀ k, q k=0 := by
  obtain ⟨d,dn,x,xs,eq⟩ := spanQ
  have gone := detect x xs (fun k hk => by rw [eq k,proj k hk,Int.mul_zero])
  intro k
  have z : evaluation B C x k=0 := by
    induction B with
    | nil => rfl
    | cons a B ih => simp [evaluation,gone a,ih]
  exact (Int.mul_eq_zero.mp ((eq k).symm.trans z)).resolve_left dn

/-- Clearing denominators shows that a dependent column of a
circuit lies in the span of the other columns. -/
theorem circuit_span_omitted (p s : List E) (a : E) (w : E → Int)
    (nonzero : w a≠0) (null : ∀ k, evaluation (p++a::s) C w k=0)
    (covers : ∀ e∈p++s, InRationalSpan C B (C e)) : InRationalSpan C B (C a) := by
  have eq (k : Nat) : evaluation (p++s) C w k=(-w a)*C a k := by
    have h := null k
    simp only [evaluation,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ⊢
    rw [Int.neg_mul]
    omega
  apply span_of_nonzero_multiple C B (-w a) (by omega)
  have hEq : evaluation (p++s) C w=(fun k => (-w a)*C a k) := funext eq
  rw [← hEq]
  exact span_evaluation C B (p++s) covers w

end SpanAlgebra

/-- The homogeneous component of the signed cone evaluation at the
span of a chosen independent word. Values from all other spans
are zero. -/
noncomputable def chartConeValue (C : E → Nat → Int) (B : List E)
    (rows : List Nat) (q : Nat → Int) (T : List E) : Int := by
  classical
  exact if T.length=rows.length ∧ (∀ i∈T, InRationalSpan C B (C i)) then
    orientedConeValue C rows q T else 0

/-- A chart needs genericity only on distinct words of the relevant
degree, with columns in its own span. Its coordinate rows are
chosen solely from the independent chart word. -/
theorem chartConeValue_descends (C : E → Nat → Int) (B : List E) (rows : List Nat)
    (q : Nat → Int) (circuit : List E → Prop)
    (models : ∀ T, circuit T → T.Nodup → ∃ w, StrictCircuit T C T w)
    (positiveRow : ∃ k, ∀ i, 0<C i k)
    (detect : ∀ w, Supported B w → (∀ k∈rows, evaluation B C w k=0) → ∀ i, w i=0)
    (regular : ∀ U, U.Nodup → U.length=rows.length+1 →
      (∀ i∈U, InRationalSpan C B (C i)) → FiberGeneric U C q) :
    Papers.FaceQuotientBoundary.Descends circuit (chartConeValue C B rows q) := by
  classical
  let F := chartConeValue C B rows q
  let f := orientedConeValue C rows q
  let inChart (U : List E) := ∀ i∈U, InRationalSpan C B (C i)
  have alt := orientation_value_alt C rows q
  constructor
  · intro p a b s
    have eq : (p++a::b::s).length=rows.length ∧ inChart (p++a::b::s) ↔
        (p++b::a::s).length=rows.length ∧ inChart (p++b::a::s) := by
      simp only [List.length_append,List.length_cons,inChart,List.mem_append,List.mem_cons]
      constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,fun i hi => k i (by tauto)⟩
    by_cases h : (p++a::b::s).length=rows.length ∧ inChart (p++a::b::s)
    · change F (p++a::b::s)+F (p++b::a::s)=0
      rw [chartConeValue,chartConeValue,if_pos h,if_pos (eq.mp h)]
      exact alt.1 _ _ _ _
    · change F (p++a::b::s)+F (p++b::a::s)=0
      rw [chartConeValue,chartConeValue,if_neg h,if_neg (fun h' => h (eq.mpr h')),Int.zero_add]
  · intro p a s
    change F (p++a::a::s)=0
    unfold F chartConeValue
    split
    · exact alt.2 p a s
    · rfl
  · intro p T s circ
    by_cases tn : T.Nodup
    · obtain ⟨w,h⟩ := models T circ tn
      let U := p++T++s
      by_cases degree : U.length=rows.length+1
      · by_cases every : inChart U
        · have terms : boundary T (fun J => F (p++J++s)) =
              boundary T (fun J => f (p++J++s)) := by
            have eq (l : List E) (a : E) (r : List E) (split : T=l++a::r) :
                F (p++(l++r)++s)=f (p++(l++r)++s) := by
              have size : (p++(l++r)++s).length=rows.length := by
                simp [U,split,List.length_append] at degree ⊢
                omega
              have inside : inChart (p++(l++r)++s) := by
                intro i hi
                apply every i
                simp only [inChart,U,split,List.mem_append,List.mem_cons] at hi ⊢
                tauto
              exact if_pos ⟨size,inside⟩
            have zero := boundary_zero_when_deletions_zero T
              (fun J => F (p++J++s)-f (p++J++s))
              (fun l a r split => Int.sub_eq_zero.mpr (eq l a r split))
            rw [boundary_sub] at zero
            exact Int.sub_eq_zero.mp zero
          change boundary T (fun J => F (p++J++s))=0
          rw [terms]
          have nz : ∃ a∈T, w a≠0 := by
            cases T with
            | nil => exact False.elim (h.1 rfl)
            | cons a t => exact ⟨a,List.mem_cons_self,h.2.2.1 a List.mem_cons_self⟩
          by_cases nd : U.Nodup
          · obtain ⟨k,pos⟩ := positiveRow
            obtain ⟨wp,wm⟩ := dependence_has_both_signs C T w k (fun i _ => pos i) (h.2.2.2.1 k) nz
            refine orientedConeValue_attached C rows q p T s tn w h.2.1 h.2.2.2.1 wp wm nd
              (regular U nd degree every) ?_
            intro v proj
            exact span_detected_on_rows C B rows detect (span_evaluation C B U every v) proj
          · exact orientedConeValue_overlap C rows q p T s tn w h.2.1 h.2.2.2.1 nz nd
        · apply boundary_zero_when_deletions_zero
          intro l a r split
          have no : ¬ inChart (p++(l++r)++s) := by
            intro rest
            have reach : InRationalSpan C B (C a) := by
              apply circuit_span_omitted C B l r a w (h.2.2.1 a (by simp [split]))
              · simpa [split] using h.2.2.2.1
              · intro i hi
                exact rest i (by simp [hi])
            apply every
            intro i hi
            have cases : i=a ∨ i∈p++(l++r)++s := by
              simp only [U,split,List.mem_append,List.mem_cons] at hi ⊢
              tauto
            exact cases.elim (fun eq => eq.symm ▸ reach) (rest i)
          exact if_neg (fun h => no h.2)
      · apply boundary_zero_when_deletions_zero
        intro l a r split
        have wrong : (p++(l++r)++s).length≠rows.length := by
          intro same
          apply degree
          simp [U,split,List.length_append] at same ⊢
          omega
        exact if_neg (fun h => wrong h.1)
    · let attached := fun J => F (p++J++s)
      let emptyCircuit : List E → Prop := fun _ => False
      have basic : Papers.FaceQuotientBoundary.Descends emptyCircuit attached := by
        have altF (p₀ : List E) (a b : E) (s₀ : List E) :
            F (p₀++a::b::s₀)+F (p₀++b::a::s₀)=0 := by
          have eq : (p₀++a::b::s₀).length=rows.length ∧ inChart (p₀++a::b::s₀) ↔
              (p₀++b::a::s₀).length=rows.length ∧ inChart (p₀++b::a::s₀) := by
            simp only [List.length_append,List.length_cons,inChart,List.mem_append,List.mem_cons]
            constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,fun i hi => k i (by tauto)⟩
          by_cases h : (p₀++a::b::s₀).length=rows.length ∧ inChart (p₀++a::b::s₀)
          · rw [chartConeValue,chartConeValue,if_pos h,if_pos (eq.mp h)]
            exact alt.1 _ _ _ _
          · rw [chartConeValue,chartConeValue,if_neg h,if_neg (fun h' => h (eq.mpr h')),Int.zero_add]
        refine ⟨?_,?_,fun _ _ _ h => h.elim⟩
        · intro l a b r
          simpa [attached,List.append_assoc] using altF (p++l) a b (r++s)
        · intro l a r
          have rep : F ((p++l)++a::a::(r++s))=0 := by
            unfold F chartConeValue
            split
            · exact alt.2 _ _ _
            · rfl
          simpa [attached,List.append_assoc] using rep
      have boundaryAlt := Papers.FaceQuotientBoundary.descends_boundary emptyCircuit attached basic
      exact Papers.FaceQuotientBoundary.alternating_zero_duplicate _ boundaryAlt.swap boundaryAlt.repeated T tn

end Papers.ConeIndicators
