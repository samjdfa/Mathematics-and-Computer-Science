import OrientationPapers.SpanChart
import OrientationPapers.IntegralSpanExchange

namespace Papers.BrokenCircuit

open Papers.RadonSupport Papers.ConeIndicators

variable {n : Nat} (C : Fin n → Nat → Int)

/-- The word-based coordinate spans agree with the span operator
of the integral NBC formalization. -/
theorem chart_span_iff_clearingSpan (U : List (Fin n)) (nd : U.Nodup) (q : Nat → Int) :
    InRationalSpan C U q ↔ clearingSpan C (supportOf U) q := by
  have support (x : Fin n → Int) : Supported U x ↔ SupportedMask (supportOf U) x := by
    constructor <;> intro h i hi <;> exact h i (fun hh => hi (by simpa [supportOf,Selected] using hh))
  have evaluationEq (x : Fin n → Int) (h : Supported U x) (k : Nat) :=
    evaluation_extend_supported U (List.finRange n) C x nd (Papers.Graph.fin_nd n) h
      (fun i _ => Papers.Graph.fin_mem n i) k
  constructor
  · rintro ⟨d,hd,x,hx,eq⟩
    exact ⟨d,hd,x,(support x).mp hx,fun k => (evaluationEq x hx k).symm.trans (eq k)⟩
  · rintro ⟨d,hd,x,hx,eq⟩
    exact ⟨d,hd,x,(support x).mpr hx,fun k => (evaluationEq x ((support x).mpr hx) k).trans (eq k)⟩

private theorem mask_null_zero (s : Mask n) (ind : Independent (integralSpanRules C) s)
    (x : Fin n → Int) (xs : SupportedMask s x)
    (null : ∀ k, evaluation (List.finRange n) C x k=0) : ∀ a, x a=0 := by
  intro a
  by_cases ha : Selected s a
  · by_contra ne
    apply ind a ha
    let v := fun i => delta a (x a) i-x i
    have vs : SupportedMask («omit» s a) v := by
      intro i hi
      by_cases eq : i=a
      · subst i; simp [v,delta]
      · have no : ¬Selected s i := fun h => hi (selected_omit.mpr ⟨h,eq⟩)
        simp [v,delta,eq,xs i no]
    refine ⟨x a,ne,v,vs,?_⟩
    intro k
    have e := evaluation_combine (List.finRange n) C (delta a (x a)) x 1 1 k
    simpa [v,null,evaluation_single (List.finRange n) (Papers.Graph.fin_nd n) C a
      (Papers.Graph.fin_mem n a)] using e
  · exact xs a ha

private theorem null_witness_of_omitted (s : Mask n) (a : Fin n) (ha : Selected s a)
    (h : clearingSpan C («omit» s a) (C a)) :
    ∃ w, SupportedMask s w ∧ w a≠0 ∧ ∀ k, evaluation (List.finRange n) C w k=0 := by
  obtain ⟨d,dn,v,vs,eq⟩ := h
  let w (i : Fin n) := delta a d i-v i
  have van : v a=0 := vs a (by simp)
  refine ⟨w,?_ ,by simpa [w,delta,van] using dn,?_⟩
  · intro i hi
    have ne : i≠a := fun eq => hi (eq.symm ▸ ha)
    have no : ¬ Selected («omit» s a) i := fun hi' => hi (selected_omit.mp hi').1
    simp [w,delta,ne,vs i no]
  · intro k
    have e := evaluation_combine (List.finRange n) C (delta a d) v 1 1 k
    simpa [w,eq,evaluation_single (List.finRange n) (Papers.Graph.fin_nd n) C a
      (Papers.Graph.fin_mem n a)] using e

/-- A distinct combinatorial circuit has the same strictly supported
integer relation used in the geometric fan argument. -/
theorem integral_circuit_strict (U : List (Fin n)) (nd : U.Nodup)
    (circ : circuitWord (integralSpanRules C) U) : ∃ w, StrictCircuit U C U w := by
  classical
  let s := supportOf U
  have witness : ∃ a, Selected s a ∧ clearingSpan C («omit» s a) (C a) := by
    by_contra! no
    exact circ.1 no
  obtain ⟨a,ha,span⟩ := witness
  obtain ⟨w,ws,wa,wn⟩ := null_witness_of_omitted C s a ha span
  have fromMask (v : Fin n → Int) (h : SupportedMask s v) : Supported U v :=
    fun i hi => h i (fun hh => hi ((supportOf_selected _ _).mp hh))
  have toMask (v : Fin n → Int) (h : Supported U v) : SupportedMask s v :=
    fun i hi => h i (fun hh => hi ((supportOf_selected _ _).mpr hh))
  have evalEq (v : Fin n → Int) (hs : Supported U v) (k : Nat) :=
    evaluation_extend_supported U (List.finRange n) C v nd (Papers.Graph.fin_nd n) hs
      (fun i _ => Papers.Graph.fin_mem n i) k
  have close (v : Fin n → Int) (vs : SupportedMask s v)
      (vn : ∀ k, evaluation (List.finRange n) C v k=0)
      (i : Fin n) (hi : i∈U) (zero : v i=0) : ∀ j, v j=0 := by
    apply mask_null_zero C («omit» s i) (circ.2 i ((supportOf_selected _ _).mpr hi)) v _ vn
    intro j hj
    by_cases z : j=i
    · simpa [z] using zero
    · exact vs j (fun p => hj (selected_omit.mpr ⟨p,z⟩))
  refine ⟨w,?_ ,fromMask w ws,?_ ,?_ ,?_⟩
  · intro eq
    have ma := (supportOf_selected _ _).mp ha
    simp [eq] at ma
  · intro i hi zero
    exact wa (close w ws wn i hi zero a)
  · intro k
    exact (evalEq w (fromMask w ws) k).trans (wn k)
  · intro v vs vn i hi zero
    exact close v (toMask v vs) (fun k => (evalEq v vs k).symm.trans (vn k)) i hi zero

theorem integral_independent_word (U : List (Fin n)) (nd : U.Nodup)
    (ind : Independent (integralSpanRules C) (supportOf U)) :
    Papers.RadonSupport.Independent U C U := by
  intro v vs vn
  exact mask_null_zero C (supportOf U) ind v
    (fun i hi => vs i (fun h => hi ((supportOf_selected _ _).mpr h)))
    (fun k => (evaluation_extend_supported U (List.finRange n) C v nd (Papers.Graph.fin_nd n) vs
      (fun i _ => Papers.Graph.fin_mem n i) k).symm.trans (vn k))

/-- A strict integral circuit on a distinct word is a circuit for
the same span rules used by NBC straightening. -/
theorem strict_integral_circuit_word (U : List (Fin n)) (nd : U.Nodup) (w : Fin n → Int)
    (circ : StrictCircuit U C U w) : circuitWord (integralSpanRules C) U := by
  let s := supportOf U
  constructor
  · intro ind
    have vanish := integral_independent_word C U nd ind w circ.2.1 circ.2.2.2.1
    obtain ⟨a,ha⟩ : ∃ a, a∈U := by
      cases U with
      | nil => exact False.elim (circ.1 rfl)
      | cons a U => exact ⟨a,List.mem_cons_self⟩
    exact circ.2.2.1 a ha (vanish a)
  · intro i hi a ha dep
    obtain ⟨v,vs,nz,null⟩ := null_witness_of_omitted C («omit» s i) a ha dep
    have uS : Supported U v := by
      intro j hj
      exact vs j (fun bad => hj ((supportOf_selected _ _).mp (selected_omit.mp bad).1))
    have zero : v i=0 := vs i (by simp)
    have along (k : Nat) : evaluation U C v k=0 :=
      (evaluation_extend_supported U (List.finRange n) C v nd (Papers.Graph.fin_nd n) uS
        (fun j _ => Papers.Graph.fin_mem n j) k).trans (null k)
    exact nz (circ.2.2.2.2 v uS along i ((supportOf_selected _ _).mp hi) zero a)

theorem independent_word_from_global (U : List (Fin n)) (nd : U.Nodup)
    (ind : Papers.RadonSupport.Independent (List.finRange n) C U) :
    Independent (integralSpanRules C) (supportOf U) := by
  intro a ha dep
  obtain ⟨w,ws,nz,wn⟩ := null_witness_of_omitted C (supportOf U) a ha dep
  have support : Supported U w := fun j hj => ws j (fun h => hj ((supportOf_selected _ _).mp h))
  exact nz (ind w support wn a)

end Papers.BrokenCircuit
