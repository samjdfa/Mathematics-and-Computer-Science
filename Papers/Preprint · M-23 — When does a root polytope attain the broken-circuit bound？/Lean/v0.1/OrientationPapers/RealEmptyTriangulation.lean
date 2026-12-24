import OrientationPapers.RealRadonCircuits

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V]

def NonnegativeOn (S : Finset E) (v : E → ℝ) : Prop :=
  weightSupport v⊆S ∧ ∀ e, 0≤v e

def InCone (C : E → V) (S : Finset E) (q : V) : Prop :=
  ∃ v, NonnegativeOn S v ∧ combination C v=q

def InConvexSection (C : E → V) (S : Finset E) (q : V) : Prop :=
  ∃ v, NonnegativeOn S v ∧ (∑ e, v e)=1 ∧ combination C v=q

theorem section_evaluation (C : E → V) (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1) (v : E → ℝ) :
    ℓ (combination C v)=∑ e, v e := by
  change ℓ (∑ e, v e • C e)=_
  simp [map_sum,map_smul,norm,smul_eq_mul]

theorem normalized_cone_iff_convex (C : E → V) (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (S : Finset E) (q : V) (normQ : ℓ q=1) :
    InCone C S q ↔ InConvexSection C S q := by
  constructor
  · rintro ⟨v,hn,eq⟩
    refine ⟨v,hn,?_ ,eq⟩
    rw [← section_evaluation C ℓ norm,eq,normQ]
  · rintro ⟨v,hn,_,eq⟩
    exact ⟨v,hn,eq⟩

def CircuitPointsPresent (C : E → V) : Prop :=
  ∀ S v, RealCircuit C S → RayRelation C S v →
    ∃ p, InConvexSection C (positives v) (C p) ∧ InConvexSection C (negatives v) (C p)

def EmptySimplex (C : E → V) (S : Finset E) : Prop :=
  ∀ e, InCone C S (C e) → e∈S

structure RealTriangulation (C : E → V) (labels : Finset E := Finset.univ) where
  face : Finset E → Prop
  inside : ∀ S, face S → S⊆labels
  independent : ∀ S, face S → FaceIndependent C S
  downward : ∀ S T, face T → S⊆T → face S
  intersection : ∀ S T, face S → face T →
    ∀ a b, NonnegativeOn S a → NonnegativeOn T b → combination C a=combination C b → a=b
  covers : ∀ q, InCone C labels q → ∃ S, face S ∧ InCone C S q

def FullUse {C : E → V} (T : RealTriangulation C) : Prop := ∀ e, T.face {e}

def vertexWeight (e : E) : E → ℝ := fun j => if j=e then 1 else 0

theorem vertexWeight_support (e : E) : weightSupport (vertexWeight e)={e} := by
  ext j
  by_cases h : j=e <;> simp [vertexWeight,h]

theorem vertexWeight_nonneg (e : E) : NonnegativeOn {e} (vertexWeight e) :=
  ⟨by rw [vertexWeight_support],fun j => by unfold vertexWeight; split <;> norm_num⟩

theorem vertexWeight_value (C : E → V) (e : E) : combination C (vertexWeight e)=C e := by
  unfold combination
  change (∑ j, vertexWeight e j • C j)=C e
  rw [Finset.sum_eq_single e]
  · simp [vertexWeight]
  · intro j _ ne
    simp [vertexWeight,ne]
  · simp

theorem supported_sub {S : Finset E} {a b : E → ℝ}
    (sa : weightSupport a⊆S) (sb : weightSupport b⊆S) :
    weightSupport (a-b)⊆S := by
  intro j h
  by_contra no
  have az : a j=0 := by by_contra e; exact no (sa ((mem_weightSupport _ _).mpr e))
  have bz : b j=0 := by by_contra e; exact no (sb ((mem_weightSupport _ _).mpr e))
  exact (mem_weightSupport _ _).mp h (by simp [Pi.sub_apply,az,bz])

theorem independent_equal {C : E → V} {S : Finset E} (ind : FaceIndependent C S)
    {a b : E → ℝ} (sa : weightSupport a⊆S) (sb : weightSupport b⊆S)
    (eq : combination C a=combination C b) : a=b := by
  apply sub_eq_zero.mp
  exact ind (a-b) (supported_sub sa sb) (by rw [map_sub,eq,sub_self])

theorem inCone_mono {C : E → V} {S T : Finset E} {q : V}
    (sub : S⊆T) : InCone C S q → InCone C T q := by
  rintro ⟨a,asup,eq⟩
  exact ⟨a,⟨asup.1.trans sub,asup.2⟩,eq⟩

theorem vertex_in_support {C : E → V} {S F : Finset E} {e : E}
    (ind : FaceIndependent C S) (sub : F⊆S) (eS : e∈S) (inF : InCone C F (C e)) :
    e∈F := by
  obtain ⟨v,hv,eq⟩ := inF
  have same := independent_equal ind (hv.1.trans sub)
    (by rw [vertexWeight_support]; exact Finset.singleton_subset_iff.mpr eS)
    (eq.trans (vertexWeight_value C e).symm)
  apply hv.1
  rw [same,vertexWeight_support]
  exact Finset.mem_singleton_self e

/-- Empty independent simplices meet along a common face when
every circuit Radon point is a labelled section point. The
separating dependence is conformal to the actual difference of
the two nonnegative representations. -/
theorem real_empty_intersection (C : E → V) (present : CircuitPointsPresent C)
    (S T : Finset E) (indS : FaceIndependent C S) (indT : FaceIndependent C T)
    (emptyS : EmptySimplex C S) (emptyT : EmptySimplex C T)
    (a b : E → ℝ) (asup : NonnegativeOn S a) (bsup : NonnegativeOn T b)
    (eq : combination C a=combination C b) : a=b := by
  by_contra different
  let w := a-b
  have wNz : w≠0 := fun h => different (sub_eq_zero.mp h)
  have wZero : combination C w=0 := by simp [w,eq]
  obtain ⟨J,v,circ,relation,conform⟩ := real_conformal_circuit C w wZero wNz
  have posIn : positives v⊆S := by
    intro j hj
    have vj : 0<v j := by simpa [positives] using hj
    have pos : 0<a j-b j := (conform j).1 vj
    have nn := bsup.2 j
    exact asup.1 ((mem_weightSupport _ _).mpr (by linarith))
  have negIn : negatives v⊆T := by
    intro j hj
    have vj : v j<0 := by simpa [negatives] using hj
    have neg : a j-b j<0 := (conform j).2 vj
    have nn := asup.2 j
    exact bsup.1 ((mem_weightSupport _ _).mpr (by linarith))
  obtain ⟨e,⟨p,ph,_,peq⟩,⟨q,qh,_,qeq⟩⟩ := present J v circ relation
  have pCone : InCone C (positives v) (C e) := ⟨p,ph,peq⟩
  have nCone : InCone C (negatives v) (C e) := ⟨q,qh,qeq⟩
  have eS := emptyS e (inCone_mono posIn pCone)
  have eT := emptyT e (inCone_mono negIn nCone)
  have ep := vertex_in_support indS posIn eS pCone
  have en := vertex_in_support indT negIn eT nCone
  have vp : 0<v e := by simpa [positives] using ep
  have vn : v e<0 := by simpa [negatives] using en
  exact (not_lt_of_ge vp.le) vn

theorem full_use_face_empty {C : E → V} (T : RealTriangulation C) (full : FullUse T)
    (S : Finset E) (face : T.face S) : EmptySimplex C S := by
  intro e cone
  obtain ⟨v,h,eq⟩ := cone
  have same := T.intersection S {e} face (full e) v (vertexWeight e) h
    (vertexWeight_nonneg e) (eq.trans (vertexWeight_value C e).symm)
  exact h.1 (by rw [same,vertexWeight_support]; simp)

private theorem sum_test_support (S : Finset E) :
    weightSupport (fun j => if j∈S then (1 : ℝ) else 0)=S := by
  ext e
  by_cases h : e∈S <;> simp [h]

/-- Every empty independent real simplex is forced into every
full-use triangulation. Choose the equal-weight point in its
relative interior and compare its representation in the fan. -/
theorem real_empty_simplex_face {C : E → V} (present : CircuitPointsPresent C)
    (T : RealTriangulation C) (full : FullUse T) (S : Finset E)
    (ind : FaceIndependent C S) (empty : EmptySimplex C S) : T.face S := by
  let a (j : E) := if j∈S then (1 : ℝ) else 0
  let q := combination C a
  have asup : weightSupport a=S := sum_test_support S
  have nonneg (j : E) : 0≤a j := by by_cases h : j∈S <;> simp [a,h]
  have qCone : InCone C Finset.univ q := ⟨a,⟨Finset.subset_univ _,nonneg⟩,rfl⟩
  obtain ⟨F,hF,b,bpos,eq⟩ := T.covers q qCone
  have same := real_empty_intersection C present S F ind (T.independent F hF)
    empty (full_use_face_empty T full F hF) a b ⟨by rw [asup],nonneg⟩ bpos eq.symm
  apply T.downward S F hF
  rw [← asup,same]
  exact bpos.1

theorem real_face_iff_empty {C : E → V} (present : CircuitPointsPresent C)
    (T : RealTriangulation C) (full : FullUse T) (S : Finset E) :
    T.face S ↔ FaceIndependent C S ∧ EmptySimplex C S :=
  ⟨fun h => ⟨T.independent S h,full_use_face_empty T full S h⟩,
    fun h => real_empty_simplex_face present T full S h.1 h.2⟩

/-- Condition 4 implies condition 5 for arbitrary real sections,
using convex coefficients for the circuit Radon points. -/
theorem real_full_use_triangulation_unique {C : E → V} (present : CircuitPointsPresent C)
    (T U : RealTriangulation C) (t : FullUse T) (u : FullUse U) :
    ∀ S, T.face S ↔ U.face S :=
  fun S => (real_face_iff_empty present T t S).trans (real_face_iff_empty present U u S).symm

end Papers.RealRadon
