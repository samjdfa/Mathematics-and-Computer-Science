import OrientationPapers.RealEmptyTriangulation

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V]

def positiveWeights (w : E → ℝ) : E → ℝ := fun e => max (w e) 0
def negativeWeights (w : E → ℝ) : E → ℝ := fun e => max (-w e) 0

theorem positiveWeights_support (w : E → ℝ) : weightSupport (positiveWeights w)=positives w := by
  ext e
  by_cases h : 0<w e
  · simp [positiveWeights,positives,max_eq_left h.le,h,ne_of_gt h]
  · simp [positiveWeights,positives,max_eq_right (le_of_not_gt h),h]

theorem negativeWeights_support (w : E → ℝ) : weightSupport (negativeWeights w)=negatives w := by
  ext e
  by_cases h : w e<0
  · simp [negativeWeights,negatives,max_eq_left (by linarith : 0≤-w e),h,ne_of_lt h]
  · simp [negativeWeights,negatives,max_eq_right (by linarith : -w e≤0),h]

theorem weight_difference (w : E → ℝ) : positiveWeights w-negativeWeights w=w := by
  funext e
  by_cases h : 0≤w e
  · simp [positiveWeights,negativeWeights,Pi.sub_apply,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [positiveWeights,negativeWeights,Pi.sub_apply,max_eq_right (le_of_not_ge h),
      max_eq_left (by linarith : 0≤-w e)]

private theorem circuit_scalar {C : E → V} {S : Finset E} {v : E → ℝ}
    (circ : RealCircuit C S) (rel : RayRelation C S v) (i : E) (vi : v i≠0)
    (a : E → ℝ) (asup : weightSupport a⊆S) (null : combination C a=0) :
    a=(a i/v i) • v := by
  classical
  let t := a i/v i
  let z := a-t • v
  have zi : z i=0 := by change a i-(a i/v i)*v i=0; rw [div_mul_cancel₀ _ vi,sub_self]
  have iS := rel.1 ▸ (mem_weightSupport v i).mpr vi
  have strict : S.erase i⊂S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset _ _,fun h => (Finset.not_mem_erase i S) (h.symm ▸ iS)⟩
  have zs : weightSupport z⊆S.erase i := by
    intro j hj
    have nz := (mem_weightSupport z j).mp hj
    have ne : j≠i := fun eq => nz (eq.symm ▸ zi)
    have jS : j∈S := by
      by_contra no
      have az : a j=0 := by by_contra h; exact no (asup ((mem_weightSupport _ _).mpr h))
      have vz : v j=0 := by by_contra h; exact no (rel.1 ▸ (mem_weightSupport _ _).mpr h)
      exact nz (by simp [z,Pi.sub_apply,Pi.smul_apply,az,vz])
    exact Finset.mem_erase.mpr ⟨ne,jS⟩
  have z0 : combination C z=0 := by simp [z,map_sub,map_smul,null,rel.2.2]
  exact sub_eq_zero.mp (circ.2 _ strict z zs z0)

private theorem circuit_signs {C : E → V} (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    {S : Finset E} {v : E → ℝ} (rel : RayRelation C S v) :
    (∃ i, 0<v i) ∧ (∃ j, v j<0) := by
  classical
  have sum : (∑ e, v e)=0 := by rw [← section_evaluation C ℓ norm,rel.2.2,map_zero]
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by by_contra! no; exact rel.2.1 (funext no)
  constructor
  · by_contra! no
    have vi : v i<0 := lt_of_le_of_ne (no i) hi
    have s : (∑ e, v e)≤v i := by
      rw [← Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)]
      exact add_le_of_nonpos_left (Finset.sum_nonpos (fun e _ => no e))
    linarith
  · by_contra! no
    have vi : 0<v i := lt_of_le_of_ne (no i) (Ne.symm hi)
    have s : v i≤∑ e, v e := Finset.single_le_sum (fun e _ => no e) (Finset.mem_univ i)
    linarith

/-- The two sign cones of a real circuit meet in its Radon ray.
The coefficient is unique up to scale, by deleting one coordinate
from the difference of two dependencies. -/
theorem real_circuit_ray {C : E → V} (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    {S : Finset E} {v : E → ℝ} (circ : RealCircuit C S) (rel : RayRelation C S v) (q : V) :
    InCone C (positives v) q ∧ InCone C (negatives v) q ↔
      ∃ t : ℝ, 0≤t ∧ q=t • combination C (positiveWeights v) := by
  obtain ⟨⟨i,vi⟩,j,vj⟩ := circuit_signs ℓ norm rel
  constructor
  · rintro ⟨⟨a,ap,ae⟩,⟨b,bp,be⟩⟩
    let z := a-b
    have aS : weightSupport a⊆S := by
      intro e he
      have pos : 0<v e := by simpa [positives] using ap.1 he
      exact rel.1 ▸ (mem_weightSupport _ _).mpr (ne_of_gt pos)
    have bS : weightSupport b⊆S := by
      intro e he
      have neg : v e<0 := by simpa [negatives] using bp.1 he
      exact rel.1 ▸ (mem_weightSupport _ _).mpr (ne_of_lt neg)
    have zS : weightSupport z⊆S := by
      intro e he
      by_contra no
      have av : a e=0 := by by_contra h; exact no (aS ((mem_weightSupport _ _).mpr h))
      have bv : b e=0 := by by_contra h; exact no (bS ((mem_weightSupport _ _).mpr h))
      exact (mem_weightSupport _ _).mp he (by simp [z,Pi.sub_apply,av,bv])
    have z0 : combination C z=0 := by simp [z,ae,be]
    have bi : b i=0 := by
      by_contra ne
      have ex : v i<0 := by simpa [negatives] using bp.1 ((mem_weightSupport _ _).mpr ne)
      exact (not_lt_of_ge vi.le) ex
    let t := a i/v i
    have scaled : z=t • v := by
      simpa [t,z,Pi.sub_apply,bi] using circuit_scalar circ rel i (ne_of_gt vi) z zS z0
    have weight : a=t • positiveWeights v := by
      funext e
      by_cases h : 0<v e
      · have bz : b e=0 := by
          by_contra ne
          have ex : v e<0 := by simpa [negatives] using bp.1 ((mem_weightSupport _ _).mpr ne)
          exact (not_lt_of_ge h.le) ex
        simpa [z,bz,Pi.sub_apply,Pi.smul_apply,positiveWeights,max_eq_left h.le] using congrFun scaled e
      · have az : a e=0 := by
          by_contra ne
          exact h (by simpa [positives] using ap.1 ((mem_weightSupport _ _).mpr ne))
        simp [az,positiveWeights,max_eq_right (le_of_not_gt h)]
    exact ⟨t,div_nonneg (ap.2 i) vi.le,by rw [← ae,weight,map_smul]⟩
  · rintro ⟨t,tp,rfl⟩
    have posneg : combination C (positiveWeights v)=combination C (negativeWeights v) := by
      have eq := congrArg (combination C) (weight_difference v)
      rw [map_sub,rel.2.2] at eq
      exact sub_eq_zero.mp eq
    have supports (a : E → ℝ) : weightSupport (t • a)⊆weightSupport a := by
      intro e he
      rw [mem_weightSupport] at he ⊢
      intro z
      exact he (by simp [Pi.smul_apply,z])
    constructor
    · exact ⟨t • positiveWeights v,⟨(supports _).trans (positiveWeights_support v).le,
        fun e => mul_nonneg tp (le_max_right _ _)⟩,by rw [map_smul]⟩
    · exact ⟨t • negativeWeights v,⟨(supports _).trans (negativeWeights_support v).le,
        fun e => mul_nonneg tp (le_max_right _ _)⟩,by rw [map_smul,posneg]⟩

def RefinesIndependent {C : E → V} (T : RealTriangulation C) : Prop :=
  ∀ S, FaceIndependent C S → ∀ q, InCone C S q →
    ∃ F, T.face F ∧ InCone C F q ∧ ∀ v, InCone C F v → InCone C S v

/-- A real triangulation refining all independent cones must
contain every circuit Radon point. The proof compares the actual
fan coefficients in the two sign cones. -/
theorem real_refinement_radon {C : E → V} (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (T : RealTriangulation C) (refines : RefinesIndependent T) :
    CircuitPointsPresent C := by
  classical
  intro S v circ rel
  obtain ⟨⟨i,vi⟩,j,vj⟩ := circuit_signs ℓ norm rel
  have pSubset : positives v⊂S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_ ,?_⟩
    · intro a ha
      have hp : 0<v a := by simpa [positives] using ha
      exact rel.1 ▸ (mem_weightSupport v a).mpr (ne_of_gt hp)
    · intro eq
      have h : j∈positives v := eq.symm ▸ (rel.1 ▸ (mem_weightSupport v j).mpr (ne_of_lt vj))
      have pos : 0<v j := by simpa [positives] using h
      exact (not_lt_of_ge pos.le) vj
  have nSubset : negatives v⊂S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_ ,?_⟩
    · intro a ha
      have hn : v a<0 := by simpa [negatives] using ha
      exact rel.1 ▸ (mem_weightSupport v a).mpr (ne_of_lt hn)
    · intro eq
      have h : i∈negatives v := eq.symm ▸ (rel.1 ▸ (mem_weightSupport v i).mpr (ne_of_gt vi))
      have neg : v i<0 := by simpa [negatives] using h
      exact (not_lt_of_ge vi.le) neg
  let q := combination C (positiveWeights v)
  have both := (real_circuit_ray ℓ norm circ rel q).mpr ⟨1,zero_le_one,(one_smul ℝ q).symm⟩
  have qNz : q≠0 := by
    have pos : 0<ℓ q := by
      rw [section_evaluation C ℓ norm]
      exact (by simpa [positiveWeights,max_eq_left vi.le] using vi : 0<positiveWeights v i).trans_le
        (Finset.single_le_sum (fun e _ => le_max_right _ _) (Finset.mem_univ i))
    intro h
    rw [h,map_zero] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨F,fFace,⟨a,ap,ae⟩,fWithin⟩ := refines (positives v) (circ.2 _ pSubset) q both.1
  obtain ⟨G,gFace,⟨b,bp,be⟩,gWithin⟩ := refines (negatives v) (circ.2 _ nSubset) q both.2
  have same := T.intersection F G fFace gFace a b ap bp (ae.trans be.symm)
  obtain ⟨e,ne⟩ : ∃ e, a e≠0 := by
    by_contra! no
    have az : a=0 := funext no
    exact qNz (by rw [← ae,az,map_zero])
  have eF := ap.1 ((mem_weightSupport a e).mpr ne)
  have eG := bp.1 ((mem_weightSupport b e).mpr (same ▸ ne))
  have column (H : Finset E) (h : e∈H) : InCone C H (C e) := by
    let w (i : E) := if i=e then 1 else 0
    refine ⟨w,⟨?_ ,fun i => by by_cases z : i=e <;> simp [w,z]⟩,?_⟩
    · intro i hi
      by_cases eq : i=e
      · exact eq.symm ▸ h
      · simp [w,eq] at hi
    · change (∑ i, w i • C i)=C e
      rw [Finset.sum_eq_single e]
      · simp [w]
      · intro i _ z
        simp [w,z]
      · simp
  refine ⟨e,(normalized_cone_iff_convex C ℓ norm _ _ (norm e)).mp (fWithin _ (column F eF)),
    (normalized_cone_iff_convex C ℓ norm _ _ (norm e)).mp (gWithin _ (column G eG))⟩

end Papers.RealRadon
