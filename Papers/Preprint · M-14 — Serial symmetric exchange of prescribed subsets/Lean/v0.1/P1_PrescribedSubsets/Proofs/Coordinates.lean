import P1_PrescribedSubsets.Proofs.InvariantCut
import P1_PrescribedSubsets.Proofs.VectorMatroid

/-! Basis coordinates on the original (possibly non-spanning) labelled family. -/
namespace BasisExchange.P1.Coordinates
open Set Matroid Submodule Represented Cut Serial
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X S : Set E} {a b : E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev VM (K : Type) [Field K] [Module K V] [FiniteDimensional K V] (v : E → V) :=
  vectorMatroid (K := K) v

def sumOn (S : Set E) {W : Type} [AddCommMonoid W] (f : E → W) :=
  ∑ e ∈ S.toFinset, f e

def Coord (K : Type) [Field K] [Module K V] (v : E → V) (A : Set E)
    (f : E → V →ₗ[K] K) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, f i (v j) = if i = j then 1 else 0

theorem coords (ha : (VM K v).IsBase A) : ∃ f, Coord K v A f := by
  have hi : LinearIndependent K (fun a : A => v a.val) := (vector_indep_iff v A).mp ha.indep
  obtain ⟨g,hg⟩ := hi.repr.exists_extend
  refine ⟨fun i => if h : i ∈ A then (Finsupp.lapply ⟨i,h⟩).comp g else 0,?_⟩
  intro i hi' j hj
  simp only [dif_pos hi',LinearMap.comp_apply]
  let w : span K (range fun a : A => v a.val) :=
    ⟨v j,subset_span ⟨⟨j,hj⟩,rfl⟩⟩
  have hh : g (v j) = hi.repr w := LinearMap.congr_fun hg w
  rw [hh,hi.repr_eq_single ⟨j,hj⟩ w rfl]
  simp [Finsupp.single_apply,eq_comm]

theorem in_span {S : Set E} (hi : (VM K v).Indep S) (h : a ∈ (VM K v).closure S) :
    v a ∈ span K (v '' S) := by
  by_contra hn
  obtain ⟨hl,ha⟩ := ((vector_indep_iff v S).mp hi).not_mem_span_iff.mp hn
  exact ((hi.not_mem_closure_iff (by simp [VM])).mpr ⟨(vector_indep_iff _ _).mpr hl,ha⟩) h

theorem base_span (ha : (VM K v).IsBase A) (e : E) : v e ∈ span K (v '' A) :=
  in_span ha.indep (by rw [ha.closure_eq]; simp [VM])

theorem span_zero {f : V →ₗ[K] K} (hf : ∀ i ∈ S, f (v i) = 0)
    {w : V} (hw : w ∈ span K (v '' S)) : f w = 0 := by
  have hs : span K (v '' S) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hf i hi
  exact hs hw

theorem swap (ha : (VM K v).IsBase A) {f : E → V →ₗ[K] K} (hf : Coord K v A f)
    (ha' : a ∈ A) (h : f a (v b) ≠ 0) : (VM K v).IsBase ((A \ {a}) ∪ {b}) := by
  rw [union_singleton]
  apply ha.exchange_base_of_not_mem_closure ha' _ (by simp [VM])
  intro hc
  apply h
  apply span_zero (S := A \ {a}) (v := v) _ (in_span (ha.indep.diff _) hc)
  intro j hj
  exact (hf a ha' j hj.1).trans (if_neg (Ne.symm hj.2))

def proj (v : E → V) (f : E → V →ₗ[K] K) (S : Set E) : V →ₗ[K] V :=
  ∑ e ∈ S.toFinset, (f e).smulRight (v e)

theorem proj_apply (v : E → V) (f : E → V →ₗ[K] K) (S : Set E) (w : V) :
    proj v f S w = sumOn S (fun i => f i w • v i) := by
  simp [proj,LinearMap.sum_apply,sumOn]

theorem proj_col {f : E → V →ₗ[K] K} (hf : Coord K v A f) (hs : S ⊆ A) (ha : a ∈ A) :
    proj v f S (v a) = if a ∈ S then v a else 0 := by
  rw [proj_apply,sumOn]
  rw [Finset.sum_congr (s₂ := S.toFinset) (g := fun i => if i = a then v a else 0) rfl
    (by
      intro i hi
      rw [hf i (hs (Set.mem_toFinset.mp hi)) a ha]
      split <;> simp_all)]
  simp

theorem expand {f : E → V →ₗ[K] K} (hf : Coord K v A f) (hs : S ⊆ A)
    {w : V} (hw : w ∈ span K (v '' S)) :
    sumOn S (fun i => f i w • v i) = w := by
  rw [← proj_apply]
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,hi,rfl⟩ := hw
    rw [proj_col hf hs (hs hi),if_pos hi]
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,h,g]
  | smul _ _ _ h => rw [map_smul,h]

theorem trace_sum {I J : Set E} {g : E → V →ₗ[K] K} {u : E → V}
    {P : V →ₗ[K] V}
    (hi : ∀ i ∈ I, P (v i) = sumOn J (fun j => g j (v i) • u j))
    {f : E → V →ₗ[K] K}
    (hj : ∀ j ∈ J, sumOn I (fun i => f i (u j) • v i) = u j)
    (hu : ∀ j ∈ J, g j (u j) = 1) :
    sumOn I (fun i => f i (P (v i))) = (J.ncard : K) := by
  unfold sumOn at *
  calc
    _ = ∑ i ∈ I.toFinset, ∑ j ∈ J.toFinset, g j (v i) * f i (u j) := by
      apply Finset.sum_congr rfl
      intro i hii
      change f i (P (v i)) = _
      rw [hi i (mem_toFinset.mp hii), map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = ∑ j ∈ J.toFinset, (1 : K) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hjj
      have hh := congrArg (g j) (hj j (mem_toFinset.mp hjj))
      rw [map_sum,hu j (mem_toFinset.mp hjj)] at hh
      simpa only [map_smul, smul_eq_mul, mul_comm] using hh
    _ = _ := by simp [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
end
end BasisExchange.P1.Coordinates
