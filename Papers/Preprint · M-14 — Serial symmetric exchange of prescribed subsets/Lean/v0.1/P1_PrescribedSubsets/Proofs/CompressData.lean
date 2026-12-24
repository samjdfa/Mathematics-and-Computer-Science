import P1_PrescribedSubsets.Proofs.Quotas
/-! Section 5. Restrict a rank-one decomposition to a basis of its span.
Keeping a zero coefficient, if one occurs, is harmless for chain lifting. -/
namespace BasisExchange.P1.Compress
open Set Matroid Submodule Represented Cut Serial Coordinates Realize Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X S : Set E} {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem span_test (ha : (VM K v).IsBase A) (hc : S.ncard = A.ncard)
    (h : ∀ F : V →ₗ[K] K, (∀ i ∈ S, F (v i) = 0) → ∀ i ∈ A, F (v i) = 0) :
    (VM K v).IsBase S := by
  obtain ⟨I,hi⟩ := (VM K v).exists_isBasis' S
  obtain ⟨Z,hz,hiz⟩ := hi.indep.exists_isBase_superset
  obtain ⟨u,hu⟩ := coords hz
  have he : Z ⊆ I := by
    intro z hzz
    by_contra hn
    have hu0 : ∀ i ∈ I, u z (v i) = 0 := fun i hii =>
      (hu z hzz i (hiz hii)).trans (if_neg (fun (eq : z = i) => hn (eq.symm ▸ hii)))
    have hh : ∀ i ∈ S, u z (v i) = 0 := fun i hsi =>
      span_zero hu0 (in_span hi.indep ((hi.isBasis (by simp [VM])).subset_closure hsi))
    have ht := span_zero (h (u z) hh) (base_span ha z)
    rw [hu z hzz z hzz,if_pos rfl] at ht
    exact one_ne_zero ht
  have hzs := he.trans hi.subset
  rwa [← eq_of_subset_of_ncard_le hzs (hc.trans (ha.ncard_eq_ncard_of_isBase hz)).le]

theorem expand_subset (ha : (VM K v).IsBase A) (hf : Coord K v A f)
    (hs : S ⊆ A) (F : V →ₗ[K] K) (hz : ∀ i ∈ A \ S, F (v i) = 0) (e : E) :
    ∑ i : S, f i.val (v e) * F (v i.val) = F (v e) := by
  have h := congrArg F (expand hf Subset.rfl (base_span ha e))
  unfold sumOn at h
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [← Finset.sum_subtype S.toFinset (fun i => (Set.mem_toFinset : i ∈ S.toFinset ↔ i ∈ S))
    (fun i => f i (v e) * F (v i))]
  refine Eq.trans (Finset.sum_subset (Set.toFinset_subset_toFinset.mpr hs) ?_) h
  intro i hi hni
  rw [hz i ⟨mem_toFinset.mp hi,fun h => hni (mem_toFinset.mpr h)⟩,mul_zero]

theorem sparsify {J : Type} [Fintype J] (w : E → J × J → K) (B : Set E)
    {z : J × J → K} (hz : z ∈ span K (w '' B)) :
    ∃ S : Set E, S ⊆ B ∧ S.ncard ≤ (Fintype.card J)^2 ∧
      ∃ c : S → K, ∑ i : S, c i • w i.val = z := by
  let M := VM K w
  obtain ⟨S,hS⟩ := M.exists_isBasis' B
  have hsp : span K (w '' B) ≤ span K (w '' S) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact in_span hS.indep ((hS.isBasis (by simp [M,VM])).subset_closure hi)
  have hc := Submodule.finrank_le (span K (w '' S))
  rw [indep_span_dim ((vector_indep_iff _ _).mp hS.indep),Module.finrank_pi,Fintype.card_prod] at hc
  refine ⟨S,hS.subset,by rwa [pow_two],?_⟩
  have he : range (fun i : S => w i.val) = w '' S := by
    ext x; exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩
  exact (mem_span_range_iff_exists_fun K).mp (by rw [he]; exact hsp hz)

def U (v : E → V) (f : E → V →ₗ[K] K) (X : Set E) {S : Set E} (c : S → K) :
    (S → K) →ₗ[K] (X → K) :=
  LinearMap.pi fun j => ∑ i : S, (c i * f j.val (v i.val)) • (LinearMap.proj i)
def T (v : E → V) (g : E → V →ₗ[K] K) (X S : Set E) :
    (X → K) →ₗ[K] (S → K) :=
  LinearMap.pi fun i => ∑ j : X, g i.val (v j.val) • (LinearMap.proj j)

theorem U_entry (c : S → K) (i : S) (j : X) :
    U v f X c (unitVec K i) j = c i * f j.val (v i.val) := by
  simp [U,LinearMap.sum_apply,unit_apply,ite_mul,mul_ite]
theorem T_entry (j : X) (i : S) :
    T v g X S (unitVec K j) i = g i.val (v j.val) := by
  simp [T,LinearMap.sum_apply,unit_apply,ite_mul,mul_ite]

theorem small_identity (hb : (VM K v).IsBase B) (hf : Coord K v A f)
    (hg : Coord K v B g) (hx : X ⊆ A \ B) :
    ∃ S : Set E, S ⊆ B \ A ∧ S.ncard ≤ X.ncard^2 ∧
      ∃ c : S → K, ∀ w, U v f X c (T v g X S w) = w := by
  let W : E → X × X → K := fun i j => f j.1.val (v i) * g i (v j.2.val)
  let z : X × X → K := fun j => if j.1 = j.2 then 1 else 0
  have he : ∑ i : ↥(B \ A), W i.val = z := by
    funext j
    rw [Finset.sum_apply]
    have hz : ∀ i ∈ B \ (B \ A), f j.1.val (v i) = 0 := by
      intro i hi
      have hia : i ∈ A := by by_contra hn; exact hi.2 ⟨hi.1,hn⟩
      exact (hf _ (hx j.1.property).1 i hia).trans (if_neg
        (fun (e : j.1.val = i) => (hx j.1.property).2 (e.symm ▸ hi.1)))
    have hh := expand_subset hb hg (diff_subset : B \ A ⊆ B) _ hz j.2.val
    rw [hf _ (hx j.1.property).1 _ (hx j.2.property).1] at hh
    have hii := Subsingleton.elim (B.fintypeDiffLeft A) (@Subtype.fintype E (Membership.mem (B \ A)) (fun a => Classical.propDecidable _) _)
    rw [hii]
    simpa only [W,z,mul_comm,Subtype.ext_iff] using hh
  have hz : z ∈ span K (W '' (B \ A)) := by
    rw [← he]; apply Submodule.sum_mem
    intro i _; exact subset_span ⟨i.val,i.property,rfl⟩
  obtain ⟨S,hs,hc,c,hc'⟩ := sparsify W _ hz
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hc
  refine ⟨S,hs,hc,c,?_⟩
  have ht (j : X) : U v f X c (T v g X S (unitVec K j)) = unitVec K j := by
    funext k
    have hh := congrFun hc' (k,j)
    rw [Finset.sum_apply] at hh
    simp only [W,z,Pi.smul_apply,smul_eq_mul] at hh
    rw [unit_apply]
    simpa only [U,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      T_entry,smul_eq_mul,mul_assoc] using hh
  intro w
  rw [← units w,map_sum,map_sum]
  simp only [map_smul,ht]
end
end BasisExchange.P1.Compress
