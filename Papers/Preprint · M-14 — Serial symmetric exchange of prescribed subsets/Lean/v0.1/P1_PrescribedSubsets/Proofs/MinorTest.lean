import P1_PrescribedSubsets.Proofs.Compression
/-! Equation (7) as injectivity of the two square linear maps.
The indexing sets need no chosen ordering. -/
namespace BasisExchange.P1.Minors
open Set Matroid Submodule Represented Cut Serial Coordinates Compress
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X Y : Set E} {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def test (v : E → V) (f : E → V →ₗ[K] K) (X Y : Set E) :
    (X → K) →ₗ[K] (Y → K) :=
  LinearMap.pi fun i => ∑ j : X, f j.val (v i.val) • (LinearMap.proj j)

theorem test_entry (x : X → K) (i : Y) :
    test v f X Y x i = ∑ j : X, f j.val (v i.val) * x j := by
  simp [test,LinearMap.sum_apply]

theorem single_minor (ha : (VM K v).IsBase A) (hf : Coord K v A f)
    (hx : X ⊆ A) (hy : Disjoint A Y) (hc : X.ncard = Y.ncard) :
    (VM K v).IsBase ((A \ X) ∪ Y) ↔ Function.Injective (test v f X Y) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro hs x hz
    let ψ : V →ₗ[K] K := ∑ j : X, x j • f j.val
    have hh : ∀ i ∈ (A \ X) ∪ Y, ψ (v i) = 0 := by
      intro i hi
      dsimp only [ψ]
      rw [LinearMap.sum_apply]
      rcases hi with hi|hi
      · apply Finset.sum_eq_zero
        intro j _
        have hne : j.val ≠ i := fun e => hi.2 (e ▸ j.property)
        rw [LinearMap.smul_apply,hf _ (hx j.property) _ hi.1,if_neg hne,smul_zero]
      · have he := congrFun hz ⟨i,hi⟩
        rw [test_entry] at he
        simpa only [LinearMap.smul_apply,smul_eq_mul,mul_comm,Pi.zero_apply] using he
    funext j
    have h := span_zero hh (base_span hs j.val)
    dsimp only [ψ] at h
    rw [LinearMap.sum_apply,Finset.sum_eq_single j] at h
    · simpa [LinearMap.smul_apply,hf _ (hx j.property) _ (hx j.property),if_pos rfl,
        smul_eq_mul,mul_one] using h
    · intro k _ hne
      rw [LinearMap.smul_apply,hf _ (hx k.property) _ (hx j.property),
        if_neg (fun e => hne (Subtype.ext e)),smul_zero]
    · simp
  · intro h
    apply span_test ha
    · rw [ncard_union_eq (hy.mono_left diff_subset),← hc,ncard_diff_add_ncard_of_subset hx]
    intro F hF a ha'
    have hz : ∀ i ∈ A \ X, F (v i) = 0 := fun _ h => hF _ (Or.inl h)
    have he : test v f X Y (fun j => F (v j.val)) = 0 := by
      funext i
      rw [test_entry,expand_subset ha hf hx F hz,hF _ (Or.inr i.property)]; rfl
    by_cases hax : a ∈ X
    · exact congrFun (h _ he) ⟨a,hax⟩
    · exact hz _ ⟨ha',hax⟩

theorem two_minors (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B) (hy : Y ⊆ B \ A)
    (hc : X.ncard = Y.ncard) :
    Good (VM K v) A B X Y ↔ Function.Injective (test v f X Y) ∧
      Function.Injective (test v g Y X) :=
  and_congr (single_minor ha hf (hx.trans diff_subset) (disjoint_left.mpr fun _ h g => (hy g).2 h) hc)
    (single_minor hb hg (hy.trans diff_subset) (disjoint_left.mpr fun _ h g => (hx g).2 h) hc.symm)

def out (v : E → V) (f : E → V →ₗ[K] K) (X : Set E) (i : E) (j : X) := f j.val (v i)
def row (v : E → V) (g : E → V →ₗ[K] K) (X : Set E) (i : E) (j : X) := g i (v j.val)

theorem outputs_indep (hc : X.ncard = Y.ncard) (ht : Function.Injective (test v f X Y)) :
    LinearIndepOn K (out v f X) Y := by
  have he : Module.finrank K (X → K) = Module.finrank K (Y → K) := by
    simp only [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hc]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp ht
  change LinearIndependent K (fun i : Y => out v f X i.val)
  rw [Fintype.linearIndependent_iff]
  intro c hh i
  obtain ⟨z,hz⟩ := hs (Realize.unitVec K i)
  have heq : ∑ k : Y, c k * test v f X Y z k = 0 := by
    simp only [test_entry,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hj := congrFun hh j
    rw [Finset.sum_apply] at hj
    simp only [Pi.smul_apply,smul_eq_mul,out,Pi.zero_apply] at hj
    rw [← Finset.sum_mul,hj,zero_mul]
  rw [hz] at heq
  simpa [Realize.unit_apply,mul_ite] using heq

theorem rows_indep (ht : Function.Injective (test v g Y X)) :
    LinearIndepOn K (row v g X) Y := by
  change LinearIndependent K (fun i : Y => row v g X i.val)
  rw [Fintype.linearIndependent_iff]
  intro c hh i
  have he : test v g Y X c = 0 := by
    funext j
    have hj := congrFun hh j
    rw [Finset.sum_apply] at hj
    simpa only [test_entry,Pi.smul_apply,smul_eq_mul,row,mul_comm] using hj
  exact congrFun (ht (he.trans (map_zero (test v g Y X)).symm)) i

theorem first_support (_ha : (VM K v).IsBase A) (hf : Coord K v A f)
    {x b : E} (hx : x ∈ A) (_hb : b ∉ A) (h : (VM K v).IsBase ((A \ {x}) ∪ {b})) :
    f x (v b) ≠ 0 := by
  intro hn
  have hz : ∀ i ∈ (A \ {x}) ∪ {b}, f x (v i) = 0 := by
    rintro i (hi|hi)
    · exact (hf _ hx _ hi.1).trans (if_neg (Ne.symm hi.2))
    · rw [mem_singleton_iff.mp hi]; exact hn
  have h' := span_zero hz (base_span h x)
  rw [hf _ hx _ hx,if_pos rfl] at h'
  exact one_ne_zero h'

end
end BasisExchange.P1.Minors
