import P2_GroupLabelProximity.Proofs.LiftIntervalBases
import P2_GroupLabelProximity.Proofs.Reduction

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E]
variable {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- Direct presentation of the uniquely feasible complementary pair.
This makes all combinatorial parts of the reduction independent of a
particular library's restriction and contraction API. -/
theorem unique_lift_presentation (M : Matroid E) (s : Finset ι) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (A B C : Finset E) (separate : Disjoint A B)
    (common : Disjoint (A ∪ B) C) (hA : M.IsBase (↑(A ∪ C) : Set E))
    (hB : Feasible M s ψ f (B ∪ C))
    (only : ∀ T, T ⊆ A ∪ B → Feasible M s ψ f (T ∪ C) → T = B) :
    ∃ M', UniquePair M' s ψ (translate ψ f C) A B := by
  obtain ⟨M', ground, bases⟩ := matroid_of_lift_interval M A B C separate common hA hB.1
  have equivalence (T : Finset E) (inside : T ⊆ A ∪ B) :
      Feasible M' s ψ (translate ψ f C) T ↔ Feasible M s ψ f (T ∪ C) := by
    unfold Feasible
    rw [bases, and_iff_right inside]
    exact and_congr_right (fun _ => (avoids_lift_iff
      (s := s) (ψ := ψ) (f := f) (common.mono_left inside)).symm)
  refine ⟨M', separate, ground, (bases A).mpr ⟨subset_union_left,hA⟩,
    (equivalence B subset_union_right).mpr hB, ?_⟩
  intro T good
  have inside := ((bases T).mp good.1).1
  exact only T inside ((equivalence T inside).mp good)

variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i}
variable {f : (i : ι) → G i}

theorem nearest_pair_exists {A B : Finset E} (hA : M.IsBase (A : Set E))
    (hB : Feasible M s ψ f B)
    (nearest : ∀ T, Feasible M s ψ f T → (B \ A).card ≤ (T \ A).card) :
    ∃ M', UniquePair M' s ψ (translate ψ f (A ∩ B)) (A \ B) (B \ A) := by
  obtain ⟨disjoint,separate,base,good,only⟩ := nearest_pair_lift_obligations hA hB nearest
  exact unique_lift_presentation M s ψ f _ _ _ disjoint separate base good only

theorem retain_first_exists {A B S : Finset E} (pair : UniquePair M s ψ f A B)
    (hS : S ⊆ A) :
    ∃ C ⊆ B, ∃ M', UniquePair M' s ψ (translate ψ f C) S (B \ C) := by
  obtain ⟨C,hC,_,base⟩ := complementary_extension pair.first_base pair.feasible.1 pair.disjoint hS
  obtain ⟨disjoint,separate,good,only⟩ := retain_lift_obligations pair hS hC base
  exact ⟨C,hC,unique_lift_presentation M s ψ f _ _ _ disjoint separate base good only⟩

theorem retain_second_exists {A B S : Finset E} (pair : UniquePair M s ψ f A B)
    (hS : S ⊆ B) :
    ∃ T ⊆ A, ∃ M', UniquePair M' s ψ (translate ψ f (B \ S)) T S := by
  obtain ⟨T,hT,_,lift⟩ := complementary_extension pair.feasible.1 pair.first_base
    pair.disjoint.symm (show B \ S ⊆ B from sdiff_subset)
  have base : M.IsBase (↑(T ∪ (B \ S)) : Set E) := by simpa only [union_comm] using lift
  obtain ⟨disjoint,separate,good,only⟩ := retain_lift_obligations pair hT sdiff_subset base
  obtain ⟨M',retained⟩ := unique_lift_presentation M s ψ f _ _ _ disjoint separate base good only
  have cancel : B \ (B \ S) = S := by
    ext x
    have inB (hx : x ∈ S) := hS hx
    simp only [mem_sdiff]
    tauto
  exact ⟨T,hT,M',by simpa only [cancel] using retained⟩

end BasisExchange.P2
