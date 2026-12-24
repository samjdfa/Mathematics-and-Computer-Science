import Mathlib
import P2_GroupLabelProximity.Proofs.Sparse

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]
variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i}
variable {f : (i : ι) → G i}

/-- Uniquely feasible second basis in a complementary pair. -/
structure UniquePair (M : Matroid E) (s : Finset ι) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (A B : Finset E) : Prop where
  disjoint : Disjoint A B
  ground : M.E = (↑(A ∪ B) : Set E)
  first_base : M.IsBase (A : Set E)
  feasible : Feasible M s ψ f B
  unique : ∀ T, Feasible M s ψ f T → T = B

/-- Contract the common part of the two lifted bases, then restrict to
the two retained parts. -/
def pairMinor (M : Matroid E) (A B C : Finset E) : Matroid E :=
  (M ／ (C : Set E)) ↾ (↑(A ∪ B) : Set E)

def translate (ψ : E → (i : ι) → G i) (f : (i : ι) → G i)
    (C : Finset E) (i : ι) : G i :=
  f i - ∑ e ∈ C, ψ e i

private theorem contract_base_lift {C T : Set E}
    (hC : M.Indep C) (hTC : Disjoint T C) :
    (M ／ C).IsBase T ↔ M.IsBase (T ∪ C) := by
  first
  | exact hC.contract_isBase_iff hTC
  | exact hC.contract_isBase_iff_of_disjoint hTC
  | exact hC.isBase_contract_iff hTC
  | exact hC.isBasis_self.contract_isBase_iff hTC
  | have eq : (M ／ C).IsBase T ↔ M.IsBase (T ∪ C) ∧ Disjoint T C :=
      hC.isBasis_self.contract_isBase_iff
    simpa only [hTC, and_true] using eq
  | have eq : (M ／ C).IsBase T ↔ Disjoint T C ∧ M.IsBase (T ∪ C) :=
      hC.isBasis_self.contract_isBase_iff
    simpa only [hTC, true_and] using eq
  | have eq : (M ／ C).IsBase T ↔ M.IsBase (C ∪ T) ∧ Disjoint C T :=
      hC.isBasis_self.contract_isBase_iff
    simpa only [union_comm C T, hTC.symm, and_true] using eq
  | exact?
  | have eq : (M ／ C).IsBase T ↔ M.IsBase (T ∪ C) ∧ Disjoint T C := by exact?
    simpa [hTC] using eq
  | have eq : (M ／ C).IsBase T ↔ Disjoint T C ∧ M.IsBase (T ∪ C) := by exact?
    simpa [hTC] using eq

private theorem restrict_base_lift {R D T : Set E}
    (hD : M.IsBase D) (hDR : D ⊆ R) (hR : R ⊆ M.E) (hTR : T ⊆ R) :
    (M ↾ R).IsBase T ↔ M.IsBase T := by
  have span : M.Spanning R := by
    first
    | exact hD.spanning.superset hDR hR
    | exact hD.spanning.superset hDR
    | exact?
  constructor
  · intro h
    have hb : M.IsBasis T R := by
      first
      | exact (Matroid.restrict_isBase_iff.mp h)
      | exact?
    first
    | exact hb.isBase_of_spanning span
    | exact hb.isBase span
    | exact?
  · intro h
    have hb : M.IsBasis T R := by
      first
      | exact h.isBasis_of_subset hTR hR
      | exact h.isBasis_of_subset hTR
      | exact?
    first
    | exact Matroid.restrict_isBase_iff.mpr hb
    | exact?

theorem pairMinor_base_iff {A B C T : Finset E} (disj : Disjoint (A ∪ B) C)
    (hA : M.IsBase (↑(A ∪ C) : Set E)) (hB : M.IsBase (↑(B ∪ C) : Set E))
    (hT : T ⊆ A ∪ B) :
    (pairMinor M A B C).IsBase (T : Set E) ↔ M.IsBase (↑(T ∪ C) : Set E) := by
  have hC : M.Indep (C : Set E) :=
    hB.indep.subset (by simp only [coe_union]; exact Set.subset_union_right)
  have intervalDisjoint {U : Finset E} (hU : U ⊆ A ∪ B) :
      Disjoint (U : Set E) (C : Set E) :=
    Set.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp disj (hU hx) hy
  have hD : (M ／ (C : Set E)).IsBase (B : Set E) := by
    apply (contract_base_lift hC (intervalDisjoint subset_union_right)).2
    simpa only [coe_union] using hB
  have hR : (↑(A ∪ B) : Set E) ⊆ (M ／ (C : Set E)).E := by
    rw [Matroid.contract_ground]
    intro x hx
    refine ⟨?_, fun hc => Finset.disjoint_left.mp disj hx hc⟩
    rcases mem_union.mp hx with hx | hx
    · exact hA.subset_ground (mem_union.mpr (Or.inl hx))
    · exact hB.subset_ground (mem_union.mpr (Or.inl hx))
  unfold pairMinor
  rw [restrict_base_lift hD (fun _ hx => mem_union.mpr (Or.inr hx)) hR (fun _ hx => hT hx)]
  simpa only [coe_union] using contract_base_lift hC (intervalDisjoint hT)

theorem pairMinor_feasible_iff {A B C T : Finset E} (disj : Disjoint (A ∪ B) C)
    (hA : M.IsBase (↑(A ∪ C) : Set E)) (hB : M.IsBase (↑(B ∪ C) : Set E))
    (hT : T ⊆ A ∪ B) :
    Feasible (pairMinor M A B C) s ψ (translate ψ f C) T ↔
      Feasible M s ψ f (T ∪ C) := by
  unfold Feasible
  rw [pairMinor_base_iff disj hA hB hT]
  exact and_congr_right (fun _ => (avoids_lift_iff (s := s) (ψ := ψ) (f := f)
    (disj.mono_left hT)).symm)

/-- Uniqueness inside the lift interval descends to the restricted contraction. -/
theorem uniquePair_of_lifts {A B C : Finset E} (hAB : Disjoint A B)
    (disj : Disjoint (A ∪ B) C)
    (hA : M.IsBase (↑(A ∪ C) : Set E)) (hB : Feasible M s ψ f (B ∪ C))
    (onlyB : ∀ T, T ⊆ A ∪ B → Feasible M s ψ f (T ∪ C) → T = B) :
    UniquePair (pairMinor M A B C) s ψ (translate ψ f C) A B := by
  refine ⟨hAB, by simp [pairMinor], ?_, ?_, ?_⟩
  · exact (pairMinor_base_iff disj hA hB.1 subset_union_left).mpr hA
  · exact (pairMinor_feasible_iff disj hA hB.1 subset_union_right).mpr hB
  · intro T hT
    have sub : T ⊆ A ∪ B := by
      intro x hx
      have := hT.1.subset_ground hx
      simpa [pairMinor] using this
    exact onlyB T sub ((pairMinor_feasible_iff disj hA hB.1 sub).mp hT)

/-- First assertion of Lemma 2.2. Any other retained basis omits a
member of `B \ A`, and its lift is strictly nearer to `A`. -/
theorem nearest_pair_lift_obligations {A B : Finset E} (hA : M.IsBase (A : Set E))
    (hB : Feasible M s ψ f B)
    (nearest : ∀ T, Feasible M s ψ f T → (B \ A).card ≤ (T \ A).card) :
    Disjoint (A \ B) (B \ A) ∧
      Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) ∧
      M.IsBase (↑((A \ B) ∪ (A ∩ B)) : Set E) ∧
      Feasible M s ψ f ((B \ A) ∪ (A ∩ B)) ∧
      ∀ T, T ⊆ (A \ B) ∪ (B \ A) → Feasible M s ψ f (T ∪ (A ∩ B)) → T = B \ A := by
  classical
  have Aeq : (A \ B) ∪ (A ∩ B) = A := by ext x; simp; tauto
  have Beq : (B \ A) ∪ (A ∩ B) = B := by ext x; simp; tauto
  have hAB : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have disj : Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    rcases mem_union.mp hx with ha | hb
    · exact (mem_sdiff.mp ha).2 (mem_inter.mp hc).2
    · exact (mem_sdiff.mp hb).2 (mem_inter.mp hc).1
  refine ⟨hAB,disj,by simpa only [Aeq] using hA,by simpa only [Beq] using hB,?_⟩
  intro T sub ok
  have diff : (T ∪ (A ∩ B)) \ A = T ∩ (B \ A) := by
    ext x
    have hs : x ∈ T → x ∈ (A \ B) ∪ (B \ A) := sub
    simp only [mem_sdiff, mem_union, mem_inter] at hs ⊢
    tauto
  have saturates : T ∩ (B \ A) = B \ A :=
    eq_of_subset_of_card_le inter_subset_right (by simpa only [diff] using nearest _ ok)
  have covers : B \ A ⊆ T := by
    intro x hx
    have h : x ∈ T ∩ (B \ A) := by rwa [saturates]
    exact (mem_inter.mp h).1
  have lifted : B ⊆ T ∪ (A ∩ B) := by
    rw [← Beq]
    exact union_subset_union covers (Subset.rfl)
  have baseEq : T ∪ (A ∩ B) = B := by
    have cardEq := bases_card_eq ok.1 hB.1
    exact (eq_of_subset_of_card_le lifted cardEq.le).symm
  have cancel : (T ∪ (A ∩ B)) \ (A ∩ B) = T := by
    ext x
    constructor
    · intro hx
      exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
    · exact fun hx => mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hx),
        Finset.disjoint_left.mp disj (sub hx)⟩
  rw [← cancel, baseEq]
  ext x
  simp
  tauto

theorem nearest_pair {A B : Finset E} (hA : M.IsBase (A : Set E))
    (hB : Feasible M s ψ f B)
    (nearest : ∀ T, Feasible M s ψ f T → (B \ A).card ≤ (T \ A).card) :
    UniquePair (pairMinor M (A \ B) (B \ A) (A ∩ B)) s ψ
      (translate ψ f (A ∩ B)) (A \ B) (B \ A) := by
  obtain ⟨disjoint,separate,base,good,only⟩ := nearest_pair_lift_obligations hA hB nearest
  exact uniquePair_of_lifts disjoint separate base good only

/-- Extend a prescribed subset (S) of one side with the other side. -/
theorem complementary_extension {A B S : Finset E}
    (hA : M.IsBase (A : Set E)) (hB : M.IsBase (B : Set E))
    (hAB : Disjoint A B) (hS : S ⊆ A) :
    ∃ C : Finset E, C ⊆ B ∧ Disjoint S C ∧ M.IsBase (↑(S ∪ C) : Set E) := by
  obtain ⟨D, hD, hSD, hDS⟩ := extend_from_basis hA hB hS
  have sub : D \ S ⊆ B := by
    intro x hx
    exact (mem_union.mp (hDS (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have union : S ∪ (D \ S) = D := by
    ext x
    have hs : x ∈ S → x ∈ D := hSD
    simp only [mem_union, mem_sdiff]
    tauto
  refine ⟨D \ S, sub, hAB.mono hS sub, ?_⟩
  simpa only [union] using hD

/-- The second assertion of Lemma 2.2, with both choices of prescribed
side encoded by producing the appropriate lifted first basis. -/
theorem retain_lift_obligations {A B A' C : Finset E} (pair : UniquePair M s ψ f A B)
    (hA' : A' ⊆ A) (hC : C ⊆ B) (hD : M.IsBase (↑(A' ∪ C) : Set E)) :
    Disjoint A' (B \ C) ∧ Disjoint (A' ∪ (B \ C)) C ∧
      Feasible M s ψ f ((B \ C) ∪ C) ∧
      ∀ T, T ⊆ A' ∪ (B \ C) → Feasible M s ψ f (T ∪ C) → T = B \ C := by
  have hAB := pair.disjoint.mono hA' (show B \ C ⊆ B from sdiff_subset)
  have disj : Disjoint (A' ∪ (B \ C)) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    rcases mem_union.mp hx with ha | hb
    · exact Finset.disjoint_left.mp pair.disjoint (hA' ha) (hC hc)
    · exact (mem_sdiff.mp hb).2 hc
  have Beq : (B \ C) ∪ C = B := by
    ext x
    have h := fun hx : x ∈ C => hC hx
    simp only [mem_union, mem_sdiff]
    tauto
  refine ⟨hAB,disj,by simpa only [Beq] using pair.feasible,?_⟩
  intro T sub hT
  have eq := pair.unique (T ∪ C) hT
  ext x
  have nodup : x ∈ T → x ∉ C := fun hx => Finset.disjoint_left.mp disj (sub hx)
  constructor
  · intro hx
    refine mem_sdiff.mpr ⟨?_, nodup hx⟩
    rw [← eq]
    exact mem_union.mpr (Or.inl hx)
  · intro hx
    have mem : x ∈ T ∪ C := by rw [eq]; exact (mem_sdiff.mp hx).1
    exact (mem_union.mp mem).resolve_right (mem_sdiff.mp hx).2

theorem retain_of_extension {A B A' C : Finset E} (pair : UniquePair M s ψ f A B)
    (hA' : A' ⊆ A) (hC : C ⊆ B) (hD : M.IsBase (↑(A' ∪ C) : Set E)) :
    UniquePair (pairMinor M A' (B \ C) C) s ψ (translate ψ f C) A' (B \ C) := by
  obtain ⟨disjoint,separate,good,only⟩ := retain_lift_obligations pair hA' hC hD
  exact uniquePair_of_lifts disjoint separate hD good only

theorem retain_first {A B S : Finset E} (pair : UniquePair M s ψ f A B)
    (hS : S ⊆ A) :
    ∃ C ⊆ B, UniquePair (pairMinor M S (B \ C) C) s ψ (translate ψ f C) S (B \ C) := by
  obtain ⟨C, hC, _, hD⟩ :=
    complementary_extension pair.first_base pair.feasible.1 pair.disjoint hS
  exact ⟨C, hC, retain_of_extension pair hS hC hD⟩

theorem retain_second {A B S : Finset E} (pair : UniquePair M s ψ f A B)
    (hS : S ⊆ B) :
    ∃ T ⊆ A, UniquePair (pairMinor M T S (B \ S)) s ψ (translate ψ f (B \ S)) T S := by
  obtain ⟨T, hT, _, hD⟩ := complementary_extension
    pair.feasible.1 pair.first_base pair.disjoint.symm (show B \ S ⊆ B from sdiff_subset)
  have d : B \ (B \ S) = S := by
    ext x
    have hs : x ∈ S → x ∈ B := hS
    simp only [mem_sdiff]
    tauto
  refine ⟨T, hT, ?_⟩
  have pair' := retain_of_extension pair hT (show B \ S ⊆ B from sdiff_subset)
    (by simpa only [union_comm] using hD)
  simpa only [d] using pair'

end BasisExchange.P2
