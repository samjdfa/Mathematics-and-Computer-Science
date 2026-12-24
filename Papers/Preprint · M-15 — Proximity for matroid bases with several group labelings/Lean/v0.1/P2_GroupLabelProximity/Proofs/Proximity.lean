import P2_GroupLabelProximity.Proofs.Interval
import Mathlib.Data.Matroid.Basic
import Mathlib.Tactic.Abel

/-! P2, §4. The interval argument with an explicit exchange hypothesis. -/
namespace BasisExchange.P2
open Finset
variable {E ι : Type} {G : ι → Type} [∀ i, AddCommGroup (G i)] [DecidableEq E]

def Feasible (M : Matroid E) (s : Finset ι) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (B : Finset E) : Prop :=
  M.IsBase (B : Set E) ∧ ∀ i ∈ s, (∑ x ∈ B, ψ x i) ≠ f i

/-- Distinct incoming and outgoing elements. Every nonempty half-open
interval of paired exchanges, performed on B, must give a basis. -/
def Block (M : Matroid E) (A B : Finset E) (m : ℕ) : Prop :=
  ∃ a b : ℕ → E,
    (∀ j < m, a j ∈ A \ B ∧ b j ∈ B \ A) ∧
    (∀ j < m, ∀ k < m, a j = a k → j = k) ∧
    (∀ j < m, ∀ k < m, b j = b k → j = k) ∧
    ∀ u v : ℕ, u < v → v ≤ m →
      M.IsBase (↑((B \ (Ico u v).image b) ∪ (Ico u v).image a) : Set E)

variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i}
    {f : (i : ι) → G i} {A B : Finset E}

/-- A block of 2^k pairs produces a strictly closer feasible basis. -/
theorem improve (ok : Feasible M s ψ f B) (h : Block M A B (2 ^ s.card)) :
    ∃ T : Finset E, Feasible M s ψ f T ∧ (T \ A).card < (B \ A).card := by
  obtain ⟨a,b,hm,ha,hb,hbse⟩ := h
  obtain ⟨u,v,lt,le,av⟩ := interval s (fun j i => ψ (a j) i - ψ (b j) i)
    (fun i => f i - ∑ x ∈ B, ψ x i) (fun i hi => sub_ne_zero.mpr (ok.2 i hi).symm)
  let J := Ico u v
  let X := J.image b
  let Y := J.image a
  have sm : ∀ j ∈ J, j < 2 ^ s.card := fun _ h => lt_of_lt_of_le (mem_Ico.mp h).2 le
  have hy : Y ⊆ A \ B := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (hm j (sm j hj)).1
  have hx : X ⊆ B := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (mem_sdiff.mp (hm j (sm j hj)).2).1
  have dis : Disjoint (B \ X) Y := disjoint_left.mpr fun _ hz hY =>
    (mem_sdiff.mp (hy hY)).2 (mem_sdiff.mp hz).1
  refine ⟨(B \ X) ∪ Y,⟨hbse u v lt le,?_⟩,?_⟩
  · intro i hi eq
    apply av i hi
    have sx : ∑ x ∈ X, ψ x i = ∑ j ∈ J, ψ (b j) i :=
      sum_image (fun j hj k hk => hb j (sm j hj) k (sm k hk))
    have sy : ∑ x ∈ Y, ψ x i = ∑ j ∈ J, ψ (a j) i :=
      sum_image (fun j hj k hk => ha j (sm j hj) k (sm k hk))
    rw [sum_union dis] at eq
    rw [sum_sub_distrib,← sx,← sy,← eq,← sum_sdiff (f := fun x => ψ x i) hx]
    abel
  · have sub : ((B \ X) ∪ Y) \ A ⊆ B \ A := by
      intro z hz
      obtain ⟨w,n⟩ := mem_sdiff.mp hz
      have hh := (mem_union.mp w).resolve_right (fun k => n (mem_sdiff.mp (hy k)).1)
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1,n⟩
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨b u,(hm u (lt_of_lt_of_le lt le)).2,?_⟩)
    intro h
    obtain ⟨w,n⟩ := mem_sdiff.mp h
    rcases mem_union.mp w with l|r
    · exact (mem_sdiff.mp l).2 (mem_image.mpr ⟨u,mem_Ico.mpr ⟨le_rfl,lt⟩,rfl⟩)
    · exact n (mem_sdiff.mp (hy r)).1

/-- Conditional proximity theorem. The exchange-block hypothesis is required
only for feasible bases far from A. It is not assumed in P2 Theorem 1.1. -/
theorem proximity_of_blocks [Fintype E] (_hA : M.IsBase (A : Set E))
    (existsB : ∃ B, Feasible M s ψ f B)
    (blocks : ∀ B, Feasible M s ψ f B → 2 ^ s.card ≤ (B \ A).card →
      Block M A B (2 ^ s.card)) :
    ∃ T, Feasible M s ψ f T ∧ (T \ A).card < 2 ^ s.card := by
  classical
  let F := univ.filter (Feasible M s ψ f)
  obtain ⟨B,hB⟩ := existsB
  have nh : F.Nonempty := ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image F (fun T => (T \ A).card) nh
  have ok := (mem_filter.mp hu).2
  refine ⟨U,ok,?_⟩
  by_contra! h
  obtain ⟨T,ht,closer⟩ := improve ok (blocks U ok h)
  exact (not_lt_of_ge (hmin T (mem_filter.mpr ⟨mem_univ _,ht⟩))) closer

/-- The constant-on-both-sides coordinates can be settled by the size alone. -/
theorem choose_exchange_size (c : Finset ι) (α β h : (i : ι) → G i)
    (hne : ∀ i ∈ c, h i ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ c.card ∧
      ∀ i ∈ c, r • α i - r • β i ≠ h i := by
  obtain ⟨u, v, huv, hv, avoids⟩ := interval c (fun _ i => α i - β i) h hne
  refine ⟨v - u, Nat.sub_pos_of_lt huv, (Nat.sub_le _ _).trans hv, ?_⟩
  intro i hi
  simpa [Nat.card_Ico, smul_sub] using avoids i hi

/-- Translating the forbidden values on contraction preserves each avoidance
condition for a basis lifted by adjoining the contracted elements. -/
theorem avoids_lift_iff {C T : Finset E} (disj : Disjoint T C) :
    (∀ i ∈ s, (∑ e ∈ T ∪ C, ψ e i) ≠ f i) ↔
      ∀ i ∈ s, (∑ e ∈ T, ψ e i) ≠ f i - ∑ e ∈ C, ψ e i := by
  constructor
  · intro avoids i hi eq
    exact avoids i hi (by rw [sum_union disj, eq, sub_add_cancel])
  · intro avoids i hi eq
    apply avoids i hi
    apply eq_sub_of_add_eq
    simpa only [sum_union disj] using eq

/-- The offset from the uniquely feasible basis remains invariant under
contracting any of its subsets. -/
theorem forbidden_offset_sdiff {C : Finset E} (hC : C ⊆ B) (i : ι) :
    (f i - ∑ e ∈ C, ψ e i) - (∑ e ∈ B \ C, ψ e i) =
      f i - (∑ e ∈ B, ψ e i) := by
  rw [← sum_sdiff (f := fun e => ψ e i) hC]
  abel

end BasisExchange.P2
