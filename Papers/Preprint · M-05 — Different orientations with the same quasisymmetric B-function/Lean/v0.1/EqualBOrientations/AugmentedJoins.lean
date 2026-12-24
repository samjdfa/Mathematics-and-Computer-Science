import EqualBOrientations.JoinedGraph

namespace EqualBOrientations

open Finset
open scoped BigOperators

/-- The missing pairs on the new sources and sinks. Indices here start
at zero, so the middle edge of the omitted path is (0,0). -/
def missingNew {t : ℕ} (i j : Fin t) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = 0)

instance {t : ℕ} (i j : Fin t) : Decidable (missingNew i j) := by
  unfold missingNew
  infer_instance

theorem missingNew_symm {t : ℕ} (i j : Fin t) : missingNew i j ↔ missingNew j i := by
  unfold missingNew
  tauto

/-- Every vertex of the missing graph has degree at most two. The
middle edge adds a neighbor only at index zero. -/
theorem missingNew_neighbor_bound {t : ℕ} (i : Fin t) :
    ((univ : Finset (Fin t)).filter fun j => missingNew i j).card ≤ 2 := by
  classical
  let S := (univ : Finset (Fin t)).filter fun j => missingNew i j
  let T : Finset ℕ := {i.val + 1, i.val - 1}
  have hsub : S.image Fin.val ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    rcases (mem_filter.mp hj).2 with h | h | ⟨h₁, h₂⟩
    · simp [T, ← h]
    · have h' : j.val = i.val - 1 := by omega
      simp [T, h']
    · simp [T, h₁, h₂]
  calc
    _ = (S.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ T.card := card_le_card hsub
    _ ≤ 2 := by
      unfold T
      have h := card_insert_le (i.val + 1) ({i.val - 1} : Finset ℕ)
      simpa using h

/-- Distance order along the omitted path, numbered from the far end
of the arm starting on the false side. -/
def omittedPathRank {t : ℕ} (x : Bool × Fin t) : ℕ :=
  if (x.1 ^^ decide (x.2.val % 2 = 1)) then t + x.2.val else t - 1 - x.2.val

theorem omittedPathRank_lt {t : ℕ} (v : Bool × Fin t) : omittedPathRank v < 2 * t := by
  unfold omittedPathRank
  have := v.2.isLt
  split <;> omega

theorem omittedPathRank_injective {t : ℕ} :
    Function.Injective (omittedPathRank (t := t)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  have hidx : i = j := by
    apply Fin.ext
    unfold omittedPathRank at h
    split at h <;> split at h <;> omega
  subst j
  have hside : a = b := by
    cases a <;> cases b <;>
      simp [omittedPathRank] at h ⊢ <;>
      split at h <;> simp_all <;> omega
  subst b
  rfl

/-- The omitted edges are exactly the consecutive pairs in the
displayed path. The two arms alternate sides. -/
theorem omitted_are_path_edges {t : ℕ} (a b : Bool) (i j : Fin t) :
    (a ≠ b ∧ missingNew i j) ↔
      (omittedPathRank (a, i) + 1 = omittedPathRank (b, j) ∨
        omittedPathRank (b, j) + 1 = omittedPathRank (a, i)) := by
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> cases b <;>
    unfold omittedPathRank missingNew <;> simp only [Prod.fst, Prod.snd] <;>
    by_cases hiOdd : i.val % 2 = 1 <;> by_cases hjOdd : j.val % 2 = 1 <;>
    simp [hiOdd, hjOdd] <;> omega

section ColorSums

variable {Q A : Type*} [Fintype Q] [LinearOrder Q] [CommSemiring A]

def augmentedSourceWeight {t : ℕ} (y z : A) (u : Q → A) (β : Fin t → Q) (c : Q) : A :=
  u c * ∏ j, comparisonWeight y z c (β j)

def augmentedSinkWeight {t : ℕ} (y z : A) (v : Q → A) (α : Fin t → Q) (c : Q) : A :=
  v c * ∏ i, comparisonWeight y z (α i) c

def newContribution {t : ℕ} (y z : A) (u v : Q → A) (α β : Fin t → Q) : A :=
  (∏ i, u (α i)) * (∏ j, v (β j)) *
    ∏ i, ∏ j, if missingNew i j then 1 else comparisonWeight y z (α i) (β j)

def joinedContribution (y z : A) (u v : Q → A) (rev : Bool) : A :=
  ∑ p : (Q × Q) × (Q × Q),
    receiving y z u v p.1.1 p.1.2 * sending y z u v p.2.1 p.2.2 *
    comparisonWeight y z p.2.1 p.1.1 * comparisonWeight y z p.2.2 p.1.2 *
      (if rev then comparisonWeight y z p.2.1 p.1.2 else comparisonWeight y z p.2.2 p.1.1)

def augmentedContribution (t : ℕ) (y z : A) (u v : Q → A) (rev : Bool) : A :=
  ∑ p : (Fin t → Q) × (Fin t → Q),
    newContribution y z u v p.1 p.2 *
      joinedContribution y z (augmentedSourceWeight y z u p.2)
        (augmentedSinkWeight y z v p.1) rev

/-- Fixing all new colors absorbs the old-new arcs and reduces the
strong two-alphabet identity to the base opposite-join identity. -/
theorem augmented_opposite_equality (t : ℕ) (y z : A) (u v : Q → A) :
    augmentedContribution t y z u v false = augmentedContribution t y z u v true := by
  unfold augmentedContribution
  apply sum_congr rfl
  intro p _
  congr 1
  unfold joinedContribution
  simpa using opposite_join_equality y z
    (augmentedSourceWeight y z u p.2) (augmentedSinkWeight y z v p.1)

end ColorSums
end EqualBOrientations
