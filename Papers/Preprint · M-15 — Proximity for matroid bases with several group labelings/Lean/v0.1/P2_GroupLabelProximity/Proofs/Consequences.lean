import P2_GroupLabelProximity.Proofs.Main
import P2_GroupLabelProximity.Proofs.Cyclic

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]
variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i} {A : Finset E}

def FeasibleFinite (M : Matroid E) (s : Finset ι) (ψ : E → (i : ι) → G i)
    (forbidden : (i : ι) → Finset (G i)) (B : Finset E) : Prop :=
  M.IsBase (B : Set E) ∧ ∀ i ∈ s, (∑ e ∈ B, ψ e i) ∉ forbidden i

theorem feasible_copies_iff {forbidden : (i : ι) → Finset (G i)} {B : Finset E} :
    Feasible M (s.sigma forbidden) (fun e (i : Sigma G) => ψ e i.1) (fun i => i.2) B ↔
      FeasibleFinite M s ψ forbidden B := by
  constructor
  · rintro ⟨base, avoids⟩
    refine ⟨base, ?_⟩
    intro i hi bad
    exact avoids ⟨i, ∑ e ∈ B, ψ e i⟩ (mem_sigma.mpr ⟨hi, bad⟩) rfl
  · rintro ⟨base, avoids⟩
    refine ⟨base, ?_⟩
    rintro ⟨i, v⟩ hv eq
    obtain ⟨hi, bad⟩ := mem_sigma.mp hv
    exact avoids i hi (by rwa [eq])

/-- The extension in §5 to a finite forbidden set per coordinate. -/
theorem proximity_finite_forbidden [Fintype E] [DecidableEq ι]
    (forbidden : (i : ι) → Finset (G i)) (hA : M.IsBase (A : Set E))
    (some : ∃ B, FeasibleFinite M s ψ forbidden B) :
    ∃ B, FeasibleFinite M s ψ forbidden B ∧
      (A \ B).card ≤ proximityBound (∑ i ∈ s, (forbidden i).card) := by
  classical
  obtain ⟨B, feasible⟩ := some
  by_cases pos : 0 < (s.sigma forbidden).card
  · obtain ⟨T, ok, close⟩ := group_label_proximity pos hA
      ⟨B, feasible_copies_iff.mpr feasible⟩
    exact ⟨T, feasible_copies_iff.mp ok, by simpa only [card_sigma] using close⟩
  · have empty : s.sigma forbidden = ∅ := card_eq_zero.mp (by omega)
    refine ⟨A, feasible_copies_iff.mp ⟨hA, ?_⟩, by simp⟩
    intro i hi
    rw [empty] at hi
    exact False.elim (notMem_empty i hi)

variable {f : (i : ι) → G i}

/-- The §5 search radius is sufficient for the ordinary single-forbidden
problem. The search tests only bases in that radius. -/
theorem feasible_iff_nearby [Fintype E] [DecidableEq ι] (positive : 0 < s.card)
    (hA : M.IsBase (A : Set E)) :
    (∃ B, Feasible M s ψ f B) ↔
      ∃ B, Feasible M s ψ f B ∧ (A \ B).card ≤ proximityBound s.card := by
  exact ⟨group_label_proximity positive hA, fun ⟨B, hB, _⟩ => ⟨B, hB⟩⟩

/-- The interval length in Lemma 2.1 cannot be lowered. A shorter interval
of the constant vector of ones attains a forbidden cyclic residue. -/
theorem no_short_avoiding_interval {k u v : ℕ} (nonempty : u < v) (short : v < 2 ^ k) :
    ∃ i : Fin k,
      (∑ _j ∈ Ico u v, (1 : ZMod (2 ^ (i.val + 1)))) = cyclicForbidden k i := by
  have h : 0 < v - u := Nat.sub_pos_of_lt nonempty
  obtain ⟨i, hi, residue⟩ := forbidden_residue h ((Nat.sub_le v u).trans_lt short)
  haveI : NeZero ((2 : ℕ) ^ (i + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  refine ⟨⟨i, hi⟩, ?_⟩
  simp only [sum_const, Nat.card_Ico, nsmul_one, cyclicForbidden]
  apply ZMod.val_injective _
  have proper : (2 : ℕ) ^ i < 2 ^ (i + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
    omega
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt proper] using residue

end BasisExchange.P2
