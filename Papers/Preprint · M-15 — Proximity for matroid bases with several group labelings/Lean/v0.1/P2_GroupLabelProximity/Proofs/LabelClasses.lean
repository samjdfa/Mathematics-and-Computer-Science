import P2_GroupLabelProximity.Proofs.LiftPresentation

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]

def ConstantOn (A : Finset E) (g : E → F) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, g a = g a'

theorem ConstantOn.mono {A A' : Finset E} {g : E → F}
    (constant : ConstantOn A g) (sub : A' ⊆ A) : ConstantOn A' g :=
  fun a ha a' ha' => constant a (sub ha) a' (sub ha')

def side (A B : Finset E) (b : Bool) : Finset E := if b then A else B

noncomputable def labelClass (A : Finset E) (g : E → F) (v : F) : Finset E := by
  classical
  exact A.filter fun a => g a = v

theorem labelClass_subset (A : Finset E) (g : E → F) (v : F) :
    labelClass A g v ⊆ A := by
  classical
  exact filter_subset _ _

theorem labelClass_constant (A : Finset E) (g : E → F) (v : F) :
    ConstantOn (labelClass A g v) g := by
  classical
  intro a ha b hb
  exact ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm

def Balanced (s : Finset ι) (ψ : E → (i : ι) → G i) (H : ℕ)
    (A B : Finset E) : Prop :=
  ∀ i ∈ s, ∀ b : Bool,
    ConstantOn (side A B b) (fun a => ψ a i) ∨
      ∀ v : G i, H * (labelClass (side A B b) (fun a => ψ a i) v).card ≤ (side A B b).card

noncomputable def unfrozen [DecidableEq ι] (s : Finset ι) (ψ : E → (i : ι) → G i)
    (A B : Finset E) : Finset (ι × Bool) := by
  classical
  exact (s ×ˢ (univ : Finset Bool)).filter fun ib =>
    ¬ ConstantOn (side A B ib.2) (fun a => ψ a ib.1)

theorem mem_unfrozen [DecidableEq ι] {s : Finset ι} {ψ : E → (i : ι) → G i}
    {A B : Finset E} {i : ι} {b : Bool} :
    (i, b) ∈ unfrozen s ψ A B ↔
      i ∈ s ∧ ¬ ConstantOn (side A B b) (fun a => ψ a i) := by
  classical
  simp [unfrozen]

theorem side_mono {A A' B B' : Finset E} (hA : A' ⊆ A) (hB : B' ⊆ B) (b : Bool) :
    side A' B' b ⊆ side A B b := by
  cases b
  · simpa [side] using hB
  · simpa [side] using hA

theorem unfrozen_mono [DecidableEq ι] {s : Finset ι} {ψ : E → (i : ι) → G i}
    {A A' B B' : Finset E} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    unfrozen s ψ A' B' ⊆ unfrozen s ψ A B := by
  rintro ⟨i, b⟩ hi
  obtain ⟨hin, no⟩ := mem_unfrozen.mp hi
  exact mem_unfrozen.mpr ⟨hin, fun h => no (h.mono (side_mono hA hB b))⟩

theorem unfrozen_card_le [DecidableEq ι] (s : Finset ι) (ψ : E → (i : ι) → G i)
    (A B : Finset E) :
    (unfrozen s ψ A B).card ≤ 2 * s.card := by
  classical
  calc
    _ ≤ (s ×ˢ (univ : Finset Bool)).card := card_filter_le _ _
    _ = _ := by simp [Nat.mul_comm]

/-- At most one restriction is needed for each coordinate on each side.
The retained rank pays at most the multiplier H at each step. -/
theorem balanced_pair_with_fuel [DecidableEq ι] {s : Finset ι} {ψ : E → (i : ι) → G i}
    (H m fuel : ℕ) (hH : 0 < H) {M : Matroid E} {f : (i : ι) → G i} {A B : Finset E}
    (pair : UniquePair M s ψ f A B) (budget : (unfrozen s ψ A B).card ≤ fuel)
    (large : m * H ^ fuel ≤ A.card) :
    ∃ (M' : Matroid E) (f' : (i : ι) → G i) (A' B' : Finset E),
      UniquePair M' s ψ f' A' B' ∧ Balanced s ψ H A' B' ∧
        A' ⊆ A ∧ B' ⊆ B ∧ m ≤ A'.card := by
  classical
  induction fuel generalizing M f A B with
  | zero =>
    refine ⟨M, f, A, B, pair, ?_, Subset.rfl, Subset.rfl, by simpa using large⟩
    intro i hi b
    left
    by_contra no
    have mem := mem_unfrozen.mpr ⟨hi, no⟩
    have pos := card_pos.mpr ⟨(i,b), mem⟩
    omega
  | succ fuel ih =>
    by_cases ok : Balanced s ψ H A B
    · refine ⟨M, f, A, B, pair, ok, Subset.rfl, Subset.rfl, ?_⟩
      have h₁ : 1 ≤ H ^ (fuel + 1) :=
        Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hH))
      calc
        m = m * 1 := by simp
        _ ≤ _ := (Nat.mul_le_mul_left m h₁).trans large
    · have bad : ∃ i ∈ s, ∃ b : Bool,
          ¬ ConstantOn (side A B b) (fun a => ψ a i) ∧
          ∃ v : G i, (side A B b).card <
            H * (labelClass (side A B b) (fun a => ψ a i) v).card := by
        by_contra absent
        apply ok
        intro i hi b
        by_cases yes : ConstantOn (side A B b) (fun a => ψ a i)
        · exact Or.inl yes
        · exact Or.inr (fun v => le_of_not_gt (fun h => absent ⟨i, hi, b, yes, v, h⟩))
      obtain ⟨i, hi, b, nonconstant, v, big⟩ := bad
      let S := labelClass (side A B b) (fun a => ψ a i) v
      have hS : S ⊆ side A B b := labelClass_subset _ _ _
      have const : ConstantOn S (fun a => ψ a i) := labelClass_constant _ _ _
      have retain : ∃ (M₀ : Matroid E) (f₀ : (i : ι) → G i) (A₀ B₀ : Finset E),
          UniquePair M₀ s ψ f₀ A₀ B₀ ∧ A₀ ⊆ A ∧ B₀ ⊆ B ∧ side A₀ B₀ b = S := by
        cases b
        · have hSB : S ⊆ B := by simpa [side] using hS
          obtain ⟨T, hT, M', p⟩ := retain_second_exists pair hSB
          exact ⟨M', _, T, S, p, hT, hSB, rfl⟩
        · have hSA : S ⊆ A := by simpa [side] using hS
          obtain ⟨C, _, M', p⟩ := retain_first_exists pair hSA
          exact ⟨M', _, S, B \ C, p, hSA, sdiff_subset, rfl⟩
      obtain ⟨M₀, f₀, A₀, B₀, p, subA, subB, same⟩ := retain
      have small : (unfrozen s ψ A₀ B₀).card ≤ fuel := by
        have proper : unfrozen s ψ A₀ B₀ ⊂ unfrozen s ψ A B := by
          apply (ssubset_iff_of_subset (unfrozen_mono subA subB)).2
          refine ⟨(i,b), mem_unfrozen.mpr ⟨hi, nonconstant⟩, ?_⟩
          intro mem
          exact (mem_unfrozen.mp mem).2 (by rw [same]; exact const)
        have decrease := card_lt_card proper
        omega
      have equalSide {N : Matroid E} {U V : Finset E} {g : (i : ι) → G i}
          (pUV : UniquePair N s ψ g U V) :
          (side U V b).card = U.card := by
        cases b
        · exact bases_card_eq pUV.feasible.1 pUV.first_base
        · rfl
      have nextSize : m * H ^ fuel ≤ A₀.card := by
        have first : H * (m * H ^ fuel) ≤ (side A B b).card := by
          rw [equalSide pair]
          calc
            _ = m * H ^ (fuel + 1) := by rw [pow_succ]; ac_rfl
            _ ≤ _ := large
        have next : (side A B b).card < H * A₀.card := by
          rw [← equalSide p, same]
          exact big
        by_contra! no
        exact (not_lt_of_ge (Nat.mul_le_mul_left H no.le)) (first.trans_lt next)
      obtain ⟨M', f', A', B', p', good, subA', subB', enough⟩ := ih p small nextSize
      exact ⟨M', f', A', B', p', good, subA'.trans subA, subB'.trans subB, enough⟩

theorem balanced_pair [DecidableEq ι] {s : Finset ι} {ψ : E → (i : ι) → G i}
    {H m : ℕ} {M : Matroid E} {f : (i : ι) → G i} {A B : Finset E}
    (hH : 0 < H) (pair : UniquePair M s ψ f A B)
    (large : m * H ^ (2 * s.card) ≤ A.card) :
    ∃ (M' : Matroid E) (f' : (i : ι) → G i) (A' B' : Finset E),
      UniquePair M' s ψ f' A' B' ∧ Balanced s ψ H A' B' ∧
        A' ⊆ A ∧ B' ⊆ B ∧ m ≤ A'.card :=
  balanced_pair_with_fuel H m (2 * s.card) hH pair (unfrozen_card_le s ψ A B) large

end BasisExchange.P2
