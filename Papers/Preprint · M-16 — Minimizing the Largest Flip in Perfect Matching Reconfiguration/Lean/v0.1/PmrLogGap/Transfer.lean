import PmrLogGap.PendantPadding

namespace PmrLogGap.Transfer

open RelativeRoute NicePath PrivateEar

variable {B W : Type*} [Fintype B] [Fintype W] {adj : Option B → Option W → Prop}

/-- The shortest nice path is used only in the bound. Any full
and any terminal-deleted matching determine the two output matchings. -/
theorem exact_transfer (D gap : ℕ) (hD : D%2 = 1)
    (hFit : D+2*gap ≤ 2*Fintype.card (Option B)-1)
    (hNice : ∃ k, Nonempty (Path adj k))
    (M : FullMatching adj) (N : InteriorMatching adj) :
    let m := Fintype.card (Option B)
    let r := (2*(9*m-gap)-D)/2
    let pad := 10*m-(m+r)
    let out := Pendant.Adj (PrivateEar.Edge adj r) (.inl none) pad
    ∃ p q : Perfect out,
      Fintype.card ((Option B ⊕ Fin r) ⊕ Fin pad) +
        Fintype.card ((Option W ⊕ Fin r) ⊕ Fin pad) = 20*m ∧
      ∃ k, Nonempty (Path adj k) ∧ (∀ l, Nonempty (Path adj l) → k ≤ l) ∧
        (∀ cap, Ear.CapRoute Cycle cap p q ↔ r+1+k ≤ cap) ∧
        (∀ cap, (∀ x y : Perfect out, Ear.CapRoute Cycle cap x y) ↔ r+1+k ≤ cap) ∧
        (2*k+1 ≤ D → Ear.CapRoute Cycle (9*m-gap) p q) ∧
        (D+2*gap ≤ 2*k+1 → ∀ cap, Ear.CapRoute Cycle cap p q → 9*m ≤ cap) := by
  classical
  let m := Fintype.card (Option B)
  let r := (2*(9*m-gap)-D)/2
  let pad := 10*m-(m+r)
  let k := Nat.find hNice
  let P := Classical.choice (Nat.find_spec hNice)
  have hMin (l : ℕ) (hl : Nonempty (Path adj l)) : k ≤ l := Nat.find_min' hNice hl
  have hk : 2*k+1 ≤ 2*m-1 := by
    have h := Fintype.card_le_of_injective P.black P.black_injective
    rw [Fintype.card_fin] at h
    change k+1 ≤ m at h
    omega
  have hParams := Pendant.transfer_parameters m D gap k hD hFit hk
  change 0 < r ∧ m ≤ r ∧ 2*(m+r+pad) = 20*m ∧ _ at hParams
  let p₀ : Actual adj r := (liftFull (r := r) M).actual
  let q₀ : Actual adj r := (liftInterior hParams.1 N).actual
  let a : Option B ⊕ Fin r := .inl none
  let p := Pendant.lift a pad p₀
  let q := Pendant.lift a pad q₀
  have hFull : ¬ UsesEnds (fromActual p₀) := liftFull_pattern M
  have hInterior : UsesEnds (fromActual q₀) := liftInterior_pattern hParams.1 N
  have hLarge : m ≤ r+1+k := by have := hParams.2.1; omega
  obtain ⟨hGlobal,hPair⟩ := ear_value hParams.1 k P hMin hLarge
  have hCap (cap : ℕ) : Ear.CapRoute Cycle cap p q ↔ r+1+k ≤ cap :=
    (Pendant.padding_preserves_cap a pad cap p₀ q₀).trans
      (hPair p₀ q₀ (by simp [hFull,hInterior]) cap)
  have hBoth : Fintype.card (Option W) = m := (Fintype.card_congr M.partner).symm
  have hSize : Fintype.card ((Option B ⊕ Fin r) ⊕ Fin pad) +
      Fintype.card ((Option W ⊕ Fin r) ⊕ Fin pad) = 20*m := by
    simp only [Fintype.card_sum,Fintype.card_fin,hBoth]
    change (m+r+pad)+(m+r+pad) = 20*m
    omega
  refine ⟨p,q,hSize,k,⟨P⟩,hMin,hCap,?_,?_,?_⟩
  · intro cap
    constructor
    · exact fun h => (hCap cap).mp (h p q)
    · intro h x y
      rw [← Pendant.lift_restrict x,← Pendant.lift_restrict y]
      exact (Pendant.padding_preserves_cap a pad cap _ _).mpr
        (Ear.cap_mono h (hGlobal _ _))
  · exact fun h => (hCap _).mpr (hParams.2.2.2.2.2.1 h)
  · exact fun h cap H => (hParams.2.2.2.2.2.2 h).trans ((hCap cap).mp H)

end PmrLogGap.Transfer
