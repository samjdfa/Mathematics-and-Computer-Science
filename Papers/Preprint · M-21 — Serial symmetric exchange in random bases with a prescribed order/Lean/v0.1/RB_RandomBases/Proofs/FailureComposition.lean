import RB_RandomBases.Proofs.BottomBlockLaw
import RB_RandomBases.Proofs.HistoryRecurrence

/-! Assemble failure estimates from the good-tail event and from the
ordinary phase, without any independence between the two failures. -/
namespace BasisExchange.RB

open scoped Classical

theorem tail_conditioning_decreases_failure {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (T F : Finset Ω) (hTF : T ⊆ F) (hF : F.Nonempty) :
    ((F \ T).card : ℝ) / F.card ≤ ((Finset.univ \ T).card : ℝ) / Fintype.card Ω := by
  have hf : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hu : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hle : (F.card : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Finset.card_le_univ F
  rw [Finset.card_sdiff_of_subset hTF, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Nat.cast_sub (Finset.card_le_card hTF), Nat.cast_sub (Finset.card_le_univ T), Finset.card_univ]
  rw [sub_div,sub_div,div_self hf.ne',div_self hu.ne',sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hf hle

/-- Counting failures in a good/bad partition. In the empty good-event
case the unconditional bad-event estimate is already sufficient. -/
theorem partition_failure {Ω : Type} [Fintype Ω] [Nonempty Ω] {good fail : Finset Ω}
    {a b : ℝ} (hb : 0 ≤ b)
    (hbad : ((Finset.univ \ good).card : ℝ) / Fintype.card Ω ≤ a)
    (hgood : ∀ h : good.Nonempty, ((fail ∩ good).card : ℝ) / good.card ≤ b) :
    (fail.card : ℝ) / Fintype.card Ω ≤ a+b := by
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hsum : fail = (fail \ good) ∪ (fail ∩ good) := by
    ext x
    by_cases h : x ∈ good <;> simp [h]
  have hd : Disjoint (fail \ good) (fail ∩ good) := by
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hFbad : ((fail \ good).card : ℝ) / Fintype.card Ω ≤ a := by
    apply le_trans ?_ hbad
    apply div_le_div_of_nonneg_right _ hN.le
    exact_mod_cast Finset.card_le_card (show fail \ good ⊆ Finset.univ \ good from by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩)
  have hFgood : ((fail ∩ good).card : ℝ) / Fintype.card Ω ≤ b := by
    by_cases hg : good.Nonempty
    · have hp : (0 : ℝ) < good.card := by exact_mod_cast Finset.card_pos.mpr hg
      have hle : (good.card : ℝ) ≤ Fintype.card Ω := by exact_mod_cast Finset.card_le_univ good
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hle).trans (hgood hg)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hg,Finset.inter_empty,Finset.card_empty,Nat.cast_zero,zero_div]
      exact hb
  conv_lhs => rw [hsum,Finset.card_union_of_disjoint hd,Nat.cast_add,add_div]
  exact add_le_add hFbad hFgood

/-- The uniform polynomial contribution from the ordinary phase after
combining its conditional bound with the reserve search. -/
theorem end_to_end_split {Ω : Type} [Fintype Ω] [Nonempty Ω] {good fail : Finset Ω}
    {q n a : ℝ} {d : ℕ} (hq : 2 ≤ q) (hn : n < q^(10*(d+1)))
    (hbad : ((Finset.univ \ good).card : ℝ) / Fintype.card Ω ≤ a)
    (hgood : ∀ h : good.Nonempty, ((fail ∩ good).card : ℝ) / good.card ≤
      1000 * (d+1) * (rho q)^(d+1)) :
    ∃ ε ≥ 0, n*ε^25 < 1 ∧
      (fail.card : ℝ) / Fintype.card Ω ≤ a+1000*(d+1)*ε := by
  have hρ := (rho_range hq).1
  have hε : 0 ≤ (rho q)^(d+1) := pow_nonneg hρ _
  exact ⟨_,hε,exponent hq hn,partition_failure (by positivity) hbad hgood⟩

end BasisExchange.RB
