import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MMS.Rounding

variable {I J : Type*} [Fintype I] [Fintype J]

def InBox (x : I → ℚ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def fractional (x : I → ℚ) : Finset I :=
  Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)

def totals (M : J → I → ℚ) (x : I → ℚ) (j : J) : ℚ :=
  ∑ i : I, M j i * x i

private theorem fractional_mem (x : I → ℚ) (i : I) :
    i ∈ fractional x ↔ 0 < x i ∧ x i < 1 := by
  simp [fractional]

private theorem integral_of_not_fractional {x : I → ℚ} (hx : InBox x) {i : I}
    (hi : i ∉ fractional x) : x i = 0 ∨ x i = 1 := by
  rw [fractional_mem] at hi
  have hlo := (hx i).1
  have hhi := (hx i).2
  by_cases h : x i = 0
  · exact Or.inl h
  · right
    by_contra hn
    exact hi ⟨lt_of_le_of_ne hlo h.symm, lt_of_le_of_ne hhi hn⟩

/-- If more coordinates are fractional than there are equations,
there is a nonzero motion supported on the fractional coordinates. -/
private theorem supported_kernel (M : J → I → ℚ) (F : Finset I)
    (hf : Fintype.card J < F.card) :
    ∃ z : I → ℚ, (∃ i, z i ≠ 0) ∧ (∀ i ∉ F, z i = 0) ∧ ∀ j, totals M z j = 0 := by
  classical
  let extend (u : F → ℚ) : I → ℚ := fun i => if h : i ∈ F then u ⟨i,h⟩ else 0
  let L : (F → ℚ) →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun u => totals M (extend u)
      map_add' := fun u v => by
        funext j
        unfold totals
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ F <;> simp [extend, h, mul_add]
      map_smul' := fun c u => by
        funext j
        unfold totals
        change (∑ i : I, M j i * extend (c • u) i) =
          c * (∑ i : I, M j i * extend u i)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ F
        · simp only [extend, dif_pos h, Pi.smul_apply, smul_eq_mul]
          ring
        · simp [extend, h] }
  have hn : ¬ Function.Injective L := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective L h
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hd
    omega
  obtain ⟨u,v,huv,hd⟩ : ∃ u v, L u = L v ∧ u ≠ v := by
    by_contra H
    exact hn (fun u v huv => by by_contra hne; exact H ⟨u,v,huv,hne⟩)
  let z := extend (u-v)
  refine ⟨z, ?_, ?_, ?_⟩
  · by_contra H
    push_neg at H
    apply hd
    funext i
    have hi := H i.val
    simpa [z, extend, i.property, sub_eq_zero] using hi
  · intro i hi
    simp [z, extend, hi]
  · intro j
    change L (u-v) j = 0
    rw [map_sub, huv, sub_self]
    rfl

/-- Move in a nonzero feasible direction until the first fractional
coordinate reaches 0 or 1. Integral coordinates stay fixed. -/
private theorem move_to_boundary {x z : I → ℚ} (hx : InBox x)
    (hz : ∃ i, z i ≠ 0) (hzf : ∀ i ∉ fractional x, z i = 0) :
    ∃ t : ℚ, 0 < t ∧ InBox (fun i => x i + t*z i) ∧
      fractional (fun i => x i + t*z i) ⊂ fractional x := by
  classical
  let active := Finset.univ.filter (fun i => z i ≠ 0)
  let bound (i : I) := if 0 < z i then (1-x i) / z i else x i / (-z i)
  have ha (i : I) : i ∈ active ↔ z i ≠ 0 := by simp [active]
  have hf (i : I) (hi : i ∈ active) : i ∈ fractional x := by
    by_contra H
    exact (ha i).mp hi (hzf i H)
  have hbound (i : I) (hi : i ∈ active) : 0 < bound i := by
    obtain ⟨h₀,h₁⟩ := (fractional_mem x i).mp (hf i hi)
    by_cases h : 0 < z i
    · simp only [bound, if_pos h]
      exact div_pos (sub_pos.mpr h₁) h
    · simp only [bound, if_neg h]
      have hi' := (ha i).mp hi
      exact div_pos h₀ (by rcases lt_trichotomy (z i) 0 with h' | h' | h' <;> linarith)
  have hne : (active.image bound).Nonempty := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨bound i, Finset.mem_image.mpr ⟨i,(ha i).mpr hi,rfl⟩⟩
  let t := (active.image bound).min' hne
  obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp ((active.image bound).min'_mem hne)
  have ht : 0 < t := hit ▸ hbound i hi
  have hb (j : I) (hj : j ∈ active) : t ≤ bound j :=
    (active.image bound).min'_le _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  let y := fun j => x j + t*z j
  have heq (j : I) (hj : z j = 0) : y j = x j := by simp [y, hj]
  have hbox : InBox y := by
    intro j
    by_cases hj : j ∈ active
    · obtain ⟨hx₀,hx₁⟩ := hx j
      have hb' := hb j hj
      by_cases hp : 0 < z j
      · rw [show bound j = (1-x j)/z j from if_pos hp, le_div_iff₀ hp] at hb'
        exact ⟨add_nonneg hx₀ (mul_nonneg ht.le hp.le), by dsimp [y]; linarith⟩
      · have hnz := (ha j).mp hj
        have hn : 0 < -z j := by rcases lt_trichotomy (z j) 0 with h | h | h <;> linarith
        rw [show bound j = x j/(-z j) from if_neg hp, le_div_iff₀ hn] at hb'
        have hh := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith : z j ≤ 0)
        exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    · have hzero : z j = 0 := by by_contra hn; exact hj ((ha j).mpr hn)
      rw [heq j hzero]
      exact hx j
  refine ⟨t, ht, hbox, ?_⟩
  have hsub : fractional y ⊆ fractional x := by
    intro j hj
    by_contra hn
    exact hn ((fractional_mem x j).mpr
      (by simpa only [heq j (hzf j hn)] using (fractional_mem y j).mp hj))
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro hsame
  have hif : i ∈ fractional y := hsame ▸ hf i hi
  obtain ⟨hleft,hright⟩ := (fractional_mem y i).mp hif
  by_cases hp : 0 < z i
  · have ht' : t = (1-x i)/z i := hit.symm.trans (if_pos hp)
    have hmul : t * z i = 1-x i := (eq_div_iff hp.ne').mp ht'
    dsimp [y] at hright
    linarith
  · have hnz := (ha i).mp hi
    have hn : 0 < -z i := by rcases lt_trichotomy (z i) 0 with h | h | h <;> linarith
    have ht' : t = x i/(-z i) := hit.symm.trans (if_neg hp)
    have hmul : t * (-z i) = x i := (eq_div_iff hn.ne').mp ht'
    dsimp [y] at hleft
    linarith

/-- Sparse bounded solutions to the equations of Proposition 2:
maintain all the sums, keep every previously integral weight frozen,
and leave at most one fractional coordinate per equation. -/
theorem sparse_weights (M : J → I → ℚ) (x : I → ℚ) (hx : InBox x) :
    ∃ y : I → ℚ, InBox y ∧ totals M y = totals M x ∧
      (∀ i ∉ fractional x, y i = x i) ∧ (fractional y).card ≤ Fintype.card J := by
  classical
  let feasible (n : ℕ) := ∃ y : I → ℚ, InBox y ∧ totals M y = totals M x ∧
    (∀ i ∉ fractional x, y i = x i) ∧ (fractional y).card = n
  have hex : ∃ n, feasible n := ⟨_,x,hx,rfl,fun _ _ => rfl,rfl⟩
  obtain ⟨y, hy, htot, hfrozen, hycard⟩ := Nat.find_spec hex
  refine ⟨y,hy,htot,hfrozen,?_⟩
  by_contra h
  obtain ⟨z,hz,hzfix,hzero⟩ := supported_kernel M (fractional y) (lt_of_not_ge h)
  obtain ⟨t,ht,htbox,htcard⟩ := move_to_boundary hy hz hzfix
  let w := fun i => y i + t*z i
  have htot' : totals M w = totals M x := by
    rw [← htot]
    funext j
    calc
      totals M w j = totals M y j + t * totals M z j := by
        unfold totals
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change M j i * (y i + t*z i) = _
        ring
      _ = _ := by rw [hzero, mul_zero, add_zero]
  have hwfix (i : I) (hi : i ∉ fractional x) : w i = x i := by
    have hyx := hfrozen i hi
    have hiy : i ∉ fractional y := by simpa only [fractional_mem, hyx] using hi
    simp [w, hyx, hzfix i hiy]
  have hmin := Nat.find_min' hex (show feasible (fractional w).card from
    ⟨w,htbox,htot',hwfix,rfl⟩)
  have hlt := Finset.card_lt_card htcard
  omega

end MMS.Rounding
