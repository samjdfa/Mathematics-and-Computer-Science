import Saf.GridZeros

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V]
  (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

noncomputable def scalarInteger : ℕ := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  exact ∑ f : V → Marked v, 2^totalLength D A₀ hv f

noncomputable def foldedDigit (B R bins h value : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range bins).filter (fun i => i%R=h), read (2^B) i value

private theorem interval_length_bound (x y : Marked v) :
    markedIntervalCount x y ≤ Nat.card (Marked v) := by
  exact Nat.card_le_card_of_injective (fun a : {z : Marked v // InInterval x y z} => a.val)
    Subtype.val_injective

theorem scalar_length_bound (f : V → Marked v) :
    totalLength D A₀ hv f ≤ Fintype.card E*Nat.card (Marked v) := by
  unfold totalLength
  calc
    _ ≤ ∑ _e : E, Nat.card (Marked v) :=
      Finset.sum_le_sum (fun _ _ => interval_length_bound _ _)
    _ = _ := by simp

/-- Decode each integer code bin before marker cancellation. -/
theorem scalar_folded_histogram (B R₀ R₁ bins MaxWeight : ℕ)
    (w : Anchors A → ℕ)
    (hR₀ : Fintype.card E < R₀) (hR₁ : Fintype.card E*MaxWeight < R₁)
    (hWeight : ∀ a, w a ≤ MaxWeight)
    (hB : 3*Fintype.card E < B)
    (hCarry : (Nat.card (Marked v))^(Fintype.card V)*2^(3*Fintype.card E) < 2^B)
    (hBins : Fintype.card E*Nat.card (Marked v) < bins)
    (hBase : ∀ a : Anchors A,
      (markedIntervalCount (v := v) (.inl a.val.1) (.inl a.val.2) : ZMod (B*(R₀*R₁))) =
        (B:ZMod (B*(R₀*R₁)))*(1+R₀*w a))
    (k : ℕ) :
    letI : Fintype (V → Marked v) := Fintype.ofFinite _
    foldedDigit B (R₀*R₁) bins k (scalarInteger D A₀ hv) =
      ∑ f : V → Marked v, if totalCode D A₀ hv (fun a => 1+R₀*w a) f=k then
        2^totalError D A₀ hv f else 0 := by
  classical
  letI : Fintype (Marked v) := Fintype.ofFinite _
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (V → Marked v))
  let H := totalCode D A₀ hv (fun a => 1+R₀*w a)
  let e := totalError D A₀ hv
  let len := totalLength D A₀ hv
  let R := R₀*R₁
  have hCount (f : V → Marked v) : (recordedArcs D A₀ hv f).card ≤ Fintype.card E :=
    Finset.card_le_univ _
  have hSum (f : V → Marked v) :
      (∑ a, codeWeight D A₀ hv w f a) ≤ Fintype.card E*MaxWeight := by
    calc
      _ ≤ ∑ _a : E, MaxWeight := Finset.sum_le_sum (fun a _ => by
        unfold codeWeight
        split
        · exact hWeight _
        · exact Nat.zero_le _)
      _ = _ := by simp
  have hCode (f : V → Marked v) : H f < R := by
    dsimp [H]
    rw [totalCode_count]
    have h₁ := (hCount f).trans_lt hR₀
    have h₂ := (hSum f).trans_lt hR₁
    dsimp [R]
    calc
      _ < R₀ + R₀*(∑ a, codeWeight D A₀ hv w f a) := Nat.add_lt_add_right h₁ _
      _ = R₀*((∑ a, codeWeight D A₀ hv w f a)+1) := by ring
      _ ≤ R₀*R₁ := Nat.mul_le_mul_left _ (by omega)
  have hSCard : S.card = (Nat.card (Marked v))^(Fintype.card V) := by
    simp [S,Fintype.card_fun,Nat.card_eq_fintype_card]
  have hFold := exact_folded_histogram S len H e B R bins (3*Fintype.card E) (by omega)
    (by rwa [hSCard]) (fun f _ => (Nat.div_le_self _ _).trans_lt ((scalar_length_bound D A₀ hv f).trans_lt hBins))
    (fun f _ => by
      have he := (assignment_residue D A₀ hv (fun a => 1+R₀*w a) B (B*R) hBase f).2
      exact ⟨he,he.trans_lt hB⟩)
    (fun f _ => hCode f) (fun f _ => by
      have hr := (assignment_residue D A₀ hv (fun a => 1+R₀*w a) B (B*R) hBase f).1
      simpa only [Nat.cast_add,Nat.cast_mul] using hr) k
  have hInt : (∑ f ∈ S, 2^len f) = scalarInteger D A₀ hv := by
    unfold scalarInteger
    congr 1
  rw [← hInt,foldedDigit,hFold,Finset.sum_filter]

/-- The complete integer-to-polynomial decoder. Its bin limit can
be chosen uniformly for all inputs of the prescribed size. -/
theorem scalar_decoded_coefficient (p B R₀ R₁ bins MaxWeight : ℕ) [NeZero p]
    (w : Anchors A → ℕ) (hMarker : ∀ a, p ∣ v a)
    (hR₀ : Fintype.card E < R₀) (hR₁ : Fintype.card E*MaxWeight < R₁)
    (hWeight : ∀ a, w a ≤ MaxWeight)
    (hB : 3*Fintype.card E < B)
    (hCarry : (Nat.card (Marked v))^(Fintype.card V)*2^(3*Fintype.card E) < 2^B)
    (hBins : Fintype.card E*Nat.card (Marked v) < bins)
    (hBase : ∀ a : Anchors A,
      (markedIntervalCount (v := v) (.inl a.val.1) (.inl a.val.2) : ZMod (B*(R₀*R₁))) =
        (B:ZMod (B*(R₀*R₁)))*(1+R₀*w a))
    (z : ℕ) :
    (foldedDigit B (R₀*R₁) bins (Fintype.card E+R₀*z) (scalarInteger D A₀ hv) : ZMod p) =
      (scalarPolynomial D A₀ (ZMod p) w).coeff z := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  rw [scalar_folded_histogram D A₀ hv B R₀ R₁ bins MaxWeight w hR₀ hR₁ hWeight hB hCarry hBins hBase]
  push_cast
  exact max_fold_polynomial D A₀ hv p R₀ z hMarker hR₀ w

/-- Dividing by the constant term removes the isolate factor and
the extra-block units from the recovered polynomial. -/
theorem normalize_component_product {R J : Type*} [Field R] [Fintype J]
    (c : R) (hc : c ≠ 0) (F : J → R[X])
    (hF : ∀ j, (F j).coeff 0 = 1) (P : R[X])
    (hP : P = Polynomial.C c*∏ j, F j) :
    P.coeff 0 = c ∧ Polynomial.C (P.coeff 0)⁻¹ * P = ∏ j, F j := by
  classical
  have h0 : P.coeff 0 = c := by
    rw [hP,← Polynomial.eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
    simp [Polynomial.eval_zero,hF]
  refine ⟨h0,?_⟩
  rw [h0,hP,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]

end Saf.Scalar
