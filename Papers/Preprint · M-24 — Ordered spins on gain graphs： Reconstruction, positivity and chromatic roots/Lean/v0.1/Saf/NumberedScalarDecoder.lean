import Saf.NumberedSeparation

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {G : Type*} [Group G] [Fintype G]
  {N p d S r : ℕ} [Fact p.Prime]

theorem sampledWeights_le (coord : RowType (p-1) G ≃ Fin d)
    (hS : 0<S) (hR : 0<r) (w : Fin r → Fin d → Fin S) (j : Option (Fin r))
    (a : RowType (p-1) G) : sampledWeights coord w j a≤2*r*S-1 := by
  have hProd : 0<2*r*S := by positivity
  cases j with
  | none => simp [sampledWeights]
  | some j =>
    have hW := (w j (coord a)).isLt
    have hJ := j.isLt
    have hMul := Nat.mul_le_mul_right S (show r+j.val+1≤2*r by omega)
    rw [Nat.add_mul,one_mul] at hMul
    simp only [sampledWeights]
    omega

noncomputable def numberedInteger (P : NumberedPresentation N G)
    (v : Option (Fin r) → RowType (p-1) G → ℕ) : ℕ := by
  classical
  letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
  exact scalarInteger P.digraph trialAction (trialMultiplicity_invariant v)

/-- The uniform digit parameters recover both arc counts and
normalized polynomials from the actual marked integer values. -/
theorem equal_numbered_integers_give_equal_products
    (coord : RowType (p-1) G ≃ Fin d) (hS : 0<S) (hR : 0<r) (w : Fin r → Fin d → Fin S)
    (t B R₀ R₁ T : ℕ) (ht : r+1=2^t) (hN : N<p) (hp : 2<p) (hG : Fintype.card G<p)
    (hR₀ : N.choose 2<R₀) (hR₁ : N.choose 2*(2*r*S-1)<R₁) (hB : 3*N.choose 2<B)
    (hBT : 1≤B*T) (hWidth : (B*T)^N*2^(3*N.choose 2)<2^B)
    (v : Option (Fin r) → RowType (p-1) G → ℕ)
    (hDiv : ∀ j a, p∣v j a)
    (hSize : Nat.card (Marked (trialMultiplicity v))≤B*T)
    (hCode : ∀ a : Anchors (TrialBase (Option (Fin r)) (p-1) G),
      (markedIntervalCount (v := trialMultiplicity v) (.inl a.val.1) (.inl a.val.2) :
        ZMod (B*(R₀*R₁))) =
        (B:ZMod (B*(R₀*R₁)))*(1+R₀*trialWeight (sampledWeights coord w) a))
    (P Q : NumberedPresentation N G) (he : numberedInteger P v=numberedInteger Q v) :
    Fintype.card P.arcs=Fintype.card Q.arcs ∧
      P.trialProductFor coord r hS w=Q.trialProductFor coord r hS w := by
  classical
  let A := TrialBase (Option (Fin r)) (p-1) G
  letI : DecidableLE A := Classical.decRel _
  let u := trialWeight (sampledWeights coord w)
  let X := Nat.card (Marked (trialMultiplicity v))
  let bins := N.choose 2*X+1
  let W := 2*r*S-1
  let e (P : NumberedPresentation N G) := Fintype.card P.arcs
  have hWeight (a : Anchors A) : u a≤W := sampledWeights_le coord hS hR w _ _
  have hMarker (a : Anchors A) : p∣trialMultiplicity v a := hDiv _ _
  have heBound (D : NumberedPresentation N G) : e D≤N.choose 2 := by
    rw [e,← Nat.card_eq_fintype_card]
    exact D.arc_count_le
  have hEBins (D : NumberedPresentation N G) : e D*X<bins := by
    have h := Nat.mul_le_mul_right X (heBound D)
    dsimp [bins]
    omega
  have hV (D : NumberedPresentation N G) : Fintype.card D.vertices≤N := D.vertex_count_le
  have hCost (D : NumberedPresentation N G) : X^(Fintype.card D.vertices)*2^(3*e D)<2^B :=
    common_target_carry (hV D) (heBound D) hSize hBT hWidth
  have hTop (D : NumberedPresentation N G) :
      ∃ f : D.vertices → A, ∀ a, trialAction.act (f (D.digraph.tail a)) (D.digraph.gain a)
        < f (D.digraph.head a) := by
    obtain ⟨ρ,hρ⟩ := topological_row_encoding D.ranked (p-1) (by have := hV D; omega)
    exact strict_row_assignment_in_trial none D.digraph ρ.row ρ.forward
  have hMax (D : NumberedPresentation N G) :=
    decoded_arc_maximum D.digraph trialAction (trialMultiplicity_invariant v) B R₀ R₁ bins W u
      ((heBound D).trans_lt hR₀) ((Nat.mul_le_mul_right W (heBound D)).trans_lt hR₁)
      hWeight (by have := heBound D; omega) (hCost D) (hEBins D) hCode (hTop D)
  let folded (D : NumberedPresentation N G) (k : ℕ) :=
    foldedDigit B (R₀*R₁) bins k (numberedInteger D v)
  have hFold : folded P=folded Q := funext (fun k => congrArg
    (foldedDigit B (R₀*R₁) bins k) he)
  have hArc : e P=e Q :=
    arc_count_from_equal_folds (hMax P).1 (hMax Q).1 (hMax P).2 (hMax Q).2 hFold
  let J (D : NumberedPresentation N G) := scalarPolynomial D.digraph trialAction (ZMod p) u
  have hJ (D : NumberedPresentation N G) (z : ℕ) :
      (J D).coeff z = (folded D (e D+R₀*z) : ZMod p) := by
    symm
    exact scalar_decoded_coefficient D.digraph trialAction (trialMultiplicity_invariant v)
      p B R₀ R₁ bins W u hMarker ((heBound D).trans_lt hR₀)
      ((Nat.mul_le_mul_right W (heBound D)).trans_lt hR₁) hWeight
      (by have := heBound D; omega) (hCost D) (hEBins D) hCode z
  have hPoly : J P=J Q := by
    apply Polynomial.ext
    intro z
    rw [hJ,hJ,hArc,hFold]
  have hP := (numbered_scalar_polynomial_normalize P coord r t ht hR hS hN hp hG w).2
  have hQ := (numbered_scalar_polynomial_normalize Q coord r t ht hR hS hN hp hG w).2
  change Polynomial.C ((J P).coeff 0)⁻¹*J P=_ at hP
  change Polynomial.C ((J Q).coeff 0)⁻¹*J Q=_ at hQ
  rw [hPoly] at hP
  exact ⟨hArc,hP.symm.trans hQ⟩

end Saf.Scalar
