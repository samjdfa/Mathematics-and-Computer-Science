import Saf.ScalarArcRecovery

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {G J : Type*} [Group G] [Fintype G] [Fintype J] {L : ℕ}

noncomputable def rowTypeCount (L : ℕ) (G : Type*) [Group G] [Fintype G] : ℕ :=
  Nat.card (RowType L G)

theorem trial_base_card :
    Fintype.card (TrialBase J L G)=Fintype.card J*L*Fintype.card G := by
  have h := Fintype.card_congr
    (show TrialBase J L G ≃ J × (Fin L × G) from
      ⟨fun x => (x.block,x.point.row,x.point.sheet),fun x => ⟨x.1,⟨x.2.1,x.2.2⟩⟩,
        fun _ => rfl,fun _ => rfl⟩)
  simpa [mul_assoc] using h

private theorem trial_anchor_card :
    Nat.card (Anchors (TrialBase J L G)) =
      Fintype.card J * rowTypeCount L G * Fintype.card G := by
  rw [Nat.card_congr anchorsByBlock,Nat.card_prod,Nat.card_congr (pairTypeEquiv L),Nat.card_prod]
  simp [rowTypeCount,Nat.card_eq_fintype_card,mul_assoc]

/-- The number of marked points is the actual number of bases
plus the sum of labelled marker multiplicities. -/
theorem trial_marked_card (v : J → RowType L G → ℕ) :
    letI : Fintype (Anchors (TrialBase J L G)) := Fintype.ofFinite _
    Nat.card (Marked (trialMultiplicity v)) =
      Fintype.card J*L*Fintype.card G + ∑ a : Anchors (TrialBase J L G), trialMultiplicity v a := by
  classical
  letI : Fintype (Anchors (TrialBase J L G)) := Fintype.ofFinite _
  rw [Nat.card_sum,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,trial_base_card,Fintype.card_sigma]
  simp

/-- Multiplicities that are p-multiples vanish in the target size
modulo p, and their uniform cap gives the exact size reserve. -/
theorem trial_marked_size_and_residue (v : J → RowType L G → ℕ) (p W : ℕ)
    (hDiv : ∀ j s, p ∣ v j s) (hBound : ∀ j s, v j s≤W) :
    Nat.card (Marked (trialMultiplicity v)) ≤
      Fintype.card J*Fintype.card G*(L+rowTypeCount L G*W) ∧
    (Nat.card (Marked (trialMultiplicity v)) : ZMod p) =
      (Fintype.card J:ZMod p)*(L:ZMod p)*(Fintype.card G:ZMod p) := by
  classical
  letI : Fintype (Anchors (TrialBase J L G)) := Fintype.ofFinite _
  have hCard : Fintype.card (Anchors (TrialBase J L G)) =
      Fintype.card J*rowTypeCount L G*Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using (trial_anchor_card (J := J) (L := L) (G := G))
  rw [trial_marked_card v]
  constructor
  · have h : (∑ a : Anchors (TrialBase J L G), trialMultiplicity v a) ≤
        Fintype.card J*rowTypeCount L G*Fintype.card G*W := by
      calc
        _ ≤ ∑ _a : Anchors (TrialBase J L G), W :=
          Finset.sum_le_sum (fun a _ => hBound _ _)
        _ = _ := by simp [hCard,nsmul_eq_mul]
    have hEq : Fintype.card J*Fintype.card G*(L+rowTypeCount L G*W) =
        Fintype.card J*L*Fintype.card G + Fintype.card J*rowTypeCount L G*Fintype.card G*W := by ring
    rw [hEq]
    exact Nat.add_le_add_left h _
  · have hz (a : Anchors (TrialBase J L G)) : (trialMultiplicity v a : ZMod p)=0 := by
      obtain ⟨k,hk⟩ := hDiv (anchorsByBlock a).1 (pairType (anchorsByBlock a).2)
      simp [trialMultiplicity,hk]
    push_cast
    simp [hz]

/-- Construct all marked trial blocks with the required residue on
every lifted anchor pair. The size and modular count concern the
actual color type used by the integer invariant. -/
theorem trial_target_markers (p B R₀ R₁ : ℕ) (hp : 0<p) (hB : 0<B)
    (h₀ : 0<R₀) (h₁ : 0<R₁) (hCoprime : p.Coprime (B*(R₀*R₁)))
    (u : J → RowType L G → ℕ) :
    ∃ v : J → RowType L G → ℕ,
      (∀ j s, p ∣ v j s) ∧ (∀ j s, v j s < p*(B*(R₀*R₁))) ∧
      (∀ a : Anchors (TrialBase J L G),
        (markedIntervalCount (v := trialMultiplicity v) (.inl a.val.1) (.inl a.val.2) :
          ZMod (B*(R₀*R₁))) =
          (B:ZMod (B*(R₀*R₁)))*(1+R₀*trialWeight u a)) ∧
      Nat.card (Marked (trialMultiplicity v)) ≤
        B*(Fintype.card J*Fintype.card G*(L+rowTypeCount L G*p*(R₀*R₁))) ∧
      (Nat.card (Marked (trialMultiplicity v)) : ZMod p) =
        (Fintype.card J:ZMod p)*(L:ZMod p)*(Fintype.card G:ZMod p) := by
  classical
  letI : NeZero (B*(R₀*R₁)) := ⟨by positivity⟩
  have h (j : J) := prescribed_all_row_residues (L := L) (G := G)
    (B*(R₀*R₁)) p hp hCoprime (fun s => B*(1+R₀*u j s))
  choose v hv hBound hCode using h
  have hSize := trial_marked_size_and_residue v p (p*(B*(R₀*R₁))) hv
    (fun j s => (hBound j s).le)
  refine ⟨v,hv,hBound,?_,?_,hSize.2⟩
  · intro a
    rw [trial_interval_count,hCode]
    push_cast
    rfl
  · apply hSize.1.trans
    have hA : Fintype.card J*Fintype.card G*L ≤ B*(Fintype.card J*Fintype.card G*L) := by
      exact (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (by omega))
    nlinarith

theorem trial_marked_free (v : J → RowType L G → ℕ) :
    letI := markerOrder (trialMultiplicity v)
    Free (markerRightAction trialAction (trialMultiplicity v) (trialMultiplicity_invariant v)) :=
  marker_action_free trialAction trial_action_free (trialMultiplicity v) (trialMultiplicity_invariant v)

/-- A strictly increasing row map supplies the assignment that
attains the full arc count in one of the actual trial blocks. -/
theorem strict_row_assignment_in_trial (j : J) {V E : Type*} (D : GainDigraph V E G)
    (ρ : V → Fin L) (hρ : ∀ e, ρ (D.tail e)<ρ (D.head e)) :
    ∃ f : V → TrialBase J L G, ∀ e,
      trialAction.act (f (D.tail e)) (D.gain e)<f (D.head e) := by
  refine ⟨fun x => ⟨j,⟨ρ x,1⟩⟩,?_⟩
  intro e
  exact (trialBase_lt _ _).mpr ⟨rfl,(rowPoint_lt _ _).mpr (hρ e)⟩

end Saf.Scalar
