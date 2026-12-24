import P1_PrescribedSubsets.Proofs.Walk
/-! The two explicit routes of §2.2 as actual base-pair walks. -/
namespace BasisExchange.P1.Obstruction
open Set Matroid Serial Represented
set_option maxHeartbeats 16000000

def hold (x y : Mask) : Set Label := {j | selected x y j}
abbrev route (n : ℕ) (x y : Mask) :=
  Walk M₀ (leftLabels 8) (rightLabels 8) n (hold (~~~x) y) (hold x (~~~y))

theorem ends : hold 255 0 = leftLabels 8 ∧ hold 0 255 = rightLabels 8 := by
  have hh : ∀ i : Fin 8, selected 255 0 (.inl i) ∧ ¬ selected 255 0 (.inr i) ∧
      ¬ selected 0 255 (.inl i) ∧ selected 0 255 (.inr i) := by decide
  constructor <;> ext j <;> cases j with
  | inl i => simp only [hold, mem_setOf_eq,left_mem,not_right_mem,iff_true,iff_false]; first | exact (hh i).1 | exact (hh i).2.2.1
  | inr i => simp only [hold, mem_setOf_eq,right_mem,not_left_mem,iff_true,iff_false]; first | exact (hh i).2.1 | exact (hh i).2.2.2

theorem start_route : route 0 0 0 := by
  change Walk M₀ _ _ 0 (hold 255 0) (hold 0 255)
  rw [ends.1,ends.2]
  exact Walk.start M₀_left M₀_right

theorem step_route {n : ℕ} {x y : Mask} (s t : Mask) (a b : Label) (w : route n x y)
    (h : selected (~~~x) y a ∧ ¬selected x (~~~y) a ∧
      selected x (~~~y) b ∧ ¬selected (~~~x) y b)
    (hl : ∀ i, selected (~~~s) t i ↔ i = b ∨ selected (~~~x) y i ∧ i ≠ a)
    (hr : ∀ i, selected s (~~~t) i ↔ i = a ∨ selected x (~~~y) i ∧ i ≠ b)
    (hs : valid s t) : route (n+1) s t := by
  have he : hold (~~~s) t = insert b (hold (~~~x) y \ {a}) := Set.ext hl
  have he' : hold s (~~~t) = insert a (hold x (~~~y) \ {b}) := Set.ext hr
  unfold route at w
  have hb : M₀.IsBase (hold (~~~x) y) ∧ M₀.IsBase (hold x (~~~y)) := by
    generalize hU : hold (~~~x) y = U at w ⊢
    generalize hV : hold x (~~~y) = V at w ⊢
    cases w <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨hu,hv⟩ := (valid_iff_linearIndependent _ _).mp hs
  have iu : M₀.Indep (hold (~~~s) t) := (vector_indep_iff _ _).mpr hu
  have iv : M₀.Indep (hold s (~~~t)) := (vector_indep_iff _ _).mpr hv
  refine Walk.step (a := a) (b := b) w ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2⟩ he he' ?_ ?_
  · rw [he] at iu ⊢
    exact hb.1.exchange_isBase_of_indep h.2.2.2 iu
  · rw [he'] at iv ⊢
    exact hb.2.exchange_isBase_of_indep h.2.1 iv

theorem common_three : route 3 7 73 := by
  have h0 := start_route
  have h1 := step_route 1 64 (.inl 0) (.inr 6) h0
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h2 := step_route 3 65 (.inl 1) (.inr 0) h1
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h3 := step_route 7 73 (.inl 2) (.inr 3) h2
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  exact h3

theorem five_route : route 5 15 27 := by
  have h3 := common_three
  have h4 := step_route 7 11 (.inr 6) (.inr 1) h3
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h5 := step_route 15 27 (.inl 3) (.inr 4) h4
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  exact h5

theorem eight_route : route 8 255 255 := by
  have h3 := common_three
  have h4 := step_route 23 75 (.inl 4) (.inr 1) h3
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h5 := step_route 31 91 (.inl 3) (.inr 4) h4
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h6 := step_route 63 219 (.inl 5) (.inr 7) h5
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h7 := step_route 127 251 (.inl 6) (.inr 5) h6
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  have h8 := step_route 255 255 (.inl 7) (.inr 2) h7
    (by decide) (by decide) (by decide) (by unfold valid independent sub; decide +kernel)
  exact h8

theorem reversal_ordered : OrderedExchange M₀ (leftLabels 8) (rightLabels 8) (leftLabels 8) := by
  have hw : Walk M₀ (leftLabels 8) (rightLabels 8) 8 (hold 0 255) (hold 255 0) := eight_route
  rw [ends.1,ends.2] at hw
  have hd := labels_disjoint 8
  apply (serial_iff_ordered M₀_left M₀_right).mp
  apply short_walk (n := 8) (Y := rightLabels 8) (toFinite _)
    (fun _ h => ⟨h,disjoint_left.mp hd h⟩) (fun _ h => ⟨h,disjoint_left.mp hd.symm h⟩)
  · simpa only [diff_self,empty_union] using hw
  · simp

theorem distance_five :
    (∃ Y ⊆ rightLabels 8 \ leftLabels 8,
      Walk M₀ (leftLabels 8) (rightLabels 8) 5 ((leftLabels 8 \ X₀) ∪ Y) ((rightLabels 8 \ Y) ∪ X₀)) ∧
    ∀ n Y, Y ⊆ rightLabels 8 \ leftLabels 8 →
      Walk M₀ (leftLabels 8) (rightLabels 8) n ((leftLabels 8 \ X₀) ∪ Y) ((rightLabels 8 \ Y) ∪ X₀) →
      5 ≤ n := by
  constructor
  · have hh : ∀ i : Label, (selected 0 27 i → selected 0 255 i ∧ ¬selected 255 0 i) ∧
        (selected (~~~15) 27 i ↔ (selected 255 0 i ∧ ¬selected 15 0 i) ∨ selected 0 27 i) ∧
        (selected 15 (~~~27) i ↔ (selected 0 255 i ∧ ¬selected 0 27 i) ∨ selected 15 0 i) := by decide
    have hu : hold (~~~15) 27 = (hold 255 0 \ X₀) ∪ hold 0 27 := Set.ext fun i => (hh i).2.1
    have hv : hold 15 (~~~27) = (hold 0 255 \ hold 0 27) ∪ X₀ := Set.ext fun i => (hh i).2.2
    rw [ends.1] at hu
    rw [ends.2] at hv
    refine ⟨hold 0 27,?_,?_⟩
    · rw [← ends.1,← ends.2]
      exact fun i => (hh i).1
    · rw [← hu,← hv]; exact five_route
  · intro n Y hy hw
    by_contra! h
    exact no_original_serial (short_walk (toFinite _) X₀_subset hy hw (by rw [X₀_card]; omega))
end BasisExchange.P1.Obstruction
