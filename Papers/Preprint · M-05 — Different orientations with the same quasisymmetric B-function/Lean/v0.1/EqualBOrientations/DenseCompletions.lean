import EqualBOrientations.CutEquality
import EqualBOrientations.PaletteRestriction

namespace EqualBOrientations

open Finset
open scoped Classical

noncomputable section

def freeTerminalPair {r s : ℕ} (x y : DenseVertex r s) : Prop :=
  ∃ i : Fin r, ∃ b : Bool, x = .inl (i, terminal b) ∧ y = .inl (i, terminal (!b))

private theorem gadget_fixed_off_pair (d e : Bool) (x y : GadgetVertex)
    (h : ¬ ∃ b : Bool, x = terminal b ∧ y = terminal (!b)) :
    gadgetArc d x y = gadgetArc e x y := by
  rcases x with (x | x) | x <;> rcases y with (y | y) | y
  · rfl
  · rfl
  · rcases x with x | x <;> cases y <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases hx : x = y
    · subst y
      cases d <;> cases e <;> cases x <;> rfl
    · exact (h ⟨x, rfl, by cases x <;> cases y <;> simp_all [terminal]⟩).elim

theorem dense_fixed_off_free_edges {r s : ℕ} (d e : Fin r → Bool) (x y : DenseVertex r s)
    (h : ¬ freeTerminalPair x y) : denseArc d x y = denseArc e x y := by
  rcases x with ⟨i, x⟩ | x <;> rcases y with ⟨j, y⟩ | y
  · by_cases h₀ : i = j
    · subst j
      simp only [denseArc, if_pos rfl]
      exact gadget_fixed_off_pair _ _ _ _ (fun ⟨b, hx, hy⟩ => h ⟨i, b, by rw [hx], by rw [hy]⟩)
    · simp [denseArc, h₀]
  · rfl
  · rfl
  · rfl

theorem dense_terminal_direction {r s : ℕ} (d : Fin r → Bool) (i : Fin r) (b : Bool) :
    denseArc (s := s) d (.inl (i, terminal b)) (.inl (i, terminal (!b))) =
      (d i != b) := by
  cases b <;> cases h : d i <;>
    simp [denseArc, gadgetArc, terminal, tailTerminal, headTerminal, h]

def DenseCompletion {r s : ℕ} (arc : DenseVertex r s → DenseVertex r s → Bool) : Prop :=
  (∀ x y, ¬ freeTerminalPair x y → arc x y = denseArc (fun _ => false) x y) ∧
    (∀ x y, freeTerminalPair x y → arc y x = !arc x y)

theorem dense_completion_exact {r s : ℕ} (arc : DenseVertex r s → DenseVertex r s → Bool) :
    DenseCompletion arc ↔ ∃! d : Fin r → Bool, arc = denseArc (s := s) d := by
  constructor
  · rintro ⟨fixed, chooses⟩
    let d : Fin r → Bool := fun i => arc (.inl (i, terminal false)) (.inl (i, terminal true))
    refine ⟨d, ?_, ?_⟩
    · funext x y
      by_cases h : freeTerminalPair x y
      · obtain ⟨i, b, rfl, rfl⟩ := h
        rw [dense_terminal_direction]
        cases b with
        | false => simp [d]
        | true =>
            have hflip := chooses (.inl (i, terminal false)) (.inl (i, terminal true))
              ⟨i, false, rfl, rfl⟩
            simpa [d] using hflip
      · exact (fixed x y h).trans (dense_fixed_off_free_edges _ _ x y h)
    · intro e he
      funext i
      have h := congrFun (congrFun he (.inl (i, terminal false))) (.inl (i, terminal true))
      simpa [d, dense_terminal_direction] using h.symm
  · rintro ⟨d, rfl, _⟩
    refine ⟨fun x y h => dense_fixed_off_free_edges _ _ x y h, ?_⟩
    rintro _ _ ⟨i, b, rfl, rfl⟩
    cases b <;> cases he : d i <;> simp [denseArc, gadgetArc, terminal, tailTerminal, headTerminal, he]

def denseCutFamily {r s : ℕ} (d : Fin r → Bool) : Finset (Finset (DenseVertex r s)) :=
  univ.filter fun D => Separates (denseAdj d) D ∧ D.card = 21 * r + s - 19

/-- The manuscript's exact number of distinct minimum cuts. -/
theorem dense_minimum_cuts_count {r s : ℕ} (d : Fin r → Bool) (hr : 2 ≤ r) :
    (denseCutFamily (s := s) d).card = 3 * (r - 1) := by
  let index := Fin (r - 1) × Fin 3
  let emb (x : index) : Fin r := ⟨x.1.val, by have := x.1.isLt; omega⟩
  let cut (x : index) : Finset (DenseVertex r s) :=
    openNeighborhood d (.inl (emb x, auxiliaryVertex x.2))
  have hinj : Function.Injective cut := by
    intro x y he
    obtain ⟨h₁, h₂⟩ := cut_neighborhood_distinct d (emb x) (emb y) x.2 y.2 he
    exact Prod.ext (Fin.ext (congrArg Fin.val h₁)) h₂
  have himage : (univ : Finset index).image cut = denseCutFamily d := by
    ext D
    simp only [denseCutFamily, mem_filter, mem_image, mem_univ, true_and, dense_minimum_cut_iff d hr]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨emb x, by have := x.1.isLt; dsimp [emb]; omega, x.2, rfl⟩
    · rintro ⟨i, hi, c, rfl⟩
      let j : Fin (r - 1) := ⟨i.val, by omega⟩
      exact ⟨(j, c), rfl⟩
  rw [← himage, card_image_of_injective _ hinj, card_univ]
  simp [index, Nat.mul_comm]

private theorem freeTerminalPair_swap {r s : ℕ} (x y : DenseVertex r s) :
    freeTerminalPair x y ↔ freeTerminalPair y x := by
  constructor <;> rintro ⟨i, b, rfl, rfl⟩ <;>
    exact ⟨i, !b, rfl, by cases b <;> rfl⟩

theorem dense_common_underlying {r s : ℕ} (d e : Fin r → Bool) (x y : DenseVertex r s) :
    denseAdj d x y = denseAdj e x y := by
  unfold denseAdj
  by_cases h : freeTerminalPair x y
  · obtain ⟨i, b, rfl, rfl⟩ := h
    cases b <;> cases hd : d i <;> cases he : e i <;>
      simp [denseArc, gadgetArc, tailTerminal, headTerminal, terminal, hd, he]
  · have h' : ¬ freeTerminalPair y x := fun h' => h ((freeTerminalPair_swap x y).2 h')
    rw [dense_fixed_off_free_edges d e x y h, dense_fixed_off_free_edges d e y x h']

def freeTerminalEdges (r s : ℕ) : Finset (DenseVertex r s × DenseVertex r s) :=
  (univ : Finset (Fin r)).image fun i => (.inl (i, terminal false), .inl (i, terminal true))

theorem freeTerminalEdges_count (r s : ℕ) : (freeTerminalEdges r s).card = r := by
  unfold freeTerminalEdges
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b he
  exact congrArg Prod.fst (Sum.inl.inj (congrArg Prod.fst he))

theorem freeTerminalEdges_exact {r s : ℕ} (x y : DenseVertex r s) :
    freeTerminalPair x y ↔ (x, y) ∈ freeTerminalEdges r s ∨ (y, x) ∈ freeTerminalEdges r s := by
  constructor
  · rintro ⟨i, b, rfl, rfl⟩
    cases b
    · exact Or.inl (mem_image_of_mem _ (mem_univ i))
    · exact Or.inr (mem_image_of_mem _ (mem_univ i))
  · rintro (h | h)
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact ⟨i, false, (congrArg Prod.fst hi).symm, (congrArg Prod.snd hi).symm⟩
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact ⟨i, true, (congrArg Prod.snd hi).symm, (congrArg Prod.fst hi).symm⟩

/-- A fixed n-vertex graph supports exactly the r free terminal-edge
choices, and all of its completions have one common B-series. -/
theorem many_completions_same_series (n : ℕ) (hn : 42 ≤ n) :
    let r := n / 21
    let s := n % 21
    let fixed := denseAdj (s := s) (fun _ : Fin r => false)
    Fintype.card (DenseVertex r s) = n ∧ (freeTerminalEdges r s).card = r ∧
    (∀ d : Fin r → Bool, denseAdj (s := s) d = fixed) ∧
    (∀ arc : DenseVertex r s → DenseVertex r s → Bool,
      DenseCompletion arc ↔ ∃! d : Fin r → Bool, arc = denseArc (s := s) d) ∧
    (∀ d e : Fin r → Bool, directedBSeries (denseArc (s := s) d) = directedBSeries (denseArc (s := s) e)) ∧
    (∀ D, Separates fixed D → n - 19 ≤ D.card) ∧
    (denseCutFamily (s := s) (fun _ : Fin r => false)).card = 3 * (r - 1) := by
  intro r s fixed
  have hrs : 21 * r + s = n := Nat.div_add_mod n 21
  have hr : 2 ≤ r := by dsimp [r]; omega
  refine ⟨(dense_card r s).trans hrs, freeTerminalEdges_count r s, ?_, dense_completion_exact,
    dense_BSeries_eq, ?_, dense_minimum_cuts_count _ hr⟩
  · intro d
    funext x y
    exact dense_common_underlying d _ x y
  · intro D h
    rw [← hrs]
    exact (dense_minimum_deletion (s := s) (fun _ : Fin r => false) hr).1 D h

end
end EqualBOrientations
