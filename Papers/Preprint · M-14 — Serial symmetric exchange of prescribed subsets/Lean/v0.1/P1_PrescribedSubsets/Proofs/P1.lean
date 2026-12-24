import Std

/-! P1, §§1–2. A concrete vector-space refutation of prescribed four-set exchange.
Bits 0 through 7 are labels 1 through 8 in the paper. All proofs run in Lean. -/
namespace BasisExchange.P1

abbrev Mask := BitVec 8
abbrev sub (x y : Mask) : Prop := x &&& y = x
def single (x : Mask) : Prop := x ≠ 0 ∧ x &&& (x - 1) = 0

/-- XOR of the A-columns selected by c. B is the unit basis, so its sum map is the identity. -/
def columns (c : Mask) : Mask :=
  (if c &&& 1 = 0 then 0 else 206) ^^^ (if c &&& 2 = 0 then 0 else 69) ^^^
  (if c &&& 4 = 0 then 0 else 147) ^^^ (if c &&& 8 = 0 then 0 else 163) ^^^
  (if c &&& 16 = 0 then 0 else 96) ^^^ (if c &&& 32 = 0 then 0 else 136) ^^^
  (if c &&& 64 = 0 then 0 else 56) ^^^ (if c &&& 128 = 0 then 0 else 39)

/-- The only binary relation between the two selected sets of columns is the zero relation.
For coefficients c on A the required coefficients on the unit columns are exactly columns c. -/
def independent (a b : Mask) : Prop :=
  ∀ c : Mask, sub c a → sub (columns c) b → c = 0

/-- x and y record labels that have crossed. Each trading step preserves the size of both sides. -/
def valid (x y : Mask) : Prop :=
  independent (~~~x) y ∧ independent x (~~~y)


set_option maxHeartbeats 16000000

theorem initial : valid 0 0 := by
  unfold valid independent sub
  decide +kernel

/-- All four possible first trades use b7 or b8. -/
theorem first (x y : Mask) (hx : single x) (hy : single y)
    (hm : sub x 15) (v : valid x y) : y = 64 ∨ y = 128 := by
  have xs : ∀ a : Mask, single a → sub a 15 → a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
    unfold single sub
    decide +kernel
  have ys : ∀ b : Mask, single b → b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 ∨ b = 128 := by
    unfold single
    decide +kernel
  rcases ys y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
  all_goals rcases xs x hx hm with rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : (1 : Mask) ≠ 0) (v.2 1 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (177 : Mask) ≠ 0) (v.1 177 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (177 : Mask) ≠ 0) (v.1 177 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (177 : Mask) ≠ 0) (v.1 177 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (146 : Mask) ≠ 0) (v.1 146 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (2 : Mask) ≠ 0) (v.2 2 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (146 : Mask) ≠ 0) (v.1 146 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (146 : Mask) ≠ 0) (v.1 146 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (228 : Mask) ≠ 0) (v.1 228 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (228 : Mask) ≠ 0) (v.1 228 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (4 : Mask) ≠ 0) (v.2 4 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (8 : Mask) ≠ 0) (v.2 8 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (76 : Mask) ≠ 0) (v.1 76 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (2 : Mask) ≠ 0) (v.2 2 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (4 : Mask) ≠ 0) (v.2 4 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (8 : Mask) ≠ 0) (v.2 8 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (1 : Mask) ≠ 0) (v.2 1 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (2 : Mask) ≠ 0) (v.2 2 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (75 : Mask) ≠ 0) (v.1 75 (by decide +kernel) (by decide +kernel)))
  · exact False.elim ((by decide : (8 : Mask) ≠ 0) (v.2 8 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (1 : Mask) ≠ 0) (v.2 1 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (2 : Mask) ≠ 0) (v.2 2 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (4 : Mask) ≠ 0) (v.2 4 rfl (by decide +kernel)))
  · exact False.elim ((by decide : (71 : Mask) ≠ 0) (v.1 71 (by decide +kernel) (by decide +kernel)))

/-- Only ten nonzero coefficient masks for each half are needed to exclude both partners. -/
private theorem endpointTest : ∀ y : Mask,
    (∀ i ∈ ([16,32,64,80,96,112,128,144,192,224] : List Mask), sub i (~~~(15 : Mask)) → sub (columns i) y → i = 0) →
    (∀ i ∈ ([1,2,3,4,6,7,8,10,11,12] : List Mask), sub i 15 → sub (columns i) (~~~y) → i = 0) →
    y &&& 192 = 0 := by
  unfold sub
  decide +kernel

theorem last (y : Mask) (v : valid 15 y) : y &&& 192 = 0 :=
  endpointTest y (fun i _ => v.1 i) (fun i _ => v.2 i)

private theorem shrink {x y z : Mask} (h : sub (x ||| y) z) : sub x z := by
  have h' : x &&& (x ||| y) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases x.getLsbD i <;> simp
  unfold sub at *
  calc
    x &&& z = (x &&& (x ||| y)) &&& z := by rw [h']
    _ = x := by rw [BitVec.and_assoc, h, h']

/-- A sequence of fresh trades, with the two current holdings tested after each move. -/
inductive Trail : Nat → Mask → Mask → Mask → Mask → Prop
  | stop (x y) : Trail 0 x y x y
  | next {n x y a b X Y} : single a → single b → x &&& a = 0 → y &&& b = 0 →
      valid (x ||| a) (y ||| b) → Trail n (x ||| a) (y ||| b) X Y →
      Trail (n+1) x y X Y

theorem monotone {n x y X Y} (p : Trail n x y X Y) : sub x X ∧ sub y Y := by
  induction p with
  | stop => exact ⟨BitVec.and_self, BitVec.and_self⟩
  | next _ _ _ _ _ _ ih => exact ⟨shrink ih.1, shrink ih.2⟩

theorem endpoint {n x y X Y} (p : Trail n x y X Y) (v : valid x y) : valid X Y := by
  induction p with
  | stop => exact v
  | next _ _ _ _ h _ ih => exact ih h

/-- P1 Theorem 1.2, negative case k = 4. In fact no fresh-trade path has this endpoint. -/
theorem no_marked_trail (n : Nat) (Y : Mask) : ¬ Trail n 0 0 15 Y := by
  intro p
  have he := last Y (endpoint p initial)
  cases p with
  | @next n x y a b X Z ha hb _ _ v t =>
    have h := monotone t

    have hm : sub a 15 := by simpa using h.1
    have hb' : sub b Y := by simpa using h.2
    have hv : valid a b := by simpa using v
    have hbad : ∀ y : Mask, y &&& 192 = 0 → ¬ sub 64 y ∧ ¬ sub 128 y := by
      unfold sub
      decide +kernel
    rcases first a b ha hb hm hv with rfl | rfl
    · exact (hbad Y he).1 hb'
    · exact (hbad Y he).2 hb'

theorem no_four_trades (Y : Mask) : ¬ Trail 4 0 0 15 Y := no_marked_trail 4 Y

/-- The free-order question has a positive answer on this same input. -/
theorem full_reversal : Trail 8 0 0 255 255 := by
  refine Trail.next (a := 1) (b := 64) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 2) (b := 1) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 4) (b := 8) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 16) (b := 2) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 8) (b := 16) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 32) (b := 128) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 64) (b := 32) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  refine Trail.next (a := 128) (b := 4) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold single; decide
  · unfold single; decide
  · decide
  · decide
  · unfold valid independent sub; decide +kernel
  exact Trail.stop _ _

end BasisExchange.P1
