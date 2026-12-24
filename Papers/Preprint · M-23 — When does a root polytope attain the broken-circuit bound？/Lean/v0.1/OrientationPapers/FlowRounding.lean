import OrientationPapers.GraphSupportRule
import OrientationPapers.Finite

namespace Papers.FlowRounding

open CycleReduction

variable {E V : Type}

def load (e : Enumeration E) (w : E → Int) : Int := (e.items.map w).sum

def fractional (e : Enumeration E) (den : Int) (w : E → Int) : Nat :=
  e.items.countP (fun a => decide (w a % den ≠ 0))

def room (den w c : Int) : Int :=
  if c = 1 then den - w % den else w % den

/-- A step in a negative direction is paid for by the present remainder,
so the scaled flow remains nonnegative. -/
theorem perturb_nonneg {den w c step : Int} (hden : 0 < den) (hw : 0 ≤ w)
    (unit : -1 ≤ c ∧ c ≤ 1) (spos : 0 ≤ step)
    (small : c ≠ 0 → step ≤ room den w c) :
    0 ≤ w + step * c := by
  have cases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases cases with rfl | rfl | rfl
  · have le := small (by decide)
    simp [room] at le
    have rem : w % den ≤ w := by
      have division := Int.emod_add_ediv w den
      have nonnegative := Int.mul_nonneg (Int.le_of_lt hden)
        (Int.ediv_nonneg hw (Int.le_of_lt hden))
      omega
    simp only [Int.mul_neg, Int.mul_one]
    omega
  · simpa using hw
  · simpa using Int.add_nonneg hw spos

/-- Reaching either endpoint of a remainder interval makes that arc
integral. No assumption about the sign of the numerator is needed. -/
theorem perturb_hits_integer {den w c : Int} (hden : 0 < den)
    (unit : -1 ≤ c ∧ c ≤ 1) (active : c ≠ 0) :
    (w + room den w c * c) % den = 0 := by
  have cases : c = -1 ∨ c = 1 := by omega
  have ediv := Int.emod_add_ediv w den
  have emod : ∀ j : Int, (den * j) % den = 0 :=
    fun j => Int.emod_eq_zero_of_dvd ⟨j, rfl⟩
  rcases cases with rfl | rfl
  · have eq : w + room den w (-1) * (-1) = den * (w / den) := by
      simp only [room, Int.reduceNeg, if_false, Int.mul_neg, Int.mul_one]
      omega
    rw [eq, emod]
  · have eq : w + room den w 1 * 1 = den * (w / den + 1) := by
      rw [room, if_pos (rfl : (1 : Int) = 1)]
      simp only [Int.mul_one, Int.mul_add]
      omega
    rw [eq, emod]

private theorem countP_mono {α : Type} (xs : List α) (p q : α → Bool)
    (sub : ∀ a ∈ xs, p a = true → q a = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have le := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    have head := sub a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons, hp, hq] at head ⊢ <;> omega

theorem countP_strict {α : Type} (xs : List α) (p q : α → Bool)
    (sub : ∀ a ∈ xs, p a = true → q a = true)
    {a : α} (ha : a ∈ xs) (hp : p a = false) (hq : q a = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have tail := fun x hx => sub x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp ha with eq | mem
    · subst b
      have h := countP_mono xs p q tail
      simp [List.countP_cons, hp, hq]
      omega
    · have strict := ih tail mem
      have head := sub b List.mem_cons_self
      cases hp' : p b <;> cases hq' : q b <;>
        simp [List.countP_cons, hp', hq'] at head ⊢ <;> omega

private theorem room_minimum (e : Enumeration E) {active : E → Prop} (r : E → Int)
    (some : ∃ a, active a) :
    ∃ a, active a ∧ ∀ b, active b → r a ≤ r b := by
  classical
  have aux (xs : List E) (h : ∃ a ∈ xs, active a) :
      ∃ a ∈ xs, active a ∧ ∀ b ∈ xs, active b → r a ≤ r b := by
    induction xs with
    | nil => simpa using h
    | cons a xs ih =>
      by_cases tail : ∃ b ∈ xs, active b
      · obtain ⟨b, hb, activeB, least⟩ := ih tail
        by_cases head : active a ∧ r a ≤ r b
        · refine ⟨a, List.mem_cons_self, head.1, ?_⟩
          intro c hc act
          rcases List.mem_cons.mp hc with rfl | mem
          · exact Int.le_refl _
          · exact Int.le_trans head.2 (least c mem act)
        · refine ⟨b, List.mem_cons_of_mem _ hb, activeB, ?_⟩
          intro c hc act
          rcases List.mem_cons.mp hc with rfl | mem
          · by_cases le : r b ≤ r c
            · exact le
            · exact False.elim (head ⟨act, by omega⟩)
          · exact least c mem act
      · obtain ⟨b, hb, act⟩ := h
        have eq := (List.mem_cons.mp hb).resolve_right (fun mem => tail ⟨b, mem, act⟩)
        refine ⟨a, List.mem_cons_self, eq ▸ act, ?_⟩
        intro c hc ac
        have same := (List.mem_cons.mp hc).resolve_right (fun mem => tail ⟨c, mem, ac⟩)
        exact same.symm ▸ Int.le_refl (r a)
  obtain ⟨a, ha⟩ := some
  obtain ⟨b, _, hb, min⟩ := aux e.items ⟨a, e.full a, ha⟩
  exact ⟨b, hb, fun x hx => min x (e.full x) hx⟩

/-- Each fractional circulation direction yields a net-preserving, load
non-increasing move that makes at least one additional arc integral. -/
theorem improve_fractional (e : Enumeration E) (net : AdditiveCoordinates E V)
    {den : Int} (hden : 0 < den) (w c : E → Int)
    (hw : Nonnegative w) (unit : UnitVector c) (balanced : net.eval c = fun _ => 0)
    (loadSign : load e c ≤ 0) (active : ∃ a, c a ≠ 0)
    (onlyFractional : ∀ a, c a ≠ 0 → w a % den ≠ 0) :
    ∃ w', Nonnegative w' ∧ net.eval w' = net.eval w ∧ load e w' ≤ load e w ∧
      fractional e den w' < fractional e den w := by
  classical
  obtain ⟨a, ha, min⟩ := room_minimum e (fun a => room den (w a) (c a)) active
  let step := room den (w a) (c a)
  let w' := fun b => w b + step * c b
  have pos : 0 < step := by
    have rem := onlyFractional a ha
    have lo := Int.emod_nonneg (w a) (by omega : den ≠ 0)
    have hi := Int.emod_lt_of_pos (w a) hden
    unfold step room
    split <;> omega
  have scale (m : Nat) : net.eval (fun b => (m : Int) * c b) = fun _ => 0 := by
    induction m with
    | zero => simpa using net.zero
    | succ m ih =>
      have stepEq : (fun b => (↑(m + 1) : Int) * c b) =
          fun b => (m : Int) * c b + c b := by
        funext b
        simp [Int.add_mul]
      rw [stepEq, net.add, ih, balanced]
      simp
  have stepNat : (step.toNat : Int) = step := Int.toNat_of_nonneg (by omega)
  have preserve : net.eval w' = net.eval w := by
    have weighted := scale step.toNat
    rw [stepNat] at weighted
    unfold w'
    rw [net.add, weighted]
    simp
  have loadEq : load e w' = load e w + step * load e c := by
    unfold load
    have aux (xs : List E) : (xs.map w').sum = (xs.map w).sum + step * (xs.map c).sum := by
      induction xs with
      | nil => simp
      | cons b xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, w', Int.mul_add]
        omega
    exact aux e.items
  refine ⟨w', fun b => perturb_nonneg hden (hw b) (unit b) (by omega) (min b), preserve,
    ?_, ?_⟩
  · rw [loadEq]
    have le := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ step by omega) loadSign
    omega
  · apply countP_strict
    · intro b _ hb
      by_cases h : c b = 0
      · simpa [w', h] using hb
      · simp [onlyFractional b h]
    · exact e.full a
    · simp [w', step, perturb_hits_integer hden (unit a) ha]
    · simp [onlyFractional a ha]

end Papers.FlowRounding
