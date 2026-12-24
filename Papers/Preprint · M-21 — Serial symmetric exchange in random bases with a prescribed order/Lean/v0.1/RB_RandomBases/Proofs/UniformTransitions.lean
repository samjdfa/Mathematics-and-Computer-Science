import RB_RandomBases.Proofs.MatrixDecisions
import RB_RandomBases.Proofs.HistoryRecurrence

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {Ω J H H' : Type} [LinearOrder J]

def uniformMass (fiber event : Finset Ω) : ℝ :=
  ((fiber ∩ event).card : ℝ) / fiber.card

def countingBranches (fiber samples : Finset Ω) (next : samples → H) : Branches H :=
  { count := samples.card
    history := fun i => next ((Fintype.equivFin samples).symm (Fin.cast (by simp) i))
    weight := fun _ => 1 / fiber.card
    nonnegative := fun _ => by positivity }

theorem countingBranches_mass (fiber samples : Finset Ω) (next : samples → H) :
    (countingBranches fiber samples next).mass = (samples.card : ℝ) / fiber.card := by
  simp [Branches.mass,countingBranches,div_eq_mul_inv]

def TurnOrdinary (v : OrdinaryTurn J) : Prop := ∃ j, v = .useOrdinary j
def TurnSpare (v : OrdinaryTurn J) : Prop := ∃ j, v = .useSpare j

theorem ordinaryTurn_not_done (ordinary spare : Finset J) (eligible : J → Bool)
    (h : ordinary.Nonempty) :
    ordinaryTurn ordinary spare eligible ≠ .done := by
  unfold ordinaryTurn
  rw [if_neg h.ne_empty]
  split <;> (try split) <;> simp

private theorem turn_partition (v : OrdinaryTurn J) (h : v ≠ .done) :
    TurnOrdinary v ∨ TurnSpare v ∨ v = .failed := by
  cases v with
  | done => exact (h rfl).elim
  | useOrdinary j => exact Or.inl ⟨j,rfl⟩
  | useSpare j => exact Or.inr (Or.inl ⟨j,rfl⟩)
  | failed => exact Or.inr (Or.inr rfl)

theorem ordinaryTurn_miss_iff (ordinary spare : Finset J) (eligible : J → Bool)
    (ho : ordinary.Nonempty) :
    (TurnSpare (ordinaryTurn ordinary spare eligible) ∨
      ordinaryTurn ordinary spare eligible = .failed) ↔
        ∀ j ∈ ordinary, eligible j = false := by
  constructor
  · rintro (⟨j,hj⟩ | hf)
    · exact (ordinaryTurn_spare hj).2.2.1
    · have hf' := (ordinaryTurn_failed_iff ordinary spare eligible).mp hf
      exact fun j hj => hf'.2 j (Finset.mem_union_left _ hj)
  · intro h
    rcases turn_partition _ (ordinaryTurn_not_done ordinary spare eligible ho) with
      ⟨j,hj⟩ | h'    
    · obtain ⟨hm,he,_⟩ := ordinaryTurn_ordinary hj
      rw [h j hm] at he
      contradiction
    · exact h'

def ordinaryEvent (fiber : Finset Ω) (turn : Ω → OrdinaryTurn J) : Finset Ω :=
  fiber.filter fun x => TurnOrdinary (turn x)

def spareEvent (fiber : Finset Ω) (turn : Ω → OrdinaryTurn J) : Finset Ω :=
  fiber.filter fun x => TurnSpare (turn x)

def abortEvent (fiber : Finset Ω) (turn : Ω → OrdinaryTurn J) : Finset Ω :=
  fiber.filter fun x => turn x = .failed

theorem turn_event_mass (fiber : Finset Ω) (hfiber : fiber.Nonempty) (turn : Ω → OrdinaryTurn J)
    (h : ∀ x ∈ fiber, turn x ≠ .done) :
    ((ordinaryEvent fiber turn).card : ℝ) / fiber.card +
      ((spareEvent fiber turn).card : ℝ) / fiber.card +
      ((abortEvent fiber turn).card : ℝ) / fiber.card = 1 := by
  have hOA : Disjoint (ordinaryEvent fiber turn) (spareEvent fiber turn) := by
    apply Finset.disjoint_left.mpr
    intro x ho hs
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ho).2
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hs).2
    rw [hi] at hj
    contradiction
  have hSA : Disjoint (ordinaryEvent fiber turn ∪ spareEvent fiber turn) (abortEvent fiber turn) := by
    apply Finset.disjoint_left.mpr
    intro x hx hf
    have he := (Finset.mem_filter.mp hf).2
    rcases Finset.mem_union.mp hx with ho | hs
    · obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ho).2
      rw [he] at hi
      contradiction
    · obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hs).2
      rw [he] at hi
      contradiction
  have hunion : ordinaryEvent fiber turn ∪ spareEvent fiber turn ∪ abortEvent fiber turn = fiber := by
    ext x
    simp only [ordinaryEvent,spareEvent,abortEvent,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun hx => by rcases hx with (⟨hh,_⟩ | ⟨hh,_⟩) | ⟨hh,_⟩ <;> exact hh,
      fun hx => by
        rcases turn_partition _ (h x hx) with h₁ | h₂ | h₃
        · exact Or.inl (Or.inl ⟨hx,h₁⟩)
        · exact Or.inl (Or.inr ⟨hx,h₂⟩)
        · exact Or.inr ⟨hx,h₃⟩⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hSA,Finset.card_union_of_disjoint hOA] at hc
  have hpos : (0 : ℝ) < fiber.card := by exact_mod_cast Finset.card_pos.mpr hfiber
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,hc,div_self hpos.ne']

/-- The conditional branch weights are exact normalized counts on
the completion fiber. The two inputs are the miss bounds from the
matrix law for ordinary columns and for all free columns. -/
def uniformTurnWithSpare (fiber : Finset Ω) (hfiber : fiber.Nonempty)
    (ordinary spare : Finset J) (ho : ordinary.Nonempty) (eligible : Ω → J → Bool)
    (nextOrdinary : ordinaryEvent fiber (fun w => ordinaryTurn ordinary spare (eligible w)) → H)
    (nextSpare : spareEvent fiber (fun w => ordinaryTurn ordinary spare (eligible w)) → H')
    (ordinaryMiss fullMiss : ℝ)
    (hOrd : ((fiber.filter (fun w => ∀ j ∈ ordinary, eligible w j = false)).card : ℝ) /
      fiber.card ≤ ordinaryMiss)
    (hAll : ((fiber.filter (fun w => ∀ j ∈ ordinary ∪ spare, eligible w j = false)).card : ℝ) /
      fiber.card ≤ fullMiss) :
    WithSpare H H' ordinaryMiss fullMiss := by
  let turn := fun w => ordinaryTurn ordinary spare (eligible w)
  let abort := abortEvent fiber turn
  let usedSpare := spareEvent fiber turn
  refine
    { ordinary := countingBranches fiber _ nextOrdinary
      spare := countingBranches fiber _ nextSpare
      abort := (abort.card : ℝ) / fiber.card
      abort_nonnegative := by positivity
      total := ?_
      ordinary_miss := ?_
      full_miss := ?_ }
  · rw [countingBranches_mass,countingBranches_mass]
    exact turn_event_mass fiber hfiber turn (fun _ _ => ordinaryTurn_not_done ordinary spare _ ho)
  · rw [countingBranches_mass,← add_div,← Nat.cast_add]
    have hd : Disjoint usedSpare abort := by
      apply Finset.disjoint_left.mpr
      intro w hw ha
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hw).2
      have hh := (Finset.mem_filter.mp ha).2
      rw [hh] at hj
      contradiction
    have he : usedSpare ∪ abort =
        fiber.filter (fun w => ∀ j ∈ ordinary, eligible w j = false) := by
      ext w
      simp only [usedSpare,abort,spareEvent,abortEvent,Finset.mem_union,Finset.mem_filter,
        ← and_or_left]
      rw [ordinaryTurn_miss_iff ordinary spare (eligible w) ho]
    change (((usedSpare.card + abort.card : ℕ) : ℝ) / fiber.card) ≤ _
    rw [← Finset.card_union_of_disjoint hd,he]
    exact hOrd
  · change ((abortEvent fiber turn).card : ℝ) / fiber.card ≤ _
    simp only [abortEvent,turn,ordinaryTurn_failed_iff,ho,true_and]
    exact hAll

end
end BasisExchange.RB
