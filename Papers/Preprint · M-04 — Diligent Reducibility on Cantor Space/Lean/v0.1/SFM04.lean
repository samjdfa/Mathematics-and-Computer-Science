namespace SFM04

/-- Consecutive cells of a cycle are related by step = Q ∘ P. The relation
expresses the index orbit without choosing a numbering or a starting cell. -/
inductive Forward {Cell : Type} (step : Cell → Cell) : Cell → Cell → Prop
  | refl (a) : Forward step a a
  | next {a b} : Forward step a b → Forward step a (step b)

private theorem propagate {Cell : Type} {step : Cell → Cell} (disagree : Cell → Prop)
    (advance : ∀ a, disagree a → disagree (step a)) {a b : Cell}
    (path : Forward step a b) (initial : disagree a) : disagree b := by
  induction path with
  | refl => exact initial
  | next _ ih => exact advance _ ih

private theorem xor_eq_of_same_disagreement (x x' y y' : Bool)
    (same : x ≠ x' ↔ y ≠ y') : (x ^^ y) = (x' ^^ y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all

/-- Determinacy of the xor on each finite cycle in Lemma cycle.
Option equations record successful evaluations of the two partial decoders. -/
theorem cycle_xor_determined {Cell : Type} (step : Cell → Cell)
    (returns : ∀ a, Forward step (step a) a)
    (theta eta : Cell → Bool → Option Bool)
    (x x' y y' : Cell → Bool)
    (thetaX : ∀ a, theta a (y a) = some (x a))
    (thetaX' : ∀ a, theta a (y' a) = some (x' a))
    (etaY : ∀ a, eta a (x (step a)) = some (y a))
    (etaY' : ∀ a, eta a (x' (step a)) = some (y' a)) :
    ∀ a, (x a ^^ y a) = (x' a ^^ y' a) := by
  have forward : ∀ a, x a ≠ x' a → y a ≠ y' a := by
    intro a different equal
    apply different
    apply Option.some.inj
    rw [← thetaX, ← thetaX', equal]
  have next : ∀ a, y a ≠ y' a → x (step a) ≠ x' (step a) := by
    intro a different equal
    apply different
    apply Option.some.inj
    rw [← etaY, ← etaY', equal]
  intro a
  refine xor_eq_of_same_disagreement _ _ _ _ ⟨forward a, ?_⟩
  intro different
  exact propagate (fun c => x c ≠ x' c) (fun c h => next c (forward c h))
    (returns a) (next a different)

private theorem common_stage {Cell : Type} (cells : List Cell) (ready : Cell → Nat → Prop)
    (eventually : ∀ c, ∃ n, ready c n)
    (keeps : ∀ c {n m}, n ≤ m → ready c n → ready c m) :
    ∃ n, ∀ c ∈ cells, ready c n := by
  induction cells with
  | nil => exact ⟨0, by simp⟩
  | cons c rest ih =>
    obtain ⟨n, hn⟩ := eventually c
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with equal | inRest
    · subst d
      exact keeps c (Nat.le_max_left n m) hn
    · exact keeps d (Nat.le_max_right n m) (hm d inRest)

/-- A finite cycle has a common stage at which its actual bit assignment
passes both tests, when successful observations persist. -/
theorem cycle_common_stage {Cell : Type} (cells : List Cell) (step : Cell → Cell)
    (thetaAt etaAt : Nat → Cell → Bool → Option Bool) (x y : Cell → Bool)
    (thetaEventual : ∀ a, ∃ n, thetaAt n a (y a) = some (x a))
    (etaEventual : ∀ a, ∃ n, etaAt n a (x (step a)) = some (y a))
    (thetaKeeps : ∀ a {n m}, n ≤ m → thetaAt n a (y a) = some (x a) →
      thetaAt m a (y a) = some (x a))
    (etaKeeps : ∀ a {n m}, n ≤ m → etaAt n a (x (step a)) = some (y a) →
      etaAt m a (x (step a)) = some (y a)) :
    ∃ n, ∀ a ∈ cells, thetaAt n a (y a) = some (x a) ∧
      etaAt n a (x (step a)) = some (y a) := by
  apply common_stage cells
  · intro a
    obtain ⟨n, hn⟩ := thetaEventual a
    obtain ⟨m, hm⟩ := etaEventual a
    exact ⟨max n m, thetaKeeps a (Nat.le_max_left n m) hn,
      etaKeeps a (Nat.le_max_right n m) hm⟩
  · intro a n m order h
    exact ⟨thetaKeeps a order h.1, etaKeeps a order h.2⟩

end SFM04
