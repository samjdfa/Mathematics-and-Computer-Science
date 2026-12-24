import Std

namespace Papers.CycleReduction

universe u

/-- Coordinate zero is the total weight; later coordinates are the arcs
in decreasing priority. A positive difference is an improvement. -/
def Positive (f : Nat → Int) : Prop :=
  ∃ i, (∀ j < i, f j = 0) ∧ 0 < f i

private theorem nonpositive_add {f g : Nat → Int} (hf : ¬ Positive f) (hg : ¬ Positive g) :
    ¬ Positive (fun k => f k + g k) := by
  rintro ⟨k, below, pos⟩
  have prefixZero (n : Nat) (le : n ≤ k) : ∀ j < n, f j = 0 ∧ g j = 0 := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      by_cases eq : j = n
      · subst j
        have f_le : f n ≤ 0 := by
          by_cases yes : 0 < f n
          · exact False.elim (hf ⟨n, fun j hj => (ih (by omega) j hj).1, yes⟩)
          · omega
        have g_le : g n ≤ 0 := by
          by_cases yes : 0 < g n
          · exact False.elim (hg ⟨n, fun j hj => (ih (by omega) j hj).2, yes⟩)
          · omega
        have sum := below n (by omega)
        change f n + g n = 0 at sum
        exact ⟨by omega, by omega⟩
      · exact ih (by omega) j (by omega)
  have f_le : f k ≤ 0 := by
    by_cases yes : 0 < f k
    · exact False.elim (hf ⟨k, fun j hj => (prefixZero k (by omega) j hj).1, yes⟩)
    · omega
  have g_le : g k ≤ 0 := by
    by_cases yes : 0 < g k
    · exact False.elim (hg ⟨k, fun j hj => (prefixZero k (by omega) j hj).2, yes⟩)
    · omega
  change 0 < f k + g k at pos
  omega

def sumVectors {α : Type u} (xs : List (α → Int)) (e : α) : Int :=
  (xs.map (fun f => f e)).sum

theorem positive_summand (xs : List (Nat → Int)) (positive : Positive (sumVectors xs)) :
    ∃ f ∈ xs, Positive f := by
  induction xs with
  | nil =>
    obtain ⟨i, _, pos⟩ := positive
    simp [sumVectors] at pos
  | cons f fs ih =>
    by_cases good : Positive f
    · exact ⟨f, List.mem_cons_self, good⟩
    · by_cases tail : Positive (sumVectors fs)
      · obtain ⟨g, hg, pos⟩ := ih tail
        exact ⟨g, List.mem_cons_of_mem _ hg, pos⟩
      · exact False.elim (nonpositive_add good tail positive)

/-- Additive net or priority coordinates, defined explicitly over the
integer arc weights. -/
structure AdditiveCoordinates (E V : Type) where
  eval : (E → Int) → V → Int
  zero : eval (fun _ => 0) = fun _ => 0
  add : ∀ a b, eval (fun e => a e + b e) = fun v => eval a v + eval b v

variable {E V : Type}

theorem AdditiveCoordinates.sub (A : AdditiveCoordinates E V) (a b : E → Int) :
    A.eval (fun e => a e - b e) = fun v => A.eval a v - A.eval b v := by
  have eq := A.add (fun e => a e - b e) b
  rw [show (fun e => a e - b e + b e) = a by funext e; omega] at eq
  funext v
  have eqv := congrFun eq v
  simp only at eqv
  omega

theorem AdditiveCoordinates.sum (A : AdditiveCoordinates E V) (cs : List (E → Int)) :
    A.eval (sumVectors cs) = sumVectors (cs.map A.eval) := by
  induction cs with
  | nil => exact A.zero
  | cons a cs ih =>
    change A.eval (fun e => a e + sumVectors cs e) =
      (fun v => A.eval a v + sumVectors (cs.map A.eval) v)
    rw [A.add, ih]

def Nonnegative (f : E → Int) : Prop := ∀ e, 0 ≤ f e
def UnitVector (f : E → Int) : Prop := ∀ e, -1 ≤ f e ∧ f e ≤ 1

def Compatible (value cycle : E → Int) : Prop :=
  ∀ e, 0 < cycle e → 0 < value e

def Least (net : AdditiveCoordinates E V) (grade : AdditiveCoordinates E Nat) (f : E → Int) :
    Prop :=
  ∀ g, Nonnegative g → net.eval g = net.eval f →
    ¬ Positive (grade.eval (fun e => f e - g e))

def Allowed (Circuit : (E → Int) → Prop) (grade : AdditiveCoordinates E Nat) (f : E → Int) :
    Prop :=
  ∀ c, Circuit c → Positive (grade.eval c) → ¬ Compatible f c

theorem least_support_allowed
    (net : AdditiveCoordinates E V) (grade : AdditiveCoordinates E Nat)
    (Circuit : (E → Int) → Prop)
    (unit : ∀ c, Circuit c → UnitVector c)
    (zeroNet : ∀ c, Circuit c → net.eval c = fun _ => 0)
    {f : E → Int} (nonnegative : Nonnegative f) (least : Least net grade f) :
    Allowed Circuit grade f := by
  intro c hc pos contains
  let g := fun e => f e - c e
  have hg : Nonnegative g := by
    intro e
    have bound := unit c hc e
    by_cases h : 0 < c e
    · have yes := contains e h
      dsimp [g]
      omega
    · have yes := nonnegative e
      dsimp [g]
      omega
  have ng : net.eval g = net.eval f := by
    dsimp [g]
    rw [net.sub, zeroNet c hc]
    funext v
    simp
  apply least g hg ng
  have eq : (fun e => f e - g e) = c := by funext e; dsimp [g]; omega
  simpa only [eq] using pos

/-- The other direction of the cycle rule. In the sign-compatible
decomposition of a better representation's difference, a positive
summand has its forbidden side contained in the old support. -/
theorem allowed_support_least
    (net : AdditiveCoordinates E V) (grade : AdditiveCoordinates E Nat)
    (Circuit : (E → Int) → Prop) {f : E → Int}
    (decompose : ∀ g, Nonnegative g → net.eval g = net.eval f →
      ∃ cs : List (E → Int), (fun e => f e - g e) = sumVectors cs ∧
        ∀ c ∈ cs, Circuit c ∧ Compatible (fun e => f e - g e) c)
    (allowed : Allowed Circuit grade f) : Least net grade f := by
  intro g hg ng improves
  obtain ⟨cs, diff, properties⟩ := decompose g hg ng
  rw [diff, grade.sum] at improves
  obtain ⟨v, hv, positive⟩ := positive_summand _ improves
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  obtain ⟨circuit, compatible⟩ := properties c hc
  apply allowed c circuit positive
  intro e h
  have yes := compatible e h
  have nonneg := hg e
  change 0 < f e - g e at yes
  change 0 ≤ g e at nonneg
  omega

end Papers.CycleReduction
