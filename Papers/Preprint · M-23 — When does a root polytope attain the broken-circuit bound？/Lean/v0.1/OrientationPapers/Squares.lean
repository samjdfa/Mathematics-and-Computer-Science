import Std
/-! Root polytopes, Appendix A. The input is the exponent formula (10).
Instead of reasoning about sorting, count subtracted exponents at most j.
That is precisely the loss at degree j after dividing by 1-t. -/
namespace Papers.Squares

abbrev Shape := Fin 5

/-- 00, 01, 11, 12, 22. -/
def arms (a : Shape) : Nat × Nat :=
  match a.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (1,1)
  | 3 => (1,2)
  | _ => (2,2)

def entries (a : Shape) :=
  let (x,y) := arms a
  ((List.range y).map (x,·)) ++ ((List.range (2-x)).map (y,·))

def large (a b : Shape) := (entries a).length == 3 && (entries b).length == 3

/-- The extra terms 2,3 normalize the smaller group. A pair (i,s)
records the sum of the two arm counts and the sum of their offsets. -/
inductive Index where
  | moving (i s : Nat)
  | fixed (s : Nat)
  deriving DecidableEq

def indices (a b : Shape) :=
  let terms := (entries a).flatMap fun x => (entries b).map fun y =>
    Index.moving (x.1 + y.1) (x.2 + y.2)
  if terms.length = 4 then terms ++ [.fixed 2,.fixed 3] else terms

def expAt (r q : Nat) : Index → Nat
  | .moving i s => s + max (r+i) (q+4-i)
  | .fixed s => s

def exps (a b : Shape) (r q : Nat) := (indices a b).map (expAt r q)
def legal (a b : Shape) (q : Nat) := q != 0 || (arms a).2 != 2 || (arms b).2 != 2

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def row (a b : Shape) (r q : Nat) : List Nat :=
  if legal a b q then (exps a b r q).foldr ins [] else []

def printed (a b : Shape) := [row a b 1 0, row a b 2 0, row a b 1 1]

/- Every printed row, including the six exclusions encoded by empty lists. -/
set_option maxHeartbeats 6000000 in
theorem appendix_table :
    printed 1 1 = [[3,3,3,4,4,4,4,4,5],[3,3,4,4,4,4,5,5,6],[3,4,4,4,4,5,5,5,5]] ∧
    printed 1 3 = [[3,3,3,4,4,4,4,5,5],[3,4,4,4,5,5,5,6,6],[3,3,4,4,4,4,5,5,5]] ∧
    printed 3 3 = [[],[],[3,4,4,4,4,5,5,5,5]] ∧
    printed 0 0 = [[2,3,4,5,5,6],[2,3,4,5,5,6],[2,3,5,6,6,7]] ∧
    printed 0 1 = [[3,4,4,4,5,5],[3,4,4,4,5,5],[4,5,5,5,6,6]] ∧
    printed 0 2 = [[2,3,3,3,4,4],[2,3,3,3,4,4],[2,3,4,4,5,5]] ∧
    printed 0 3 = [[3,3,4,4,4,5],[3,4,4,4,5,5],[3,4,4,5,5,6]] ∧
    printed 0 4 = [[2,3,3,4,4,5],[2,3,4,5,5,6],[2,3,3,4,4,5]] ∧
    printed 1 2 = [[3,3,3,3,4,4],[3,3,4,4,5,5],[3,3,4,4,4,4]] ∧
    printed 1 4 = [[3,4,4,5,5,6],[4,5,5,6,6,7],[3,4,4,5,5,6]] ∧
    printed 2 2 = [[2,3,3,3,3,3],[2,3,4,4,4,4],[2,3,3,3,3,3]] ∧
    printed 2 3 = [[3,3,4,4,4,4],[4,4,5,5,5,5],[3,3,4,4,4,4]] ∧
    printed 2 4 = [[2,3,4,4,5,5],[2,3,5,5,6,6],[2,3,4,4,5,5]] ∧
    printed 3 4 = [[],[],[4,5,5,5,6,6]] ∧
    printed 4 4 = [[],[],[2,3,5,6,6,7]] := by decide

def loss (xs : List Nat) (j : Nat) := (xs.filter (· ≤ j)).length
def best (big : Bool) (k : Nat) := exps 1 (if big then 3 else 4) k 0

/- At the three base choices one winner per group. -/
set_option maxHeartbeats 12000000 in
theorem finite_comparison : ∀ a b : Shape, ∀ mixed : Bool, ∀ short : Bool,
    let r := if short || mixed then 1 else 2
    let q := if mixed then 1 else 0
    let xs := exps a b r q
    let ys := best (large a b) (r+q)
    legal a b q = true → (short && mixed) = false →
    (∀ i : Fin 8, loss ys i.val ≤ loss xs i.val) ∧
    xs.length = ys.length ∧ xs.all (· ≤ 7) = true ∧
    (mixed = true ∨ ¬ ((a = 1 ∧ (b = 3 ∨ b = 4)) ∨
      (b = 1 ∧ (a = 3 ∨ a = 4))) → ¬ ∀ j : Fin 8, loss ys j.val = loss xs j.val) := by
  decide

theorem shifted_loss (is : List Index) (r q u v j : Nat) :
    loss (is.map (expAt r q)) j ≤ loss (is.map (expAt (r+u) (q+v))) (j+(u+v)) := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have h : expAt (r+u) (q+v) i ≤ expAt r q i + (u+v) := by
      cases i <;> simp only [expAt] <;> omega
    unfold loss at *
    simp only [List.map_cons, List.filter_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem best_move (big : Bool) (n : Nat) :
    best big (2+n) = (best big 2).map (· + n) := by
  unfold best exps
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have good : ∀ b : Bool, (indices 1 (if b then 3 else 4)).all
      (fun z => match z with | .fixed _ => false | .moving x _ => decide (1 ≤ x)) = true := by
    decide
  have h := List.all_eq_true.mp (good big) i hi
  cases i with
  | fixed => contradiction
  | moving x s =>
    simp only [decide_eq_true_eq] at h
    simp only [Function.comp_apply, expAt]
    omega

theorem loss_move (xs : List Nat) (n j : Nat) :
    loss (xs.map (· + n)) (j+n) = loss xs j := by
  simp [loss, List.filter_map, Function.comp_def]

set_option maxHeartbeats 1500000 in
/-- Every mixed path starts at (1,1), every longer directed path at (2,0).
The winning loss is at most every competing loss in the same group,
at every coefficient. -/
theorem long_path (a b : Shape) (r q : Nat) (len : 2 ≤ r+q) (dir : q ≤ r)
    (ok : legal a b q = true) (j : Nat) :
    loss (best (large a b) (r+q)) j ≤ loss (exps a b r q) j := by
  let mixed := decide (q ≠ 0)
  let r₀ := if mixed then 1 else 2
  let q₀ := if mixed then 1 else 0
  have base : r₀+q₀ = 2 := by unfold r₀ q₀; split <;> rfl
  have rr : r₀ ≤ r := by unfold r₀ mixed; split <;> simp_all <;> omega
  have qq : q₀ ≤ q := by unfold q₀ mixed; split <;> simp_all <;> omega
  have ok₀ : legal a b q₀ = true := by
    by_cases h : q = 0
    · simpa [q₀,mixed,h] using ok
    · simp [q₀,mixed,h,legal]
  have small := finite_comparison a b mixed false ok₀ (by rfl)
  change (∀ i : Fin 8, loss (best (large a b) (r₀+q₀)) i.val ≤
    loss (exps a b r₀ q₀) i.val) ∧
      (exps a b r₀ q₀).length = (best (large a b) (r₀+q₀)).length ∧
      (exps a b r₀ q₀).all (· ≤ 7) = true ∧ _ at small
  simp only [base] at small
  let n := (r-r₀)+(q-q₀)
  have size : r+q = 2+n := by unfold n; omega
  rw [size, best_move]
  by_cases hj : n ≤ j
  · obtain ⟨i,hi⟩ : ∃ i, j = i+n := ⟨j-n, by omega⟩
    rw [hi, loss_move]
    have h : loss (best (large a b) 2) i ≤ loss (exps a b r₀ q₀) i := by
      by_cases h : i < 8
      · exact small.1 ⟨i,h⟩
      · have hall := List.all_eq_true.mp small.2.2.1
        unfold loss
        rw [List.filter_eq_self.mpr (show ∀ x ∈ exps a b r₀ q₀, decide (x ≤ i) = true by
              intro x hx; have hx' := hall x hx; simp at hx' ⊢; omega)]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq small.2.1.symm)
    have h' := shifted_loss (indices a b) r₀ q₀ (r-r₀) (q-q₀) i
    rw [Nat.add_sub_of_le rr, Nat.add_sub_of_le qq] at h'
    exact Nat.le_trans h h'
  · unfold loss
    rw [List.filter_eq_nil_iff.mpr (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      simp; omega)]
    exact Nat.zero_le _

end Papers.Squares
