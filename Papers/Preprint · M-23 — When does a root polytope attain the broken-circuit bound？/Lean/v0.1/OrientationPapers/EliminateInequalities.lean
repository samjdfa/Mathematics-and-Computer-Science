import OrientationPapers.RationalLift
import OrientationPapers.GenericFanPoints

namespace Papers.RationalLift

open Papers.GenericFanPoints (linearForm)

structure Inequality (n : Nat) where
  coeff : Fin n → Int
  rhs : Int

def RationalFeasible (n : Nat) (rows : List (Inequality n)) : Prop :=
  ∃ d : Int, 0 < d ∧ ∃ x : Fin n → Int,
    ∀ r ∈ rows, r.rhs*d ≤ linearForm n r.coeff x

def tailRow {n : Nat} (r : Inequality (n+1)) : Inequality n :=
  ⟨fun j => r.coeff j.succ, r.rhs⟩

def combineRows {n : Nat} (l u : Inequality (n+1)) : Inequality n :=
  ⟨fun j => (-u.coeff 0)*l.coeff j.succ + (l.coeff 0)*u.coeff j.succ,
    (-u.coeff 0)*l.rhs + (l.coeff 0)*u.rhs⟩

def projectRows {n : Nat} (rows : List (Inequality (n+1))) : List (Inequality n) :=
  ((rows.filter fun r => decide (r.coeff 0 = 0)).map tailRow) ++
  (rows.filter fun r => decide (0 < r.coeff 0)).flatMap (fun l =>
    (rows.filter fun r => decide (r.coeff 0 < 0)).map (combineRows l))

private theorem scaleForm (n : Nat) (a : Fin n → Int) (x : Fin n → Int) (c : Int) :
    linearForm n a (fun j => c*x j) = c*linearForm n a x := by
  induction n with
  | zero => simp [linearForm]
  | succ n ih =>
    simp only [linearForm, ih, Int.mul_add]
    rw [Int.mul_left_comm (a 0) c]

theorem combineForm (n : Nat) (a b x : Fin n → Int) (u v : Int) :
    linearForm n (fun i => u*a i+v*b i) x =
      u*linearForm n a x+v*linearForm n b x := by
  induction n with
  | zero => simp [linearForm]
  | succ n ih =>
    simp only [linearForm, ih, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

/-- Lift a rational solution of the projected inequalities. The old
common denominator is multiplied by the denominator of the recovered
coordinate, so the witnesses stay integral throughout. -/
theorem lift_system {n : Nat} (rows : List (Inequality (n+1))) :
    RationalFeasible n (projectRows rows) → RationalFeasible (n+1) rows := by
  rintro ⟨d, dp, y, solved⟩
  let after (r : Inequality (n+1)) := linearForm n (fun j => r.coeff j.succ) y
  let convert (r : Inequality (n+1)) : Row := ⟨r.coeff 0, r.rhs*d-after r⟩
  have compatible : EliminationConditions (rows.map convert) := by
    constructor
    · intro s hs za
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      have h := solved (tailRow r) (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa [convert] using za⟩, rfl⟩)))
      dsimp [convert, after, tailRow] at *
      omega
    · intro l hl u hu lp up
      obtain ⟨a, aa, rfl⟩ := List.mem_map.mp hl
      obtain ⟨b, bb, rfl⟩ := List.mem_map.mp hu
      have pr : combineRows a b ∈ projectRows rows :=
        List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨a, List.mem_filter.mpr ⟨aa, by simpa [convert] using lp⟩,
            List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨bb, by simpa [convert] using up⟩, rfl⟩⟩))
      have h := solved _ pr
      simp only [combineRows, combineForm, Int.add_mul, Int.mul_assoc] at h
      dsimp [convert, after]
      simp only [Int.sub_mul, Int.neg_sub, Int.mul_sub, Int.neg_mul, Int.mul_neg,
        Int.mul_left_comm, Int.mul_comm, Int.mul_assoc] at h ⊢
      omega
  obtain ⟨x, done⟩ := lift_eliminated_coordinate (rows.map convert) compatible
  refine ⟨d*x.den, Int.mul_pos dp x.positive, Fin.cases x.num (fun j => x.den*y j), ?_⟩
  intro r hr
  have inList : convert r ∈ rows.map convert := List.mem_map.mpr ⟨r, hr, rfl⟩
  have h := done (convert r) inList
  change (r.rhs*d-after r)*x.den ≤ r.coeff 0*x.num at h
  change r.rhs*(d*x.den) ≤ r.coeff 0*x.num + linearForm n (fun j => r.coeff j.succ)
    (fun j => x.den*y j)
  rw [scaleForm]
  rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm (after r) x.den] at h
  exact (by dsimp [after] at h; omega)

/-- The fragment of an ordered rational vector space used when
projecting a real solution. It consists of its additive operations,
integer scalar multiplication, and order. -/
structure OrderedCoordinates (A : Type) where
  integer : Int → A
  add : A → A → A
  scale : Int → A → A
  le : A → A → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  integer_add : ∀ a b, integer (a+b) = add (integer a) (integer b)
  integer_scale : ∀ a b, integer (a*b) = scale a (integer b)
  integer_le : ∀ a b, le (integer a) (integer b) ↔ a ≤ b
  scale_zero : ∀ a, scale 0 a = integer 0
  zero_add : ∀ a, add (integer 0) a = a
  add_mono : ∀ {a b c d}, le a c → le b d → le (add a b) (add c d)
  scale_mono : ∀ a, 0 ≤ a → ∀ {x y}, le x y → le (scale a x) (scale a y)
  scale_add : ∀ a x y, scale a (add x y) = add (scale a x) (scale a y)
  add_scale : ∀ a b x, scale (a+b) x = add (scale a x) (scale b x)
  scale_scale : ∀ a b x, scale a (scale b x) = scale (a*b) x

namespace OrderedCoordinates

variable (A : OrderedCoordinates K)

def evaluate : (n : Nat) → (Fin n → Int) → (Fin n → K) → K
  | 0, _, _ => A.integer 0
  | n+1, a, x => A.add (A.scale (a 0) (x 0)) (evaluate n (fun j => a j.succ) (fun j => x j.succ))

theorem scale_evaluate (n : Nat) (a : Fin n → Int) (x : Fin n → K) (c : Int) :
    A.scale c (A.evaluate n a x) = A.evaluate n (fun j => c*a j) x := by
  induction n with
  | zero => simp [evaluate, ← A.integer_scale]
  | succ n ih => simp only [evaluate, A.scale_add, A.scale_scale, ih]

theorem add_evaluate (n : Nat) (a b : Fin n → Int) (x : Fin n → K) :
    A.add (A.evaluate n a x) (A.evaluate n b x) = A.evaluate n (fun j => a j+b j) x := by
  induction n with
  | zero => simp [evaluate, A.zero_add]
  | succ n ih =>
    simp only [evaluate, A.add_scale, ← ih]
    rw [A.add_assoc, A.add_assoc, ← A.add_assoc (A.evaluate n _ _) (A.scale _ _) ,
      A.add_comm (A.evaluate n _ _) (A.scale _ _), A.add_assoc]

def Feasible (n : Nat) (rows : List (Inequality n)) : Prop :=
  ∃ x : Fin n → K, ∀ r ∈ rows, A.le (A.integer r.rhs) (A.evaluate n r.coeff x)

theorem feasible_projects {n : Nat} (rows : List (Inequality (n+1))) :
    A.Feasible (n+1) rows → A.Feasible n (projectRows rows) := by
  rintro ⟨x, solves⟩
  refine ⟨fun j => x j.succ, fun row presents => ?_⟩
  rcases List.mem_append.mp presents with fromZero | fromPair
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp fromZero
    have hi := List.mem_filter.mp hr
    have zero : r.coeff 0 = 0 := by simpa using hi.2
    simpa [tailRow, evaluate, zero, A.scale_zero, A.zero_add] using solves r hi.1
  · obtain ⟨l, hl, mem⟩ := List.mem_flatMap.mp fromPair
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
    have il := List.mem_filter.mp hl
    have iu := List.mem_filter.mp hu
    have lp : 0 ≤ l.coeff 0 := (show 0 < l.coeff 0 by simpa using il.2).le
    have un : 0 ≤ -u.coeff 0 := by
      have neg : u.coeff 0 < 0 := by simpa using iu.2
      omega
    have sum := A.add_mono (A.scale_mono (-u.coeff 0) un (solves l il.1))
      (A.scale_mono (l.coeff 0) lp (solves u iu.1))
    rw [← A.integer_scale, ← A.integer_scale, ← A.integer_add,
      A.scale_evaluate, A.scale_evaluate, A.add_evaluate] at sum
    have zero : -u.coeff 0*l.coeff 0 + l.coeff 0*u.coeff 0 = 0 := by
      rw [Int.neg_mul, Int.mul_comm (u.coeff 0)]
      omega
    simpa only [combineRows, evaluate, zero, A.scale_zero, A.zero_add] using sum

/-- Rationalization of feasible integer affine inequalities. The
ordered coordinates may be real, and the output is an explicit common
positive denominator with integer numerators. -/
theorem rationalize (n : Nat) (rows : List (Inequality n)) :
    A.Feasible n rows → RationalFeasible n rows := by
  induction n generalizing rows with
  | zero =>
    rintro ⟨x, hx⟩
    refine ⟨1, by omega, Fin.elim0, fun r hr => ?_⟩
    have le : r.rhs ≤ 0 := (A.integer_le _ _).mp (hx r hr)
    simpa [linearForm] using le
  | succ n ih =>
    intro feasible
    exact lift_system rows (ih (projectRows rows) (A.feasible_projects rows feasible))

end OrderedCoordinates
end Papers.RationalLift
