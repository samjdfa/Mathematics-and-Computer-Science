import OrientationPapers.Reciprocity

namespace Papers.ArmSupports

open Papers.Layers (total total_add total_zero total_mul total_right)

structure Parts where
  forward : Bool
  backward : Bool

def patterns : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def parts (x : Nat) (p : Bool × Bool) : Parts :=
  match x with
  | 0 => ⟨true, p.1 && p.2⟩
  | 1 => ⟨p.1, p.2⟩
  | _ + 2 => ⟨p.1 && p.2, true⟩

def armWeight (t : Int) (p : Bool × Bool) : Int :=
  (if p.1 then t else 1 - t) * (if p.2 then t else 1 - t)

def noForward : List Parts → Bool
  | [] => true
  | p :: ps => !p.forward && noForward ps

def allowed (back : Bool) : List Parts → Bool
  | [] => true
  | p :: ps => !(back && p.forward) && allowed (back || p.backward) ps

def indicator (b : Bool) : Int := if b then 1 else 0

def weighted (t : Int) : List Nat → (List Parts → Int) → Int
  | [], test => test []
  | x :: xs, test =>
      total patterns fun p => armWeight t p * weighted t xs (fun ps => test (parts x p :: ps))

private theorem weighted_add (t : Int) (xs : List Nat) (f g : List Parts → Int) :
    weighted t xs (fun ps => f ps + g ps) = weighted t xs f + weighted t xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [weighted, ih, Int.mul_add, total_add]

private theorem weighted_zero (t : Int) (xs : List Nat) :
    weighted t xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weighted, ih, total_zero]

private theorem allowed_back (ps : List Parts) : allowed true ps = noForward ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p.forward <;> simp [allowed, noForward, *]

private theorem noForward_allowed (ps : List Parts) :
    noForward ps = true → allowed false ps = true := by
  induction ps with
  | nil => simp [allowed]
  | cons p ps ih =>
    intro h
    have tail : noForward ps = true := (Bool.and_eq_true_iff.mp h).2
    cases b : p.backward
    · simp [allowed, b, ih tail]
    · simp [allowed, b, allowed_back, tail]

private theorem split_last_forward (q : Parts) (ps : List Parts) :
    indicator (allowed false (q :: ps) && !noForward (q :: ps)) =
      (if q.forward then indicator (noForward ps) else 0) +
        (if q.backward then 0 else indicator (allowed false ps && !noForward ps)) := by
  have allowed_if_no := noForward_allowed ps
  cases f : q.forward <;> cases b : q.backward <;>
    cases n : noForward ps <;> cases a : allowed false ps <;>
    simp_all [indicator, allowed, noForward, allowed_back]

private theorem total_missing_forward (t : Int) (x : Nat) (hx : x ≤ 2) :
    total patterns (fun p => if (parts x p).forward then 0 else armWeight t p) =
      1 - t ^ x := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl <;>
    simp [total, patterns, parts, armWeight, Int.pow_succ, Int.sub_mul, Int.mul_sub] <;> omega

private theorem total_complete_forward (t : Int) (x : Nat) (hx : x ≤ 2) :
    total patterns (fun p => if (parts x p).forward then armWeight t p else 0) =
      t ^ x := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl <;>
    simp [total, patterns, parts, armWeight, Int.pow_succ, Int.sub_mul, Int.mul_sub] <;> omega

private theorem total_missing_backward (t : Int) (x : Nat) (hx : x ≤ 2) :
    total patterns (fun p => if (parts x p).backward then 0 else armWeight t p) =
      1 - t ^ (2 - x) := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl <;>
    simp [total, patterns, parts, armWeight, Int.pow_succ, Int.sub_mul, Int.mul_sub] <;> omega

def missingProduct (t : Int) : List Nat → Int
  | [] => 1
  | x :: xs => (1 - t ^ x) * missingProduct t xs

def lastComplete (t : Int) : List Nat → Int
  | [] => 0
  | x :: xs => t ^ x * missingProduct t xs + (1 - t ^ (2 - x)) * lastComplete t xs

private theorem total_congr_fn {f g : (Bool × Bool) → Int}
    (h : ∀ p, f p = g p) : total patterns f = total patterns g := by
  rw [funext h]

theorem no_forward_mass (t : Int) (xs : List Nat) (valid : ∀ x ∈ xs, x ≤ 2) :
    weighted t xs (fun ps => indicator (noForward ps)) = missingProduct t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hv := valid x (by simp)
    have ht := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    rw [weighted, missingProduct, ← total_missing_forward t x hv, ← total_right]
    apply total_congr_fn
    intro p
    cases h : (parts x p).forward
    · simpa [noForward, h] using congrArg (armWeight t p * ·) ht
    · simp [noForward, indicator, h, weighted_zero]

/-- The last complete forward part partitions the allowed supports. Its
mass is t^x on the selected arm; earlier arms miss a backward part and
later arms miss a forward part. -/
theorem last_complete_mass (t : Int) (xs : List Nat) (valid : ∀ x ∈ xs, x ≤ 2) :
    weighted t xs (fun ps => indicator (allowed false ps && !noForward ps)) =
      lastComplete t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hv := valid x (by simp)
    have tv := fun x hx => valid x (List.mem_cons_of_mem _ hx)
    have tail := ih tv
    rw [weighted, lastComplete]
    calc
      _ = total patterns (fun p =>
          (if (parts x p).forward then armWeight t p else 0) * missingProduct t xs +
          (if (parts x p).backward then 0 else armWeight t p) * lastComplete t xs) := by
        apply total_congr_fn
        intro p
        simp only [split_last_forward, weighted_add, Int.mul_add]
        cases h : (parts x p).forward <;> cases b : (parts x p).backward <;>
          simp [h, b, weighted_zero, no_forward_mass t xs tv, tail]
      _ = _ := by rw [total_add, total_right, total_right, total_complete_forward t x hv,
        total_missing_backward t x hv]

def bracket (t : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + t * bracket t n

theorem one_sub_pow (t : Int) (n : Nat) :
    1 - t ^ n = (1 - t) * bracket t n := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    calc
      1 - t ^ (n + 1) = (1 - t) + t * (1 - t ^ n) := by
        rw [Int.pow_succ, Int.mul_sub, Int.mul_one, Int.mul_comm t (t ^ n)]
        omega
      _ = (1 - t) * bracket t (n + 1) := by
        rw [ih, bracket, Int.mul_add, Int.mul_one]
        rw [Int.mul_left_comm]

def productBrackets (t : Int) : List Nat → Int
  | [] => 1
  | x :: xs => bracket t x * productBrackets t xs

def expandedLast (t : Int) : List Nat → Int
  | [] => 0
  | x :: xs => t ^ x * productBrackets t xs + bracket t (2 - x) * expandedLast t xs

theorem missing_product_factored (t : Int) (xs : List Nat) :
    missingProduct t xs = (1 - t) ^ xs.length * productBrackets t xs := by
  induction xs with
  | nil => simp [missingProduct, productBrackets]
  | cons x xs ih =>
    rw [missingProduct, one_sub_pow, ih, productBrackets, List.length_cons, Int.pow_succ]
    ac_rfl

theorem last_complete_factored (t : Int) (xs : List Nat) :
    (1 - t) * lastComplete t xs = (1 - t) ^ xs.length * expandedLast t xs := by
  induction xs with
  | nil => simp [lastComplete, expandedLast]
  | cons x xs ih =>
    rw [lastComplete, missing_product_factored, one_sub_pow, expandedLast, List.length_cons]
    simp only [Int.mul_add, Int.pow_succ]
    have left : (1 - t) * (t ^ x * ((1 - t) ^ xs.length * productBrackets t xs)) =
        ((1 - t) ^ xs.length * (1 - t)) * (t ^ x * productBrackets t xs) := by ac_rfl
    have right : (1 - t) * ((1 - t) * bracket t (2 - x) * lastComplete t xs) =
        ((1 - t) ^ xs.length * (1 - t)) * (bracket t (2 - x) * expandedLast t xs) := by
      rw [show (1 - t) * ((1 - t) * bracket t (2 - x) * lastComplete t xs) =
        ((1 - t) * lastComplete t xs) * ((1 - t) * bracket t (2 - x)) by ac_rfl, ih]
      ac_rfl
    rw [left, right]

/-- Equation (eq:arms) for the ordered support rule, with the denominator
cleared. This includes the summand for no complete forward part. -/
theorem ordered_arm_expansion (t : Int) (xs : List Nat) (valid : ∀ x ∈ xs, x ≤ 2) :
    (1 - t) * weighted t xs (fun ps => indicator (allowed false ps)) =
      (1 - t) ^ xs.length * ((1 - t) * productBrackets t xs + expandedLast t xs) := by
  have split : (fun ps => indicator (allowed false ps)) =
      fun ps => indicator (noForward ps) + indicator (allowed false ps && !noForward ps) := by
    funext ps
    have h := noForward_allowed ps
    cases n : noForward ps <;> cases a : allowed false ps <;> simp_all [indicator]
  rw [split, weighted_add, no_forward_mass t xs valid, last_complete_mass t xs valid,
    Int.mul_add, missing_product_factored, last_complete_factored, Int.mul_add]
  congr 1
  ac_rfl

end Papers.ArmSupports
