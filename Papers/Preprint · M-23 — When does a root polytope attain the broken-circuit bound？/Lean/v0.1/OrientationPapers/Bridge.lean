import Std

/-! SAF Section 7.1 and root polytopes Section 1.1.
Each row of the signed expansion is indexed by a dijoin J.
Write r=rank(J), c=d-r and h=|J|-r. This is a proof of the change of
variable on the common expansion, not a derivation of either expansion. -/
namespace Papers.Bridge

structure Row where
  rank : Nat
  corank : Nat
  nullity : Nat

def avoidance (a : Row) (z : Int) :=
  (-1 : Int) ^ ((a.rank + a.corank) + (a.rank + a.nullity)) * z ^ a.corank

def signed (a : Row) (x : Int) :=
  (-1 : Int) ^ a.nullity * (x-1) ^ a.corank

private theorem flip2 (n : Nat) :
    (-1 : Int) ^ (n + 2) = (-1 : Int) ^ n := by
  rw [Int.pow_succ, Int.pow_succ, Int.mul_neg_one, Int.mul_neg_one, Int.neg_neg]

private theorem cancel (r c h : Nat) :
    (-1 : Int) ^ ((r+c)+(r+h)) = (-1 : Int) ^ (c+h) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (r+1+c)+(r+1+h) = (r+c)+(r+h)+2 by omega, flip2, ih]

private theorem flip (x : Int) (c h : Nat) :
    (-1 : Int) ^ (c+h) * (1-x)^c = (-1 : Int)^h * (x-1)^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show c+1+h = c+h+1 by omega, Int.pow_succ, Int.mul_neg_one,
        Int.pow_succ (1-x), Int.pow_succ (x-1), ← Int.mul_assoc,
        Int.neg_mul, ih, Int.neg_mul, Int.mul_sub, Int.mul_one,
        Int.neg_sub, ← Int.mul_assoc, Int.mul_sub, Int.mul_one]

theorem term_identity (j : Row) (x : Int) : avoidance j (1-x) = signed j x := by
  unfold avoidance signed
  rw [cancel, flip]

def F (rows : List Row) (z : Int) := (rows.map (avoidance · z)).sum
def S (rows : List Row) (x : Int) := (rows.map (signed · x)).sum

theorem one_spin (rows : List Row) (x : Int) : F rows (1-x) = S rows x := by
  simp only [F, S, term_identity]

/-- Alternating square. Two perfect matchings, four spanning trees
and the entire square, in the order of the signed expansion. -/
def square : List Row :=
  [⟨2,1,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨3,0,0⟩,⟨3,0,1⟩]

theorem square_polynomial (x : Int) : F square (1-x) = 1+2*x := by
  rw [one_spin]
  simp [S,square,signed, Int.pow_succ]
  omega
end Papers.Bridge
