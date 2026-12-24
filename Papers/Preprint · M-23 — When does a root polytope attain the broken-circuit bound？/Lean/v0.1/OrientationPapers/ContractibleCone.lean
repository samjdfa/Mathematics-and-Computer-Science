import OrientationPapers.RelativeLink

namespace Papers.StressChase

/-- A chain complex in explicit integer coefficient coordinates.
The maps may already have restricted or relative basis sets. -/
structure CoordinateChain where
  basis : Nat → Type
  boundary : (n : Nat) → (basis (n+1) → Int) → basis n → Int
  zero : ∀ n, boundary n (fun _ => 0) = fun _ => 0
  sub : ∀ n x y, boundary n (fun i => x i-y i) =
    fun i => boundary n x i-boundary n y i
  sq : ∀ n x, boundary n (boundary (n+1) x) = fun _ => 0

namespace CoordinateChain

variable (A : CoordinateChain)

theorem neg (n : Nat) (x : A.basis (n+1) → Int) :
    A.boundary n (fun i => -x i) = fun i => -A.boundary n x i := by
  have h := A.sub n (fun _ => 0) x
  simpa [A.zero] using h

theorem add (n : Nat) (x y : A.basis (n+1) → Int) :
    A.boundary n (fun i => x i+y i) = fun i => A.boundary n x i+A.boundary n y i := by
  have h := A.sub n x (fun i => -y i)
  simpa [A.neg, Int.sub_neg] using h

def asChain : Chain where
  group n := A.basis n → Int
  zero _ _ := 0
  sub _ x y i := x i-y i
  sub_zero := by intro n x; funext i; simp
  sub_self := by intro n x; funext i; simp
  eq_of_sub_zero := by
    intro n x y h
    funext i
    exact Int.sub_eq_zero.mp (congrFun h i)
  d := A.boundary
  d_zero := A.zero
  d_sub := A.sub
  d_sq := A.sq

/-- For a fixed positive Koszul multidegree, separate faces containing
the first active exterior coordinate from those omitting it. The two
summands are an augmented cone, with precisely this differential. -/
def ConeBasis (A : CoordinateChain) : Nat → Type
  | 0 => A.basis 0
  | n+1 => Sum (A.basis (n+1)) (A.basis n)

def coneBoundary (A : CoordinateChain) :
    (n : Nat) → (A.ConeBasis (n+1) → Int) → (A.ConeBasis n → Int)
  | 0, x, i => A.boundary 0 (fun j => x (.inl j)) i + x (.inr i)
  | n+1, x, .inl i => A.boundary (n+1) (fun j => x (.inl j)) i + x (.inr i)
  | n+1, x, .inr i => -A.boundary n (fun j => x (.inr j)) i

def cone (A : CoordinateChain) : CoordinateChain where
  basis := A.ConeBasis
  boundary := A.coneBoundary
  zero := by
    intro n
    funext i
    cases n with
    | zero => simp [coneBoundary, A.zero]
    | succ n => cases i <;> simp [coneBoundary, A.zero]
  sub := by
    intro n x y
    funext i
    cases n with
    | zero =>
      simp only [coneBoundary, A.sub]
      omega
    | succ n =>
      cases i <;> simp only [coneBoundary, A.sub] <;> omega
  sq := by
    intro n x
    funext i
    cases n with
    | zero =>
      simp only [coneBoundary, A.add, A.sq]
      omega
    | succ n =>
      cases i with
      | inl a =>
        simp only [coneBoundary, A.add, A.sq]
        omega
      | inr a =>
        simp only [coneBoundary, A.neg, A.sq, Int.neg_zero]

/-- The augmentation is contractible: insert the first coordinate
only in the summands where it is absent. -/
theorem cone_exact (A : CoordinateChain) (n : Nat) : ExactAt A.cone.asChain n := by
  cases n with
  | zero =>
    intro x
    let y : A.ConeBasis 1 → Int := fun c => match c with
      | .inl _ => 0
      | .inr i => x i
    refine ⟨y, funext fun i => ?_⟩
    change A.coneBoundary 0 y i = x i
    simp [coneBoundary, y, A.zero]
  | succ n =>
    intro x cycle
    let y : A.ConeBasis (n+2) → Int := fun c => match c with
      | .inl _ => 0
      | .inr j => x (.inl j)
    refine ⟨y, funext fun i => ?_⟩
    cases i with
    | inl j =>
      change A.coneBoundary (n+1) y (.inl j) = x (.inl j)
      simp [coneBoundary, y, A.zero]
    | inr j =>
      let u : A.ConeBasis n :=
        match n with
        | 0 => j
        | _+1 => .inl j
      have eq := congrFun cycle u
      have condition : A.boundary n (fun j => x (.inl j)) j + x (.inr j) = 0 := by
        cases n <;> exact eq
      change A.coneBoundary (n+1) y (.inr j) = x (.inr j)
      simp only [coneBoundary, y]
      omega

end CoordinateChain
end Papers.StressChase
