import Mathlib.Logic.Embedding.Basic

namespace Papers.StressChase

/-- The operations needed for the degreewise diagram chase. In the
stress complex these are vector subtraction, zero, and deletion. -/
structure Chain where
  group : Nat → Type
  zero : (n : Nat) → group n
  sub : (n : Nat) → group n → group n → group n
  sub_zero : ∀ n x, sub n x (zero n) = x
  sub_self : ∀ n x, sub n x x = zero n
  eq_of_sub_zero : ∀ n x y, sub n x y = zero n → x = y
  d : (n : Nat) → group (n + 1) → group n
  d_zero : ∀ n, d n (zero (n + 1)) = zero n
  d_sub : ∀ n x y, d n (sub (n + 1) x y) = sub n (d n x) (d n y)
  d_sq : ∀ n x, d n (d (n + 1) x) = zero n

structure Map (A B : Chain) where
  toFun : (n : Nat) → A.group n → B.group n
  zero : ∀ n, toFun n (A.zero n) = B.zero n
  sub : ∀ n x y, toFun n (A.sub n x y) = B.sub n (toFun n x) (toFun n y)
  comm : ∀ n x, B.d n (toFun (n + 1) x) = toFun n (A.d n x)

structure ShortExact (A B C : Chain) where
  inject : Map A B
  project : Map B C
  inj : ∀ n, Function.Injective (inject.toFun n)
  onto : ∀ n, Function.Surjective (project.toFun n)
  kernel : ∀ n b, project.toFun n b = C.zero n ↔ ∃ a, inject.toFun n a = b

def ExactAt (A : Chain) : Nat → Prop
  | 0 => ∀ x : A.group 0, ∃ y, A.d 0 y = x
  | n + 1 => ∀ x : A.group (n + 1), A.d n x = A.zero n → ∃ y, A.d (n + 1) y = x

/-- This is the common part of both the augmented degree-zero chase
and the positive-degree chase. Correct a preimage by a boundary in B,
then lift it through the degreewise kernel. -/
theorem correct_preimage {A B C : Chain} (seq : ShortExact A B C) {j : Nat}
    (a : A.group j) (b : B.group (j + 1)) (boundary : B.d j b = seq.inject.toFun j a)
    (exactC : ExactAt C (j + 1)) :
    ∃ z, A.d j z = a := by
  have cycle : C.d j (seq.project.toFun (j + 1) b) = C.zero j := by
    rw [seq.project.comm, boundary]
    exact (seq.kernel j _).2 ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := exactC (seq.project.toFun (j + 1) b) cycle
  obtain ⟨b', hb'⟩ := seq.onto (j + 2) c
  let fixed := B.sub (j + 1) b (B.d (j + 1) b')
  have projects : seq.project.toFun (j + 1) fixed = C.zero (j + 1) := by
    dsimp only [fixed]
    rw [seq.project.sub, ← seq.project.comm (j + 1), hb', hc, C.sub_self]
  obtain ⟨z, hz⟩ := (seq.kernel (j + 1) fixed).1 projects
  refine ⟨z, seq.inj j ?_⟩
  rw [← seq.inject.comm, hz]
  dsimp only [fixed]
  rw [B.d_sub, B.d_sq, B.sub_zero, boundary]

/-- If the middle complex is exact in degree j and the quotient
complex in degree j+1, the subcomplex is exact in degree j. -/
theorem exact_left {A B C : Chain} (seq : ShortExact A B C) (j : Nat)
    (middle : ExactAt B j) (right : ExactAt C (j + 1)) : ExactAt A j := by
  cases j with
  | zero =>
    intro a
    obtain ⟨b, hb⟩ := middle (seq.inject.toFun 0 a)
    exact correct_preimage seq a b hb right
  | succ j =>
    intro a cycle
    have closed : B.d j (seq.inject.toFun (j + 1) a) = B.zero j := by
      rw [seq.inject.comm j, cycle, seq.inject.zero]
    obtain ⟨b, hb⟩ := middle _ closed
    exact correct_preimage seq a b hb right

/-- Break the fixed-face resolution into short exact sequences.
Each step loses at most one degree of exactness. -/
inductive Resolution (d : Nat) : Nat → Chain → Prop
  | last {C} : (∀ j < d, ExactAt C j) → Resolution d 0 C
  | more {n A B C} : ShortExact A B C → (∀ j < d, ExactAt B j) →
      Resolution d n C → Resolution d (n + 1) A

theorem resolution_vanishing {d n : Nat} {C : Chain} (r : Resolution d n C) :
    ∀ j, j + n < d → ExactAt C j := by
  induction r with
  | last h => exact fun j hj => h j (by omega)
  | more seq middle _ ih =>
    intro j hj
    exact exact_left seq j (middle j (by omega)) (ih (j + 1) (by omega))

def Kernel (A : Chain) (j : Nat) :=
  {x : A.group (j + 1) // A.d j x = A.zero j}

/-- The chain injection restricts to an injection of the stress
kernels, with the deleted boundary terms handled by the relative map. -/
def kernelEmbedding {A B : Chain} (f : Map A B) (j : Nat)
    (injective : Function.Injective (f.toFun (j + 1))) : Kernel A j ↪ Kernel B j where
  toFun x := ⟨f.toFun _ x.val, by rw [f.comm, x.property, f.zero]⟩
  inj' := by
    intro x y eq
    exact Subtype.ext (injective (congrArg Subtype.val eq))

end Papers.StressChase
