import QuantumPath.Commutator

namespace QuantumPath

open scoped BigOperators

/-- The integer adjacency matrix used in the supplemental
commutator certificates. -/
def integerAdjacency (N : ℕ) : Matrix (Site N) (Site N) ℤ :=
  fun i j => if separation i j=1 then 1 else 0

def integerCommutator {V : Type} [Fintype V] (A B : Matrix V V ℤ) : Matrix V V ℤ :=
  A*B-B*A

def integerVirial {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (f : V → ℤ) : Matrix V V ℤ :=
  -integerCommutator A (integerCommutator A (Matrix.diagonal f))

private theorem integerCommutator_diagonal {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (f : V → ℤ) (i j : V) :
    integerCommutator A (Matrix.diagonal f) i j=A i j*(f j-f i) := by
  simp [integerCommutator,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

private theorem integerVirial_entry {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (f : V → ℤ) (i j : V) :
    integerVirial A f i j=∑ k,A i k*A k j*(2*f k-f i-f j) := by
  simp only [integerVirial,integerCommutator,Matrix.neg_apply,Matrix.sub_apply,
    Matrix.mul_apply,integerCommutator_diagonal,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem cast_adjacency (N : ℕ) (i j : Site N) :
    (integerAdjacency N i j : ℂ)=2*generator N i j := by
  by_cases h : separation i j=1
  · norm_num [integerAdjacency,generator,h]
  · simp [integerAdjacency,generator,h]

private theorem cast_virial (N : ℕ) (f : Site N → ℤ) (i j : Site N) :
    (integerVirial (integerAdjacency N) f i j : ℂ)=
      4*(-commutator (generator N)
        (commutator (generator N) (Matrix.diagonal fun k => (f k : ℂ)))) i j := by
  rw [integerVirial_entry,double_commutator_diag_entry,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [cast_adjacency,cast_adjacency]
  ring

private theorem cast_adjacency_square (N : ℕ) (i j : Site N) :
    (((integerAdjacency N)^2) i j : ℂ)=4*(generator N^2) i j := by
  rw [pow_two,pow_two,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [cast_adjacency,cast_adjacency]
  ring

def integerEndpoint (N i : ℕ) : Matrix (Site N) (Site N) ℤ :=
  Matrix.diagonal fun j => if j.val=i then 1 else 0

private theorem cast_integerEndpoint (N i : ℕ) (u v : Site N) :
    (integerEndpoint N i u v : ℂ)=
      (Matrix.diagonal fun j : Site N => if j.val=i then (1 : ℂ) else 0) u v := by
  by_cases huv : u=v
  · subst v
    by_cases h : u.val=i <;> simp [integerEndpoint,h]
  · simp [integerEndpoint,Matrix.diagonal_apply_ne _ huv]

/-- First exact certificate, scaled by four. -/
theorem integer_first_virial {N : ℕ} (h : 1≤N) :
    integerVirial (integerAdjacency N) (fun j => (j.val : ℤ)) =
      (2 : ℤ) • (integerEndpoint N 0-integerEndpoint N N) := by
  ext i j
  apply (Int.cast_injective (R := ℂ))
  rw [cast_virial]
  push_cast
  rw [first_finite_virial h]
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Int.cast_mul,Int.cast_sub,
    Int.cast_ofNat,cast_integerEndpoint]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Second exact certificate, with the same scaling and an integer
adjacency square. These formulas hold at every positive path size. -/
theorem integer_second_virial {N : ℕ} (h : 1≤N) :
    integerVirial (integerAdjacency N) (fun j => ((j.val : ℤ)+1)^2) =
      (8 : ℤ) • (1 : Matrix (Site N) (Site N) ℤ) -
        (2 : ℤ) • (integerAdjacency N)^2 -
        (4*((N : ℤ)+2)) • integerEndpoint N N := by
  ext i j
  apply (Int.cast_injective (R := ℂ))
  rw [cast_virial]
  push_cast
  change 4*(-commutator (generator N) (commutator (generator N) (squareCoordinate N))) i j=_
  rw [second_finite_virial h]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,
    Int.cast_add,Int.cast_natCast,Int.cast_ofNat,cast_adjacency_square,cast_integerEndpoint]
  have identity : (((1 : Matrix (Site N) (Site N) ℤ) i j) : ℂ)=
      (1 : Matrix (Site N) (Site N) ℂ) i j := by
    by_cases h : i=j
    · subst j
      simp
    · simp [Matrix.one_apply_ne h]
  rw [identity]
  unfold endpointProjection
  ring

end QuantumPath
