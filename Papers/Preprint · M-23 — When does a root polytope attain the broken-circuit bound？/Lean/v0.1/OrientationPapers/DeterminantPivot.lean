import OrientationPapers.DeterminantColumns

namespace Papers.OrientedMinors

variable {E : Type} [DecidableEq E]

private theorem contract_row_combine (r s : E → Int) (a b : Int) (cols : List E)
    (f : List E → Int) : contract (fun i => a*r i-b*s i) cols f =
      a*contract r cols f-b*contract s cols f := by
  induction cols generalizing f with
  | nil => simp [contract]
  | cons i cols ih =>
    simp only [contract,ih,Int.sub_mul,Int.mul_sub,Int.mul_assoc]
    omega

/-- The determinant is linear in any row, by moving the linear
combination through the preceding Laplace contractions. -/
theorem determinant_row_combine (p s : List (E → Int)) (r t : E → Int)
    (a b : Int) (cols : List E) :
    determinant (p++(fun i => a*r i-b*t i)::s) cols =
      a*determinant (p++r::s) cols-b*determinant (p++t::s) cols := by
  induction p generalizing cols with
  | nil => exact contract_row_combine r t a b cols (determinant s)
  | cons head p ih =>
    simp only [List.cons_append,determinant]
    rw [show determinant (p++(fun i => a*r i-b*t i)::s)=
      (fun w => a*determinant (p++r::s) w-b*determinant (p++t::s) w) from funext ih,
      contract_sub,contract_scale,contract_scale]

def clearRow (pivot : E → Int) (a : E) (row : E → Int) (i : E) : Int :=
  pivot a*row i-row a*pivot i

/-- Clearing each tail row changes the determinant by the
corresponding power of the pivot entry. No division is used. -/
theorem determinant_clear_rows (pivot : E → Int) (a : E) (p s : List (E → Int)) (cols : List E) :
    determinant (pivot::(p++s.map (clearRow pivot a))) cols =
      (pivot a)^s.length*determinant (pivot::(p++s)) cols := by
  induction s generalizing p with
  | nil => simp
  | cons r s ih =>
    have dup : determinant (pivot::(p++pivot::s.map (clearRow pivot a))) cols=0 :=
      determinant_row_repeat pivot _ (List.mem_append.mpr (.inr List.mem_cons_self)) cols
    have move := determinant_row_combine (pivot::p) (s.map (clearRow pivot a)) r pivot (pivot a) (r a) cols
    change determinant (pivot::(p++clearRow pivot a r::s.map (clearRow pivot a))) cols =
      pivot a*determinant (pivot::(p++r::s.map (clearRow pivot a))) cols-r a*
      determinant (pivot::(p++pivot::s.map (clearRow pivot a))) cols at move
    rw [dup,Int.mul_zero,Int.sub_zero] at move
    simp only [List.map_cons,List.length_cons,Int.pow_succ]
    rw [move]
    have e := ih (p++[r])
    simp only [List.append_assoc,List.singleton_append] at e
    rw [e]
    ac_rfl

private theorem contract_zero_deletions (r : E → Int) (cols : List E) (f : List E → Int)
    (zero : ∀ l i s, cols=l++i::s → f (l++s)=0) : contract r cols f=0 := by
  induction cols generalizing f with
  | nil => rfl
  | cons i cols ih =>
    rw [contract,zero [] i cols rfl,ih (fun w => f (i::w))]
    · simp
    · intro l j s e
      exact zero (i::l) j s (by simp [e])

/-- After clearing a column, its Laplace expansion keeps only
the pivot. The remaining determinant is the Schur numerator. -/
theorem determinant_pivot_reduction (C : E → Nat → Int) (a : E) (p : Nat)
    (rows : List Nat) (S : List E) :
    (C a p)^(rows.length)*determinant ((p::rows).map fun k i => C i k) (a::S) =
      C a p*determinant (rows.map fun k i => C a p*C i k-C i p*C a k) S := by
  let r (i : E) := C i p
  let R := rows.map fun k i => C i k
  let H := R.map (clearRow r a)
  have h := determinant_clear_rows r a [] R (a::S)
  have eq : determinant (r::H) (a::S)=C a p*determinant H S := by
    change r a*determinant H S-contract r S (fun w => determinant H (a::w))=_
    have z : ∀ w : List E, determinant H (a::w)=0 := by
      intro w
      apply determinant_zero_column H a _ [] w
      intro row hr
      obtain ⟨prev,_,rfl⟩ := List.mem_map.mp hr
      simp [clearRow,Int.mul_comm]
    rw [show (fun w => determinant H (a::w))=(fun _ => 0) from funext z,contract_zero,Int.sub_zero]
    rfl
  have hform : H=rows.map (fun k i => C a p*C i k-C i p*C a k) := by
    simp [H,R,r,clearRow,List.map_map,Function.comp_def,Int.mul_comm]
  rw [← hform]
  change (r a)^rows.length*determinant (r::R) (a::S)=r a*determinant H S
  have form : determinant (r::H) (a::S)=(r a)^rows.length*determinant (r::R) (a::S) := by
    simpa [H,R] using h
  exact form.symm.trans eq

end Papers.OrientedMinors
