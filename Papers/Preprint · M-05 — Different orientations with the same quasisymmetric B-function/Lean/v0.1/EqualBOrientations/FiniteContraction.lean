import EqualBOrientations.BaseDigits

namespace EqualBOrientations

open Finset
open scoped BigOperators

/-- A sum in increasing color index, usable without a function-space
enumeration or a finite-set computation. -/
def colorFold {A : Type*} [AddMonoid A] : (n : ℕ) → (Fin n → A) → A
  | 0, _ => 0
  | n+1, f => colorFold n (fun i => f i.castSucc) + f (Fin.last n)

theorem colorFold_eq_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Fin n → A) :
    colorFold n f = ∑ i, f i := by
  induction n with
  | zero => simp [colorFold]
  | succ n ih => rw [colorFold,ih,Fin.sum_univ_castSucc]

section
variable {A : Type*} [CommSemiring A] {q : ℕ}

def pairWeightFold (M : Fin q → Fin q → A) (a b x : Fin q) (next : Option (Fin q)) : A :=
  colorFold q fun c => M a c * M b c * M x c *
    (match next with | none => 1 | some y => M y c)

/-- One matrix entry for a pair of matching colors. Its four sink
color sums are evaluated independently. -/
def matchingWeightFold (M : Fin q → Fin q → A) (a : Fin 4 → Fin q)
    (i : Fin 3) (x y : Fin q) : A :=
  let f (b : Fin 2) :=
    let p := pairAt i b
    pairWeightFold M (a (firstRoot p)) (a (secondRoot p)) x none *
      pairWeightFold M (a (firstRoot p)) (a (secondRoot p)) x (some y)
  f 0 * f 1

theorem matchingWeightFold_eq (M : Fin q → Fin q → A) (a : Fin 4 → Fin q)
    (i : Fin 3) (x y : Fin q) :
    matchingWeightFold M a i x y = localMatchingWeight M 1 a i x y := by
  unfold matchingWeightFold localMatchingWeight pairWeightFold
  simp only [colorFold_eq_sum,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,
    Pi.one_apply,mul_one,one_mul]

/-- The three-matrix trace with one inner color sum cached for every
ordered pair of endpoints. -/
def rootTraceFold (M : Fin q → Fin q → A) (a : Fin 4 → Fin q) : A :=
  colorFold q fun x =>
    colorFold q fun y =>
      matchingWeightFold M a 0 x y *
        colorFold q (fun z => matchingWeightFold M a 1 y z * matchingWeightFold M a 2 z x)

theorem rootTraceFold_eq_table (M : Fin q → Fin q → A) (a : Fin 4 → Fin q) :
    rootTraceFold M a = rootEliminationTable M 1 1 1 a := by
  rw [root_table_matching_cycle]
  simp only [rootTraceFold,colorFold_eq_sum,matchingWeightFold_eq,Pi.one_apply,prod_const_one,
    one_mul,mul_sum]
  simpa [mul_assoc] using
    (matching_cycle_trace fun i x y => localMatchingWeight M 1 a i x y).symm

private def quadrupleColors (q : ℕ) : (Fin 4 → Fin q) ≃ Fin q × Fin q × Fin q × Fin q where
  toFun a := (a 0,a 1,a 2,a 3)
  invFun a := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def terminalTableFold (M : Fin q → Fin q → A) (s t : Fin q) : A :=
  colorFold q fun x => colorFold q fun y => colorFold q fun z => colorFold q fun w =>
    let a : Fin 4 → Fin q := ![x,y,z,w]
    rootTraceFold M a * terminalWeight M s t a

theorem terminalTableFold_eq (M : Fin q → Fin q → A) (s t : Fin q) :
    terminalTableFold M s t = conditionedSum M 1 1 1 s t := by
  rw [conditioned_root_table]
  simp only [terminalTableFold,colorFold_eq_sum,rootTraceFold_eq_table,Pi.one_apply,mul_one]
  simp_rw [← Fintype.sum_prod_type]
  symm
  apply Fintype.sum_equiv (quadrupleColors q)
  intro f
  change _ = rootEliminationTable M 1 1 1 ((quadrupleColors q).symm ((quadrupleColors q) f)) *
    terminalWeight M s t ((quadrupleColors q).symm ((quadrupleColors q) f))
  rw [Equiv.symm_apply_apply]

def oneArcFold (M : Fin q → Fin q → A) (d : Bool) : A :=
  colorFold q fun s => colorFold q fun t =>
    terminalTableFold M s t * (if d then M s t else M t s)

theorem oneArcFold_eq (M : Fin q → Fin q → A) (d : Bool) :
    oneArcFold M d = colorPartition (gadgetArc d) M (fun _ _ => 1) := by
  have h : classWeight (1 : Fin q → A) 1 1 = fun _ _ => 1 := by
    funext v c
    rcases v with ((r | a) | p) | b <;> rfl
  rw [← h,gadget_partition_eq]
  simp only [oneArcFold,colorFold_eq_sum,terminalTableFold_eq,withTerminalArc,Fintype.sum_prod_type]

def joinedFold (M : Fin q → Fin q → A) (rev : Bool) : A :=
  colorFold q fun s => colorFold q fun t => colorFold q fun a => colorFold q fun b =>
    terminalTableFold M s t * terminalTableFold (fun x y => M y x) a b *
      M a s * M b t * (if rev then M a t else M b s)

theorem joinedFold_eq (M : Fin q → Fin q → A) (rev : Bool) :
    joinedFold M rev = matrixJoinedContribution M 1 1 rev := by
  simp only [joinedFold,colorFold_eq_sum,terminalTableFold_eq,matrixJoinedContribution,
    Fintype.sum_prod_type]

end

theorem q6_counts_via_color_fold :
    forbiddenColorCount joinedArc = joinedFold q6ForbiddenWeight false ∧
    forbiddenColorCount (fun x y => joinedArc y x) = joinedFold q6ForbiddenWeight true := by
  simp only [joinedFold_eq]
  exact q6_join_counts

theorem q4_degree_six_via_color_fold (d : Bool) :
    (colorPartition (gadgetArc d) q4IntervalWeight (fun _ _ => 1)).coeff 6 =
      (oneArcFold (fun c t => (2^43 : ℕ) ^ q4Interval c t) d / (2^43 : ℕ)^6) % 2^43 := by
  rw [oneArcFold_eq,q4_gadget_base_digit]

end EqualBOrientations
