import EqualBOrientations.JoinReversal

namespace EqualBOrientations

section
variable {A : Type*} [CommSemiring A] {q : ℕ}

/-- Array tabulation of a color-indexed function. Lookup is exactly
the original value, so replacing a repeated sum by the table is exact. -/
def tabulate (f : Fin q → A) : Fin q → A :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simpa using i.isLt)

@[simp] theorem tabulate_apply (f : Fin q → A) (i : Fin q) : tabulate f i = f i := by
  simp [tabulate]

private def tableMatrix (f : Fin q → Fin q → A) : Fin q → Fin q → A :=
  let a := Array.ofFn (fun i => Array.ofFn (f i))
  fun i j => (a[i.val]'(by simpa using i.isLt))[j.val]'(by simpa using j.isLt)

@[simp] private theorem tableMatrix_apply (f : Fin q → Fin q → A) (i j : Fin q) :
    tableMatrix f i j = f i j := by
  simp [tableMatrix]

private def tableRootTrace (M : Fin q → Fin q → A) (u : Fin 4 → Fin q) : A :=
  let F := tableMatrix (matchingWeightFold M u 0)
  let G := tableMatrix (matchingWeightFold M u 1)
  let H := tableMatrix (matchingWeightFold M u 2)
  colorFold q fun x => colorFold q fun y =>
    F x y * colorFold q (fun z => G y z * H z x)

private theorem tableRootTrace_eq (M : Fin q → Fin q → A) (u : Fin 4 → Fin q) :
    tableRootTrace M u = rootTraceFold M u := by
  simp [tableRootTrace,rootTraceFold]

private def tableQuadruple (f : Fin q → Fin q → Fin q → Fin q → A) :
    Fin q → Fin q → Fin q → Fin q → A :=
  let T := Array.ofFn fun i => Array.ofFn fun j => Array.ofFn fun k => Array.ofFn (f i j k)
  fun i j k l =>
    (((T[i.val]'(by simpa using i.isLt))[j.val]'(by simpa using j.isLt))[k.val]'
      (by simpa using k.isLt))[l.val]'(by simpa using l.isLt)

@[simp] private theorem tableQuadruple_apply (f : Fin q → Fin q → Fin q → Fin q → A)
    (i j k l : Fin q) : tableQuadruple f i j k l = f i j k l := by
  simp [tableQuadruple]

private def cachedTerminal (M : Fin q → Fin q → A) : Fin q → Fin q → A :=
  let roots := tableQuadruple (fun x y z w => tableRootTrace M ![x,y,z,w])
  tableMatrix fun s t =>
    colorFold q fun x => colorFold q fun y => colorFold q fun z => colorFold q fun w =>
      roots x y z w * terminalWeight M s t ![x,y,z,w]

@[simp] private theorem cachedTerminal_apply (M : Fin q → Fin q → A) (s t : Fin q) :
    cachedTerminal M s t = terminalTableFold M s t := by
  simp [cachedTerminal,terminalTableFold,tableRootTrace_eq]

def cachedOneArc (M : Fin q → Fin q → A) (d : Bool) : A :=
  let F := cachedTerminal M
  colorFold q fun s => colorFold q fun t => F s t * (if d then M s t else M t s)

theorem cachedOneArc_eq (M : Fin q → Fin q → A) (d : Bool) :
    cachedOneArc M d = oneArcFold M d := by simp [cachedOneArc,oneArcFold]

def cachedJoin (M : Fin q → Fin q → A) (rev : Bool) : A :=
  let F := cachedTerminal M
  let G := cachedTerminal (fun c d => M d c)
  colorFold q fun s => colorFold q fun t => colorFold q fun a => colorFold q fun b =>
    F s t * G a b * M a s * M b t * (if rev then M a t else M b s)

theorem cachedJoin_eq (M : Fin q → Fin q → A) (rev : Bool) :
    cachedJoin M rev = joinedFold M rev := by simp [cachedJoin,joinedFold]

end

theorem q6_separator_table :
    forbiddenColorCount joinedArc = 1145371660095392312172922 ∧
    forbiddenColorCount (fun x y => joinedArc y x) = 1145371659936668135823432 := by
  rw [q6_counts_via_color_fold.1,q6_counts_via_color_fold.2,← cachedJoin_eq,← cachedJoin_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

private def quarterBaseModulus : ℕ := ((2^43 : ℕ)^7)

private def q4ResidueWeight (c d : Fin 4) : ZMod quarterBaseModulus :=
  ((2^43 : ℕ) : ZMod quarterBaseModulus)^q4Interval c d

private theorem colorFold_natCast_zmod {q : ℕ} (f : Fin q → ℕ) :
    ((colorFold q f : ℕ) : ZMod quarterBaseModulus) =
      colorFold q (fun i => (f i : ZMod quarterBaseModulus)) := by
  induction q with
  | zero => simp [colorFold]
  | succ q ih => simp [colorFold,ih]

private theorem oneArcFold_natCast (d : Bool) :
    ((oneArcFold (fun c t => (2^43 : ℕ)^q4Interval c t) d : ℕ) :
      ZMod quarterBaseModulus) = oneArcFold q4ResidueWeight d := by
  unfold oneArcFold terminalTableFold rootTraceFold matchingWeightFold pairWeightFold q4ResidueWeight
  simp_rw [colorFold_natCast_zmod,Nat.cast_mul,Nat.cast_pow,apply_ite,apply_dite,Nat.cast_one]
  have htw (M : Fin 4 → Fin 4 → ℕ) (s t : Fin 4) (a : Fin 4 → Fin 4) :
      (terminalWeight M s t a : ZMod quarterBaseModulus) =
        terminalWeight (fun c d => (M c d : ZMod quarterBaseModulus)) s t a := by
    simp [terminalWeight]
  simp_rw [htw]
  congr 1
  funext s
  congr 1
  funext t
  split <;> rfl

private theorem q4_degree_six_residue (d : Bool) :
    (colorPartition (gadgetArc d) q4IntervalWeight (fun _ _ => 1)).coeff 6 =
      ((cachedOneArc q4ResidueWeight d).val / (2^43 : ℕ)^6) % 2^43 := by
  rw [q4_degree_six_via_color_fold,cachedOneArc_eq,← oneArcFold_natCast, ZMod.val_natCast]
  let a := oneArcFold (fun c t => (2^43 : ℕ)^q4Interval c t) d
  let B := (2^43 : ℕ)
  change a / B^6 % B = (a % B^7) / B^6 % B
  have ha := Nat.mod_add_div a (B^7)
  conv_lhs => rw [← ha]
  rw [show B^7 = B^6 * B from by rw [pow_succ],mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity),← Nat.mul_assoc]
  simp

theorem q4_separator_table :
    (colorPartition (gadgetArc true) q4IntervalWeight (fun _ _ => 1)).coeff 6 = 2913788934 ∧
    (colorPartition (gadgetArc false) q4IntervalWeight (fun _ _ => 1)).coeff 6 = 2913788939 := by
  rw [q4_degree_six_residue,q4_degree_six_residue]
  exact ⟨by decide +kernel,by decide +kernel⟩

end EqualBOrientations
