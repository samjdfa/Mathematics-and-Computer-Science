import OrientationPapers.EhrhartCoefficients

namespace Papers.RelativePolynomial

open Papers.EhrhartCoefficients

/-- Monomial coordinates of the polynomial `(t-1)^k`, with zero
extension outside its degree. -/
def fallingPower (k j : Nat) : Int := (-1 : Int)^(k-j)*binom k j

theorem fallingPower_vanish (k j : Nat) (h : k<j) : fallingPower k j=0 := by
  simp [fallingPower,binom_vanish k j h]

theorem fallingPower_succ_zero (k : Nat) : fallingPower (k+1) 0= -fallingPower k 0 := by
  have atZero (k : Nat) : binom k 0=1 := by cases k <;> rfl
  simp only [fallingPower,Nat.sub_zero,atZero,Int.mul_one,Int.pow_succ,Int.mul_neg,Int.mul_one]

theorem fallingPower_succ_succ (k j : Nat) :
    fallingPower (k+1) (j+1)=fallingPower k j-fallingPower k (j+1) := by
  by_cases h : j<k
  · have eq : k-j=(k-(j+1))+1 := by omega
    simp only [fallingPower,Nat.add_sub_add_right,binom,Int.mul_add]
    rw [eq,Int.pow_succ,Int.neg_one_mul] <;> simp only [Int.mul_neg,Int.mul_one,Int.neg_mul] <;> omega
  · have gone := binom_vanish k (j+1) (by omega)
    simp [fallingPower,binom,gone]

private theorem eval_shift_aux (k top : Nat) (t : Int) (h : k≤top) :
    ((List.range (top+1)).map fun j => fallingPower k j*t^j).sum=
      ((List.range (k+1)).map fun j => fallingPower k j*t^j).sum := by
  induction top with
  | zero => have e : k=0 := by omega; subst k; rfl
  | succ top ih =>
    by_cases e : k=top+1
    · simp [e]
    · have less : k≤top := by omega
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
        fallingPower_vanish k (top+1) (by omega),Int.zero_mul,Int.add_zero,ih less]

/-- Exact evaluation of each of the face contributions. -/
theorem evaluate_fallingPower (k : Nat) (t : Int) :
    ((List.range (k+1)).map fun j => fallingPower k j*t^j).sum=(t-1)^k := by
  have sub (L : List Nat) (f g : Nat → Int) :
      (L.map fun j => f j-g j).sum=(L.map f).sum-(L.map g).sum := by
    induction L with
    | nil => rfl
    | cons j L ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have scale (L : List Nat) (f : Nat → Int) (a : Int) :
      (L.map fun j => a*f j).sum=a*(L.map f).sum := by
    induction L with
    | nil => simp
    | cons j L ih => simp [ih,Int.mul_add]
  induction k with
  | zero => simp [fallingPower,binom]
  | succ k ih =>
    let f (j : Nat) := fallingPower k j*t^j
    have e (j : Nat) : fallingPower (k+1) (j+1)*t^(j+1) = t*f j-f (j+1) := by
      rw [fallingPower_succ_succ,Int.sub_mul]
      unfold f
      rw [Int.pow_succ]
      simp only [Int.pow_succ]
      ac_rfl
    have head : f 0+((List.range (k+1)).map fun j => f (j+1)).sum=(t-1)^k := by
      have p := eval_shift_aux k (k+1) t (by omega)
      change ((List.range (k+2)).map f).sum=_ at p
      rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at p
      exact p.trans ih
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      fallingPower_succ_zero,Int.pow_zero,Int.mul_one]
    rw [List.map_congr_left (fun j _ => e j),sub,scale]
    change -f 0 + (t*((List.range (k+1)).map f).sum-((List.range (k+1)).map fun j => f (j+1)).sum)=_
    have rest : ((List.range (k+1)).map fun j => f (j+1)).sum=(t-1)^k-f 0 := by omega
    rw [rest]
    change -f 0+(t*((List.range (k+1)).map fun j => fallingPower k j*t^j).sum-((t-1)^k-f 0))=_
    rw [ih,Int.pow_succ,Int.mul_sub,Int.mul_one,Int.mul_comm ((t-1)^k) t]
    omega

def coefficients (d : Nat) (faces : List (List E)) (inBoundary : List E → Bool) (j : Nat) : Int :=
  (faces.map fun U => if inBoundary U then 0 else fallingPower (d-U.length) j).sum

def facets (d : Nat) (faces : List (List E)) : Nat := (faces.filter fun U => decide (U.length=d)).length

private theorem sum_swap {A B : Type} (L : List A) (T : List B) (g : A → B → Int) :
    (L.map fun a => (T.map (g a)).sum).sum=(T.map fun b => (L.map fun a => g a b).sum).sum := by
  have plus (f h : B → Int) : (T.map fun j => f j+h j).sum=(T.map f).sum+(T.map h).sum := by
    induction T with
    | nil => simp
    | cons j T ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction L with
  | nil => induction T <;> simp_all
  | cons a L ih => simp only [List.map_cons,List.sum_cons]; rw [plus,ih]

/-- Evaluating the relative polynomial at one counts precisely the
maximal faces. A genuine boundary never discards one of them. -/
theorem relative_value_one (d : Nat) (faces : List (List E)) (flag : List E → Bool)
    (degree : ∀ F∈faces, F.length≤d) (proper : ∀ F∈faces, flag F=true → F.length<d) :
    ((List.range (d+1)).map (coefficients d faces flag)).sum=(facets d faces : Int) := by
  unfold coefficients
  rw [sum_swap]
  have one (F : List E) (hF : F∈faces) :
      ((List.range (d+1)).map fun j => if flag F then 0 else fallingPower (d-F.length) j).sum=
        if F.length=d then 1 else 0 := by
    by_cases removed : flag F=true
    · have small := proper F hF removed
      rw [if_neg (by omega)]
      simp only [removed,if_true]
      induction (List.range (d+1)) <;> simp_all
    · simp only [if_neg removed]
      have eq := eval_shift_aux (d-F.length) d 1 (Nat.sub_le _ _)
      simp only [Int.one_pow,Int.mul_one] at eq
      have all := evaluate_fallingPower (d-F.length) 1
      simp only [Int.one_pow,Int.mul_one,Int.sub_self] at all
      rw [eq,all]
      by_cases h : F.length=d
      · simp [h]
      · have pos : d-F.length≠0 := by have := degree F hF; omega
        simp [h,Int.zero_pow pos]
  rw [List.map_congr_left one]
  unfold facets
  induction faces with
  | nil => rfl
  | cons F faces ih =>
    by_cases h : F.length=d <;> simp [List.filter_cons,h,ih,Int.natCast_add,Int.add_comm]

private theorem same_from_sum (J : List Nat) (f g : Nat → Int)
    (le : ∀ j∈J, f j≤g j) (sum : (J.map f).sum=(J.map g).sum) : ∀ j∈J, f j=g j := by
  have mono (L : List Nat) (h : ∀ i∈L, f i≤g i) : (L.map f).sum≤(L.map g).sum := by
    induction L with
    | nil => exact le_rfl
    | cons i L ih => exact Int.add_le_add (h i List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
  induction J with
  | nil => simp
  | cons i J ih =>
    have expected (j : Nat) (hj : j∈J) := le j (List.mem_cons_of_mem _ hj)
    have eq : f i=g i := by
      have hi := le i List.mem_cons_self
      have last := mono J expected
      simp only [List.map_cons,List.sum_cons] at sum
      omega
    have rest : (J.map f).sum=(J.map g).sum := by simp only [List.map_cons,List.sum_cons,eq] at sum; omega
    intro j hj
    exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ eq) (ih expected rest j)

/-- Given the coefficientwise inequality, equality of the two
polynomials is equivalent to equality of their maximal face counts.
The fact applies unchanged to the absolute and relative cuts. -/
theorem comparison_equality_iff_facets (d : Nat) (F G : List (List E)) (a b : List E → Bool)
    (fDim : ∀ U∈F, U.length≤d) (gDim : ∀ U∈G, U.length≤d)
    (aProper : ∀ U∈F, a U=true → U.length<d) (bProper : ∀ U∈G, b U=true → U.length<d)
    (le : ∀ j, coefficients d F a j≤coefficients d G b j) :
    (∀ j, coefficients d F a j=coefficients d G b j) ↔ facets d F=facets d G := by
  have eF := relative_value_one d F a fDim aProper
  have eG := relative_value_one d G b gDim bProper
  constructor
  · intro eq
    have s := List.map_congr_left (fun j (_ : j∈List.range (d+1)) => eq j)
    rw [s,eG] at eF
    omega
  · intro eq j
    by_cases degree : j≤d
    · apply same_from_sum (List.range (d+1)) _ _ (fun j _ => le j) _ j (List.mem_range.mpr (by omega))
      simpa only [eq,eG] using eF
    · have zero (K : List (List E)) (c : List E → Bool) : coefficients d K c j=0 := by
        induction K with
        | nil => rfl
        | cons U K ih => simp [coefficients,fallingPower_vanish (d-U.length) j (by omega),ih]
      rw [zero,zero]

end Papers.RelativePolynomial
