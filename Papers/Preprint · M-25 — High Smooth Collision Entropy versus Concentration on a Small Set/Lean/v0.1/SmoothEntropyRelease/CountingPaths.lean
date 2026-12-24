import SmoothEntropyRelease.ShannonPromiseMaps
import SmoothEntropyRelease.OracleSignedCount

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- A finite fair-bit computation after its deterministic tests are
fixed. A probability test can be an oracle call; the arithmetic below
uses only its accepting paths. -/
structure BitCount where
  width : ℕ
  test : BitStrings width → Bool

def BitCount.accepting (P : BitCount) := {x : BitStrings P.width // P.test x = true}

def BitCount.count (P : BitCount) : ℕ := Fintype.card P.accepting

def splitPath (a b : ℕ) : BitStrings (a+b) ≃ BitStrings a × BitStrings b where
  toFun x := (fun i => x (i.castAdd b),fun j => x (j.natAdd a))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  right_inv p := by
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp

def BitCount.both (P Q : BitCount) : BitCount :=
  ⟨P.width+Q.width,fun x =>
    let p := splitPath P.width Q.width x
    P.test p.1 && Q.test p.2⟩

theorem BitCount.both_count (P Q : BitCount) : (P.both Q).count = P.count*Q.count := by
  let e := splitPath P.width Q.width
  let f : (P.both Q).accepting ≃ P.accepting × Q.accepting :=
    { toFun := fun x => let h := Bool.and_eq_true.mp x.property
        (⟨(e x).1,h.1⟩,⟨(e x).2,h.2⟩)
      invFun := fun p => ⟨e.symm (p.1,p.2),by
        change P.test (e (e.symm (p.1,p.2))).1 && Q.test (e (e.symm (p.1,p.2))).2 = true
        rw [e.apply_symm_apply]
        simp [p.1.property,p.2.property]⟩
      left_inv := by intro x; exact Subtype.ext (e.symm_apply_apply x.val)
      right_inv := by
        intro p
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg Prod.fst (e.apply_symm_apply (p.1.val,p.2.val))
        · exact congrArg Prod.snd (e.apply_symm_apply (p.1.val,p.2.val)) }
  rw [BitCount.count,Fintype.card_congr f,Fintype.card_prod]
  rfl

def pathBit : F₂ ≃ Bool where
  toFun z := decide (z≠0)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

def firstPathBit : BitStrings 1 ≃ Bool where
  toFun x := pathBit (x 0)
  invFun b := fun _ => pathBit.symm b
  left_inv x := by funext i; rw [Subsingleton.elim i 0]; exact pathBit.symm_apply_apply _
  right_inv b := pathBit.apply_symm_apply b

private def selectPath (a b : ℕ) :
    BitStrings (1+(a+b)) ≃ Bool × (BitStrings a × BitStrings b) :=
  (splitPath 1 (a+b)).trans (Equiv.prodCongr
    firstPathBit (splitPath a b))

private def zeroPath (n : ℕ) : BitStrings n := fun _ => 0

def BitCount.either (P Q : BitCount) : BitCount :=
  ⟨1+(P.width+Q.width),fun x =>
    let p := selectPath P.width Q.width x
    if p.1 then decide (p.2.1 = zeroPath P.width) && Q.test p.2.2
    else P.test p.2.1 && decide (p.2.2 = zeroPath Q.width)⟩

/-- The unused branch bits must be zero, giving exactly one dummy
encoding, and hence no spurious multiplicity from balancing widths. -/
theorem BitCount.either_count (P Q : BitCount) :
    (P.either Q).count = P.count+Q.count := by
  let e := selectPath P.width Q.width
  let f : (P.either Q).accepting ≃ P.accepting ⊕ Q.accepting :=
    { toFun := fun x =>
        if h : (e x).1 = true then .inr ⟨(e x).2.2,by
          have hx := x.property
          change (if (e x).1 then _ else _) = true at hx
          rw [if_pos h] at hx
          exact (Bool.and_eq_true.mp hx).2⟩
        else .inl ⟨(e x).2.1,by
          have hx := x.property
          change (if (e x).1 then _ else _) = true at hx
          rw [if_neg h] at hx
          exact (Bool.and_eq_true.mp hx).1⟩
      invFun := fun x => match x with
        | .inl p => ⟨e.symm (false,p.val,zeroPath Q.width),by
            change (if (e (e.symm (false,p.val,zeroPath Q.width))).1 then _ else _) = true
            rw [e.apply_symm_apply]
            simp [p.property]⟩
        | .inr q => ⟨e.symm (true,zeroPath P.width,q.val),by
            change (if (e (e.symm (true,zeroPath P.width,q.val))).1 then _ else _) = true
            rw [e.apply_symm_apply]
            simp [q.property]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply e.injective
        rcases he : e x with ⟨b,p,q⟩
        have hx := x.property
        change (if (e x).1 then _ else _) = true at hx
        cases b
        · have hh : q = zeroPath Q.width := by simpa [he] using (Bool.and_eq_true.mp (by simpa [he] using hx)).2
          simp [he,hh]
        · have hh : p = zeroPath P.width := by simpa [he] using (Bool.and_eq_true.mp (by simpa [he] using hx)).1
          simp [he,hh]
      right_inv := by
        rintro (p | q) <;> simp }
  rw [BitCount.count,Fintype.card_congr f,Fintype.card_sum]
  rfl

/-- The head is the most significant digit. The product equivalence
uses the value of the tail as the low-order index. -/
def bitPathIndex : (w : ℕ) → BitStrings w ≃ Fin (2^w)
  | 0 => { toFun := fun _ => 0
           invFun := fun _ i => Fin.elim0 i
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _ }
  | w+1 =>
    let headTail : BitStrings (w+1) ≃ Fin 2 × BitStrings w :=
      { toFun := fun x => (x 0,fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := by intro x; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        right_inv := by rintro ⟨a,f⟩; rfl }
    headTail.trans ((Equiv.prodCongr (Equiv.refl _) (bitPathIndex w)).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_comm]))))

def BitCount.const (w a : ℕ) : BitCount := ⟨w,fun x => decide ((bitPathIndex w x).val < a)⟩

theorem BitCount.const_count {w a : ℕ} (ha : a ≤ 2^w) :
    (BitCount.const w a).count = a := by
  let e : (BitCount.const w a).accepting ≃ Fin a :=
    { toFun := fun x => ⟨(bitPathIndex w x).val, by
        exact of_decide_eq_true x.property⟩
      invFun := fun j => ⟨(bitPathIndex w).symm (j.castLE ha),by
        change decide ((bitPathIndex w ((bitPathIndex w).symm (j.castLE ha))).val < a) = true
        simp [j.isLt]⟩
      left_inv := by intro x; apply Subtype.ext; exact (bitPathIndex w).symm_apply_apply x.val
      right_inv := by intro j; apply Fin.ext; simp }
  rw [BitCount.count,Fintype.card_congr e,Fintype.card_fin]

structure SignedPaths where
  pos : BitCount
  neg : BitCount

def SignedPaths.value (P : SignedPaths) : ℤ := (P.pos.count : ℤ)-P.neg.count

def SignedPaths.flip (P : SignedPaths) : SignedPaths := ⟨P.neg,P.pos⟩

def SignedPaths.plus (P Q : SignedPaths) : SignedPaths :=
  ⟨P.pos.either Q.pos,P.neg.either Q.neg⟩

def SignedPaths.times (P Q : SignedPaths) : SignedPaths :=
  ⟨(P.pos.both Q.pos).either (P.neg.both Q.neg),
    (P.pos.both Q.neg).either (P.neg.both Q.pos)⟩

theorem SignedPaths.flip_value (P : SignedPaths) : P.flip.value = - P.value := by
  unfold SignedPaths.flip SignedPaths.value
  ring

theorem SignedPaths.plus_value (P Q : SignedPaths) : (P.plus Q).value = P.value+Q.value := by
  simp only [SignedPaths.plus,SignedPaths.value,BitCount.either_count,Nat.cast_add]
  ring

theorem SignedPaths.times_value (P Q : SignedPaths) : (P.times Q).value = P.value*Q.value := by
  simp only [SignedPaths.times,SignedPaths.value,BitCount.either_count,BitCount.both_count,
    Nat.cast_add,Nat.cast_mul]
  ring

/-- Right padding requires all additional guesses to be zero. This
increases the number of guess bits without changing the path count. -/
def BitCount.pad (P : BitCount) {n : ℕ} (h : P.width ≤ n) : BitCount :=
  ⟨n, fun x =>
    let e : BitStrings n ≃ BitStrings (P.width+(n-P.width)) :=
      { toFun := fun a i => a (i.cast (Nat.add_sub_of_le h))
        invFun := fun a i => a (i.cast (Nat.add_sub_of_le h).symm)
        left_inv := by intro a; funext i; rfl
        right_inv := by intro a; funext i; rfl }
    let y := splitPath P.width (n-P.width) (e x)
    P.test y.1 && decide (y.2 = zeroPath (n-P.width))⟩

theorem BitCount.pad_count (P : BitCount) {n : ℕ} (h : P.width ≤ n) :
    (P.pad h).count = P.count := by
  let e₀ : BitStrings n ≃ BitStrings (P.width+(n-P.width)) :=
    { toFun := fun a i => a (i.cast (Nat.add_sub_of_le h))
      invFun := fun a i => a (i.cast (Nat.add_sub_of_le h).symm)
      left_inv := by intro a; funext i; rfl
      right_inv := by intro a; funext i; rfl }
  let e := e₀.trans (splitPath P.width (n-P.width))
  let f : (P.pad h).accepting ≃ P.accepting :=
    { toFun := fun x => ⟨(e x).1,(Bool.and_eq_true.mp x.property).1⟩
      invFun := fun x => ⟨e.symm (x,zeroPath (n-P.width)),by
        change P.test (e (e.symm (x,zeroPath (n-P.width)))).1 &&
          decide ((e (e.symm (x,zeroPath (n-P.width)))).2 = zeroPath (n-P.width)) = true
        rw [e.apply_symm_apply]
        simp [x.property]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have hx : (e x).2 = zeroPath (n-P.width) := by
          exact of_decide_eq_true (Bool.and_eq_true.mp x.property).2
        change e.symm ((e x).1,zeroPath (n-P.width)) = x.val
        rw [← hx]
        exact e.symm_apply_apply x.val
      right_inv := by intro x; apply Subtype.ext; exact congrArg Prod.fst (e.apply_symm_apply (x,zeroPath _)) }
  exact Fintype.card_congr f

private def splitSelector (n : ℕ) : BitStrings (1+n) ≃ Bool × BitStrings n :=
  (splitPath 1 n).trans (Equiv.prodCongr
    { toFun := fun x => x 0
      invFun := fun b _ => b
      left_inv := by intro x; funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi]
      right_inv := fun _ => rfl } (Equiv.refl _))

/-- A common tape of length max(P.width,Q.width) suffices for a
sum. There is no need to guess both branch tapes. -/
def BitCount.sharedEither (P Q : BitCount) : BitCount :=
  let n := max P.width Q.width
  ⟨1+n,fun x =>
    let e := splitSelector n x
    if e.1 then (Q.pad (le_max_right _ _)).test e.2
    else (P.pad (le_max_left _ _)).test e.2⟩

theorem BitCount.sharedEither_count (P Q : BitCount) :
    (P.sharedEither Q).count = P.count+Q.count := by
  let n := max P.width Q.width
  let e := splitSelector n
  let A := P.pad (le_max_left P.width Q.width)
  let B := Q.pad (le_max_right P.width Q.width)
  let f : (P.sharedEither Q).accepting ≃ A.accepting ⊕ B.accepting :=
    { toFun := fun x =>
        if hx : (e x).1 = true then .inr ⟨(e x).2,by
          have hu : (if (e x).1 then B.test (e x).2 else A.test (e x).2) = true := x.property
          simpa [hx] using hu⟩
        else .inl ⟨(e x).2,by
          have hu : (if (e x).1 then B.test (e x).2 else A.test (e x).2) = true := x.property
          simpa [hx] using hu⟩
      invFun := fun x => match x with
        | .inl a => ⟨e.symm (false,a),by
            change (if (e (e.symm (false,a))).1 then B.test (e (e.symm (false,a))).2
              else A.test (e (e.symm (false,a))).2) = true
            rw [e.apply_symm_apply]
            simpa using a.property⟩
        | .inr b => ⟨e.symm (true,b),by
            change (if (e (e.symm (true,b))).1 then B.test (e (e.symm (true,b))).2
              else A.test (e (e.symm (true,b))).2) = true
            rw [e.apply_symm_apply]
            simpa using b.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rcases hx : e x with ⟨k,t⟩
        cases k <;> simp [hx] <;> exact (congrArg e.symm hx).symm.trans (e.symm_apply_apply _)
      right_inv := by rintro (a | b) <;> simp }
  rw [BitCount.count,Fintype.card_congr f,Fintype.card_sum]
  exact congrArg₂ Nat.add (P.pad_count _) (Q.pad_count _)

def BitCount.invert (P : BitCount) : BitCount :=
  ⟨P.width,fun x => !P.test x⟩

theorem BitCount.invert_count (P : BitCount) : P.invert.count + P.count = 2^P.width := by
  have h := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (BitStrings P.width))) (p := fun x => P.test x = true)
  rw [BitCount.count,BitCount.count,Fintype.card_subtype,Fintype.card_subtype]
  have he (x : BitStrings P.width) : P.invert.test x = true ↔ ¬ P.test x = true := by
    cases hx : P.test x <;> simp [BitCount.invert,hx]
  simp_rw [he]
  simpa [Nat.add_comm,BitStrings,Fintype.card_pi,F₂] using h

def SignedPaths.strictMajority (P : SignedPaths) : BitCount := P.pos.sharedEither P.neg.invert

theorem SignedPaths.strictMajority_iff_same_width (P : SignedPaths)
    (h : P.pos.width = P.neg.width) :
    2^P.pos.width < P.strictMajority.count ↔ 0 < P.value := by
  rw [SignedPaths.strictMajority,BitCount.sharedEither_count,SignedPaths.value,h]
  have hi := P.neg.invert_count
  omega

def SignedPaths.sharedPlus (P Q : SignedPaths) : SignedPaths :=
  ⟨P.pos.sharedEither Q.pos,P.neg.sharedEither Q.neg⟩

def SignedPaths.sharedTimes (P Q : SignedPaths) : SignedPaths :=
  ⟨(P.pos.both Q.pos).sharedEither (P.neg.both Q.neg),
    (P.pos.both Q.neg).sharedEither (P.neg.both Q.pos)⟩

theorem SignedPaths.sharedPlus_value (P Q : SignedPaths) :
    (P.sharedPlus Q).value = P.value+Q.value := by
  simp only [SignedPaths.sharedPlus,SignedPaths.value,BitCount.sharedEither_count,Nat.cast_add]
  ring

theorem SignedPaths.sharedTimes_value (P Q : SignedPaths) :
    (P.sharedTimes Q).value = P.value*Q.value := by
  simp only [SignedPaths.sharedTimes,SignedPaths.value,BitCount.sharedEither_count,
    BitCount.both_count,Nat.cast_add,Nat.cast_mul]
  ring

def SignedPaths.width (P : SignedPaths) : ℕ := max P.pos.width P.neg.width

theorem SignedPaths.sharedTimes_width (P Q : SignedPaths) :
    (P.sharedTimes Q).width ≤ 1+P.width+Q.width := by
  unfold SignedPaths.width SignedPaths.sharedTimes BitCount.sharedEither BitCount.both
  simp only
  omega

end
end SmoothEntropyRelease
