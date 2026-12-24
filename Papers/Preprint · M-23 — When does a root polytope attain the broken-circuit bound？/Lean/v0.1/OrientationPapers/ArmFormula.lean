import OrientationPapers.Poles
namespace Papers.Poles

def add (p q : Poly) : Poly := fun i => p i+q i
def z : Poly := fun _ => 0
def mon (j : Nat) : Poly := fun i => if i=j then 1 else 0
def timesT (p : Poly) : Poly
  | 0 => 0
  | n+1 => p n

def bracket : Nat → Poly → Poly
  | 0,_ => z
  | 1,p => p
  | _+2,p => step p

def product : List Nat → Poly
  | [] => mon 0
  | i::xs => bracket i (product xs)

def powerT : Nat → Poly → Poly
  | 0,p => p
  | n+1,p => timesT (powerT n p)

/-- The sum over the last complete forward arm in the ordered-arm
expansion. The no-complete-arm term is included in armValue. -/
def contributions : List Nat → Poly
  | [] => z
  | x::xs => add (powerT x (product xs)) (bracket (2-x) (contributions xs))

def armValue (xs : List Nat) (i : Nat) : Int :=
  (product xs i : Int) - timesT (product xs) i + contributions xs i

theorem shift_step (p : Poly) : timesT (step p)=step (timesT p) := by
  funext i; match i with
  | 0 | 1 | _+2 => simp [timesT,step]

theorem add_lift (n : Nat) (p q : Poly) :
    add (lift n p) (lift n q)=lift n (add p q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lift,← ih]
    funext j; cases j <;> simp [add,step] <;> omega

theorem shift_lift (n : Nat) (p : Poly) : timesT (lift n p)=lift n (timesT p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lift,shift_step,ih]

def tailArms (b c : Nat) := List.replicate b 1 ++ List.replicate c 2

def tailCore (b c : Nat) : Poly
  | 0 => 0
  | 1 => b
  | 2 => b + if c=0 then 0 else 1
  | _ => 0

theorem prod_twos (c : Nat) : product (List.replicate c 2) = lift c (mon 0) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ,product,ih]; rfl

theorem prod_tail (b c : Nat) : product (tailArms b c)=lift c (mon 0) := by
  induction b with
  | zero => exact prod_twos _
  | succ b ih =>
    change product (1::tailArms b c) = _
    rw [product,ih]; rfl

def tailTerm (b c : Nat) := add (lift c (mon 0)) (step (contributions (tailArms b c)))

theorem tail_zero (c : Nat) : tailTerm 0 c=lift c (core 0 (if c=0 then 0 else 1)) := by
  cases c with
  | zero =>
    funext i; match i with
    | 0 | 1 | 2 | _+3 => simp [tailTerm,tailArms,lift,contributions,add,z,step,mon,core]
  | succ c =>
    change add (lift (c+1) (mon 0)) (step (contributions (2::List.replicate c 2))) = _
    rw [contributions,prod_twos]
    have h (p : Poly) : add p z=p := by funext i; simp [add,z]
    simp only [powerT,bracket,show 2-2=0 by decide,h,shift_lift]
    change add (lift (c+1) (mon 0)) (lift (c+1) (timesT (timesT (mon 0))))=_
    rw [add_lift]
    apply congrArg (lift (c+1))
    funext j; match j with
    | 0 | 1 | 2 | _+3 => simp [add,mon,timesT,core]

theorem tail_step (b c : Nat) :
    tailTerm (b+1) c=add (tailTerm b c) (lift c (step (timesT (mon 0)))) := by
  change add (lift c (mon 0)) (step (contributions (1::tailArms b c))) = _
  rw [contributions,prod_tail]
  change add (lift c (mon 0)) (step (add (timesT (lift c (mon 0))) (contributions (tailArms b c))))=_
  rw [shift_lift,← lift_next]
  funext j; cases j <;> simp [tailTerm,add,lift,step] <;> omega

theorem tail_formula (b c : Nat) :
    tailTerm b c = lift c (core b (if c=0 then 0 else 1)) := by
  induction b with
  | zero => exact tail_zero _
  | succ b ih =>
    rw [tail_step,ih,add_lift]
    apply congrArg (lift c)
    funext i; match i with
    | 0 | 1 | 2 | _+3 => simp [core,add,step,timesT,mon] <;> omega

theorem ordered_nonempty (a b c : Nat) :
    contributions (List.replicate (a+1) 0 ++ tailArms b c) =
      lift (a+c) (core b (if c=0 then 0 else 1)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add,List.replicate_succ,List.cons_append,List.replicate_zero,List.nil_append,
      contributions,prod_tail]
    rw [Nat.zero_add]; exact tail_formula b c
  | succ a ih =>
    let xs := List.replicate (a+1) 0 ++ tailArms b c
    have pe : product xs=z := rfl
    change contributions (0::xs)=_
    rw [contributions,pe,Nat.succ_add]
    change add z (step (contributions xs))=_
    have e (p : Poly) : add z p=p := by funext i; simp [add,z]
    rw [e]; exact congrArg step ih

theorem arm_formula (a b c : Nat) (j : Nat) :
    armValue (List.replicate (a+1) 0 ++ tailArms b c) j =
      (profile (a+1+b+c) (if c=0 then 0 else 1) (a+1+c) j : Int) := by
  unfold armValue
  rw [ordered_nonempty]
  have u : product (List.replicate (a+1) 0 ++ tailArms b c)=z := rfl
  rw [u,Nat.succ_add a c,profile,show a+1+b+c-(a+c+1)=b by omega]
  have q : timesT z=z := by funext i; cases i <;> rfl
  rw [q]; simp [z]

theorem all_mixed (m : Nat) (hm : m≥1) (j : Nat) :
    armValue (List.replicate m 1) j = (profile m 0 0 j : Int) := by
  have prod (n : Nat) : product (List.replicate n 1) = mon 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,product,ih]; rfl
  have con (n : Nat) : contributions (List.replicate n 1) j = if j=1 then n else 0 := by
    induction n with
    | zero => simp [contributions,z]
    | succ n ih =>
      rw [List.replicate_succ,contributions,prod]
      change timesT (mon 0) j + contributions (List.replicate n 1) j = _
      rw [ih]; match j with
      | 0 | 1 | _+2 => simp [timesT,mon,Nat.add_comm]
  unfold armValue
  rw [prod,con]
  match j with
  | 0 | 1 | _+2 => simp [profile,mon,timesT] <;> omega

end Papers.Poles
