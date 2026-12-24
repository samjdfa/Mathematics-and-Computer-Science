import OrientationPapers.OrientedMinors
import OrientationPapers.FaceQuotientBoundary

namespace Papers.OrientedMinors

variable {E : Type} [DecidableEq E]

theorem contract_add (r : E → Int) (xs : List E) (f g : List E → Int) :
    contract r xs (fun s => f s+g s)=contract r xs f+contract r xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons a xs ih => simp only [contract,ih,Int.mul_add]; omega

theorem contract_append (r : E → Int) (xs ys : List E) (f : List E → Int) :
    contract r (xs++ys) f =
      contract r xs (fun s => f (s++ys)) +
        ((-1 : Int)^xs.length)*contract r ys (fun s => f (xs++s)) := by
  induction xs generalizing f with
  | nil => simp [contract]
  | cons x xs ih =>
    simp only [List.cons_append,contract,ih,List.length_cons,Int.pow_succ,Int.mul_neg,
      Int.mul_one,Int.neg_mul]
    omega

def Alternating (f : List E → Int) : Prop :=
  (∀ p a b s, f (p++a::b::s)+f (p++b::a::s)=0) ∧
  (∀ p a s, f (p++a::a::s)=0)

theorem contract_alternating (r : E → Int) (f : List E → Int) (alt : Alternating f) :
    Alternating (fun G => contract r G f) := by
  constructor
  · intro p a b s
    rw [contract_append r p (a::b::s),contract_append r p (b::a::s)]
    have first : contract r p (fun J => f (J++a::b::s))+
        contract r p (fun J => f (J++b::a::s))=0 := by
      rw [← contract_add,show (fun J => f (J++a::b::s)+f (J++b::a::s))=
        (fun _ => 0) from funext (fun J => alt.1 J a b s),contract_zero]
    have last :
        contract r (a::b::s) (fun J => f (p++J))+
          contract r (b::a::s) (fun J => f (p++J))=0 := by
      change r a*f (p++b::s)-(r b*f (p++a::s)-contract r s (fun J => f (p++a::b::J))) +
        (r b*f (p++a::s)-(r a*f (p++b::s)-contract r s (fun J => f (p++b::a::J))))=0
      have h := contract_add r s (fun J => f (p++a::b::J)) (fun J => f (p++b::a::J))
      rw [show (fun J => f (p++a::b::J)+f (p++b::a::J)) = (fun _ => 0) from
        funext (alt.1 p a b),contract_zero] at h
      omega
    have h := congrArg (fun u : Int => (-1 : Int)^p.length*u) last
    simp only [Int.mul_add,Int.mul_zero] at h
    omega
  · intro p a s
    rw [contract_append r p (a::a::s)]
    have head : contract r p (fun J => f (J++a::a::s))=0 := by
      rw [show (fun J => f (J++a::a::s))=(fun _ => 0) from funext (fun J => alt.2 J a s),
        contract_zero]
    have tail : contract r s (fun J => f (p++a::a::J))=0 := by
      rw [show (fun J => f (p++a::a::J))=(fun _ => 0) from funext (alt.2 p a),contract_zero]
    change contract r p (fun J => f (J++a::a::s)) +
      (-1 : Int)^p.length*(r a*f (p++a::s)-
        (r a*f (p++a::s)-contract r s (fun J => f (p++a::a::J))))=0
    rw [head,tail,Int.sub_zero,Int.sub_self,Int.mul_zero,Int.add_zero]

theorem determinant_alternating (rows : List (E → Int)) : Alternating (determinant rows) := by
  induction rows with
  | nil =>
    constructor
    · intro p a b s
      cases p <;> simp [determinant]
    · intro p a s
      cases p <;> simp [determinant]
  | cons r rs ih => exact contract_alternating r (determinant rs) ih

theorem determinant_zero_column (rows : List (E → Int)) (x : E)
    (zero : ∀ r∈rows, r x=0) (p q : List E) : determinant rows (p++x::q)=0 := by
  induction rows generalizing p q with
  | nil => cases p <;> rfl
  | cons r rs ih =>
    have h : ∀ s∈rs, s x=0 := fun s hs => zero s (List.mem_cons_of_mem _ hs)
    rw [determinant,contract_append r p (x::q)]
    have head : contract r p (fun w => determinant rs (w++x::q))=0 := by
      rw [show (fun w => determinant rs (w++x::q))=(fun _ => 0) from funext
        (fun w => ih h w q),contract_zero]
    have tail : contract r q (fun J => determinant rs (p++x::J))=0 := by
      rw [show (fun J => determinant rs (p++x::J))=(fun _ => 0) from funext
        (fun J => ih h p J),contract_zero]
    change contract r p (fun w => determinant rs (w++x::q))+
      (-1 : Int)^p.length*(r x*determinant rs (p++q)-
        contract r q (fun J => determinant rs (p++x::J)))=0
    rw [head,tail,zero r List.mem_cons_self,Int.zero_mul,Int.sub_zero,Int.mul_zero,Int.add_zero]

/-- A determinant of ordered basis vectors evaluates to one in
their own order. This is the diagonal flag-evaluation identity. -/
theorem determinant_diagonal (xs : List E) (nd : xs.Nodup) :
    determinant (xs.map fun x y => if x=y then (1 : Int) else 0) xs=1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    let r (x : E) : Int := if a=x then 1 else 0
    have zero (ss : List E) (sub : ∀ i∈ss, i∈as) (f : List E → Int) :
        contract r ss f=0 := by
      induction ss generalizing f with
      | nil => rfl
      | cons x xs step =>
        have ne : a≠x := fun h => outside (h.symm ▸ sub x List.mem_cons_self)
        simp [contract,r,ne,step (fun j hj => sub j (List.mem_cons_of_mem _ hj))]
    change r a*determinant (as.map fun x y => if x=y then (1 : Int) else 0) as-
      contract r as (fun s => determinant (as.map fun x y => if x=y then (1 : Int) else 0) (a::s))=1
    simp only [r,if_pos rfl,Int.one_mul,ih tail,zero as (fun _ h => h),Int.sub_zero]

end Papers.OrientedMinors
