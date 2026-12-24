import OrientationPapers.CircuitRay

namespace Papers.OrientedMinors

variable {E : Type} [DecidableEq E]

/-- Contraction by a row, with the standard alternating deletion
sign. This is Laplace expansion along the first row. -/
def contract (r : E → Int) : List E → (List E → Int) → Int
  | [], _ => 0
  | a :: as, f => r a * f as - contract r as (fun x => f (a::x))

theorem contract_sub (r : E → Int) (xs : List E) (f g : List E → Int) :
    contract r xs (fun x => f x-g x) = contract r xs f-contract r xs g := by
  induction xs generalizing f g with
  | nil => simp [contract]
  | cons a xs ih => simp only [contract,ih,Int.mul_sub]; omega

theorem contract_scale (r : E → Int) (xs : List E) (k : Int) (f : List E → Int) :
    contract r xs (fun x => k*f x) = k*contract r xs f := by
  induction xs generalizing f with
  | nil => simp [contract]
  | cons a xs ih =>
    simp only [contract,ih,Int.mul_sub]
    rw [Int.mul_comm (r a) k,Int.mul_assoc,Int.mul_assoc]

theorem contract_zero (r : E → Int) (xs : List E) :
    contract r xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [contract]

/-- The two deletion orders have opposite signs, even for different
rows. This realizes the alternating determinant over integer cells. -/
theorem contract_anticommute (r s : E → Int) (xs : List E) (f : List E → Int) :
    contract r xs (fun x => contract s x f) +
      contract s xs (fun x => contract r x f) = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    change r a*contract s xs f -
      contract r xs (fun x => s a*f x-contract s x (fun y => f (a::y))) +
      (s a*contract r xs f -
      contract s xs (fun x => r a*f x-contract r x (fun y => f (a::y)))) = 0
    rw [contract_sub,contract_sub,contract_scale,contract_scale]
    have h := ih (fun y => f (a::y))
    omega

def determinant : List (E → Int) → List E → Int
  | [], xs => if xs.isEmpty then 1 else 0
  | r::rs, xs => contract r xs (determinant rs)

theorem determinant_row_repeat (r : E → Int) (rs : List (E → Int))
    (mem : r ∈ rs) (xs : List E) : determinant (r::rs) xs=0 := by
  induction rs generalizing xs with
  | nil => simp at mem
  | cons s rs ih =>
    rcases List.mem_cons.mp mem with eq | hm
    · subst s
      have h := contract_anticommute r r xs (determinant rs)
      change contract r xs (fun y => contract r y (determinant rs))=0
      omega
    · have h := contract_anticommute r s xs (determinant rs)
      have z : (fun y => contract r y (determinant rs)) = fun _ => 0 := by
        funext y
        exact ih hm y
      rw [z,contract_zero] at h
      change contract r xs (fun y => contract s y (determinant rs))=0
      omega

def cofactor : List E → (List E → Int) → E → Int
  | [], _, _ => 0
  | a::as, f, i => if i=a then f as else -cofactor as (fun x => f (a::x)) i

theorem cofactor_supported (xs : List E) (f : List E → Int) :
    RadonSupport.Supported xs (cofactor xs f) := by
  induction xs generalizing f with
  | nil => simp [cofactor,RadonSupport.Supported]
  | cons a xs ih =>
    intro i no
    have ne : i≠a := fun h => no (h ▸ List.mem_cons_self)
    have tail : i∉xs := fun hi => no (List.mem_cons_of_mem _ hi)
    simp [cofactor,ne,ih _ i tail]

theorem laplace_cofactor (r : E → Int) (xs : List E) (nd : xs.Nodup) (f : List E → Int) :
    contract r xs f = (xs.map fun i => cofactor xs f i*r i).sum := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨no,hn⟩ := List.nodup_cons.mp nd
    rw [contract,ih hn (fun x => f (a::x))]
    have tail :
        (xs.map fun i => cofactor (a::xs) f i*r i) =
          xs.map (fun i => -(cofactor xs (fun x => f (a::x)) i*r i)) := by
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ a := fun h => no (h ▸ hi)
      simp [cofactor,ne,Int.neg_mul]
    have negate (l : List E) (g : E → Int) :
        (l.map fun i => -(g i)).sum = -(l.map g).sum := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    rw [List.map_cons,List.sum_cons,tail,negate,cofactor,if_pos rfl,Int.mul_comm (r a)]
    omega

/-- The cofactor vector records the deletion sign relative to the
position in the original ordered list. -/
theorem cofactor_at (before after : List E) (i : E) (nd : (before++i::after).Nodup)
    (f : List E → Int) :
    cofactor (before++i::after) f i = ((-1 : Int)^before.length)*f (before++after) := by
  induction before generalizing f with
  | nil => simp [cofactor]
  | cons a before ih =>
    have no := List.nodup_cons.mp nd
    have ne : i ≠ a := fun h => no.1 (h ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
    simp only [List.cons_append, cofactor, if_neg ne, ih no.2, List.length_cons,
      Int.pow_succ, Int.mul_neg, Int.mul_one, Int.neg_mul]

/-- The signed maximal minors annihilate each original row. -/
theorem signed_minors_kernel (C : E → Nat → Int) (rows : List Nat) (xs : List E)
    (nd : xs.Nodup) (k : Nat) (hk : k ∈ rows) :
    RadonSupport.evaluation xs C (cofactor xs (determinant (rows.map fun k i => C i k))) k = 0 := by
  let r (i : E) := C i k
  let rs := rows.map fun j i => C i j
  have contained : r ∈ rs := List.mem_map.mpr ⟨k,hk,rfl⟩
  have h := determinant_row_repeat r rs contained xs
  change contract r xs (determinant rs)=0 at h
  rw [laplace_cofactor r xs nd] at h
  exact h

/-- Once one square minor is nonzero, the determinant cofactor
orientations on a circuit agree with its dependency signs up to
the single orientation of its span. -/
theorem circuit_minor_orientation (C : E → Nat → Int) (rows : List Nat) (xs : List E)
    (nd : xs.Nodup) (w : E → Int) (circ : RadonSupport.StrictCircuit xs C xs w)
    (covers : ∀ k, k ∈ rows ∨
      ∀ v : E → Int, (∀ j ∈ rows, RadonSupport.evaluation xs C v j=0) →
        RadonSupport.evaluation xs C v k=0)
    (i : E) (hi : i ∈ xs)
    (z : cofactor xs (determinant (rows.map fun k a => C a k)) i ≠ 0) :
    ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ ∀ j,
      a*cofactor xs (determinant (rows.map fun k a => C a k)) j = b*w j := by
  let v := cofactor xs (determinant (rows.map fun k a => C a k))
  have support := cofactor_supported xs (determinant (rows.map fun k a => C a k))
  have null (k : Nat) : RadonSupport.evaluation xs C v k=0 := by
    rcases covers k with h | h
    · exact signed_minors_kernel C rows xs nd k h
    · exact h v (signed_minors_kernel C rows xs nd)
  refine ⟨w i,v i,circ.2.2.1 i hi,z,?_⟩
  intro j
  rw [Int.mul_comm (v i) (w j)]
  exact RadonSupport.strict_circuit_proportional xs C xs w circ v support null i hi j

end Papers.OrientedMinors
