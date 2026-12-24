import OrientationPapers.RealCircuitEndpoints
import OrientationPapers.ShellingCohomology
import OrientationPapers.OrientedMinors

namespace Papers.RealRadon

open scoped BigOperators

variable {E : Type} [DecidableEq E]

def realContract (r : E → ℝ) : List E → (List E → ℝ) → ℝ
  | [],_ => 0
  | a::s,f => r a*f s-realContract r s (fun t => f (a::t))

theorem realContract_sub (r : E → ℝ) (s : List E) (f g : List E → ℝ) :
    realContract r s (fun t => f t-g t)=realContract r s f-realContract r s g := by
  induction s generalizing f g with
  | nil => simp [realContract]
  | cons a s ih => simp only [realContract,ih]; ring

theorem realContract_scale (r : E → ℝ) (s : List E) (a : ℝ) (f : List E → ℝ) :
    realContract r s (fun t => a*f t)=a*realContract r s f := by
  induction s generalizing f with
  | nil => simp [realContract]
  | cons a s ih => simp only [realContract,ih]; ring

theorem realContract_zero (r : E → ℝ) (s : List E) :
    realContract r s (fun _ => 0)=0 := by
  induction s <;> simp_all [realContract]

theorem realContract_anticommute (r u : E → ℝ) (s : List E) (f : List E → ℝ) :
    realContract r s (fun t => realContract u t f)+realContract u s (fun t => realContract r t f)=0 := by
  induction s generalizing f with
  | nil => simp [realContract]
  | cons a s ih =>
    change r a*realContract u s f-
      realContract r s (fun t => u a*f t-realContract u t (fun z => f (a::z)))+
      (u a*realContract r s f-
      realContract u s (fun t => r a*f t-realContract r t (fun z => f (a::z))))=0
    rw [realContract_sub,realContract_sub,realContract_scale,realContract_scale]
    linear_combination ih (fun z => f (a::z))

def realListDet : List (E → ℝ) → List E → ℝ
  | [],s => if s.isEmpty then 1 else 0
  | r::R,s => realContract r s (realListDet R)

theorem realListDet_repeat_row (r : E → ℝ) (R : List (E → ℝ)) (h : r∈R) (cols : List E) :
    realListDet (r::R) cols=0 := by
  induction R generalizing cols with
  | nil => simp at h
  | cons a R ih =>
    rcases List.mem_cons.mp h with eq | tail
    · subst a
      have h := realContract_anticommute r r cols (realListDet R)
      change realContract r cols (fun s => realContract r s (realListDet R))=0
      linarith
    · have h := realContract_anticommute r a cols (realListDet R)
      have zero : (fun s => realContract r s (realListDet R))=(fun _ => 0) := funext (ih tail)
      rw [zero,realContract_zero,add_zero] at h
      exact h

theorem realContract_alternates (r : E → ℝ) {f : List E → ℝ}
    (alt : ShellingCohomology.Alternates f) :
    ShellingCohomology.Alternates (fun s => realContract r s f) := by
  have head (a b : E) (s : List E) :
      realContract r (a::b::s) f+realContract r (b::a::s) f=0 := by
    have lin (g h : List E → ℝ) :
        realContract r s (fun z => g z+h z)=realContract r s g+realContract r s h := by
      induction s generalizing g h with
      | nil => simp [realContract]
      | cons a s ih => simp only [realContract,ih]; ring
    have h := lin (fun z => f (a::b::z)) (fun z => f (b::a::z))
    rw [show (fun z => f (a::b::z)+f (b::a::z))=(fun _ => 0) from funext (alt [] a b),
      realContract_zero] at h
    simp only [realContract]
    linear_combination -h
  intro p a b s
  induction p generalizing f with
  | nil => exact head a b s
  | cons e p ih =>
    have prefix : ShellingCohomology.Alternates (fun t => f (e::t)) := fun q => alt (e::q)
    have pTerm := alt p a b s
    have tTerm := ih prefix
    simp only [List.cons_append,realContract]
    linear_combination r e*pTerm-tTerm

theorem realListDet_alternates (R : List (E → ℝ)) :
    ShellingCohomology.Alternates (realListDet R) := by
  induction R with
  | nil => intro p a b s; cases p <;> simp [realListDet]
  | cons r R ih => exact realContract_alternates r ih

theorem realListDet_wrong_length (R : List (E → ℝ)) (L : List E) (bad : R.length≠L.length) :
    realListDet R L=0 := by
  induction R generalizing L with
  | nil => cases L <;> simp_all [realListDet]
  | cons r R ih =>
    have enough (T : List E) (len : T.length+1=L.length) : realListDet R T=0 := ih T (by simp at bad; omega)
    have all (L p : List E) (len : p.length+L.length≠R.length+1) :
        realContract r L (fun T => realListDet R (p++T))=0 := by
      induction L generalizing p with
      | nil => rfl
      | cons a L ihL =>
        change r a*realListDet R (p++L)-realContract r L (fun t => realListDet R (p++a::t))=0
        have head : realListDet R (p++L)=0 := ih _ (by simp at len ⊢; omega)
        have tail := ihL (p++[a]) (by simp only [List.length_append,List.length_singleton,List.length_cons] at len ⊢; omega)
        simpa [List.append_assoc,head] using congrArg (fun x => 0-x) tail
    exact all L [] (by simpa [eq_comm] using bad)

def realCofactor : List E → (List E → ℝ) → E → ℝ
  | [],_,_ => 0
  | a::s,f,i => if i=a then f s else -realCofactor s (fun w => f (a::w)) i

theorem realCofactor_outside (L : List E) (f : List E → ℝ) (i : E) (h : i∉L) :
    realCofactor L f i=0 := by
  induction L generalizing f with
  | nil => rfl
  | cons a s ih =>
    have ne : i≠a := fun e => h (e.symm ▸ List.mem_cons_self)
    have tail : i∉s := fun hi => h (List.mem_cons_of_mem _ hi)
    simp [realCofactor,ne,ih _ tail]

theorem realCofactor_split (L R : List E) (a : E) (nd : (L++a::R).Nodup)
    (f : List E → ℝ) :
    realCofactor (L++a::R) f a=(-1 : ℝ)^L.length*f (L++R) := by
  induction L generalizing f with
  | nil => simp [realCofactor]
  | cons b L ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have ne : a≠b := fun e => no (e ▸ List.mem_append.mpr (.inr List.mem_cons_self))
    simp only [List.cons_append,realCofactor,if_neg ne,ih tail,List.length_cons,pow_succ]
    ring

theorem realLaplace (r : E → ℝ) (L : List E) (nd : L.Nodup) (f : List E → ℝ) :
    realContract r L f=(L.map fun i => realCofactor L f i*r i).sum := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    rw [realContract,ih tail]
    have terms :
        L.map (fun i => realCofactor (a::L) f i*r i)=
        L.map (fun i => -(realCofactor L (fun t => f (a::t)) i*r i)) := by
      apply List.map_congr_left
      intro i hi
      have ne : i≠a := fun e => outside (e ▸ hi)
      simp [realCofactor,ne,neg_mul]
    have negSum (xs : List E) (g : E → ℝ) : (xs.map fun x => -g x).sum=-(xs.map g).sum := by
      induction xs <;> simp_all <;> ring
    simp only [List.map_cons,List.sum_cons,realCofactor,if_pos rfl]
    rw [terms,negSum]
    ring

private theorem listSum_toFinset {A : Type} [DecidableEq A] (L : List A) (nd : L.Nodup) (f : A → ℝ) :
    (L.map f).sum=∑ a∈L.toFinset,f a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp nd
    simp [ih unique,Finset.sum_insert,show a∉L.toFinset by simpa using no]

def coordinateRows {d : ℕ} (C : E → Fin d → ℝ) : List (E → ℝ) :=
  (List.finRange d).map fun k e => C e k

def realSignedMinors {d : ℕ} (C : E → Fin d → ℝ) (L : List E) : E → ℝ :=
  realCofactor L (realListDet (coordinateRows C))

/-- The signed maximal minors give an actual real kernel vector
for the columns of the enlarged word. -/
theorem realSignedMinors_kernel {d n : ℕ} (C : Fin n → Fin d → ℝ) (L : List (Fin n)) (nd : L.Nodup) :
    weightSupport (realSignedMinors C L)⊆L.toFinset ∧ combination C (realSignedMinors C L)=0 := by
  classical
  have sup : weightSupport (realSignedMinors C L)⊆L.toFinset := by
    intro j hj
    by_contra no
    exact (mem_weightSupport _ _).mp hj (realCofactor_outside L _ j (by simpa using no))
  refine ⟨sup,?_⟩
  funext k
  let row (i : Fin n) := C i k
  have rowIn : row∈coordinateRows C := List.mem_map.mpr ⟨k,by simp,rfl⟩
  have z := realListDet_repeat_row row (coordinateRows C) rowIn L
  change realContract row L (realListDet (coordinateRows C))=0 at z
  rw [realLaplace _ _ nd,listSum_toFinset _ nd] at z
  change (∑ j, realSignedMinors C L j • C j) k=0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ L.toFinset) ?_]
  · exact z
  · intro j _ notin
    have e : realSignedMinors C L j=0 := by
      by_contra h
      exact notin (sup ((mem_weightSupport _ _).mpr h))
    simp [e]

def realOrientation (x : ℝ) : Int :=
  if 0<x then 1 else if x<0 then -1 else 0

theorem realOrientation_neg (x : ℝ) : realOrientation (-x)=-realOrientation x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [realOrientation,h,show ¬0<x by linarith]
  · simp [realOrientation]
  · simp [realOrientation,h,show ¬x<0 by linarith]

theorem realOrientation_pow_neg_one (n : ℕ) (x : ℝ) :
    realOrientation ((-1 : ℝ)^n*x)=(-1 : Int)^n*realOrientation x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show (-1 : ℝ)^n*(-1)*x= -((-1 : ℝ)^n*x) by ring,
      realOrientation_neg,ih]
    ring

theorem realOrientation_opposite {x y : ℝ} (opposite : x*y<0) :
    realOrientation x+realOrientation y=0 := by
  rcases mul_neg_iff.mp opposite with ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp [realOrientation,a,b,show ¬x<0 → ¬x<0 by tauto] <;> split <;> linarith

end Papers.RealRadon
