import OrientationPapers.ShellingCohomology
import OrientationPapers.KoszulMonomials

namespace Papers.SplitKoszulResolution

open ShellingCohomology

variable {E K : Type} [DecidableEq E] [Field K] [CharZero K]

abbrev Words (K E : Type) := List (K × List E)

def evaluate (C : Words K E) (f : List E → K) : K :=
  (C.map fun t => t.1*f t.2).sum

def Equivalent (C D : Words K E) : Prop :=
  ∀ f : List E → K, Alternates f → evaluate C f=evaluate D f

def deleteTerm : K → List E → Words K E
  | _,[] => []
  | a,x::xs => (a,xs)::(deleteTerm (-a) xs).map (fun t => (t.1,x::t.2))

def delete (C : Words K E) : Words K E := C.flatMap fun t => deleteTerm t.1 t.2

private theorem evaluate_append (C D : Words K E) (f : List E → K) :
    evaluate (C++D) f=evaluate C f+evaluate D f := by
  simp [evaluate,List.map_append,List.sum_append]

theorem evaluate_deleteTerm (a : K) (w : List E) (f : List E → K) :
    evaluate (deleteTerm a w) f=a*coboundary w f := by
  induction w generalizing a f with
  | nil => simp [deleteTerm,evaluate,coboundary]
  | cons x w ih =>
    change a*f w+evaluate ((deleteTerm (-a) w).map (fun t => (t.1,x::t.2))) f=_
    have term : evaluate ((deleteTerm (-a) w).map (fun t => (t.1,x::t.2))) f =
        evaluate (deleteTerm (-a) w) (fun t => f (x::t)) := by
      simp [evaluate,List.map_map,Function.comp_def]
    rw [term,ih,coboundary]
    ring

theorem evaluate_delete (C : Words K E) (f : List E → K) :
    evaluate (delete C) f=evaluate C (fun w => coboundary w f) := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [delete,List.flatMap_cons,evaluate_append,evaluate_deleteTerm]
    change a.1*coboundary a.2 f+evaluate (delete C) f=_
    rw [ih]
    rfl

theorem delete_squared (C : Words K E) : Equivalent (delete (delete C)) [] := by
  intro f alt
  rw [evaluate_delete,evaluate_delete]
  simp [evaluate,coboundary_square]

theorem delete_congr {C D : Words K E} (h : Equivalent C D) :
    Equivalent (delete C) (delete D) := by
  intro f alt
  rw [evaluate_delete,evaluate_delete]
  exact h _ alt.coboundary

/-- Fixed exponent vector after moving each active exterior factor
into the symmetric degree. The kernel exterior factors are held
fixed and contribute only a constant sign to deletion. -/
def multidegree (a : E → ℕ) (w : List E) : E → ℕ :=
  KoszulMonomials.totalDegree a w

def exponent (m : E → ℕ) (w : List E) : E → ℕ :=
  KoszulMonomials.complementDegree m w

def Admissible (m : E → ℕ) (r : ℕ) (C : Words K E) : Prop :=
  ∀ t∈C, t.2.Nodup ∧ t.2.length=r ∧ ∀ e∈t.2, 0<m e

theorem exponent_unique (m a : E → ℕ) (w : List E) :
    multidegree a w=m → exponent m w=a := by
  rintro rfl
  exact KoszulMonomials.complement_total a w

theorem exponent_recovers (m : E → ℕ) (w : List E) (nd : w.Nodup)
    (ok : ∀ e∈w, 0<m e) : multidegree (exponent m w) w=m := by
  apply KoszulMonomials.total_complement
  intro e
  by_cases h : e∈w
  · have cap : w.count e≤1 := by
      induction w with
      | nil => simp
      | cons x w ih =>
        obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
        by_cases eq : e=x
        · subst e
          simp [List.count_eq_zero_of_not_mem out]
        · have mem : e∈w := (List.mem_cons.mp h).resolve_left eq
          simpa [eq,Ne.symm eq] using ih tail mem (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    exact cap.trans (ok e h)
  · simp [List.count_eq_zero_of_not_mem h]

/-- The exterior deletion really is the local resolution map:
each deleted coordinate is multiplied into its symmetric exponent. -/
theorem delete_exponent (m : E → ℕ) (p s : List E) (a : E)
    (nd : (p++a::s).Nodup) (ok : ∀ e∈p++a::s, 0<m e) :
    exponent m (p++s)=KoszulMonomials.exponentAdd (exponent m (p++a::s)) a := by
  apply exponent_unique
  rw [multidegree,KoszulMonomials.totalDegree_deletion]
  exact exponent_recovers m _ nd ok

private theorem deleteTerm_sublist (a : K) (w : List E) (t : K × List E)
    (mem : t∈deleteTerm a w) : t.2.Sublist w ∧ t.2.length+1=w.length := by
  induction w generalizing a t with
  | nil => simp [deleteTerm] at mem
  | cons x w ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨w.sublist_cons_self x,by simp⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
      obtain ⟨sub,len⟩ := ih (-a) v hv
      exact ⟨sub.cons_cons x,by simp only [List.length_cons]; omega⟩

theorem delete_admissible (m : E → ℕ) (r : ℕ) {C : Words K E}
    (h : Admissible m (r+1) C) : Admissible m r (delete C) := by
  intro t ht
  obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp ht
  obtain ⟨sub,len⟩ := deleteTerm_sublist v.1 v.2 t mem
  obtain ⟨nd,rk,ok⟩ := h v hv
  exact ⟨nd.sublist sub,by omega,fun e he => ok e (sub.subset he)⟩

def insertTerm (pivot : E) (t : K × List E) : Words K E :=
  if pivot∈t.2 then [] else [(t.1,pivot::t.2)]

def insertVariable (pivot : E) (C : Words K E) : Words K E :=
  C.flatMap (insertTerm pivot)

theorem evaluate_insert (pivot : E) (C : Words K E) (f : List E → K)
    (alt : Alternates f) :
    evaluate (insertVariable pivot C) f=evaluate C (fun w => f (pivot::w)) := by
  induction C with
  | nil => rfl
  | cons t C ih =>
    rw [insertVariable,List.flatMap_cons,evaluate_append]
    change evaluate (insertTerm pivot t) f+evaluate (insertVariable pivot C) f=_
    rw [ih]
    by_cases h : pivot∈t.2
    · have zero := alt.repetition (w := pivot::t.2) (fun nd => (List.nodup_cons.mp nd).1 h)
      simp [insertTerm,evaluate,h,zero]
    · simp [insertTerm,evaluate,h]

theorem insert_admissible (m : E → ℕ) (pivot : E) (hp : 0<m pivot) (r : ℕ) {C : Words K E}
    (h : Admissible m r C) : Admissible m (r+1) (insertVariable pivot C) := by
  intro t ht
  obtain ⟨v,hv,loc⟩ := List.mem_flatMap.mp ht
  obtain ⟨nd,len,ok⟩ := h v hv
  by_cases has : pivot∈v.2
  · simp [insertTerm,has] at loc
  · have eq : t=(v.1,pivot::v.2) := by simpa [insertTerm,has] using loc
    subst t
    refine ⟨List.nodup_cons.mpr ⟨has,nd⟩,by simp [len],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact hp
    · exact ok a tail

/-- The contracting homotopy on each positive multidegree
is a genuine identity on exterior words over the field. -/
theorem splitKoszul_homotopy (pivot : E) (C : Words K E) (f : List E → K)
    (alt : Alternates f) :
    evaluate (delete (insertVariable pivot C)) f+
      evaluate (insertVariable pivot (delete C)) f=evaluate C f := by
  rw [evaluate_delete,evaluate_insert pivot C _ alt.coboundary,evaluate_insert pivot (delete C) _ alt,
    evaluate_delete]
  induction C with
  | nil => simp [evaluate]
  | cons t C ih =>
    simp only [evaluate,List.map_cons,List.sum_cons,coboundary] at ih ⊢
    linear_combination ih

/-- Every cycle of positive multidegree has an explicit primitive
in the resolved local complex, including at the end of a strand. -/
theorem splitKoszul_positive_exact (m : E → ℕ) (pivot : E) (hp : 0<m pivot)
    (r : ℕ) (C : Words K E) (h : Admissible m r C) (cycle : Equivalent (delete C) []) :
    ∃ D, Admissible m (r+1) D ∧ Equivalent (delete D) C := by
  refine ⟨insertVariable pivot C,insert_admissible m pivot hp r h,?_⟩
  intro f alt
  have pref : Alternates (fun w => f (pivot::w)) := fun p => alt (pivot::p)
  have zero := cycle _ pref
  have hom := splitKoszul_homotopy pivot C f alt
  rw [evaluate_insert pivot (delete C) f alt,zero,show evaluate ([] : Words K E) _=0 from rfl,
    add_zero] at hom
  exact hom

/-- In zero multidegree no evaluated exterior factor and no
positive symmetric coordinate survive. The remaining terms are
exactly those belonging to the kernel exterior summand. -/
theorem splitKoszul_zero_support (m : E → ℕ) (hm : ∀ e, m e=0)
    (r : ℕ) (C : Words K E) (h : Admissible m r C) :
    ∀ t∈C, t.2=[] ∧ r=0 ∧ exponent m t.2=fun _ => 0 := by
  intro t ht
  obtain ⟨_,len,ok⟩ := h t ht
  have nil : t.2=[] := by
    cases eq : t.2 with
    | nil => rfl
    | cons a s =>
      have aM := ok a (by simp [eq])
      rw [hm] at aM
      exact (lt_irrefl _ aM).elim
  refine ⟨nil,by simp [nil] at len; exact len.symm,?_⟩
  funext e
  simp [exponent,KoszulMonomials.complementDegree,hm]

end Papers.SplitKoszulResolution
