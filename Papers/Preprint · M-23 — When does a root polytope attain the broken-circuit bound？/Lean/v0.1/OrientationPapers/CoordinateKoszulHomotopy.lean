import OrientationPapers.RealAnnihilatorChart

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {d : ℕ}
local notation "Letter" => Fin d
local notation "Exponent" => Letter → ℕ
local notation "Coefficients" => Exponent → List Letter → ℝ

def coordinateDifferential (A : Finset Letter) (f : Coefficients) (a : Exponent) (u : List Letter) : ℝ :=
  ∑ j∈A, if 0<a j then f (exponentPred a j) (j::u) else 0

def multiplyExponent (a : Exponent) (e : Letter) : Exponent :=
  fun j => if j=e then a j+1 else a j

def coordinateDegree (a : Exponent) (u : List Letter) : Exponent :=
  fun j => a j+u.count j

private theorem degree_cons_pred (a : Exponent) (u : List Letter) (j : Letter) (pos : 0<a j) :
    coordinateDegree (exponentPred a j) (j::u)=coordinateDegree a u := by
  funext k
  by_cases h : k=j
  · subst k
    simp only [coordinateDegree,exponentPred,if_true,List.count_cons_self]
    omega
  · simp [coordinateDegree,exponentPred,h,Ne.symm h]

private theorem degree_swap (a : Exponent) (p q : List Letter) (i j : Letter) :
    coordinateDegree a (p++i::j::q)=coordinateDegree a (p++j::i::q) := by
  funext k
  simp [coordinateDegree,List.count_append,List.count_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem degree_permutation (a : Exponent) {u v : List Letter} (h : u.Perm v) :
    coordinateDegree a u=coordinateDegree a v := by
  funext j
  rw [coordinateDegree,coordinateDegree,h.count_eq]

private theorem mul_pred_self (a : Exponent) (j : Letter) (pos : 0<a j) :
    multiplyExponent (exponentPred a j) j=a := by
  funext i
  by_cases h : i=j
  · subst i
    simp only [multiplyExponent,exponentPred,if_true]
    omega
  · simp [multiplyExponent,exponentPred,h]

private theorem pred_mul_self (a : Exponent) (j : Letter) :
    exponentPred (multiplyExponent a j) j=a := by
  funext i
  by_cases h : i=j <;> simp [multiplyExponent,exponentPred,h]

private theorem pred_mul_commute (a : Exponent) (i j : Letter) (h : i≠j) :
    exponentPred (multiplyExponent a i) j=multiplyExponent (exponentPred a j) i := by
  funext k
  by_cases ei : k=i
  · subst k; simp [exponentPred,multiplyExponent,h]
  · by_cases ej : k=j
    · subst k; simp [exponentPred,multiplyExponent,h,Ne.symm h]
    · simp [exponentPred,multiplyExponent,ei,ej]

noncomputable def positivePivot (A : Finset Letter) (m : Exponent) : Option Letter := by
  classical
  exact if h : ∃ j∈A, 0<m j then some h.choose else none

theorem positivePivot_spec (A : Finset Letter) (m : Exponent) (h : ∃ j∈A, 0<m j) :
    ∃ j, positivePivot A m=some j ∧ j∈A ∧ 0<m j := by
  simp only [positivePivot,dif_pos h]
  exact ⟨h.choose,rfl,h.choose_spec⟩

/-- Remove a specified exterior coordinate with its ordinary ordered
deletion sign. Repeated-letter words vanish for alternating coefficients. -/
def retainIfAbsent (j : Letter) (f : List Letter → ℝ) (w : List Letter) : ℝ :=
  if j∈w then 0 else f w

def pivotRemoval (j : Letter) (f : List Letter → ℝ) (w : List Letter) : ℝ :=
  if j∈w then coboundary w (retainIfAbsent j f) else 0

theorem pivotRemoval_absent {j : Letter} {w : List Letter} (h : j∉w) (f : List Letter → ℝ) :
    pivotRemoval j f w=0 := if_neg h

private theorem notmem_sublist' {j : Letter} {u v : List Letter} (h : j∉v) (s : u.Sublist v) :
    j∉u := fun mem => h (s.subset mem)

theorem pivotRemoval_head (j : Letter) (q : List Letter) (outside : j∉q) (f : List Letter → ℝ) :
    pivotRemoval j f (j::q)=f q := by
  rw [pivotRemoval,if_pos List.mem_cons_self,coboundary]
  have z : (fun u => retainIfAbsent j f (j::u))=0 := funext fun u => by simp [retainIfAbsent]
  rw [z]
  have cob (q : List Letter) : coboundary q (0 : List Letter → ℝ)=0 := by
    induction q with
    | nil => rfl
    | cons a q ih => simp [coboundary,ih]
  simp [retainIfAbsent,outside,cob]

theorem pivotRemoval_second (j e : Letter) (q : List Letter) (ne : e≠j) (outside : j∉q)
    (f : List Letter → ℝ) : pivotRemoval j f (e::j::q)= -f (e::q) := by
  rw [pivotRemoval,if_pos (List.mem_cons_of_mem _ List.mem_cons_self),coboundary,coboundary]
  have z : (fun w => retainIfAbsent j f (e::j::w))=0 := funext fun w => by simp [retainIfAbsent]
  rw [z]
  have cob (w : List Letter) : coboundary w (0 : List Letter → ℝ)=0 := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [coboundary,ih]
  simp [retainIfAbsent,outside,cob,Ne.symm ne]

private theorem retainIfAbsent_alt (j : Letter) {f : List Letter → ℝ} (alt : Alternates f) :
    Alternates (retainIfAbsent j f) := by
  intro p a b q
  have same : j∈p++a::b::q ↔ j∈p++b::a::q := by simp [or_comm,or_left_comm]
  by_cases h : j∈p++a::b::q
  · simp [retainIfAbsent,h,same.mp h]
  · simpa [retainIfAbsent,h,mt same.mpr h] using alt p a b q

theorem pivotRemoval_alt (j : Letter) {f : List Letter → ℝ} (alt : Alternates f) :
    Alternates (pivotRemoval j f) := by
  intro p a b q
  have same : j∈p++a::b::q ↔ j∈p++b::a::q := by simp [or_comm,or_left_comm]
  by_cases h : j∈p++a::b::q
  · simpa [pivotRemoval,h,same.mp h] using (retainIfAbsent_alt j alt).coboundary p a b q
  · simp [pivotRemoval,h,mt same.mpr h]

theorem coordinateDifferential_alt (A : Finset Letter) {f : Coefficients}
    (alt : ∀ a, Alternates (f a)) (a : Exponent) :
    Alternates (coordinateDifferential A f a) := by
  intro p i j q
  rw [coordinateDifferential,coordinateDifferential,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : 0<a k
  · simpa [h,List.cons_append] using alt (exponentPred a k) (k::p) i j q
  · simp [h]

/-- In each positive multidegree insert the first chosen active exterior
coordinate and lower its symmetric exponent by one. On coefficients this
is the transpose rule, deleting that coordinate from the test word. -/
noncomputable def coordinateHomotopy (A : Finset Letter) (f : Coefficients)
    (a : Exponent) (w : List Letter) : ℝ :=
  match positivePivot A (coordinateDegree a w) with
  | none => 0
  | some j => pivotRemoval j (f (multiplyExponent a j)) w

theorem coordinateHomotopy_alt (A : Finset Letter) {f : Coefficients}
    (alt : ∀ a, Alternates (f a)) (a : Exponent) :
    Alternates (coordinateHomotopy A f a) := by
  intro p i j w
  simp only [coordinateHomotopy,degree_swap a p w i j]
  cases pick : positivePivot A (coordinateDegree a (p++j::i::w)) with
  | none => simp
  | some j => exact pivotRemoval_alt j (alt (multiplyExponent a j)) p i _ w

private theorem coordinateHomotopy_absent_case (A : Finset Letter) (f : Coefficients)
    (a : Exponent) (w : List Letter) (e : Letter)
    (selected : positivePivot A (coordinateDegree a w)=some e) (mem : e∈A)
    (pos : 0<coordinateDegree a w e) (absent : e∉w) :
    coordinateDifferential A (coordinateHomotopy A f) a w+
      coordinateHomotopy A (coordinateDifferential A f) a w=f a w := by
  have ae : 0<a e := by simpa [coordinateDegree,List.count_eq_zero_of_not_mem absent] using pos
  rw [coordinateHomotopy,selected,pivotRemoval_absent absent,add_zero,coordinateDifferential,
    Finset.sum_eq_single e]
  · rw [if_pos ae,coordinateHomotopy,degree_cons_pred a w e ae,selected,
      pivotRemoval_head e w absent,mul_pred_self a e ae]
  · intro j _ ne
    by_cases aj : 0<a j
    · rw [if_pos aj,coordinateHomotopy,degree_cons_pred a w j aj,selected]
      exact pivotRemoval_absent (by simp [Ne.symm ne,absent]) _
    · simp [aj]
  · exact fun no => (no mem).elim

private theorem coordinateHomotopy_head_case (A : Finset Letter) (f : Coefficients)
    (alt : ∀ a, Alternates (f a)) (a : Exponent) (w : List Letter) (e : Letter)
    (selected : positivePivot A (coordinateDegree a (e::w))=some e) (mem : e∈A)
    (absent : e∉w) :
    coordinateDifferential A (coordinateHomotopy A f) a (e::w)+
      coordinateHomotopy A (coordinateDifferential A f) a (e::w)=f a (e::w) := by
  rw [coordinateHomotopy,selected,pivotRemoval_head e w absent]
  unfold coordinateDifferential
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single e]
  · have next : 0<multiplyExponent a e e := by simp [multiplyExponent]
    rw [if_pos next,pred_mul_self]
    have van : (if 0<a e then coordinateHomotopy A f (exponentPred a e) (e::e::w) else 0)=0 := by
      have doubled := (coordinateHomotopy_alt A alt (exponentPred a e)) [] e e w
      simp only [List.nil_append] at doubled
      have zero : coordinateHomotopy A f (exponentPred a e) (e::e::w)=0 := by linarith
      simp [zero]
    rw [van,zero_add]
  · intro j _ ne
    have jval : multiplyExponent a e j=a j := by simp [multiplyExponent,ne]
    rw [jval]
    by_cases active : 0<a j
    · rw [if_pos active,if_pos active,coordinateHomotopy,degree_cons_pred a (e::w) j active,
        selected,pivotRemoval_second e j w ne absent,pred_mul_commute a e j (Ne.symm ne),neg_add_cancel]
    · simp [active]
  · exact fun no => (no mem).elim

/-- The coordinate Koszul homotopy is the identity on every nonzero
active multidegree. The cancellation is between inserting an active
coordinate and deleting it as the first exterior factor. -/
theorem coordinateKoszul_homotopy (A : Finset Letter) (f : Coefficients)
    (alt : ∀ a, Alternates (f a)) (a : Exponent) (w : List Letter)
    (existsPositive : ∃ j∈A, 0<coordinateDegree a w j) :
    coordinateDifferential A (coordinateHomotopy A f) a w+
      coordinateHomotopy A (coordinateDifferential A f) a w=f a w := by
  classical
  obtain ⟨e,selected,mem,pos⟩ := positivePivot_spec A (coordinateDegree a w) existsPositive
  by_cases absent : e∉w
  · exact coordinateHomotopy_absent_case A f a w e selected mem pos absent
  · let G (w : List Letter) :=
      coordinateDifferential A (coordinateHomotopy A f) a w+
        coordinateHomotopy A (coordinateDifferential A f) a w-f a w
    have altG : Alternates G := by
      intro p i j q
      have u := coordinateDifferential_alt A (coordinateHomotopy_alt A alt) a p i j q
      have v := coordinateHomotopy_alt A (coordinateDifferential_alt A alt) a p i j q
      have w := alt a p i j q
      dsimp [G]
      linarith
    change G w=0
    by_cases simple : w.Nodup
    · obtain ⟨p,q,rfl⟩ := List.append_of_mem (not_not.mp absent)
      have perm : (p++e::q).Perm (e::(p++q)) := by
        exact List.perm_middle
      have rem : e∉p++q := by
        obtain ⟨_,tail,disj⟩ := List.nodup_append.mp simple
        intro h
        rcases List.mem_append.mp h with before | after
        · exact disj e before List.mem_cons_self
        · exact (List.nodup_cons.mp tail).1 after
      have chosen : positivePivot A (coordinateDegree a (e::(p++q)))=some e := by
        rw [← degree_permutation a perm]
        exact selected
      apply (permutation_zero altG perm []).mpr
      simpa [G] using sub_eq_zero.mpr (coordinateHomotopy_head_case A f alt a (p++q) e chosen mem rem)
    · exact altG.repetition simple

end Papers.RealStress
