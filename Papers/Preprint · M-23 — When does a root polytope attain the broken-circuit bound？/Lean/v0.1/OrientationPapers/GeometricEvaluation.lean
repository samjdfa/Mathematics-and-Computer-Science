import OrientationPapers.IndicatorRelation
import OrientationPapers.RootLatticePoints

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.OrientedMinors Papers.ExteriorBoundary

variable {E : Type} [DecidableEq E]

def InGeneratedCone (C : E → Nat → Int) (q : Nat → Int) (labels : List E) : Prop :=
  ∃ d x, InFiber labels C q d x

noncomputable def orientedConeValue (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (labels : List E) : Int := by
  classical
  exact if InGeneratedCone C q labels then
    orientationSign (determinant (rows.map fun k i => C i k) labels) else 0

private theorem evaluation_split_zero (p s : List E) (a : E) (C : E → Nat → Int)
    (x : E → Int) (zero : x a=0) (k : Nat) :
    evaluation (p++a::s) C x k=evaluation (p++s) C x k := by
  simp [evaluation,List.map_append,List.sum_append,zero]

theorem member_split {A : Type} (xs : List A) (a : A) (ha : a∈xs) :
    ∃ p s, xs=p++a::s := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨[],xs,rfl⟩
    · obtain ⟨p,s,e⟩ := ih ht
      exact ⟨b::p,s,by simp [e]⟩

private theorem support_split {a : E} {p s : List E} (x : E → Int)
    (h : Supported (p++a::s) x) (zero : x a=0) : Supported (p++s) x := by
  intro i hi
  by_cases e : i=a
  · simpa [e] using zero
  · apply h i
    simpa only [List.mem_append,List.mem_cons,e,false_or] using hi

theorem deletion_contains_iff (C : E → Nat → Int) (q : Nat → Int)
    (p s : List E) (a : E) (distinct : (p++a::s).Nodup) :
    DeletionContains (p++a::s) C q a ↔ InGeneratedCone C q (p++s) := by
  constructor
  · rintro ⟨d,x,h,z⟩
    exact ⟨d,x,h.1,support_split x h.2.1 z,h.2.2.1,fun k =>
      (evaluation_split_zero p s a C x z k).symm.trans (h.2.2.2 k)⟩
  · rintro ⟨d,x,h⟩
    have parts := Papers.Graph.nodup_parts distinct
    have aNot : a∉p++s := by
      intro mem
      rcases List.mem_append.mp mem with left | right
      · exact parts.2.2 a left List.mem_cons_self
      · exact (List.nodup_cons.mp parts.2.1).1 right
    have z := h.2.1 a aNot
    refine ⟨d,x,⟨h.1,?_ ,h.2.2.1,fun k => (evaluation_split_zero p s a C x z k).trans (h.2.2.2 k)⟩,z⟩
    intro i hi
    apply h.2.1 i
    intro hmem
    apply hi
    rcases List.mem_append.mp hmem with left | right
    · exact List.mem_append.mpr (.inl left)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ right))

private theorem orientation_sign_factor (n : Nat) (z : Int) :
    orientationSign ((-1 : Int)^n*z)=(-1 : Int)^n*orientationSign z := by
  have sign_neg (z : Int) : orientationSign (-z)= -orientationSign z := by
    by_cases hp : 0<z
    · simp [orientationSign,hp,show ¬0 < -z by omega,show -z<0 by omega]
    · by_cases hn : z<0
      · simp [orientationSign,hp,hn,show 0 < -z by omega]
      · have e : z=0 := by omega
        simp [orientationSign,e]
  induction n with
  | zero => simp
  | succ n ih => simpa only [Int.pow_succ,Int.mul_neg,Int.mul_one,Int.neg_mul,sign_neg] using congrArg Neg.neg ih

private theorem boundary_as_cofactors (f : List E → Int) (xs : List E) (nd : xs.Nodup) :
    boundary xs f=(xs.map (cofactor xs f)).sum := by
  have h : boundary xs f=contract (fun _ => 1) xs f := by
    induction xs generalizing f with
    | nil => rfl
    | cons a xs ih => simp [boundary,contract,ih]
  rw [h,laplace_cofactor _ _ nd]
  simp

private theorem cofactor_oriented_value (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (U : List E) (nd : U.Nodup) (a : E) (ha : a∈U) :
    cofactor U (orientedConeValue C rows q) a =
      if DeletionContains U C q a then
        orientationSign (cofactor U (determinant (rows.map fun k i => C i k)) a) else 0 := by
  classical
  obtain ⟨p,s,eq⟩ := member_split U a ha
  subst U
  rw [cofactor_at _ _ _ nd,cofactor_at _ _ _ nd,deletion_contains_iff C q p s a nd]
  by_cases h : InGeneratedCone C q (p++s)
  · rw [if_pos h,orientedConeValue,if_pos h,orientation_sign_factor]
  · simp [orientedConeValue,h]

/-- The geometric indicator itself kills the full deletion
relation on a list of distinct circuit-extension columns. -/
theorem orientedConeValue_boundary (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (U : List E) (nd : U.Nodup) (w : E → Int)
    (wS : Supported U w) (wNull : ∀ k, evaluation U C w k=0)
    (positive : ∃ i, 0<w i) (negative : ∃ i, w i<0)
    (generic : FiberGeneric U C q)
    (covers : ∀ u, (∀ k∈rows, evaluation U C u k=0) → ∀ k, evaluation U C u k=0) :
    boundary U (orientedConeValue C rows q)=0 := by
  classical
  rw [boundary_as_cofactors _ _ nd]
  rw [List.map_congr_left (cofactor_oriented_value C rows q U nd)]
  exact determinant_indicator_full U C rows q nd w wNull wS positive negative generic covers

/-- Cofactor terms at labels outside the original circuit vanish.
The statement also holds when there is no cone point in the union. -/
theorem orientedConeValue_cofactor_zero (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (U : List E) (nd : U.Nodup) (w : E → Int)
    (wS : Supported U w) (wNull : ∀ k, evaluation U C w k=0)
    (positive : ∃ i, 0<w i) (generic : FiberGeneric U C q)
    (a : E) (ha : a∈U) (zero : w a=0) :
    cofactor U (orientedConeValue C rows q) a=0 := by
  rw [cofactor_oriented_value C rows q U nd a ha]
  exact if_neg (zero_relation_deletion U C q w wNull wS positive generic a ha zero)

theorem evaluation_extend_supported (A B : List E) (C : E → Nat → Int)
    (w : E → Int) (ndA : A.Nodup) (ndB : B.Nodup) (ws : Supported A w)
    (inside : ∀ a∈A, a∈B) (k : Nat) : evaluation A C w k=evaluation B C w k := by
  classical
  let active := B.filter fun a => decide (a∈A)
  have same (a : E) : a∈A ↔ a∈active := by
    simpa [active,List.mem_filter] using
      (show a∈A ↔ a∈B ∧ a∈A from ⟨fun h => ⟨inside a h,h⟩,And.right⟩)
  have perm := Papers.GraphSupportRule.perm_of_same_members A active ndA (ndB.filter _) same
  have eq := Papers.GraphSupportRule.int_sum_perm (perm.map fun i => w i*C i k)
  have trim (Z : List E) : evaluation (Z.filter fun i => decide (i∈A)) C w k=evaluation Z C w k := by
    induction Z with
    | nil => rfl
    | cons a Z ih =>
      by_cases h : a∈A
      · simp [List.filter_cons,h,evaluation] at ih ⊢
        simpa only [ih]
      · simp [List.filter_cons,h,evaluation,ws a h] at ih ⊢
        exact ih
  exact eq.trans (trim B)

theorem orientation_value_alt (C : E → Nat → Int) (rows : List Nat) (q : Nat → Int) :
    Alternating (orientedConeValue C rows q) := by
  classical
  let D := determinant (rows.map fun k i => C i k)
  have alt : Alternating D := determinant_alternating _
  constructor
  · intro p a b s
    let X := p++a::b::s
    let Y := p++b::a::s
    have perm : X.Perm Y := (List.Perm.swap b a s).append_left p
    have same : InGeneratedCone C q X ↔ InGeneratedCone C q Y := by
      have pass {U V : List E} (pm : U.Perm V) : InGeneratedCone C q U → InGeneratedCone C q V := by
        rintro ⟨d,w,hs⟩
        refine ⟨d,w,hs.1,fun i hi => hs.2.1 i (fun h => hi (pm.mem_iff.mp h)),hs.2.2.1,?_⟩
        intro k
        have e := Papers.GraphSupportRule.int_sum_perm (pm.map fun i => w i*C i k)
        exact e.symm.trans (hs.2.2.2 k)
      exact ⟨pass perm,pass perm.symm⟩
    have detEq : D X= -D Y := by have h := alt.1 p a b s; change D X+D Y=0 at h; omega
    by_cases inside : InGeneratedCone C q X
    · change orientedConeValue C rows q X+orientedConeValue C rows q Y=0
      rw [orientedConeValue,orientedConeValue,if_pos inside,if_pos (same.mp inside)]
      change orientationSign (D X)+orientationSign (D Y)=0
      rw [detEq]
      have e : orientationSign (-D Y)= -orientationSign (D Y) := by
        simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.neg_one_mul] using
          orientation_sign_factor 1 (D Y)
      omega
    · have noY := fun h => inside (same.mpr h)
      change orientedConeValue C rows q X+orientedConeValue C rows q Y=0
      simp [orientedConeValue,inside,noY]
  · intro p a s
    simp [orientedConeValue,alt.2 p a s,orientationSign]

theorem boundary_zero_when_deletions_zero (B : List E) (f : List E → Int)
    (zero : ∀ p a s, B=p++a::s → f (p++s)=0) : boundary B f=0 := by
  induction B generalizing f with
  | nil => rfl
  | cons a B ih =>
    rw [boundary,zero [] a B rfl,ih (fun s => f (a::s))]
    · rfl
    · intro p b s eq
      exact zero (a::p) b s (by simp [eq])

private theorem insert_nodup (p s : List E) (a : E)
    (nd : (p++s).Nodup) (absent : a∉p++s) : (p++a::s).Nodup := by
  have parts := Papers.Graph.nodup_parts nd
  apply Papers.Graph.append_nd p (a::s) parts.1
  · exact List.nodup_cons.mpr ⟨fun h => absent (List.mem_append.mpr (.inr h)),parts.2.1⟩
  · intro x hx hh
    rcases List.mem_cons.mp hh with rfl | body
    · exact absent (List.mem_append.mpr (.inl hx))
    · exact parts.2.2 x hx body

/-- If the attached circuit word repeats a column, every surviving
term contains the whole circuit. Duplicate terms vanish by
alternation and surviving terms by actual column dependence. -/
theorem orientedConeValue_overlap (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (p B s : List E) (BN : B.Nodup) (w : E → Int)
    (ws : Supported B w) (wn : ∀ k, evaluation B C w k=0)
    (nonzero : ∃ i∈B, w i≠0) (repeat : ¬ (p++B++s).Nodup) :
    boundary B (fun J => orientedConeValue C rows q (p++J++s))=0 := by
  apply boundary_zero_when_deletions_zero
  intro l a r split
  let U := p++(l++r)++s
  let D := determinant (rows.map fun k i => C i k)
  have z : D U=0 := by
    by_cases nd : U.Nodup
    · have a_in : a∈U := by
        by_contra no
        have uND : ((p++l)++(r++s)).Nodup := by simpa [U,List.append_assoc] using nd
        have notIn : a∉(p++l)++(r++s) := by simpa [U,List.append_assoc] using no
        apply repeat
        rw [split]
        simpa only [List.append_assoc,List.cons_append] using insert_nodup (p++l) (r++s) a uND notIn
      have contained (i : E) (hi : i∈B) : i∈U := by
        rw [split,List.mem_append,List.mem_cons] at hi
        rcases hi with left | rfl | right
        · simp [U,left]
        · exact a_in
        · simp [U,right]
      obtain ⟨i,hi,wi⟩ := nonzero
      apply determinant_zero_of_dependence _ U nd w i (contained i hi) wi
      intro row hr
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      change evaluation U C w k=0
      exact (evaluation_extend_supported B U C w BN nd ws contained k).symm.trans (wn k)
    · have alt := determinant_alternating (rows.map fun k i => C i k)
      exact Papers.FaceQuotientBoundary.alternating_zero_duplicate D alt.1 alt.2 U nd
  change orientedConeValue C rows q U=0
  simp [orientedConeValue,show determinant (rows.map fun k i => C i k) U=0 from z,orientationSign]

private theorem supported_in_union (w : E → Int) (A B : List E)
    (ws : Supported A w) (inside : ∀ i∈A, i∈B) : Supported B w :=
  fun i hi => ws i (fun ha => hi (inside i ha))

/-- In a distinct attached word the exterior deletions have
zero cofactor value. The full boundary identity therefore reduces
exactly to the attached circuit boundary. -/
theorem orientedConeValue_attached (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (p B s : List E) (BN : B.Nodup) (w : E → Int)
    (ws : Supported B w) (wn : ∀ k, evaluation B C w k=0)
    (positive : ∃ i, 0<w i) (negative : ∃ i, w i<0) (nd : (p++B++s).Nodup)
    (generic : FiberGeneric (p++B++s) C q)
    (covers : ∀ u, (∀ k∈rows, evaluation (p++B++s) C u k=0) →
      ∀ k, evaluation (p++B++s) C u k=0) :
    boundary B (fun J => orientedConeValue C rows q (p++J++s))=0 := by
  let U := p++B++s
  let f := orientedConeValue C rows q
  have bin (i : E) (hi : i∈B) : i∈U := by simp [U,hi]
  have wS := supported_in_union w B U ws bin
  have wNull (k : Nat) : evaluation U C w k=0 :=
    (evaluation_extend_supported B U C w BN nd ws bin k).symm.trans (wn k)
  have full := orientedConeValue_boundary C rows q U nd w wS wNull positive negative generic covers
  have parts := Papers.Graph.nodup_parts nd
  have separate := Papers.Graph.nodup_parts parts.1
  have zero (a : E) (ha : a∈U) (out : a∉B) :=
    orientedConeValue_cofactor_zero C rows q U nd w wS wNull positive generic a ha (ws a out)
  have first : boundary p (fun J => f (J++B++s))=0 := by
    apply boundary_zero_when_deletions_zero
    intro l a r split
    have ap : a∈p := by simp [split]
    have aU : a∈U := by simp [U,ap]
    have out : a∉B := fun h => separate.2.2 a ap h
    have eq : U=l++a::(r++B++s) := by simp [U,split,List.append_assoc]
    have cof := cofactor_at l (r++B++s) a (eq ▸ nd) f
    rw [← eq,zero a aU out] at cof
    have product : (-1 : Int)^l.length*f ((l++r)++B++s)=0 := by
      simpa only [List.append_assoc] using cof.symm
    exact (Int.mul_eq_zero.mp product).resolve_left (by simp)
  have last : boundary s (fun J => f (p++B++J))=0 := by
    apply boundary_zero_when_deletions_zero
    intro l a r split
    have ap : a∈s := by simp [split]
    have aU : a∈U := by simp [U,ap]
    have out : a∉B := fun h => parts.2.2 a (List.mem_append.mpr (.inr h)) ap
    have eq : U=(p++B++l)++a::r := by simp [U,split,List.append_assoc]
    have cof := cofactor_at (p++B++l) r a (eq ▸ nd) f
    rw [← eq,zero a aU out] at cof
    have product : (-1 : Int)^(p++B++l).length*f (p++B++(l++r))=0 := by
      simpa only [List.append_assoc] using cof.symm
    exact (Int.mul_eq_zero.mp product).resolve_left (by simp)
  change boundary ((p++B)++s) f=0 at full
  rw [boundary_append (p++B) s,boundary_append p B,first,last,Int.mul_zero,Int.add_zero,Int.zero_add] at full
  exact (Int.mul_eq_zero.mp full).resolve_left (by simp)

/-- A strictly positive row forces a supported nonzero dependence
to have both signs. -/
theorem dependence_has_both_signs (C : E → Nat → Int) (B : List E) (w : E → Int)
    (k : Nat) (row : ∀ i∈B, 0<C i k) (zero : evaluation B C w k=0)
    (nonzero : ∃ i∈B, w i≠0) : (∃ i, 0<w i) ∧ (∃ i, w i<0) := by
  have sum_positive (L : List E) (g : E → Int) (nn : ∀ i∈L, 0≤g i)
      (somePositive : ∃ i∈L, 0<g i) : 0<(L.map g).sum := by
    induction L with
    | nil => simp at somePositive
    | cons a L ih =>
      obtain ⟨i,hi,gi⟩ := somePositive
      have rest (j : E) (hj : j∈L) := nn j (List.mem_cons_of_mem _ hj)
      rcases List.mem_cons.mp hi with rfl | later
      · have s0 : 0≤(L.map g).sum := by
          clear ih
          induction L with
          | nil => rfl
          | cons x xs step =>
            simp only [List.map_cons,List.sum_cons]
            exact Int.add_nonneg (rest x List.mem_cons_self)
              (step (fun y hy => rest y (List.mem_cons_of_mem _ hy)))
        simpa only [List.map_cons,List.sum_cons] using Int.add_pos_of_pos_of_nonneg gi s0
      · exact Int.add_pos_of_nonneg_of_pos (nn a List.mem_cons_self) (ih rest ⟨i,later,gi⟩)
  obtain ⟨a,ha,an⟩ := nonzero
  constructor
  · by_contra! none
    have pos := sum_positive B (fun i => -(w i*C i k))
      (fun i hi => by have h := Int.mul_nonpos_of_nonpos_of_nonneg (none i) (row i hi).le; omega)
      ⟨a,ha,by have h := Int.mul_neg_of_neg_of_pos (show w a<0 by have := none a; omega) (row a ha); omega⟩
    have negSum (L : List E) : (L.map fun i => -(w i*C i k)).sum= -evaluation L C w k := by
      induction L with
      | nil => rfl
      | cons i L ih => simp only [List.map_cons,List.sum_cons,evaluation] at ih ⊢; omega
    rw [negSum,zero] at pos
    omega
  · by_contra! none
    have pos := sum_positive B (fun i => w i*C i k)
      (fun i hi => Int.mul_nonneg (none i) (row i hi).le)
      ⟨a,ha,Int.mul_pos (by have := none a; omega) (row a ha)⟩
    change 0<evaluation B C w k at pos
    omega

/-- The geometric evaluation descends for the actual circuit
relations at a generic point of a coordinate chart. -/
theorem orientedConeValue_descends (C : E → Nat → Int) (rows : List Nat) (q : Nat → Int)
    (circuit : List E → Prop)
    (models : ∀ B, circuit B → B.Nodup ∧ ∃ w, StrictCircuit B C B w)
    (positiveRow : ∃ k, ∀ i, 0<C i k)
    (generic : ∀ p B s, circuit B → (p++B++s).Nodup → FiberGeneric (p++B++s) C q)
    (covers : ∀ p B s, circuit B → (p++B++s).Nodup → ∀ u,
      (∀ k∈rows, evaluation (p++B++s) C u k=0) → ∀ k, evaluation (p++B++s) C u k=0) :
    Papers.FaceQuotientBoundary.Descends circuit (orientedConeValue C rows q) := by
  have alt := orientation_value_alt C rows q
  refine ⟨alt.1,alt.2,?_⟩
  intro p B s circ
  obtain ⟨BN,w,hw⟩ := models B circ
  have nz : ∃ i∈B, w i≠0 := by
    cases B with
    | nil => exact False.elim (hw.1 rfl)
    | cons a t => exact ⟨a,List.mem_cons_self,hw.2.2.1 a List.mem_cons_self⟩
  by_cases nd : (p++B++s).Nodup
  · obtain ⟨k,pos⟩ := positiveRow
    obtain ⟨wp,wm⟩ := dependence_has_both_signs C B w k (fun i _ => pos i) (hw.2.2.2.1 k) nz
    exact orientedConeValue_attached C rows q p B s BN w hw.2.1 hw.2.2.2.1 wp wm nd
      (generic p B s circ nd) (covers p B s circ nd)
  · exact orientedConeValue_overlap C rows q p B s BN w hw.2.1 hw.2.2.2.1 nz nd

end Papers.ConeIndicators
