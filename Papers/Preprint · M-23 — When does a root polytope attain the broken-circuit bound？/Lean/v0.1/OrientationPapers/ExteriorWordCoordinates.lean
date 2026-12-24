import OrientationPapers.NBCCoordinates
import OrientationPapers.ShellingCohomology

namespace Papers.ShellingCohomology

open Papers.BrokenCircuit

variable {n : ℕ} {K : Type} [Field K] [CharZero K]

def inversions : List (Fin n) → ℕ
  | [] => 0
  | a::L => (L.filter fun b => decide (b<a)).length+inversions L

private theorem inversions_zero_of_sorted (L : List (Fin n)) (sorted : L.Pairwise (·<·)) :
    inversions L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨later,tail⟩ := List.pairwise_cons.mp sorted
    have empty : L.filter (fun b => decide (b<a))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨hb,ba⟩ := List.mem_filter.mp hb
      exact (not_lt_of_ge (later b hb).le) (of_decide_eq_true ba)
    simp [inversions,empty,ih tail]

private theorem inversions_swap (p : List (Fin n)) (a b : Fin n) (s : List (Fin n))
    (lt : a<b) : inversions (p++b::a::s)=inversions (p++a::b::s)+1 := by
  have same (r : Fin n) :
      ((p++a::b::s).filter fun j => decide (j<r)).length =
        ((p++b::a::s).filter fun j => decide (j<r)).length := by
    simp only [List.filter_append,List.length_append]
    by_cases ha : a<r <;> by_cases hb : b<r <;> simp [ha,hb,Nat.add_comm]
  induction p with
  | nil =>
    simp [inversions,lt,show ¬b<a from not_lt_of_ge lt.le]
    omega
  | cons x p ih =>
    simp only [List.cons_append,inversions]
    have q :
        ((p++a::b::s).filter fun j => decide (j<x)).length =
        ((p++b::a::s).filter fun j => decide (j<x)).length := by
      simp only [List.filter_append,List.length_append]
      by_cases ha : a<x <;> by_cases hb : b<x <;> simp [ha,hb,Nat.add_comm]
    omega

def faceWord (F : Finset (Fin n)) : List (Fin n) := orderWord F.toList

theorem faceWord_nodup (F : Finset (Fin n)) : (faceWord F).Nodup :=
  (orderWord_perm _).nodup_iff.mp (Finset.nodup_toList F)

theorem faceWord_length (F : Finset (Fin n)) : (faceWord F).length=F.card :=
  (orderWord_perm _).length_eq.symm.trans (Finset.length_toList F)

theorem faceWord_set (F : Finset (Fin n)) : (faceWord F).toFinset=F := by
  ext a
  simp only [List.mem_toFinset]
  exact (orderWord_perm _).mem_iff.symm.trans Finset.mem_toList

theorem permutation_zero {f : List (Fin n) → K} (alt : Alternates f)
    {L M : List (Fin n)} (perm : L.Perm M) (p : List (Fin n)) :
    f (p++L)=0 ↔ f (p++M)=0 := by
  induction perm generalizing p with
  | nil => rfl
  | cons a _ ih =>
    simpa [List.append_assoc] using ih (p++[a])
  | swap a b s =>
    have h := alt p a b s
    constructor <;> intro e <;> rw [e] at h <;> simpa using h
  | trans _ _ first second => exact (first p).trans (second p)

abbrev ExteriorFace (X : Finset (Fin n) → Prop) (i : ℕ) :=
  {F : Finset (Fin n) // F.card=i ∧ X F}

noncomputable def extendExterior (X : Finset (Fin n) → Prop) (i : ℕ)
    (c : ExteriorFace X i → K) (L : List (Fin n)) : K :=
  if h : L.Nodup ∧ L.length=i ∧ X L.toFinset then
    (-1 : K)^inversions L*c ⟨L.toFinset,(List.toFinset_card_of_nodup h.1).trans h.2.1,h.2.2⟩
  else 0

theorem extendExterior_cochain (X : Finset (Fin n) → Prop) (i : ℕ)
    (c : ExteriorFace X i → K) : Cochain X i (extendExterior X i c) := by
  classical
  refine ⟨?_ ,?_⟩
  · intro p a b s
    let L := p++a::b::s
    let M := p++b::a::s
    have perm : L.Perm M := by
      exact (List.Perm.swap b a s).append_left p
    have eq : L.toFinset=M.toFinset := by ext j; simpa using perm.mem_iff
    have cond : (L.Nodup ∧ L.length=i ∧ X L.toFinset) ↔
        (M.Nodup ∧ M.length=i ∧ X M.toFinset) := by
      rw [perm.nodup_iff,perm.length_eq,eq]
    by_cases yes : L.Nodup ∧ L.length=i ∧ X L.toFinset
    · have my := cond.mp yes
      change extendExterior X i c L+extendExterior X i c M=0
      rw [extendExterior,dif_pos yes,extendExterior,dif_pos my]
      have inputs : (⟨L.toFinset,(List.toFinset_card_of_nodup yes.1).trans yes.2.1,yes.2.2⟩ : ExteriorFace X i)=
          ⟨M.toFinset,(List.toFinset_card_of_nodup my.1).trans my.2.1,my.2.2⟩ := Subtype.ext eq
      rw [inputs]
      have ne : a≠b := by
        intro e
        subst b
        have tail := (List.nodup_append.mp yes.1).2.1
        exact (List.nodup_cons.mp tail).1 List.mem_cons_self
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [inversions_swap p a b s lt,pow_succ]
        ring
      · rw [inversions_swap p b a s gt,pow_succ]
        ring
    · have my : ¬(M.Nodup ∧ M.length=i ∧ X M.toFinset) := fun h => yes (cond.mpr h)
      change extendExterior X i c L+extendExterior X i c M=0
      simp [extendExterior,yes,my]
  · intro L h
    rcases h with len | no <;> simp [extendExterior,len,no]

theorem extendExterior_recovers (X : Finset (Fin n) → Prop) (i : ℕ)
    (c : ExteriorFace X i → K) (F : ExteriorFace X i) :
    extendExterior X i c (faceWord F.val)=c F := by
  classical
  have good : (faceWord F.val).Nodup ∧ (faceWord F.val).length=i ∧ X (faceWord F.val).toFinset :=
    ⟨faceWord_nodup _,(faceWord_length _).trans F.property.1,by simpa [faceWord_set] using F.property.2⟩
  rw [extendExterior,dif_pos good,inversions_zero_of_sorted _
    (orderWord_sorted _ (Finset.nodup_toList F.val)),pow_zero,one_mul]
  exact congrArg c (Subtype.ext (faceWord_set F.val))

theorem exterior_coordinates_injective {X : Finset (Fin n) → Prop} {i : ℕ}
    {f g : List (Fin n) → K} (hf : Cochain X i f) (hg : Cochain X i g)
    (matchCoordinates : ∀ F : ExteriorFace X i, f (faceWord F.val)=g (faceWord F.val)) : f=g := by
  classical
  let q (L : List (Fin n)) := f L-g L
  have alt : Alternates q := by
    intro p a b s
    have either := hf.1 p a b s
    have other := hg.1 p a b s
    linear_combination either-other
  funext L
  apply sub_eq_zero.mp
  change q L=0
  by_cases nd : L.Nodup
  · by_cases good : L.length=i ∧ X L.toFinset
    · let F : ExteriorFace X i := ⟨L.toFinset,(List.toFinset_card_of_nodup nd).trans good.1,good.2⟩
      have perm : L.Perm (faceWord F.val) := by
        apply List.Perm.of_nodup_nodup_toFinset_eq nd (faceWord_nodup _)
        exact (faceWord_set F.val).symm
      have h := permutation_zero alt perm []
      apply h.mpr
      simpa [q] using sub_eq_zero.mpr (matchCoordinates F)
    · by_cases len : L.length=i
      · have outside : ¬X L.toFinset := fun hx => good ⟨len,hx⟩
        simp [q,hf.2 L (.inr outside),hg.2 L (.inr outside)]
      · simp [q,hf.2 L (.inl len),hg.2 L (.inl len)]
  · exact alt.repetition nd

def exteriorWordSpace (X : Finset (Fin n) → Prop) (i : ℕ) :
    Submodule K (List (Fin n) → K) where
  carrier := {f | Cochain X i f}
  zero_mem' := by constructor <;> simp [Alternates]
  add_mem' := by
    intro f g hf hg
    refine ⟨?_ , fun L h => by change f L+g L=0; rw [hf.2 L h,hg.2 L h,add_zero]⟩
    intro p a b s
    have a₁ := hf.1 p a b s
    have a₂ := hg.1 p a b s
    change (f (p++a::b::s)+g (p++a::b::s))+(f (p++b::a::s)+g (p++b::a::s))=0
    linear_combination a₁+a₂
  smul_mem' := by
    intro c f hf
    refine ⟨?_ ,fun L h => by change c*f L=0; rw [hf.2 L h,mul_zero]⟩
    intro p a b s
    change c*f (p++a::b::s)+c*f (p++b::a::s)=0
    rw [← mul_add,hf.1 p a b s,mul_zero]

/-- The exterior coefficient of a face is uniquely specified by
its values in the ordered exterior basis. -/
noncomputable def exteriorWordEquiv (X : Finset (Fin n) → Prop) (i : ℕ) :
    exteriorWordSpace (K := K) X i ≃ₗ[K] (ExteriorFace X i → K) :=
  LinearEquiv.ofBijective
    { toFun := fun f F => f.val (faceWord F.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ⟨fun f g h => Subtype.ext (exterior_coordinates_injective f.property g.property (congrFun h)),
      fun c => ⟨⟨extendExterior X i c,extendExterior_cochain X i c⟩,
        funext (extendExterior_recovers X i c)⟩⟩

/-- The whole i-th exterior degree on n independent coordinates
has the exact binomial dimension, including i>n. -/
theorem exteriorWord_dimension (i : ℕ) :
    Module.finrank K (exteriorWordSpace (K := K) (n := n) (fun _ => True) i)=n.choose i := by
  classical
  let X : Finset (Fin n) → Prop := fun _ => True
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard i
  letI : Fintype (ExteriorFace X i) := Fintype.ofFinset U (by intro F; simp [U,X])
  have card : Fintype.card (ExteriorFace X i)=n.choose i := by
    have h := Fintype.card_ofFinset U (by intro F; simp [U,X])
    simpa [U,Finset.card_powersetCard,Fintype.card_fin] using h
  rw [(exteriorWordEquiv (K := K) X i).finrank_eq,Module.finrank_fintype_fun_eq_card]
  exact card

end Papers.ShellingCohomology
