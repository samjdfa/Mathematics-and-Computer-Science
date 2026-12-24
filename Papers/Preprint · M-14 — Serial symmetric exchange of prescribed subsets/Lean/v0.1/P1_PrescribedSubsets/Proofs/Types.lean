import P1_PrescribedSubsets.Proofs.Plane
/-! Reduction from a binary instance on any finite label set to its
set of nonzero coefficient pairs. No multiplicity bound is used. -/
namespace BasisExchange.P1.BinaryTypes
open Set Matroid Submodule Represented Cut Serial Coordinates Minors Compress
noncomputable section
open scoped Classical
variable {E V : Type} [AddCommGroup V] [Module F V] [Fintype E]
  [FiniteDimensional F V] {v : E → V} {A B X Y : Set E} {f g : E → V →ₗ[F] F}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Pair (X : Set E) := (X → F) × (X → F)
def nonzero (X : Set E) : Set (Pair X) :=
  (univ \ {0}) ×ˢ (univ \ {0})

theorem count (hx : X.ncard = 4) : (nonzero X).ncard = 225 := by
  have he : Fintype.card X = 4 := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hx]
  have hc : (univ : Set (X → F)).ncard = 16 := by
    rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,he]
    change (Fintype.card (ZMod 2)) ^ 4 = 16
    rw [ZMod.card]
    decide
  rw [nonzero,ncard_prod,ncard_diff_singleton_of_mem (mem_univ _),hc]

def pairOf (v : E → V) (f g : E → V →ₗ[F] F) (X : Set E) (i : E) : Pair X :=
  (out v f X i,row v g X i)
def support (v : E → V) (f g : E → V →ₗ[F] F) (A B X : Set E) : Set (Pair X) :=
  (pairOf v f g X '' (B \ A)) ∩ nonzero X
def outer (p : Pair X) (j : X × X) : F := p.1 j.1 * p.2 j.2
def delta (X : Set E) (j : X × X) : F := if j.1 = j.2 then 1 else 0

theorem support_spans (hb : (VM F v).IsBase B) (hf : Coord F v A f)
    (hg : Coord F v B g) (hx : X ⊆ A \ B) :
    delta X ∈ span F (outer '' support v f g A B X) := by
  obtain ⟨S,hs,_,c,hi⟩ := small_identity hb hf hg hx
  have he : ∑ i : S, c i • outer (pairOf v f g X i.val) = delta X := by
    funext j
    have hh := congrFun (hi (Realize.unitVec F j.2)) j.1
    rw [Realize.unit_apply] at hh
    rw [Finset.sum_apply]
    simpa only [Compress.U,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply,T_entry,smul_eq_mul,mul_assoc,Pi.smul_apply,outer,pairOf,out,row,delta] using hh
  rw [← he]; apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let t := pairOf v f g X i.val
  by_cases hn : t ∈ nonzero X
  · exact subset_span ⟨t,⟨⟨i.val,hs i.property,rfl⟩,hn⟩,rfl⟩
  have hz : t.1 = 0 ∨ t.2 = 0 := by
    by_contra! h
    exact hn ⟨⟨mem_univ _,h.1⟩,⟨mem_univ _,h.2⟩⟩
  have h0 : outer t = 0 := by
    funext j; rcases hz with h|h <;> simp [outer,h]
  change outer t ∈ _
  rw [h0]; exact zero_mem _

theorem indep_left (hc : X.ncard = Y.ncard) (hl : LinearIndepOn F (out v f X) Y) :
    Function.Injective (test v f X Y) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have htop : span F (out v f X '' Y) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [indep_span_dim hl,Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hc]
  let φ : (X → F) →ₗ[F] F := ∑ i : X, w i • LinearMap.proj i
  have hz : ∀ i ∈ Y, φ (out v f X i) = 0 := by
    intro i hi
    have he := congrFun hw ⟨i,hi⟩
    rw [test_entry] at he
    simpa only [φ,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      out,smul_eq_mul,mul_comm,Pi.zero_apply] using he
  funext j
  have he := span_zero hz (w := Realize.unitVec F j) (by rw [htop]; exact mem_top)
  simpa [φ,LinearMap.sum_apply,Realize.unit_apply,mul_ite] using he

theorem indep_right (hl : LinearIndepOn F (row v g X) Y) :
    Function.Injective (test v g Y X) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hh : ∑ i : Y, w i • row v g X i.val = 0 := by
    funext j
    have he := congrFun hw j
    rw [test_entry] at he
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply,smul_eq_mul,row,mul_comm] using he
  funext i
  exact Fintype.linearIndependent_iff.mp
    (show LinearIndependent F (fun i : Y => row v g X i.val) from hl) w hh i

/-- Legality uses only the coordinate set and the selected pairs. -/
def Legal {X : Set E} (P : Set E) (D : Set (Pair X)) : Prop :=
  ∃ h : P ⊆ X, P.ncard = D.ncard ∧
    LinearIndepOn F (fun t : Pair X => fun i : P => t.1 ⟨i.val,h i.property⟩) D ∧
    LinearIndepOn F (fun t : Pair X => fun i : P => t.2 ⟨i.val,h i.property⟩) D

inductive Chain (X : Set E) : ℕ → Set E → Set (Pair X) → Prop
  | start : Chain X 0 ∅ ∅
  | step {n P D x t} : Chain X n P D → x ∈ X → x ∉ P → t ∉ D →
      Legal (insert x P) (insert t D) → Chain X (n+1) (insert x P) (insert t D)

theorem pull {T W : Type} [AddCommGroup W] [Module F W] {D : Set T}
    {r : T → E} {u : E → W} {a : T → W} (h : LinearIndepOn F a D)
    (he : ∀ t ∈ D, u (r t) = a t) : LinearIndepOn F u (r '' D) := by
  have hh : ∀ i : ↥(r '' D), ∃ j : D, r j.val = i.val := by
    intro i
    obtain ⟨t,ht,eq⟩ := i.property
    exact ⟨⟨t,ht⟩,eq⟩
  choose l hl using hh
  have hi : Function.Injective l := by
    intro i j e
    apply Subtype.ext; rw [← hl i,← hl j,e]
  have h' : LinearIndependent F (fun i : D => a i.val) := h
  have eq : (fun i : ↥(r '' D) => u i.val) = (fun i : D => a i.val) ∘ l := by
    funext i; exact (congrArg u (hl i)).symm.trans (he _ (l i).property)
  change LinearIndependent F (fun i : ↥(r '' D) => u i.val)
  rw [eq]; exact h'.comp l hi

theorem lift_types (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B)
    {n : ℕ} {P : Set E} {D : Set (Pair X)}
    (hc : Chain X n P D) (hs : D ⊆ support v f g A B X)
    (r : Pair X → E) (hr : ∀ t ∈ support v f g A B X, r t ∈ B \ A ∧ pairOf v f g X (r t) = t) :
    Path (VM F v) A B n P (r '' D) := by
  have hi : Set.InjOn r (support v f g A B X) := fun i h j k e =>
    (hr i h).2.symm.trans ((congrArg (pairOf v f g X) e).trans (hr j k).2)
  induction hc with
  | start => rw [image_empty]; exact Path.start
  | @step n P D x t hc hxx hxp ht leg ih =>
    obtain ⟨hsub,hcard,hu,hv⟩ := leg
    have ht' := hs (mem_insert t D)
    have hD := (subset_insert t D).trans hs
    have hy : r '' insert t D ⊆ B \ A := by
      rintro _ ⟨z,hz,rfl⟩; exact (hr z (hs hz)).1
    have hh : Good (VM F v) A B (insert x P) (r '' insert t D) := by
      have hcy := hcard.trans (ncard_image_of_injOn (hi.mono hs)).symm
      apply (two_minors ha hb hf hg (hsub.trans hx) hy hcy).mpr
      constructor
      · apply indep_left hcy
        apply pull hu
        intro z hz
        funext i; exact congrFun (congrArg Prod.fst (hr z (hs hz)).2) ⟨i.val,hsub i.property⟩
      · apply indep_right
        apply pull hv
        intro z hz
        funext i; exact congrFun (congrArg Prod.snd (hr z (hs hz)).2) ⟨i.val,hsub i.property⟩
    rw [image_insert_eq] at hh ⊢
    refine Path.step (ih hD) (hx hxx) hxp (hr t ht').1 ?_ hh
    rintro ⟨z,hz,eq⟩
    exact ht ((hi (hD hz) ht' eq) ▸ hz)

theorem no_type_chain (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B)
    (h4 : X.ncard = 4) (no : ¬ OrderedExchange (VM F v) A B X) :
    ∀ D ⊆ support v f g A B X, ¬ Chain X 4 X D := by
  intro D hd hc
  obtain ⟨e,_⟩ := (ncard_pos (toFinite X)).mp (by omega)
  have he : ∀ t : Pair X, ∃ i : E, t ∈ support v f g A B X → i ∈ B \ A ∧ pairOf v f g X i = t := by
    intro t
    by_cases h : t ∈ support v f g A B X
    · obtain ⟨i,hi,he⟩ := h.1; exact ⟨i,fun _ => ⟨hi,he⟩⟩
    · exact ⟨e,fun ht => (h ht).elim⟩
  choose r hr using he
  apply no
  apply (serial_iff_ordered ha hb).mp
  exact ⟨_,h4.symm ▸ lift_types ha hb hf hg hx hc hd r hr⟩
end
end BasisExchange.P1.BinaryTypes
