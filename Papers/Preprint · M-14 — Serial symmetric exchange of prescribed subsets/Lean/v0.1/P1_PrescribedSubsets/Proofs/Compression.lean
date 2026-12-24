import P1_PrescribedSubsets.Proofs.Lift
/-! Proposition 5.1. Every fresh chain in the smaller vector matroid
would give a fresh chain on the original labels. -/
namespace BasisExchange.P1.Compress
open Set Matroid Submodule Represented Cut Serial Coordinates Realize Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X S : Set E} {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

theorem chain (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B)
    (hs : S ⊆ B \ A) {c : S → K} (h : ∀ w, U v f X c (T v g X S w) = w)
    {n : ℕ} {P Q : Set (Realize.Label (U v f X c))}
    (hp : Path (mat (U v f X c) (T v g X S)) (Realize.A (U v f X c)) (Realize.B (U v f X c)) n P Q)
    (hpX : P ⊆ Realize.X (U v f X c)) :
    ∃ (R : Set X) (W : Set S), P = mark (U v f X c) '' R ∧ Q = other (U v f X c) '' W ∧
      Path (VM K v) A B n (Subtype.val '' R) (Subtype.val '' W) := by
  let u := U v f X c
  induction hp with
  | start => exact ⟨∅,∅,by simp,by simp,by simpa using
      (Path.start : Path (VM K v) A B 0 ∅ ∅)⟩
  | @step n P Q a b hp' ha' hfa hb' hfb good ih =>
    obtain ⟨j,_,rfl⟩ := hpX (mem_insert a P)
    obtain ⟨i,_,rfl⟩ := hb'.1
    obtain ⟨R,W,rfl,rfl,hr⟩ := ih ((subset_insert _ _).trans hpX)
    have hj : j.val ∉ Subtype.val '' R := by
      rintro ⟨k,hk,eq⟩
      exact hfa ⟨k,hk,congrArg (mark u) (Subtype.ext eq)⟩
    have hi : i.val ∉ Subtype.val '' W := by
      rintro ⟨k,hk,eq⟩
      exact hfb ⟨k,hk,congrArg (other u) (Subtype.ext eq)⟩
    have hc := (path_cards hp').2.2.1.trans (path_cards hp').2.2.2.symm
    rw [ncard_image_of_injective _ (injM u),ncard_image_of_injective _ (injB u)] at hc
    have he : (insert j R).ncard = (insert i W).ncard := by
      rw [ncard_insert_of_not_mem (fun hh => hj ⟨j,hh,rfl⟩),
        ncard_insert_of_not_mem (fun hh => hi ⟨i,hh,rfl⟩),hc]
    refine ⟨insert j R,insert i W,by rw [image_insert_eq],by rw [image_insert_eq],?_⟩
    rw [← image_insert_eq,← image_insert_eq] at good
    have hl := left_lift ha hf hx h _ _ (held_card hx hs _ _ he) good.1
    have hr' := right_lift hb hg hs _ _ (held_card hs hx _ _ he.symm) good.2
    rw [image_insert_eq,image_insert_eq] at hl hr' ⊢
    exact Path.step hr (hx j.property) hj (hs i.property) hi ⟨hl,hr'⟩

theorem lift_order (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B)
    (hs : S ⊆ B \ A) {c : S → K} (h : ∀ w, U v f X c (T v g X S w) = w)
    (ord : OrderedExchange (mat (U v f X c) (T v g X S)) (Realize.A (U v f X c))
      (Realize.B (U v f X c)) (Realize.X (U v f X c))) : OrderedExchange (VM K v) A B X := by
  obtain ⟨Y,hy⟩ := orders_path ord
  obtain ⟨R,W,he,_,hp⟩ := chain ha hb hf hg hx hs h hy Subset.rfl
  have heq : Subtype.val '' R = X := by
    ext x; constructor
    · rintro ⟨i,_,rfl⟩; exact i.property
    · intro hxx
      have hh := mark_in (U v f X c) ⟨x,hxx⟩
      rw [he] at hh
      obtain ⟨i,hi,he'⟩ := hh
      exact ⟨i,hi,congrArg Subtype.val (injM _ he')⟩
  rw [heq,cardX,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hp
  exact (serial_iff_ordered ha hb).mp ⟨_,hp⟩

/-- The rank bound is independent of the field size. Both failures are
stated using the actual ordered-exchange predicate of Definition 1.1. -/
theorem compression (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hx : X ⊆ A \ B) (no : ¬ OrderedExchange (VM K v) A B X) :
    ∃ (S : Set E) (_ : S ⊆ B \ A) (u : (S → K) →ₗ[K] (X → K))
      (w : Realize.Label u → S → K) (A' B' X' : Set (Realize.Label u)),
      let N := vectorMatroid (K := K) w
      N.E.Finite ∧ N.eRank ≤ (↑(X.ncard^2) : ℕ∞) ∧ N.IsBase A' ∧ N.IsBase B' ∧
        Disjoint A' B' ∧ X' ⊆ A' \ B' ∧ X'.ncard = X.ncard ∧ ¬ OrderedExchange N A' B' X' := by
  obtain ⟨f,hf⟩ := coords ha
  obtain ⟨g,hg⟩ := coords hb
  obtain ⟨S,hs,hc,c,h⟩ := small_identity hb hf hg hx
  let u := U v f X c
  let t := T v g X S
  refine ⟨S,hs,u,col u t,Realize.A u,Realize.B u,Realize.X u,toFinite _,?_,
    left_base u t h,right_base u t,disj u,marked u,?_,fun ho => no (lift_order ha hb hf hg hx hs h ho)⟩
  · change (mat u t).eRank ≤ _
    rw [full_rank,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact_mod_cast hc
  · rw [cardX,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
end
end BasisExchange.P1.Compress
