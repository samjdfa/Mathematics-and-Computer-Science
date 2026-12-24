import Saf.DualityWitness
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace Saf.DualityTests

theorem sum_powerset_insert {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (s : Finset I) (a : I) (ha : a∉s) (f : Finset I → R) :
    (∑ T ∈ (insert a s).powerset, f T) =
      (∑ T ∈ s.powerset, f T)+(∑ T ∈ s.powerset, f (insert a T)) := by
  classical
  have hs {T : Finset I} (hT : T∈s.powerset) : a∉T :=
    fun ht => ha (Finset.mem_powerset.mp hT ht)
  have hParts : (insert a s).powerset=s.powerset ∪ (s.powerset.image (insert a)) := by
    ext T
    simp only [Finset.mem_powerset,Finset.mem_union,Finset.mem_image]
    constructor
    · intro hT
      by_cases h : a∈T
      · exact Or.inr ⟨T.erase a,fun x hx => by
          obtain ⟨hx',hxT⟩ := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hT hxT)).resolve_left hx',Finset.insert_erase h⟩
      · exact Or.inl (fun x hx => (Finset.mem_insert.mp (hT hx)).resolve_left (fun rfl => h hx))
    · rintro (hT|⟨U,hU,rfl⟩) x hx
      · exact Finset.mem_insert_of_mem (hT hx)
      · exact (Finset.mem_insert.mp hx).elim
          (fun h => Finset.mem_insert.mpr (Or.inl h)) (fun h => Finset.mem_insert_of_mem (hU h))
  have hDis : Disjoint s.powerset (s.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    rintro T hT hU
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hU
    exact hs hT (Finset.mem_insert_self _ _)
  rw [hParts,Finset.sum_union hDis,Finset.sum_image]
  intro S hS T hT he
  have hEq := congrArg (fun U : Finset I => U.erase a) he
  simpa [Finset.erase_insert,hs hS,hs hT] using hEq

/-- Expanding a finite product of two-term factors with one
constant term. This applies both to equality exclusions and
to subtracting the unit weight from each requested test arc. -/
theorem powerset_product_expansion {I R : Type*} [DecidableEq I] [CommRing R]
    (s : Finset I) (f : I → R) :
    (∏ a ∈ s, (1+f a))=∑ T ∈ s.powerset, ∏ a ∈ T, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,ih,sum_powerset_insert s a ha]
    have hProd (T : Finset I) (hT : T∈s.powerset) :
        (∏ x ∈ insert a T, f x)=f a*∏ x ∈ T, f x :=
      Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hT h))
    rw [Finset.sum_congr rfl hProd,← Finset.mul_sum]
    ring

variable {L R Q K : Type*} [Fintype L] [Fintype R] [Fintype Q] [CommRing K]

abbrev EqualityTest (L R : Type*) :=
  {p : L × L // p.1≠p.2} ⊕ {p : R × R // p.1≠p.2}

def Holds (f : L → Q) (g : R → Q) : EqualityTest L R → Prop
  | .inl p => f p.val.1=f p.val.2
  | .inr p => g p.val.1=g p.val.2

private theorem injective_iff_no_test (f : L → Q) (g : R → Q) :
    (Function.Injective f ∧ Function.Injective g) ↔ ∀ e, ¬ Holds f g e := by
  constructor
  · rintro ⟨hf,hg⟩ (a|a) he
    · exact a.property (hf he)
    · exact a.property (hg he)
  · intro h
    constructor
    · intro x y he
      by_contra hn
      exact h (.inl ⟨(x,y),hn⟩) he
    · intro x y he
      by_contra hn
      exact h (.inr ⟨(x,y),hn⟩) he

def equalitySetoid {A : Type*} (edge : A → A → Prop) : Setoid A :=
  ⟨Relation.EqvGen edge,⟨Relation.EqvGen.refl,fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩⟩

noncomputable def SelectedLeft (H : Finset (EqualityTest L R)) (x y : L) : Prop :=
  ∃ h : x≠y, Sum.inl ⟨(x,y),h⟩∈H

noncomputable def SelectedRight (H : Finset (EqualityTest L R)) (x y : R) : Prop :=
  ∃ h : x≠y, Sum.inr ⟨(x,y),h⟩∈H

abbrev LeftQuotient (H : Finset (EqualityTest L R)) := Quotient (equalitySetoid (SelectedLeft H))
abbrev RightQuotient (H : Finset (EqualityTest L R)) := Quotient (equalitySetoid (SelectedRight H))

theorem leftQuotient_card (H : Finset (EqualityTest L R)) :
    Nat.card (LeftQuotient H)≤Fintype.card L := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

theorem rightQuotient_card (H : Finset (EqualityTest L R)) :
    Nat.card (RightQuotient H)≤Fintype.card R := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

private theorem constant_on_generated {A : Type*} (edge : A → A → Prop) (f : A → Q)
    (hf : ∀ x y, edge x y → f x=f y) {x y : A}
    (h : Relation.EqvGen edge x y) : f x=f y := by
  induction h with
  | rel x y he => exact hf x y he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Taking an equality term in inclusion–exclusion identifies
exactly the selected vertices inside each side. The original
arc labels do not change, including parallel arcs. -/
def quotientAssignments (H : Finset (EqualityTest L R)) :
    ((LeftQuotient H → Q) × (RightQuotient H → Q)) ≃
      {f : (L → Q) × (R → Q) // ∀ e∈H, Holds f.1 f.2 e} where
  toFun f := ⟨(f.1 ∘ Quotient.mk _,f.2 ∘ Quotient.mk _),by
    rintro (⟨⟨x,y⟩,h⟩|⟨⟨x,y⟩,h⟩) he
    · exact congrArg f.1 (Quotient.sound (Relation.EqvGen.rel _ _ ⟨h,he⟩))
    · exact congrArg f.2 (Quotient.sound (Relation.EqvGen.rel _ _ ⟨h,he⟩))⟩
  invFun f :=
    (Quotient.lift f.val.1 (fun _ _ h =>
      constant_on_generated _ _ (fun _ _ ⟨_,he⟩ => f.property _ he) h),
     Quotient.lift f.val.2 (fun _ _ h =>
      constant_on_generated _ _ (fun _ _ ⟨_,he⟩ => f.property _ he) h))
  left_inv f := by
    apply Prod.ext
    · funext x
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
      rfl
    · funext x
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
      rfl
  right_inv f := by rfl

noncomputable def quotientWeight (H : Finset (EqualityTest L R)) (w : (L → Q) × (R → Q) → K) : K := by
  classical
  letI : Fintype (LeftQuotient H) := Fintype.ofFinite _
  letI : Fintype (RightQuotient H) := Fintype.ofFinite _
  exact ∑ f : (LeftQuotient H → Q) × (RightQuotient H → Q), w (quotientAssignments H f).val

/-- The injective bipartite sum is determined by the ordinary
bipartite sums on same-side quotients. The two quotient parts
have at most the original number of vertices. -/
theorem injective_quotient_expansion (w : (L → Q) × (R → Q) → K) :
    (∑ f : (L → Q) × (R → Q),
      if Function.Injective f.1 ∧ Function.Injective f.2 then w f else 0) =
      ∑ H ∈ (Finset.univ : Finset (EqualityTest L R)).powerset,
        (-1:K)^H.card*quotientWeight H w := by
  classical
  let I := EqualityTest L R
  letI : Fintype I := Fintype.ofFinite _
  let P := (Finset.univ : Finset I).powerset
  let i (f : (L → Q) × (R → Q)) (e : I) : K := if Holds f.1 f.2 e then -1 else 0
  have hFirst (f : (L → Q) × (R → Q)) :
      (if Function.Injective f.1 ∧ Function.Injective f.2 then w f else 0)=
        (∏ e : I, (1+i f e))*w f := by
    by_cases h : Function.Injective f.1 ∧ Function.Injective f.2
    · have hE := (injective_iff_no_test f.1 f.2).mp h
      simp [h,i,hE]
    · have hE : ∃ e, Holds f.1 f.2 e := by
        by_contra hn
        exact h ((injective_iff_no_test f.1 f.2).mpr (fun e he => hn ⟨e,he⟩))
      obtain ⟨e,he⟩ := hE
      have hz : (∏ a : I, (1+i f a))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by simp [i,he])
      simp [h,hz]
  have hProd (f : (L → Q) × (R → Q)) (H : Finset I) :
      (∏ e ∈ H, i f e)*w f=
        if ∀ e∈H, Holds f.1 f.2 e then (-1:K)^H.card*w f else 0 := by
    by_cases h : ∀ e∈H, Holds f.1 f.2 e
    · rw [if_pos h]
      congr 1
      rw [Finset.prod_congr rfl (fun e he => show i f e=(-1:K) from if_pos (h e he))]
      simp
    · obtain ⟨e,he,hn⟩ : ∃ e∈H, ¬ Holds f.1 f.2 e := by push_neg at h; exact h
      rw [Finset.prod_eq_zero he (show i f e=0 from if_neg hn),if_neg h,zero_mul]
  have hQ (H : Finset I) :
      (∑ f : (L → Q) × (R → Q),
        if ∀ e∈H, Holds f.1 f.2 e then (-1:K)^H.card*w f else 0)=
        (-1:K)^H.card*quotientWeight H w := by
    letI : Fintype (LeftQuotient H) := Fintype.ofFinite _
    letI : Fintype (RightQuotient H) := Fintype.ofFinite _
    rw [← Finset.sum_filter,← Finset.sum_attach]
    change (∑ f : {f : (L → Q) × (R → Q) // ∀ e∈H, Holds f.1 f.2 e},
      (-1:K)^H.card*w f.val)=_
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.sum_equiv (quotientAssignments H) _ _ (fun _ => rfl)).symm
  calc
    _ = ∑ f : (L → Q) × (R → Q), (∑ H ∈ P, ∏ e ∈ H, i f e)*w f := by
      apply Finset.sum_congr rfl
      intro f _
      rw [hFirst,powerset_product_expansion]
    _ = ∑ H ∈ P, ∑ f : (L → Q) × (R → Q), (∏ e ∈ H, i f e)*w f := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun H _ => by simp_rw [hProd]; exact hQ H)

end Saf.DualityTests
