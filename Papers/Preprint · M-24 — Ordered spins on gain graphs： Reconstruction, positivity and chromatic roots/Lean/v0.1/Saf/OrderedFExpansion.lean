import Saf.OrderedFSign

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex FArc

variable {Q : Type*} [Fintype Q] [PartialOrder Q]

def fCycle : Finset FArc := {long₀,long₁,long₂,long₃,short₀,short₁}

def fRequired : Finset FArc := {extra₀,extra₁}

def fShort : Finset FArc := {short₀,short₁}

def fOptional : Finset FArc := {long₁,long₃}

def fChosen (S : Finset FArc) : Finset FArc := fRequired ∪ S

def fPathCondition (S : Finset FArc) : Prop :=
  (∀ i, longPath i∈S) ∨ (∀ i, shortPath i∈S)

instance fPathConditionDecidable (S : Finset FArc) : Decidable (fPathCondition S) := by
  unfold fPathCondition
  infer_instance

theorem fChosen_dijoin {G : Type*} [Group G] (S : Finset FArc) :
    Dijoin (fCore G) (↑(fChosen S)) ↔ fPathCondition S := by
  have hl (i : Fin 4) : longPath i∈fChosen S ↔ longPath i∈S := by
    fin_cases i <;> simp [fChosen,fRequired,longPath]
  have hs (i : Fin 2) : shortPath i∈fChosen S ↔ shortPath i∈S := by
    fin_cases i <;> simp [fChosen,fRequired,shortPath]
  rw [fCore_dijoin]
  change (extra₀∈fChosen S ∧ extra₁∈fChosen S ∧
    ((∀ i, longPath i∈fChosen S) ∨ (∀ i, shortPath i∈fChosen S))) ↔ _
  have h₀ : extra₀∈fChosen S := by simp [fChosen,fRequired]
  have h₁ : extra₁∈fChosen S := by simp [fChosen,fRequired]
  simp only [h₀,h₁,true_and,hl,hs,fPathCondition]

def fMissing (S : Finset FArc) : ℕ := (fCycle \ S).card

noncomputable def fCycleCoefficient (k : ℝ) (S : Finset FArc) : ℝ :=
  if fMissing S=0 then -k else (-1)^(fMissing S-1)*k^fMissing S

noncomputable def fArcIndicator (x : FVertex → Q) (e : FArc) : ℝ := by
  classical
  exact if x ((fCore Unit).tail e)≤x ((fCore Unit).head e) then 1 else 0

noncomputable def fCoreWeight (p q : Q → ℝ) (x : FVertex → Q) : ℝ :=
  p (x source)*p (x extraSource)*q (x first)*q (x third)

noncomputable def fCoreSummand (p q : Q → ℝ) (k : ℝ)
    (x : FVertex → Q) (S : Finset FArc) : ℝ :=
  fCycleCoefficient k S*fCoreWeight p q x*(∏ e∈fChosen S, fArcIndicator x e)

noncomputable def fCycleChoices : Finset (Finset FArc) :=
  fCycle.powerset.filter fPathCondition

noncomputable def fCoreTotal (p q : Q → ℝ) (k : ℝ) : ℝ :=
  ∑ x : FVertex → Q, ∑ S∈fCycleChoices, fCoreSummand p q k x S

def fBothOmitted (S : Finset FArc) : Prop := long₀∉S ∧ long₂∉S

instance fBothOmittedDecidable (S : Finset FArc) : Decidable (fBothOmitted S) := by
  unfold fBothOmitted
  infer_instance

private theorem fBothOmitted_choices :
    fCycleChoices.filter fBothOmitted=(fOptional.powerset.image (fun T => fShort∪T)) := by
  classical
  ext S
  have hShort : (∀ i, shortPath i∈S) ↔ short₀∈S ∧ short₁∈S := by
    constructor
    · exact fun h => ⟨h 0,h 1⟩
    · rintro ⟨h₀,h₁⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
  constructor
  · intro h
    simp only [fCycleChoices,Finset.mem_filter,Finset.mem_powerset,fBothOmitted,fPathCondition] at h
    obtain ⟨⟨hSub,hPath⟩,h₀,h₂⟩ := h
    have hs := hShort.mp (hPath.resolve_left (fun h => h₀ (h 0)))
    refine Finset.mem_image.mpr ⟨S∩fOptional,Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    ext e
    have he : e∈S → e∈fCycle := hSub
    cases e <;> simp_all [fOptional,fShort,fCycle]
  · intro h
    obtain ⟨T,hT,h⟩ := Finset.mem_image.mp h
    subst S
    have ht := Finset.mem_powerset.mp hT
    simp only [fCycleChoices,Finset.mem_filter,Finset.mem_powerset,fBothOmitted,fPathCondition]
    refine ⟨⟨?_,Or.inr (hShort.mpr ⟨Finset.mem_union_left _ (by simp [fShort]),
      Finset.mem_union_left _ (by simp [fShort])⟩)⟩,?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he|he
      · cases e <;> simp_all [fShort,fCycle]
      · have hh := ht he
        cases e <;> simp_all [fOptional,fCycle]
    · simp only [Finset.mem_union,not_or]
      exact ⟨by simp [fShort],fun h => by simpa [fOptional] using ht h⟩
    · simp only [Finset.mem_union,not_or]
      exact ⟨by simp [fShort],fun h => by simpa [fOptional] using ht h⟩

private theorem fShort_union_injective_on :
    Set.InjOn (fun T : Finset FArc => fShort∪T) (↑(fOptional.powerset)) := by
  intro S hS T hT h
  have hDis (U : Finset FArc) (hU : U∈fOptional.powerset) : (fShort∪U)∩fOptional=U := by
    ext e
    have hl : e∈fShort → e∉fOptional := by cases e <;> simp [fShort,fOptional]
    have hr : e∈U → e∈fOptional := Finset.mem_powerset.mp hU
    simp only [Finset.mem_union,Finset.mem_inter]
    tauto
  have he := congrArg (fun W => W∩fOptional) h
  simpa only [hDis S hS,hDis T hT] using he

def fCoreAssignments (Q : Type*) : (FVertex → Q) ≃ FQuadruple Q × FQuadruple Q where
  toFun x := ((x source,x short,x sink,x third),(x extraSource,x extraMiddle,x middle,x first))
  invFun p
    | source => p.1.1 | short => p.1.2.1 | sink => p.1.2.2.1 | third => p.1.2.2.2
    | extraSource => p.2.1 | extraMiddle => p.2.2.1 | middle => p.2.2.2.1 | first => p.2.2.2.2
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := rfl

private theorem fCore_omission_pointwise (p q : Q → ℝ) (k : ℝ) (x : FVertex → Q) :
    let a := (fCoreAssignments Q x).1
    let b := (fCoreAssignments Q x).2
    (∑ S∈fCycleChoices.filter fBothOmitted, fCoreSummand p q k x S)=
      -(k^2)*(comparableArmWeight p q a-k*tripleArmWeight p q a)*
        (comparableArmWeight p q b-k*tripleArmWeight p q b) := by
  classical
  dsimp only
  rw [fBothOmitted_choices,Finset.sum_image (fun a ha b hb h => fShort_union_injective_on ha hb h)]
  have hSet : fOptional.powerset=({∅,{long₁},{long₃},{long₁,long₃}} : Finset (Finset FArc)) := by
    ext T
    constructor
    · intro h
      have hs := Finset.mem_powerset.mp h
      by_cases h₁ : long₁∈T <;> by_cases h₃ : long₃∈T
      · have he : T={long₁,long₃} := by
          ext e
          have hh : e∈T → e∈fOptional := hs
          cases e <;> simp_all [fOptional]
        simp [he]
      · have he : T={long₁} := by
          ext e
          have hh : e∈T → e∈fOptional := hs
          cases e <;> simp_all [fOptional]
        simp [he]
      · have he : T={long₃} := by
          ext e
          have hh : e∈T → e∈fOptional := hs
          cases e <;> simp_all [fOptional]
        simp [he]
      · have he : T=∅ := by
          ext e
          have hh : e∈T → e∈fOptional := hs
          cases e <;> simp_all [fOptional]
        simp [he]
    · intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [fOptional]
  rw [hSet]
  have hSum (v : Finset FArc → ℝ) :
      (∑ T∈({∅,{long₁},{long₃},{long₁,long₃}} : Finset (Finset FArc)), v T)=
        v ∅+v {long₁}+v {long₃}+v {long₁,long₃} := by
    have h₀ : (∅ : Finset FArc)∉({{long₁},{long₃},{long₁,long₃}} : Finset (Finset FArc)) := by decide
    have h₁ : ({long₁} : Finset FArc)∉({{long₃},{long₁,long₃}} : Finset (Finset FArc)) := by decide
    have h₃ : ({long₃} : Finset FArc)∉({{long₁,long₃}} : Finset (Finset FArc)) := by decide
    rw [Finset.sum_insert h₀,Finset.sum_insert h₁,Finset.sum_insert h₃,Finset.sum_singleton]
    ring
  rw [hSum]
  simp only [fCoreSummand,fCoreWeight,fCoreAssignments,Equiv.coe_fn_mk,
    comparableArmWeight,tripleArmWeight]
  have hA₀ : fMissing (fShort∪∅)=4 := by decide
  have hA₁ : fMissing (fShort∪{long₁})=3 := by decide
  have hA₃ : fMissing (fShort∪{long₃})=3 := by decide
  have hAB : fMissing (fShort∪{long₁,long₃})=2 := by decide
  have e₀ : fChosen (fShort∪∅)={extra₀,extra₁,short₀,short₁} := by decide
  have e₁ : fChosen (fShort∪{long₁})=insert long₁ (fChosen (fShort∪∅)) := by decide
  have e₃ : fChosen (fShort∪{long₃})=insert long₃ (fChosen (fShort∪∅)) := by decide
  have eB : fChosen (fShort∪{long₁,long₃})=insert long₁ (insert long₃ (fChosen (fShort∪∅))) := by decide
  rw [e₁,e₃,eB]
  rw [Finset.prod_insert (by decide : long₁∉insert long₃ (fChosen (fShort∪∅)))]
  rw [Finset.prod_insert (by decide : long₁∉fChosen (fShort∪∅)),
    Finset.prod_insert (by decide : long₃∉fChosen (fShort∪∅))]
  rw [e₀,Finset.prod_insert (by decide : extra₀∉({extra₁,short₀,short₁} : Finset FArc)),
    Finset.prod_insert (by decide : extra₁∉({short₀,short₁} : Finset FArc)),
    Finset.prod_insert (by decide : short₀∉({short₁} : Finset FArc)),Finset.prod_singleton]
  simp only [fCycleCoefficient,hA₀,hA₁,hA₃,hAB,fArcIndicator,fCore]
  by_cases h₀ : x source≤x short <;> by_cases h₁ : x short≤x sink <;>
    by_cases h₂ : x extraSource≤x extraMiddle <;> by_cases h₃ : x extraMiddle≤x middle <;>
    by_cases h₄ : x first≤x middle <;> by_cases h₅ : x third≤x sink <;>
    simp [h₀,h₁,h₂,h₃,h₄,h₅] <;> ring

theorem fCore_omitted_sum (p q : Q → ℝ) (k : ℝ) :
    (∑ x : FVertex → Q, ∑ S∈fCycleChoices.filter fBothOmitted, fCoreSummand p q k x S)=
      fOmittedTwoTerm p q k := by
  classical
  rw [Fintype.sum_equiv (fCoreAssignments Q) _ _ (fCore_omission_pointwise p q k)]
  rw [Fintype.sum_prod_type]
  unfold fOmittedTwoTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem fCore_split (p q : Q → ℝ) (k : ℝ) :
    fCoreTotal p q k=fOmittedTwoTerm p q k+
      ∑ x : FVertex → Q, ∑ S∈fCycleChoices.filter (fun S => ¬fBothOmitted S), fCoreSummand p q k x S := by
  classical
  unfold fCoreTotal
  rw [← fCore_omitted_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.sum_filter_add_sum_filter_not fCycleChoices fBothOmitted (fCoreSummand p q k x)).symm

end Saf.OrderedWitness
