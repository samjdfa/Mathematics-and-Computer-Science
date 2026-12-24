import PmrLogGap.SweepInstance

namespace PmrLogGap.Boundary

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E]

def optionLabels (k : ℕ) (xs : Fin k → Option E) : Finset E :=
  Finset.univ.biUnion (fun i => match xs i with | none => ∅ | some e => {e})

theorem optionLabels_member (k : ℕ) (xs : Fin k → Option E) (e : E) :
    e∈optionLabels k xs ↔ ∃ i, xs i=some e := by
  simp only [optionLabels,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,h⟩ => ⟨i,by cases he : xs i <;> simp_all⟩,
    fun ⟨i,h⟩ => ⟨i,by simp [h]⟩⟩

theorem optionLabels_card (k : ℕ) (xs : Fin k → Option E) : (optionLabels k xs).card≤k := by
  unfold optionLabels
  refine (Finset.card_biUnion_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => by cases h : xs i <;> simp [h])
    _ = k := by simp

theorem optionLabels_surjective (k : ℕ) (S : Finset E) (h : S.card≤k) :
    ∃ xs : Fin k → Option E, optionLabels k xs=S := by
  let ls := S.sort (·≤·)
  let xs (i : Fin k) := ls[i.val]?
  have hLen : ls.length=S.card := by simp [ls]
  refine ⟨xs,?_⟩
  ext e
  rw [optionLabels_member]
  constructor
  · rintro ⟨i,hi⟩
    simpa [ls] using (List.mem_of_getElem? hi : e∈ls)
  · intro he
    have hm : e∈ls := by simpa [ls] using he
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i,by rw [hLen] at hi; omega⟩,by simpa [xs,List.getElem?_eq_getElem hi] using he⟩

/-- A bounded inventory is enumerated by its optional-label
slots. The generator never forms the full powerset of the
edge universe. -/
def inventoryChoices (k : ℕ) : Finset {S : Finset E // S.card≤k} :=
  Finset.univ.image (fun xs : Fin k → Option E => ⟨optionLabels k xs,optionLabels_card k xs⟩)

theorem inventoryChoices_complete (k : ℕ) (S : {S : Finset E // S.card≤k}) :
    S∈inventoryChoices k := by
  obtain ⟨xs,hxs⟩ := optionLabels_surjective k S.val S.property
  exact Finset.mem_image.mpr ⟨xs,Finset.mem_univ _,Subtype.ext hxs⟩

theorem inventoryChoices_count (k : ℕ) :
    (inventoryChoices (E := E) k).card≤(Fintype.card E+1)^k := by
  exact (Finset.card_image_le.trans (by simp))

instance boundedInventoryFintype (k : ℕ) : Fintype {S : Finset E // S.card≤k} :=
  ⟨inventoryChoices k,inventoryChoices_complete k⟩

def ValidPartnerTable (Z marks : Finset V) (side : V → Bool)
    (p : marks → Option (marks × Option Z)) : Prop :=
  (∀ x y m, p x=some (y,m) → p y=some (x,m)) ∧
  (∀ x y m, p x=some (y,m) → x≠y) ∧
  (∀ x y m, p x=some (y,m) → (m=none ↔ side x.val≠side y.val)) ∧
  (∀ x y j, p x=some (y,some j) → side j.val≠side x.val) ∧
  (∀ x y j, p x=some (y,some j) → j.val∉marks) ∧
  (∀ x y x' y' j, p x=some (y,some j) → p x'=some (y',some j) → x'=x ∨ x'=y)

instance (Z marks : Finset V) (side : V → Bool) (p : marks → Option (marks × Option Z)) :
    Decidable (ValidPartnerTable Z marks side p) := by
  unfold ValidPartnerTable
  infer_instance

def suffixTableEquiv (Z marks : Finset V) (side : V → Bool) :
    SuffixGuess Z marks side ≃ {p : marks → Option (marks × Option Z) // ValidPartnerTable Z marks side p} where
  toFun g := ⟨g.partner,g.symmetric,g.distinct,g.parity,g.interior_shore,g.interior_unmarked,g.interior_unique⟩
  invFun p := ⟨p.val,p.property.1,p.property.2.1,p.property.2.2.1,p.property.2.2.2.1,
    p.property.2.2.2.2.1,p.property.2.2.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := rfl

instance suffixGuessFintype (Z marks : Finset V) (side : V → Bool) : Fintype (SuffixGuess Z marks side) :=
  Fintype.ofEquiv _ (suffixTableEquiv Z marks side).symm

instance suffixGuessDecidableEq (Z marks : Finset V) (side : V → Bool) :
    DecidableEq (SuffixGuess Z marks side) :=
  (suffixTableEquiv Z marks side).injective.decidableEq

abbrev EligibleCross (l r : E → V) (Z : Finset V) (C : ℕ) :=
  {c : {S : Finset E // S.card≤2*C} // ∀ e∈c.val, CrossesPrefix l r Z e}

instance crossIsEligible (l r : E → V) (Z : Finset V) (c : Finset E) :
    Decidable (∀ e∈c, CrossesPrefix l r Z e) := by
  unfold CrossesPrefix
  infer_instance

def blockGuessEquiv (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) :
    BlockGuess l r Z F del side C ≃
      (Σ c : EligibleCross l r Z C,
        SuffixGuess Z (suffixMarks l r Z c.val.val del) side × FinalPartners E F) where
  toFun g := ⟨⟨g.cross,g.crossing⟩,g.suffix,g.finalPartners⟩
  invFun z := ⟨z.1.val,z.1.property,z.2.1,z.2.2⟩
  left_inv g := by cases g; rfl
  right_inv z := by rcases z with ⟨⟨c,hc⟩,s,f⟩; rfl

instance blockGuessFintype (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) :
    Fintype (BlockGuess l r Z F del side C) :=
  Fintype.ofEquiv _ (blockGuessEquiv l r Z F del side C).symm

instance blockGuessDecidableEq (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) :
    DecidableEq (BlockGuess l r Z F del side C) :=
  (blockGuessEquiv l r Z F del side C).injective.decidableEq

def blockGuesses (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) :
    Finset (BlockGuess l r Z F del side C) := Finset.univ

theorem blockGuesses_complete (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ)
    (g : BlockGuess l r Z F del side C) : g∈blockGuesses l r Z F del side C := Finset.mem_univ _

theorem blockGuesses_count (l r : E → V) (Z F del : Finset V) (side : V → Bool)
    (C u n m : ℕ) (hN : 2≤n) (hV : Fintype.card V≤n) (hD : del.card≤u)
    (hE : Fintype.card E+1≤n^m) :
    (blockGuesses l r Z F del side C).card≤n^(2*C*m+3*(2*C+u)+2*m*F.card) := by
  rw [blockGuesses,Finset.card_univ,← Nat.card_eq_fintype_card]
  exact blockGuess_card l r Z F del side C u n m hN hV hD hE

end PmrLogGap.Boundary
