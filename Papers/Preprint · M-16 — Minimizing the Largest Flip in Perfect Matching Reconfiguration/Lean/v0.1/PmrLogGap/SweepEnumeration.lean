import PmrLogGap.SweepForwardRestriction
import PmrLogGap.SweepResources

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Original edge labels allowed at each charged vertex on
the final level of a sweep block. There are at most two. -/
abbrev FinalPartners (E : Type*) [DecidableEq E] (F : Finset V) :=
  F → {s : Finset E // s.card≤2}

noncomputable def finalPartnerChoices (l r : E → V) (F : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N) :
    FinalPartners E F := by
  intro x
  let S := incident l r M x.val
  let T := incident l r N x.val
  refine ⟨S∪T,?_⟩
  have ha : S.card≤1 := by dsimp [S]; rw [hM]; split <;> decide
  have hb : T.card≤1 := by dsimp [T]; rw [hN]; split <;> decide
  exact (Finset.card_union_le S T).trans (by omega)

theorem finalPartners_contains_original_left (l r : E → V) (F : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (x : F) (e : E) (he : e∈M∪N) (hx : l e=x.val) :
    e∈(finalPartnerChoices l r F M N dM dN hM hN x).val := by
  rcases Finset.mem_union.mp he with hm|hn
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,Or.inl hx⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,Or.inl hx⟩)

theorem finalPartners_card (F : Finset V) (n m : ℕ) (hE : Fintype.card E+1≤n^m) :
    Nat.card (FinalPartners E F)≤n^(2*m*F.card) := by
  classical
  have hc := bounded_subsets_card (A := E) 2
  rw [Nat.card_fun,Nat.card_eq_fintype_card]
  calc
    _ ≤ ((Fintype.card E+1)^2)^F.card := Nat.pow_le_pow_left hc _
    _ ≤ ((n^m)^2)^F.card := Nat.pow_le_pow_left (Nat.pow_le_pow_left hE 2) _
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm m 2]

/-- A complete choice at a cut consists of the next original
crossing inventory, one of the admissible short suffix patterns,
and the charged final-level partners. -/
structure BlockGuess (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) where
  cross : {S : Finset E // S.card≤2*C}
  crossing : ∀ e∈cross.val, CrossesPrefix l r Z e
  suffix : SuffixGuess Z (suffixMarks l r Z cross.val del) side
  finalPartners : FinalPartners E F

private theorem blockGuess_injective (l r : E → V) (Z F del : Finset V) (side : V → Bool) (C : ℕ) :
    Function.Injective (fun g : BlockGuess l r Z F del side C =>
      (⟨g.cross,(g.suffix,g.finalPartners)⟩ :
        Σ s : {S : Finset E // S.card≤2*C},
          SuffixGuess Z (suffixMarks l r Z s.val del) side × FinalPartners E F)) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

theorem blockGuess_card (l r : E → V) (Z F del : Finset V) (side : V → Bool)
    (C u n m : ℕ) (hN : 2≤n) (hV : Fintype.card V≤n) (hD : del.card≤u)
    (hE : Fintype.card E+1≤n^m) :
    Nat.card (BlockGuess l r Z F del side C)≤n^(2*C*m+3*(2*C+u)+2*m*F.card) := by
  classical
  let Cross := {S : Finset E // S.card≤2*C}
  let Tail (s : Cross) := SuffixGuess Z (suffixMarks l r Z s.val del) side × FinalPartners E F
  have hBound (s : Cross) : Nat.card (Tail s)≤n^(3*(2*C+u)+2*m*F.card) := by
    have hMark := suffixMarks_card l r Z s.val del C u s.property hD
    have hZ : Z.card≤n := (Finset.card_le_univ Z).trans hV
    have hM : (suffixMarks l r Z s.val del).card≤n :=
      (Finset.card_le_univ _).trans hV
    have hGuess := suffix_guess_count Z _ side n (2*C+u) hN hZ hM hMark
    rw [Tail,Nat.card_prod,pow_add]
    exact Nat.mul_le_mul hGuess (finalPartners_card F n m hE)
  have hCross : Nat.card Cross≤n^(2*C*m) := by
    exact (bounded_subsets_card (A := E) (2*C)).trans
      ((Nat.pow_le_pow_left hE _).trans_eq (by rw [← pow_mul,Nat.mul_comm]))
  have hFin (s : Cross) : Finite (Tail s) := by
    apply Finite.of_injective (fun g : Tail s => (g.1.partner,g.2))
    intro a b h
    cases a with
    | mk p q =>
      cases b with
      | mk p' q' =>
        have h1 : p.partner=p'.partner := congrArg Prod.fst h
        have h2 : q=q' := congrArg Prod.snd h
        cases p
        cases p'
        cases h1
        cases h2
        rfl
  letI (s : Cross) : Fintype (Tail s) := Fintype.ofFinite _
  calc
    _ ≤ Nat.card (Σ s : Cross, Tail s) :=
      Nat.card_le_card_of_injective _ (blockGuess_injective l r Z F del side C)
    _ = ∑ s : Cross, Nat.card (Tail s) := by simp [Nat.card_eq_fintype_card,Fintype.card_sigma]
    _ ≤ ∑ _s : Cross, n^(3*(2*C+u)+2*m*F.card) := Finset.sum_le_sum (fun s _ => hBound s)
    _ = Nat.card Cross*n^(3*(2*C+u)+2*m*F.card) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hCross

/-- The suffix replacement retains no more than one additional
original interior vertex per two paired marks. The weaker
2·marks bound suffices for the enumeration exponent. -/
theorem suffix_kept_card (Z marks : Finset V) (side : V → Bool) (D : SuffixGuess Z marks side) :
    D.kept.card≤2*marks.card := by
  classical
  let inner (x : marks) : Finset V :=
    match D.partner x with
    | some (_,some a) => {a.val}
    | _ => ∅
  have hCard (x : marks) : (inner x).card≤1 := by
    unfold inner
    cases h : D.partner x with
    | none => simp [h]
    | some p =>
      obtain ⟨a,b⟩ := p
      cases b <;> simp [h]
  change (marks∪Finset.univ.biUnion inner).card≤_
  calc
    _ ≤ marks.card+(Finset.univ.biUnion inner).card := Finset.card_union_le _ _
    _ ≤ marks.card+∑ x : marks, (inner x).card := Nat.add_le_add_left (Finset.card_biUnion_le _ _) _
    _ ≤ marks.card+∑ x : marks, 1 := Nat.add_le_add_left (Finset.sum_le_sum (fun x _ => hCard x)) _
    _ = _ := by simp; omega

end PmrLogGap.Boundary
