import Saf.NumberedScalarDecoder
import Saf.GlueSwitching

open scoped BigOperators

namespace Saf.Scalar

universe u
variable {G : Type*} [Group G] [Fintype G]

noncomputable def trialInteger {V E J : Type*} [Fintype V] [Fintype E] [Fintype J] {L : ℕ}
    (D : GainDigraph V E G) (v : J → RowType L G → ℕ) : ℕ := by
  classical
  letI : DecidableLE (TrialBase J L G) := Classical.decRel _
  exact scalarInteger D trialAction (trialMultiplicity_invariant v)

theorem trialInteger_eq_of_switching {V E V' E' J : Type*}
    [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [Fintype J] {L : ℕ}
    {D : GainDigraph V E G} {D' : GainDigraph V' E' G}
    (h : SwitchingIso D D') (v : J → RowType L G → ℕ) :
    trialInteger D v=trialInteger D' v := by
  classical
  letI : DecidableLE (TrialBase J L G) := Classical.decRel _
  exact h.scalarInteger_eq trialAction (trialMultiplicity_invariant v)

theorem trialInteger_empty {V E J : Type*} [Fintype V] [Fintype E] [Fintype J]
    [IsEmpty V] {L : ℕ} (D : GainDigraph V E G) (v : J → RowType L G → ℕ) :
    trialInteger D v=1 := by
  classical
  letI : IsEmpty E := ⟨fun e => isEmptyElim (D.tail e)⟩
  letI : Fintype (V → Marked (trialMultiplicity v)) := Fintype.ofFinite _
  have hUnique : Unique (V → Marked (trialMultiplicity v)) :=
    ⟨⟨fun x => isEmptyElim x⟩,fun f => funext (fun x => isEmptyElim x)⟩
  letI := hUnique
  simp [trialInteger,scalarInteger,totalLength]

theorem trialInteger_ge_card {V E J : Type*} [Fintype V] [Fintype E] [Fintype J]
    [Nonempty V] {L : ℕ} (D : GainDigraph V E G) (v : J → RowType L G → ℕ) :
    Nat.card (Marked (trialMultiplicity v))≤trialInteger D v := by
  classical
  letI : Fintype (Marked (trialMultiplicity v)) := Fintype.ofFinite _
  letI : Fintype (V → Marked (trialMultiplicity v)) := Fintype.ofFinite _
  letI : DecidableLE (TrialBase J L G) := Classical.decRel _
  let x : V := Classical.choice inferInstance
  let hv := trialMultiplicity_invariant v
  let f (a : Marked (trialMultiplicity v)) : V → Marked (trialMultiplicity v) := fun _ => a
  have hInj : Function.Injective f := fun a b h => congrFun h x
  calc
    Nat.card (Marked (trialMultiplicity v)) ≤ Fintype.card (V → Marked (trialMultiplicity v)) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hInj
    _ = ∑ _a : V → Marked (trialMultiplicity v), (1:ℕ) := by simp
    _ ≤ trialInteger D v := by
      change _ ≤ ∑ a : V → Marked (trialMultiplicity v), 2^totalLength D trialAction hv a
      exact Finset.sum_le_sum (fun _ _ => Nat.succ_le_of_lt (by positivity))

theorem trial_target_two {J : Type*} [Fintype J] [Nonempty J] {L : ℕ} (hL : 2≤L)
    (v : J → RowType L G → ℕ) : 1<Nat.card (Marked (trialMultiplicity v)) := by
  classical
  let j : J := Classical.choice inferInstance
  let f (i : Fin 2) : Marked (trialMultiplicity v) := .inl ⟨j,⟨Fin.castLE hL i,1⟩⟩
  have hi : Function.Injective f := by
    intro i k he
    apply Fin.ext
    exact congrArg (fun x : TrialBase J L G => x.point.row.val) (Sum.inl.inj he)
  have h := Nat.card_le_card_of_injective f hi
  simpa using h

/-- Exact switching recovery on the numbered family once the
sample distinguishes their lists of nontrivial components. -/
theorem numbered_switching_from_products {N p d S r : ℕ} [Fact p.Prime]
    (coord : RowType (p-1) G ≃ Fin d) (hS : 0<S) (hR : 0<r) (w : Fin r → Fin d → Fin S)
    (t B R₀ R₁ T : ℕ) (ht : r+1=2^t) (hN : N<p) (hp : 2<p) (hG : Fintype.card G<p)
    (hR₀ : N.choose 2<R₀) (hR₁ : N.choose 2*(2*r*S-1)<R₁) (hB : 3*N.choose 2<B)
    (hBT : 1≤B*T) (hWidth : (B*T)^N*2^(3*N.choose 2)<2^B)
    (v : Option (Fin r) → RowType (p-1) G → ℕ)
    (hDiv : ∀ j a, p∣v j a) (hSize : Nat.card (Marked (trialMultiplicity v))≤B*T)
    (hCode : ∀ a : Anchors (TrialBase (Option (Fin r)) (p-1) G),
      (markedIntervalCount (v := trialMultiplicity v) (.inl a.val.1) (.inl a.val.2) :
        ZMod (B*(R₀*R₁))) =
        (B:ZMod (B*(R₀*R₁)))*(1+R₀*trialWeight (sampledWeights coord w) a))
    (hSample : ∀ P Q : NumberedPresentation N G,
      P.trialProductFor coord r hS w=Q.trialProductFor coord r hS w →
      P.componentList.Perm Q.componentList)
    (P Q : NumberedPresentation N G) :
    numberedInteger P v=numberedInteger Q v ↔ Nonempty (SwitchingIso P.digraph Q.digraph) := by
  classical
  letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
  constructor
  · intro he
    have hDecoded := equal_numbered_integers_give_equal_products coord hS hR w t B R₀ R₁ T ht
      hN hp hG hR₀ hR₁ hB hBT hWidth v hDiv hSize hCode P Q he
    obtain ⟨e,hComp⟩ := component_class_bijection P.ranked Q.ranked N
      P.vertex_count_le Q.vertex_count_le P.simple Q.simple (hSample P Q hDecoded.2)
    letI : Nonempty (TrialBase (Option (Fin r)) (p-1) G) :=
      ⟨⟨none,⟨⟨0,by omega⟩,1⟩⟩⟩
    have hIso := isolate_count_from_component_bijection P.digraph Q.digraph trialAction
      (trialMultiplicity_invariant v) (trial_target_two (by omega) v) e hComp he
    exact switching_of_components_and_isolates P.digraph Q.digraph e hComp hIso
  · rintro ⟨e⟩
    exact trialInteger_eq_of_switching e v

def SeparatesRanked (N : ℕ) {J : Type*} [Fintype J] {L : ℕ}
    (v : J → RowType L G → ℕ) : Prop :=
  ∀ {V E V' E' : Type u} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    (D : RankedDigraph V E G) (D' : RankedDigraph V' E' G),
    Fintype.card V≤N → Fintype.card V'≤N →
    SimpleArcs D.digraph → SimpleArcs D'.digraph →
    (trialInteger D.digraph v=trialInteger D'.digraph v ↔ Nonempty (SwitchingIso D.digraph D'.digraph))

private theorem empty_switching {V E V' E' : Type*} [IsEmpty V] [IsEmpty V']
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G) :
    Nonempty (SwitchingIso D D') := by
  letI : IsEmpty E := ⟨fun e => isEmptyElim (D.tail e)⟩
  letI : IsEmpty E' := ⟨fun e => isEmptyElim (D'.tail e)⟩
  let e : ∀ {A B : Type*} [IsEmpty A] [IsEmpty B], A ≃ B := fun {A B} _ _ =>
    ⟨isEmptyElim,isEmptyElim,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  exact ⟨⟨e,e,isEmptyElim,fun a => isEmptyElim a,fun a => isEmptyElim a,fun a => isEmptyElim a⟩⟩

/-- Every supported input reduces to the actual numbered family.
An empty input has scalar one and every nonempty input has scalar
at least the number of points in the common target. -/
theorem separatesRanked_of_numbered {N L : ℕ} {J : Type*} [Fintype J]
    (v : J → RowType L G → ℕ) (hX : 1<Nat.card (Marked (trialMultiplicity v)))
    (h : ∀ P Q : NumberedPresentation N G, trialInteger P.digraph v=trialInteger Q.digraph v →
      Nonempty (SwitchingIso P.digraph Q.digraph)) : SeparatesRanked.{u} N v := by
  classical
  intro V E V' E' _ _ _ _ D D' hV hV' hSimple hSimple'
  refine ⟨?_,fun ⟨e⟩ => trialInteger_eq_of_switching e v⟩
  intro he
  cases isEmpty_or_nonempty V with
  | inl h₀ =>
    letI := h₀
    cases isEmpty_or_nonempty V' with
    | inl h₀' =>
      letI := h₀'
      exact empty_switching D.digraph D'.digraph
    | inr hPos' =>
      letI := hPos'
      rw [trialInteger_empty D.digraph v] at he
      exact (Nat.not_lt_of_ge ((trialInteger_ge_card D'.digraph v).trans_eq he.symm) hX).elim
  | inr hPos =>
    letI := hPos
    cases isEmpty_or_nonempty V' with
    | inl h₀' =>
      letI := h₀'
      rw [trialInteger_empty D'.digraph v] at he
      exact (Nat.not_lt_of_ge ((trialInteger_ge_card D.digraph v).trans_eq he) hX).elim
    | inr hPos' =>
      letI := hPos'
      obtain ⟨P,⟨e⟩⟩ := represented_by_numbered D N Fintype.card_pos hV hSimple
      obtain ⟨Q,⟨e'⟩⟩ := represented_by_numbered D' N Fintype.card_pos hV' hSimple'
      obtain ⟨e₀⟩ := h P Q ((trialInteger_eq_of_switching e v).symm.trans
        (he.trans (trialInteger_eq_of_switching e' v)))
      exact ⟨e.trans (e₀.trans e'.symm)⟩

end Saf.Scalar
