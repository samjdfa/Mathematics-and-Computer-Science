import PmrLogGap.SweepResources

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

def TouchesPrefix (l r : E → V) (P : Finset V) (e : E) : Prop :=
  l e∈P ∨ r e∈P

def CrossesPrefix (l r : E → V) (P : Finset V) (e : E) : Prop :=
  (l e∈P ∧ r e∉P) ∨ (l e∉P ∧ r e∈P)

def prefixEdges (l r : E → V) (P : Finset V) (M : Finset E) : Finset E :=
  M.filter (fun e => l e∈P ∨ r e∈P)

def crossingEdges (l r : E → V) (P : Finset V) (M : Finset E) : Finset E :=
  M.filter (fun e => (l e∈P ∧ r e∉P) ∨ (l e∉P ∧ r e∈P))

noncomputable def replacePrefix (l r : E → V) (P : Finset V) (record M : Finset E) : Finset E := by
  classical
  exact record ∪ M.filter (fun e => ¬ TouchesPrefix l r P e)

structure PrefixMatching (l r : E → V) (P : Finset V) (d : V → Prop) [DecidablePred d]
    (record : Finset E) : Prop where
  touches : ∀ e∈record, TouchesPrefix l r P e
  covered : ∀ x∈P, (incident l r record x).card=if d x then 0 else 1

theorem prefixEdges_is_record (l r : E → V) (P : Finset V) (d : V → Prop) [DecidablePred d]
    (M : Finset E) (h : CoversExactly l r d M) : PrefixMatching l r P d (prefixEdges l r P M) := by
  classical
  refine ⟨fun e he => (Finset.mem_filter.mp he).2,?_⟩
  intro x hx
  have hEq : incident l r (prefixEdges l r P M) x=incident l r M x := by
    ext e
    simp only [incident,prefixEdges,Finset.mem_filter]
    constructor
    · rintro ⟨⟨he,_⟩,ht⟩
      exact ⟨he,ht⟩
    · rintro ⟨he,ht⟩
      have hTouch : TouchesPrefix l r P e := ht.elim (fun h => Or.inl (h.symm ▸ hx))
        (fun h => Or.inr (h.symm ▸ hx))
      exact ⟨⟨he,hTouch⟩,ht⟩
  rw [hEq,h x]

theorem crossingEdges_prefix (l r : E → V) (P : Finset V) (M : Finset E) :
    crossingEdges l r P (prefixEdges l r P M)=crossingEdges l r P M := by
  classical
  ext e
  simp only [crossingEdges,prefixEdges,Finset.mem_filter]
  constructor
  · rintro ⟨⟨he,_⟩,hc⟩
    exact ⟨he,hc⟩
  · rintro ⟨he,hc⟩
    exact ⟨⟨he,hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩,hc⟩

theorem replacePrefix_inside_incident (l r : E → V) (P : Finset V)
    (record M : Finset E) {x : V} (hx : x∈P) :
    incident l r (replacePrefix l r P record M) x=incident l r record x := by
  classical
  ext e
  simp only [incident,replacePrefix,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro ⟨he | ⟨_,hn⟩,ht⟩
    · exact ⟨he,ht⟩
    · exact (hn (ht.elim (fun h => Or.inl (h.symm ▸ hx)) (fun h => Or.inr (h.symm ▸ hx)))).elim
  · rintro ⟨he,ht⟩
    exact ⟨Or.inl he,ht⟩

theorem replacePrefix_outside_incident (l r : E → V) (P : Finset V)
    (record M : Finset E) (hTouch : ∀ e∈record, TouchesPrefix l r P e)
    (hCross : crossingEdges l r P record=crossingEdges l r P M) {x : V} (hx : x∉P) :
    incident l r (replacePrefix l r P record M) x=incident l r M x := by
  classical
  have hClass (e : E) (ht : Touches l r x e) (hp : TouchesPrefix l r P e) :
      CrossesPrefix l r P e := by
    rcases ht with h|h
    · have hn : l e∉P := fun he => hx (h ▸ he)
      exact Or.inr ⟨hn,hp.resolve_left hn⟩
    · have hn : r e∉P := fun he => hx (h ▸ he)
      exact Or.inl ⟨hp.resolve_right hn,hn⟩
  ext e
  simp only [incident,replacePrefix,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro ⟨he|⟨he,_⟩,ht⟩
    · have hc : e∈crossingEdges l r P record :=
        Finset.mem_filter.mpr ⟨he,hClass e ht (hTouch e he)⟩
      rw [hCross] at hc
      exact ⟨(Finset.mem_filter.mp hc).1,ht⟩
    · exact ⟨he,ht⟩
  · rintro ⟨he,ht⟩
    by_cases h : TouchesPrefix l r P e
    · have hc : e∈crossingEdges l r P M := Finset.mem_filter.mpr ⟨he,hClass e ht h⟩
      rw [← hCross] at hc
      exact ⟨Or.inl (Finset.mem_filter.mp hc).1,ht⟩
    · exact ⟨Or.inr ⟨he,h⟩,ht⟩

/-- Replacing a prefix by any generated record with the same
crossing edges gives an actual feasible completion. Agreement
of their outer incidences is separate for each matching. -/
theorem replacePrefix_covers (l r : E → V) (P : Finset V) (d : V → Prop) [DecidablePred d]
    (record M : Finset E) (hRecord : PrefixMatching l r P d record) (h : CoversExactly l r d M)
    (hCross : crossingEdges l r P record=crossingEdges l r P M) :
    CoversExactly l r d (replacePrefix l r P record M) := by
  intro x
  by_cases hx : x∈P
  · rw [replacePrefix_inside_incident l r P record M hx,hRecord.covered x hx]
  · rw [replacePrefix_outside_incident l r P record M hRecord.touches hCross hx,h x]

theorem replacePrefix_recovers_exact_record (l r : E → V) (P : Finset V) (record M : Finset E)
    (hTouch : ∀ e∈record, TouchesPrefix l r P e) :
    prefixEdges l r P (replacePrefix l r P record M)=record := by
  classical
  ext e
  simp only [prefixEdges,replacePrefix,Finset.mem_filter,Finset.mem_union]
  exact ⟨fun ⟨h,ht⟩ => h.elim id (fun hh => (hh.2 ht).elim),fun h => ⟨Or.inl h,hTouch e h⟩⟩

private theorem incident_equal_disagreement_at (l r : E → V) (M N M' N' : Finset E)
    (x : V) (hM : incident l r M x=incident l r M' x)
    (hN : incident l r N x=incident l r N' x) :
    (∃ e∈N \\ M, l e=x) ↔ (∃ e∈N' \\ M', l e=x) := by
  have hAt {S T : Finset E} {e : E} (he : l e=x) (h : incident l r S x=incident l r T x) :
      e∈S ↔ e∈T := by
    have h' : e∈incident l r S x ↔ e∈incident l r T x := h ▸ Iff.rfl
    simpa [incident,Touches,he] using h'
  constructor <;> rintro ⟨e,h,he⟩ <;> obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
  · exact ⟨e,Finset.mem_sdiff.mpr ⟨(hAt he hN).mp hp,fun m => hn ((hAt he hM).mpr m)⟩,he⟩
  · exact ⟨e,Finset.mem_sdiff.mpr ⟨(hAt he hN).mpr hp,fun m => hn ((hAt he hM).mp m)⟩,he⟩

/-- Keeping a cheaper stored record never raises the cost of the
feasible completion. The disagreement indicator is unchanged
on every charged vertex beyond the cut. -/
theorem cheaper_prefix_record (l r : E → V) (P W : Finset V)
    (M N m n : Finset E) (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (hm : PrefixMatching l r P dM m) (hn : PrefixMatching l r P dN n)
    (hMc : crossingEdges l r P m=crossingEdges l r P M)
    (hNc : crossingEdges l r P n=crossingEdges l r P N)
    (hCost : (disagreement l (W∩P) m n).card≤(disagreement l (W∩P) M N).card) :
    let M' := replacePrefix l r P m M
    let N' := replacePrefix l r P n N
    CoversExactly l r dM M' ∧ CoversExactly l r dN N' ∧
      prefixEdges l r P M'=m ∧ prefixEdges l r P N'=n ∧
      (disagreement l W M' N').card≤(disagreement l W M N).card := by
  classical
  let M' := replacePrefix l r P m M
  let N' := replacePrefix l r P n N
  refine ⟨replacePrefix_covers l r P dM m M hm hM hMc,replacePrefix_covers l r P dN n N hn hN hNc,
    replacePrefix_recovers_exact_record l r P m M hm.touches,
    replacePrefix_recovers_exact_record l r P n N hn.touches,?_⟩
  have split (U V : Finset E) :
      disagreement l W U V=disagreement l (W∩P) U V ∪ disagreement l (W \\ P) U V := by
    ext x
    simp [disagreement]
    tauto
  have disjoint (U V : Finset E) :
      Disjoint (disagreement l (W∩P) U V) (disagreement l (W \\ P) U V) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).2 ((Finset.mem_inter.mp (Finset.mem_filter.mp h₁).1).2)
  have hIn : disagreement l (W∩P) M' N'=disagreement l (W∩P) m n := by
    ext x
    simp only [disagreement,Finset.mem_filter]
    apply and_congr_right
    intro hx
    have hP := (Finset.mem_inter.mp hx).2
    exact incident_equal_disagreement_at l r M' N' m n x (replacePrefix_inside_incident l r P m M hP)
      (replacePrefix_inside_incident l r P n N hP)
  have hOut : disagreement l (W \\ P) M' N'=disagreement l (W \\ P) M N := by
    ext x
    simp only [disagreement,Finset.mem_filter]
    apply and_congr_right
    intro hx
    have hP := (Finset.mem_sdiff.mp hx).2
    exact incident_equal_disagreement_at l r M' N' M N x
      (replacePrefix_outside_incident l r P m M hm.touches hMc hP)
      (replacePrefix_outside_incident l r P n N hn.touches hNc hP)
  rw [split M' N',split M N,Finset.card_union_of_disjoint (disjoint M' N'),
    Finset.card_union_of_disjoint (disjoint M N),hIn,hOut]
  exact Nat.add_le_add_right hCost _

end PmrLogGap.Boundary
