import Saf.BinaryCWitness

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex FArc

abbrev BinaryFVertex (h : ℕ) := FVertex ⊕ (FSite × BinaryVertex h)
abbrev BinaryFArm (h : ℕ) := FSite × (Unit ⊕ BinaryEdge h)
abbrev BinaryFEdge (h : ℕ) := FArc ⊕ BinaryFArm h

def binaryFGraph (G : Type*) [Group G] (h : ℕ) :
    GainDigraph (BinaryFVertex h) (BinaryFEdge h) G where
  tail
    | .inl e => .inl ((fCore G).tail e)
    | .inr (s,.inl _) =>
      if s.1 then .inl (fSiteRoot s) else .inr (s,binaryRoot h)
    | .inr (s,.inr e) => .inr (s,(binaryGraph G h (!s.1)).tail e)
  head
    | .inl e => .inl ((fCore G).head e)
    | .inr (s,.inl _) =>
      if s.1 then .inr (s,binaryRoot h) else .inl (fSiteRoot s)
    | .inr (s,.inr e) => .inr (s,(binaryGraph G h (!s.1)).head e)
  gain _ := 1

def binaryFRoot (h : ℕ) : BinaryFVertex h → FVertex :=
  Sum.elim id (fun s => fSiteRoot s.1)

def binaryFColor (h : ℕ) : BinaryFVertex h → Bool
  | .inl v => fCoreColor v
  | .inr (s,x) => xor (!(fCoreColor (fSiteRoot s))) (decide (binaryDepth h x%2=1))

theorem binaryF_order (h : ℕ) :
    Fintype.card (BinaryFVertex h)=8+4*(2^(h+1)-1) ∧
    Fintype.card (BinaryFEdge h)=Fintype.card (BinaryFVertex h) := by
  have hV : Fintype.card FVertex=8 := by decide
  have hE : Fintype.card FArc=8 := by decide
  have hb₁ := binaryVertex_count h
  have hb₂ := binaryEdge_count h
  simp [BinaryFVertex,BinaryFEdge,BinaryFArm,FSite,hV,hE]
  omega

theorem binaryF_bipartite (G : Type*) [Group G] (h : ℕ) (e : BinaryFEdge h) :
    binaryFColor h ((binaryFGraph G h).tail e)≠binaryFColor h ((binaryFGraph G h).head e) := by
  rcases e with (e|⟨⟨b,c⟩,(_|e)⟩)
  · cases e <;> decide
  · cases b <;> cases c <;> simp [binaryFGraph,binaryFColor,binary_root_depth,fCoreColor,fSiteRoot]
  · have hd := binary_adjacent_depth h e
    have hp : binaryDepth h (binaryLower h e)%2=1 ↔ ¬binaryDepth h (binaryUpper h e)%2=1 := by omega
    cases b <;> cases c <;> by_cases he : binaryDepth h (binaryUpper h e)%2=1 <;>
      simp [binaryFGraph,binaryFColor,binaryGraph,fCoreColor,fSiteRoot,hp,he]

def binaryFArmSide (h : ℕ) (e : BinaryFArm h) : Set (BinaryFVertex h)
  | .inl _ => False
  | .inr (s,x) => s=e.1 ∧ match e.2 with
    | .inl _ => True
    | .inr a => x∈binaryCut h a

theorem binaryFArmSide_own (G : Type*) [Group G] (h : ℕ) (e : BinaryFArm h) :
    ¬ (((binaryFGraph G h).tail (.inr e))∈binaryFArmSide h e ↔
        ((binaryFGraph G h).head (.inr e))∈binaryFArmSide h e) := by
  rcases e with ⟨⟨b,c⟩,(_|e)⟩
  · cases b <;> simp [binaryFArmSide,binaryFGraph]
  · have hh := binaryCut_bounds h e
    cases b <;> simp [binaryFArmSide,binaryFGraph,binaryGraph,hh]

theorem binaryFArmSide_other (G : Type*) [Group G] (h : ℕ) (e : BinaryFArm h)
    (f : BinaryFEdge h) (hNe : f≠.inr e) :
    ((binaryFGraph G h).tail f)∈binaryFArmSide h e ↔
      ((binaryFGraph G h).head f)∈binaryFArmSide h e := by
  obtain ⟨s,e⟩ := e
  cases f with
  | inl f => rfl
  | inr f =>
    obtain ⟨t,f⟩ := f
    by_cases hst : t=s
    · subst t
      rcases s with ⟨b,c⟩
      rcases e with (⟨⟩|e) <;> rcases f with (⟨⟩|f)
      · exact (hNe rfl).elim
      · rfl
      · have hRoot := binaryCut_root h e
        cases b <;> simp [binaryFArmSide,binaryFGraph,hRoot]
      · have h' : f≠e := fun hh => hNe (by subst f; rfl)
        have hh := binaryCut_other h e f h'
        cases b
        · simpa [binaryFArmSide,binaryFGraph,binaryGraph] using hh
        · simpa [binaryFArmSide,binaryFGraph,binaryGraph] using hh.symm
    · rcases t with ⟨b,c⟩
      cases b <;> cases f <;> simp [binaryFArmSide,binaryFGraph,hst]

theorem binaryF_arms_forced (G : Type*) [Group G] (h : ℕ) (S : Set (BinaryFEdge h))
    (hD : Dijoin (binaryFGraph G h) S) (a : BinaryFArm h) : Sum.inr a∈S := by
  classical
  let D := binaryFGraph G h
  let W := binaryFArmSide h a
  let U := if D.tail (.inr a)∈W then W else Wᶜ
  have hSep := binaryFArmSide_own G h a
  change ¬ (D.tail (.inr a)∈W ↔ D.head (.inr a)∈W) at hSep
  have hA : D.tail (.inr a)∈U ∧ D.head (.inr a)∉U := by
    by_cases ht : D.tail (.inr a)∈W
    · simp only [U,if_pos ht]
      exact ⟨ht,fun hh => hSep (iff_of_true ht hh)⟩
    · simp only [U,if_neg ht,Set.mem_compl_iff]
      exact ⟨ht,not_not_intro (by by_contra hh; exact hSep (iff_of_false ht hh))⟩
  have hOthers (e : BinaryFEdge h) (he : e≠.inr a) : D.tail e∈U ↔ D.head e∈U := by
    have hh := binaryFArmSide_other G h a e he
    dsimp [U]
    split
    · exact hh
    · exact not_congr hh
  have hCut : DirectedCut D U := ⟨⟨.inr a,hA⟩,fun e he => by
    by_cases h : e=.inr a
    · exact h.symm ▸ hA.1
    · exact (hOthers e h).mpr he⟩
  obtain ⟨e,he,ht,hh⟩ := hD U hCut
  have hEq : e=.inr a := by by_contra hn; exact hh ((hOthers e hn).mp ht)
  exact hEq ▸ he

theorem binaryF_arm_root_eq (G : Type*) [Group G] (h : ℕ) (a : BinaryFArm h) :
    binaryFRoot h ((binaryFGraph G h).tail (.inr a))=
      binaryFRoot h ((binaryFGraph G h).head (.inr a)) := by
  rcases a with ⟨⟨(_|_),b⟩,(_|_)⟩ <;> rfl

theorem binaryF_dijoin (G : Type*) [Group G] (h : ℕ) (S : Set (BinaryFEdge h)) :
    Dijoin (binaryFGraph G h) S ↔
      (∀ a : BinaryFArm h, Sum.inr a∈S) ∧ Dijoin (fCore G) (Sum.inl ⁻¹' S) := by
  let D := binaryFGraph G h
  constructor
  · intro hD
    refine ⟨binaryF_arms_forced G h S hD,?_⟩
    intro U hU
    let W := binaryFRoot h ⁻¹' U
    have hW : DirectedCut D W := by
      obtain ⟨e,he⟩ := hU.1
      refine ⟨⟨.inl e,he⟩,?_⟩
      intro a ha
      cases a with
      | inl a => exact hU.2 a ha
      | inr a => exact (binaryF_arm_root_eq G h a).symm ▸ ha
    obtain ⟨e,he,ht,hh⟩ := hD W hW
    cases e with
    | inl e => exact ⟨e,he,ht,hh⟩
    | inr e => exact (hh (binaryF_arm_root_eq G h e ▸ ht)).elim
  · rintro ⟨hArms,hCore⟩ W hW
    obtain ⟨e,ht,hh⟩ := hW.1
    cases e with
    | inr e => exact ⟨.inr e,hArms e,ht,hh⟩
    | inl e =>
      obtain ⟨a,ha,ht',hh'⟩ := hCore (Sum.inl ⁻¹' W) ⟨⟨e,ht,hh⟩,fun e => hW.2 (.inl e)⟩
      exact ⟨.inl a,ha,ht',hh'⟩

end Saf.OrderedWitness
