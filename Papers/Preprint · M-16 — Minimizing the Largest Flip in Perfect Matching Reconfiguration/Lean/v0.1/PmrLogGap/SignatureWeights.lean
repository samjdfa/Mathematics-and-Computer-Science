import PmrLogGap.SignatureFibers
import PmrLogGap.Signatures

open scoped BigOperators

namespace PmrLogGap.RelativeRoute

variable {B W C : Type*} [Fintype B] [Fintype W] [Fintype C]
  [DecidableEq B] [DecidableEq W] [DecidableEq C] {adj : B → W → Prop}

noncomputable def matchingEdges (M : Perfect adj) : Finset (B × W) :=
  Finset.univ.image (fun b => (b,M.val b))

theorem mem_matchingEdges (M : Perfect adj) (e : B × W) :
    e ∈ matchingEdges M ↔ e.2 = M.val e.1 := by
  constructor
  · rintro h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨e.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩

theorem mismatch_edge_difference (M N : Perfect adj) :
    (matchingEdges N \ matchingEdges M).card = (mismatches M N).card := by
  classical
  have hS : matchingEdges N \ matchingEdges M =
      (mismatches M N).image (fun b => (b,N.val b)) := by
    ext e
    simp only [Finset.mem_sdiff,mem_matchingEdges,Finset.mem_image,mismatches,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨he,hn⟩
      exact ⟨e.1,fun h => hn (he.trans h.symm),Prod.ext rfl he.symm⟩
    · rintro ⟨b,hn,rfl⟩
      exact ⟨rfl,hn.symm⟩
  rw [hS,Finset.card_image_of_injective]
  exact fun _ _ he => congrArg Prod.fst he

noncomputable def internalEdges (colorB : B → C) (colorW : W → C)
    (M : Perfect adj) (i : C) : Finset (B × W) :=
  (matchingEdges M).filter (fun e => colorB e.1 = i ∧ colorW e.2 = i)

theorem mem_crossing_edges (colorB : B → C) (colorW : W → C) (M : Perfect adj)
    (e : B × W) :
    e ∈ crossSignature colorB colorW M ↔
      e ∈ matchingEdges M ∧ colorB e.1 ≠ colorW e.2 := by
  classical
  rw [mem_matchingEdges]
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact ⟨rfl,(Finset.mem_filter.mp hb).2⟩
  · rintro ⟨he,hne⟩
    exact Finset.mem_image.mpr ⟨e.1,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simpa only [he] using hne⟩,Prod.ext rfl he.symm⟩

/-- The exact directional discrepancy is the signature change
plus the sum of the directional discrepancies in each part.
The internal edge sets can have different sizes on the two sides. -/
theorem mismatch_by_parts (colorB : B → C) (colorW : W → C) (M N : Perfect adj) :
    (mismatches M N).card =
      (crossSignature colorB colorW N \ crossSignature colorB colorW M).card +
        ∑ i : C, (internalEdges colorB colorW N i \ internalEdges colorB colorW M i).card := by
  classical
  let U (i : Option C) : Finset (B × W) :=
    match i with
    | none => crossSignature colorB colorW N \ crossSignature colorB colorW M
    | some i => internalEdges colorB colorW N i \ internalEdges colorB colorW M i
  let label (e : B × W) :=
    if colorB e.1 = colorW e.2 then some (colorB e.1) else none
  have hu (i : Option C) (e : B × W) :
      e ∈ U i ↔ e ∈ (matchingEdges N \ matchingEdges M) ∧ label e = i := by
    by_cases h : colorB e.1 = colorW e.2
    · cases i with
      | none => simp [U,label,h,mem_crossing_edges]
      | some i =>
        simp [U,label,h,internalEdges,Finset.mem_filter,Finset.mem_sdiff]
        tauto
    · cases i with
      | none =>
        simp [U,label,h,mem_crossing_edges,Finset.mem_sdiff]
      | some i =>
        simp only [U,label,if_neg h,Option.none_ne_some,and_false,iff_false,internalEdges,
          Finset.mem_sdiff,Finset.mem_filter]
        exact fun he => h (he.1.2.1.trans he.1.2.2.symm)
  have hD : (↑(Finset.univ : Finset (Option C)) : Set (Option C)).PairwiseDisjoint U := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr (fun e hi hj =>
      hne (((hu i e).mp hi).2.symm.trans ((hu j e).mp hj).2))
  have hh : Finset.univ.biUnion U = matchingEdges N \ matchingEdges M := by
    ext e
    constructor
    · rintro he
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      exact ((hu i e).mp hi).1
    · exact fun he => Finset.mem_biUnion.mpr ⟨label e,Finset.mem_univ _,(hu _ _).mpr ⟨he,rfl⟩⟩
  calc
    _ = (matchingEdges N \ matchingEdges M).card := (mismatch_edge_difference M N).symm
    _ = ∑ i : Option C, (U i).card := by rw [← hh,Finset.card_biUnion hD]
    _ = _ := by simp [Fintype.sum_option,U]

theorem exact_signature_quotient (colorB : B → C) (colorW : W → C)
    (h t : ℕ) (ht : h ≤ t)
    (residual : ∀ (M : Perfect adj) i,
      globalCap (fun (x : residualLeft colorB colorW M i)
        (y : residualRight colorB colorW M i) => adj x.val y.val) ≤ h)
    (M N : Perfect adj) :
    Ear.CapRoute Cycle t M N ↔
      Relation.ReflTransGen
        (Signatures.SigEdge (crossSignature colorB colorW)
          (fun M N => (mismatches M N).card) t)
        (crossSignature colorB colorW M) (crossSignature colorB colorW N) := by
  have hh := Signatures.signature_quotient (fun M N : Perfect adj => (mismatches M N).card)
    Cycle (crossSignature colorB colorW) h t
    (fun _ _ _ hf => (cycle_count hf).le) route
    (fun M N he => same_signature_route colorB colorW M N he h (residual M))
  exact ⟨hh.1 M N,hh.2 ht M N⟩

end PmrLogGap.RelativeRoute

namespace PmrLogGap.Signatures

/-- Independent choices in the residual parts attain their separate
minima simultaneously. The fixed crossing mismatch is added once. -/
theorem independent_minimum {I : Type*} [Fintype I] {X : I → Type*}
    (cost : ∀ i, X i → ℕ) (best : I → ℕ) (cross : ℕ)
    (lower : ∀ i a, best i ≤ cost i a) (attain : ∀ i, ∃ a, cost i a = best i) :
    (∀ f : ∀ i, X i, cross+∑ i, best i ≤ cross+∑ i, cost i (f i)) ∧
      ∃ f : ∀ i, X i, cross+∑ i, cost i (f i) = cross+∑ i, best i := by
  classical
  refine ⟨fun f => Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => lower i (f i))) _,?_⟩
  choose f hf using attain
  exact ⟨f,by simp only [hf]⟩

end PmrLogGap.Signatures
