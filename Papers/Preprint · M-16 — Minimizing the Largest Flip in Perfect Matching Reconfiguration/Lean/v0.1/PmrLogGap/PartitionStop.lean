import PmrLogGap.ForcedCut

namespace PmrLogGap.SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def outNeighbors (arc : V → V → Prop) (S U : Finset V) : Finset V := by
  classical
  exact (S \ U).filter (fun y => ∃ x ∈ U, arc x y)

theorem enum_finds_cut (arc : V → V → Prop) (S W : Finset V) (q d : ℕ)
    (hW : W ⊆ S) (hsize : d ≤ W.card) (hfar : W.card+2*d ≤ S.card)
    (hN : (outNeighbors arc S W).card ≤ q) :
    ∃ Z U : Finset V, Z ⊆ S ∧ Z.card ≤ q ∧ U ⊆ S \ Z ∧ d ≤ U.card ∧
      U.card+d ≤ S.card ∧ ∀ x ∈ U, ∀ y ∈ S \ U, arc x y → y ∈ Z := by
  let Z := outNeighbors arc S W
  have hZ : Z ⊆ S := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
  have hD : W ⊆ S \ Z := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hW hx,fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx⟩
  have hClosed (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ S \ Z) (ha : arc x y) : y ∈ W := by
    by_contra h
    obtain ⟨hS,hn⟩ := Finset.mem_sdiff.mp hy
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS,h⟩,x,hx,ha⟩)
  obtain ⟨U,hU,hcard,hroom,hout⟩ := scan_finds_cut arc S Z W d hD hsize hfar hClosed
  exact ⟨Z,U,hZ,hN,hU,hcard,hroom,hout⟩

/-- Restoring the deleted right vertices adds at most q neighbors.
The original reference matching supplies one neighbor per member of U. -/
theorem restored_neighbor_bound (arc : V → V → Prop) (reference : ∀ v, arc v v)
    (S L R : Finset V) (hL : L ⊆ S) (hR : R ⊆ S) (T : Finset L)
    (q c : ℕ) (hdeleted : (S \ R).card ≤ q)
    (hafter : ((Finset.univ : Finset R).filter
      (fun y => ∃ x ∈ T, arc x.val y.val)).card ≤ T.card+c) :
    let U := T.map (⟨Subtype.val,Subtype.val_injective⟩ : L ↪ V)
    (outNeighbors arc S U).card ≤ q+c := by
  classical
  let U := T.map (⟨Subtype.val,Subtype.val_injective⟩ : L ↪ V)
  let N := S.filter (fun y => ∃ x ∈ U, arc x y)
  let Q := (Finset.univ : Finset R).filter (fun y => ∃ x ∈ T, arc x.val y.val)
  let K := Q.map (⟨Subtype.val,Subtype.val_injective⟩ : R ↪ V)
  have hU : U ⊆ N := by
    intro x hx
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hx
    refine Finset.mem_filter.mpr ⟨hL (he ▸ u.property),x,hx,reference x⟩
  have hN : N ⊆ K ∪ (S \ R) := by
    intro y hy
    obtain ⟨hyS,x,hx,ha⟩ := Finset.mem_filter.mp hy
    by_cases h : y ∈ R
    · obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hx
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨⟨y,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,he.symm ▸ ha⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyS,h⟩)
  have hOut : outNeighbors arc S U = N \ U := by
    ext y
    simp [outNeighbors,N]
    tauto
  have hCount := (Finset.card_le_card hN).trans (Finset.card_union_le _ _)
  have hSum := Finset.card_sdiff_add_card_eq_card hU
  have hk : K.card = Q.card := Finset.card_map _
  have ht : U.card = T.card := Finset.card_map _
  rw [hOut]
  omega

/-- Stopping the split search certifies the cap in the graph left
by any feasible deletions of crossing endpoints from the part. -/
theorem stopped_part_cap (arc : V → V → Prop) (reference : ∀ v, arc v v)
    (S L R : Finset V) (hL : L ⊆ S) (hR : R ⊆ S) (p q h : ℕ)
    (hp : L.card ≤ p) (hh : 5 ≤ h)
    (hdeleted : (S \ R).card ≤ q)
    (stopped : ¬ ∃ Z U : Finset V,
      Z ⊆ S ∧ Z.card ≤ q+(p+(h+1)/6-1)/((h+1)/6) ∧ U ⊆ S \ Z ∧
      (h+1)/6 ≤ U.card ∧ U.card+(h+1)/6 ≤ S.card ∧
      ∀ x ∈ U, ∀ y ∈ S \ U, arc x y → y ∈ Z) :
    RelativeRoute.globalCap (fun (x : L) (y : R) => arc x.val y.val) ≤ h := by
  classical
  by_contra H
  let d := (h+1)/6
  let c := (p+d-1)/d
  let HArc := fun (x : L) (y : R) => arc x.val y.val
  obtain ⟨T,hT,hroom,hN⟩ := RelativeRoute.forced_cut (adj := HArc) p h
    (by simpa using hp) hh (lt_of_not_ge H)
  let U := T.map (⟨Subtype.val,Subtype.val_injective⟩ : L ↪ V)
  have hc : U.card = T.card := Finset.card_map _
  have hUs : U ⊆ S := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hu
    exact hL x.property
  have hUS : U.card+2*d ≤ S.card := by
    have h := Finset.card_le_card hL
    rw [Fintype.card_coe] at hroom
    omega
  have hCut := restored_neighbor_bound arc reference S L R hL hR T q c hdeleted hN
  rw [← hc] at hT
  exact stopped (enum_finds_cut arc S U (q+c) d hUs hT hUS hCut)

end PmrLogGap.SparsePartition
