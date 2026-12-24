import P1_PrescribedSubsets.Proofs.ConcreteOrbits

namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule

theorem decodeLabel_universe :
    (Finset.univ : Finset Labels).map decodeLabel = (nonzeroUniverse : Finset CanonicalType) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hp
    rw [← nonzeroUniverse_coe]
    exact decodeLabel_nonzero a
  · rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
    have hx : CoordinateSet.ncard = 4 := by simp
    have h := BinaryTypes.count hx
    rw [← nonzeroUniverse_coe,Set.ncard_coe_finset] at h
    omega

def replayCoordinates : Fin 16 ≃ CoordinateSet × CoordinateSet :=
  fourSquare.trans (canonicalCoordinates.prodCongr canonicalCoordinates)

def manuscriptSnapshot (k : ℕ) : PoolTables 225 :=
  orbitReplay replayCoordinates decodeLabel concretePrefixOrbits k

def manuscriptFamily (k : ℕ) : FiniteFamily CoordinateSet :=
  ((manuscriptPrune replayCoordinates nonzeroUniverse)^[k]) (initialFinite nonzeroUniverse)

theorem manuscriptSnapshot_honest (k : ℕ) :
    (manuscriptSnapshot k).Honest decodeLabel (manuscriptFamily k) := by
  simpa [manuscriptSnapshot,manuscriptFamily,decodeLabel_universe] using
    orbitReplay_honest replayCoordinates decodeLabel concretePrefixOrbits k

def slotVertices (k : ℕ) : Finset Labels := (manuscriptSnapshot k).singles.decode

def slotEdges (k : ℕ) : Finset (Finset Labels) :=
  ((Finset.univ : Finset Labels).powersetCard 2).filter (fun S =>
    readSmall (manuscriptSnapshot k) S = true)

theorem slotVertices_image (k : ℕ) :
    (slotVertices k).map decodeLabel = survivorsIn (manuscriptFamily k) := by
  ext p
  rw [survivorsIn,Finset.mem_filter,← decodeLabel_universe,Finset.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,Finset.mem_univ _,rfl⟩,(manuscriptSnapshot_honest k).1 i
      |>.mp ((LabelMask.mem_decode _ _).mp hi)⟩
  · rintro ⟨⟨i,_,rfl⟩,hi⟩
    exact ⟨i,(LabelMask.mem_decode _ _).mpr ((manuscriptSnapshot_honest k).1 i |>.mpr hi),rfl⟩

theorem manuscriptFamily_subset_initial (k : ℕ) :
    manuscriptFamily k ⊆ initialFinite nonzeroUniverse := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      rw [manuscriptFamily, Function.iterate_succ_apply']
      exact (Finset.filter_subset _ _).trans ih

theorem slotEdges_image (k : ℕ) :
    (slotEdges k).image (Finset.map decodeLabel) =
      (manuscriptFamily k).filter (fun S => S.card = 2) := by
  ext S
  constructor
  · intro h
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hD
    have hc := (Finset.mem_powersetCard.mp h₁).2
    refine Finset.mem_filter.mpr ⟨(readSmall_correct _ _ _ (manuscriptSnapshot_honest k) D
      (Finset.card_pos.mp (by omega)) (by omega)).mp h₂,by simpa using hc⟩
  · intro h
    obtain ⟨hmem,hc⟩ := Finset.mem_filter.mp h
    have hsub := (mem_initialFinite _ _).mp (manuscriptFamily_subset_initial k hmem) |>.1
    rw [← decodeLabel_universe] at hsub
    let D := (Finset.univ : Finset Labels).filter (fun d => decodeLabel d ∈ S)
    have he : D.map decodeLabel = S := by
      ext p
      constructor
      · rintro hh
        obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hh
        exact (Finset.mem_filter.mp hd).2
      · intro hp
        obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp (hsub hp)
        exact Finset.mem_map.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hp⟩,rfl⟩
    have hc' : D.card = 2 := by rw [← Finset.card_map decodeLabel,he,hc]
    refine Finset.mem_image.mpr ⟨D,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc'⟩,?_⟩,he⟩
    exact (readSmall_correct _ _ _ (manuscriptSnapshot_honest k) D
      (Finset.card_pos.mp (by omega)) (by omega)).mpr (he.symm ▸ hmem)

/-- An exact check of the two projections is sufficient. Larger sets
in the last replay snapshot need not be written into the certificate. -/
def graphProjectionCheck (k : ℕ) : Bool :=
  decide (slotVertices k = labelVertices ∧ slotEdges k = labelEdges)

theorem manuscript_graph_of_check (k : ℕ) (h : graphProjectionCheck k = true) :
    survivorsIn (manuscriptFamily k) = recordedVertices ∧
      (manuscriptFamily k).filter (fun S => S.card = 2) = recordedEdges := by
  obtain ⟨hv,he⟩ := of_decide_eq_true h
  exact ⟨(slotVertices_image k).symm.trans (congrArg (Finset.map decodeLabel) hv),
    (slotEdges_image k).symm.trans (congrArg (Finset.image (Finset.map decodeLabel)) he)⟩

theorem canonical_candidate_of_projection (k : ℕ) (h : graphProjectionCheck k = true)
    {H : Set CanonicalType} (hH : candidate H) :
    ∃ b ∈ templatePlacements canonicalCoordinates, H ⊆ (↑(templateSet b) : Set CanonicalType) := by
  obtain ⟨hv,he⟩ := manuscript_graph_of_check k h
  apply cover_from_recorded_graph
    (manuscriptRounds_run replayCoordinates nonzeroUniverse nonzeroUniverse_coe k)
    (hvertices := hv.le) (hH := hH)
  intro S hS hcard hne
  have hpos := Finset.card_pos.mpr hne
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h₁ | h₂
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h₁
    have hp : p ∈ survivorsIn (manuscriptFamily k) := by
      apply Finset.mem_filter.mpr
      exact ⟨(mem_initialFinite _ _).mp (manuscriptFamily_subset_initial k hS) |>.1
        (Finset.mem_singleton_self _),hS⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p,hv ▸ hp,rfl⟩))
  · have hp : S ∈ (manuscriptFamily k).filter (fun S => S.card = 2) :=
      Finset.mem_filter.mpr ⟨hS,h₂⟩
    exact Finset.mem_union.mpr (Or.inl (he ▸ hp))

theorem canonical_counts_of_projection (k : ℕ) (h : graphProjectionCheck k = true) :
    (survivorsIn (manuscriptFamily k)).card = 74 ∧
      ((manuscriptFamily k).filter (fun S => S.card = 2)).card = 780 := by
  obtain ⟨hv,he⟩ := manuscript_graph_of_check k h
  rw [hv,he]
  exact recorded_vertex_edge_counts

end BasisExchange.P1.BinaryTypes.FiveTrades
