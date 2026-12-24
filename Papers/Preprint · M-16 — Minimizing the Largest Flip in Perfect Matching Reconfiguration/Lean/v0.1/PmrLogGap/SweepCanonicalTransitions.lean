import PmrLogGap.SweepCanonicalShortGraph

namespace PmrLogGap.Boundary.CanonicalBlockGuess

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {H : SweepInstance side} {U F A B : Finset V} {C : ℕ}
  {q : SolvedPair H A B} (D : CanonicalBlockGuess H U F A B C q)

abbrev child (P : Finset V) (state : PrefRecord V) :=
  shortenedInstance H P U F (A∪B) C state D.guess

def originalToChild : H.edges ↪ D.Label := ⟨Sum.inl,Sum.inl_injective⟩

def artificial : Finset D.Label :=
  Finset.univ.biUnion (fun s => (D.shortPath s).edges)

def universe (P : Finset V) (state : PrefRecord V) : Finset D.Label :=
  (restrictedLabels H (allowedOriginal H P U F (A∪B) C state D.guess)).map
    D.originalToChild ∪ D.artificial

theorem original_artificial_disjoint :
    Disjoint (Finset.univ.map D.originalToChild) D.artificial := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hs
  change Sum.inr _ = Sum.inl a at hi
  cases hi

theorem universe_image (P : Finset V) (state : PrefRecord V) :
    (D.universe P state).image (endpointLabel D.shortLeft D.shortRight) =
      (D.child P state).edges := by
  classical
  ext e
  constructor
  · rintro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_union_left _ (Finset.mem_filter.mp hb).2
    · obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨hl,hr⟩ := D.shortPath_shores s i
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hl,hr,(D.suffixEdges_exact _ _).mpr ⟨s,i,Or.inl ⟨rfl,rfl⟩⟩⟩)
  · rintro he
    rcases Finset.mem_union.mp he with he|he
    · let a : H.edges := ⟨e,(Finset.mem_filter.mp he).1⟩
      exact Finset.mem_image.mpr ⟨D.originalToChild a,Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩),rfl⟩
    · obtain ⟨_,hl,hr,ha⟩ := Finset.mem_filter.mp he
      obtain ⟨s,i,hi⟩ := (D.suffixEdges_exact _ _).mp ha
      have hh := D.shortPath_shores s i
      have heq := hi.resolve_right (fun h => by rw [h.1,hh.2] at hl; contradiction)
      exact Finset.mem_image.mpr ⟨(D.shortPath s).edge i,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,
          Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩),Prod.ext heq.1.symm heq.2.symm⟩

theorem universe_inj (P : Finset V) (state : PrefRecord V) :
    Set.InjOn (endpointLabel D.shortLeft D.shortRight) (↑(D.universe P state) : Set D.Label) := by
  have hArt := endpointLabels_injective_on_short_paths (side := side) D.path D.path_disjoint
  have hMixed : ∀ e, e∈(restrictedLabels H
      (allowedOriginal H P U F (A∪B) C state D.guess)).map D.originalToChild →
      ∀ f∈D.artificial, endpointLabel D.shortLeft D.shortRight e ≠ endpointLabel D.shortLeft D.shortRight f := by
    intro e he f hf h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hl,hr⟩ := D.shortPath_in_suffix s i
    have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2.1
    have hL := congrArg Prod.fst h
    have hR := congrArg Prod.snd h
    exact ht.elim (fun hm => (Finset.mem_sdiff.mp hl).2 (hL ▸ hm))
      (fun hm => (Finset.mem_sdiff.mp hr).2 (hR ▸ hm))
  intro e he f hf h
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hf
    exact congrArg D.originalToChild ((originalEdgeEmbedding H).injective h)
  · exact (hMixed e he f hf h).elim
  · exact (hMixed f hf e he h.symm).elim
  · exact hArt he hf h

abbrev readChild (P : Finset V) (state : PrefRecord V) (M : Finset (ShoreEdge V)) :=
  readEndpointLabels D.shortLeft D.shortRight (D.universe P state) M

theorem readChild_image (P : Finset V) (state : PrefRecord V) (M : Finset (ShoreEdge V))
    (hM : M⊆(D.child P state).edges) :
    (D.readChild P state M).image (endpointLabel D.shortLeft D.shortRight)=M := by
  apply readEndpointLabels_image
  rwa [D.universe_image]

theorem readChild_match (P : Finset V) (state : PrefRecord V) (S : Finset V)
    (M : Finset (ShoreEdge V)) (hU : U⊆H.vertices)
    (hM : (D.child P state).feasible S M) :
    ∀ x∈D.kept, (incident D.shortLeft D.shortRight (D.readChild P state M) x).card =
      if H.absent S x then 0 else 1 := by
  classical
  intro x hx
  have hsub : D.readChild P state M⊆D.universe P state := Finset.filter_subset _ _
  rw [← image_incident_card D.shortLeft D.shortRight _ _ ((D.universe_inj P state).mono hsub),
    D.readChild_image P state M hM.1,hM.2 x]
  rcases Finset.mem_union.mp hx with hx|hx
  · have hx' := shortened_vertices_subset H P U F (A∪B) C state D.guess hU hx
    simp [SweepInstance.absent,show x∈(D.child P state).vertices from hx,hx']
  · have hn := (Finset.mem_sdiff.mp hx).2
    have hn' : x∉(D.child P state).vertices :=
      fun hm => hn (shortened_vertices_subset H P U F (A∪B) C state D.guess hU hm)
    simp [SweepInstance.absent,hn,hn']

end PmrLogGap.Boundary.CanonicalBlockGuess
