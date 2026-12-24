import PmrLogGap.SweepCompletion

namespace PmrLogGap.Boundary

variable {V L : Type*} [DecidableEq V] [Fintype L] [DecidableEq L]

def endpointLabel (l r : L → V) (e : L) : ShoreEdge V := (l e,r e)

theorem image_incident_eq (l r : L → V) (M : Finset L) (x : V) :
    incident Prod.fst Prod.snd (M.image (endpointLabel l r)) x=
      (incident l r M x).image (endpointLabel l r) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩,rfl⟩
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,hm,rfl⟩,ht⟩

theorem image_incident_card (l r : L → V) (M : Finset L) (x : V)
    (h : Set.InjOn (endpointLabel l r) (↑M : Set L)) :
    (incident Prod.fst Prod.snd (M.image (endpointLabel l r)) x).card=
      (incident l r M x).card := by
  rw [image_incident_eq,Finset.card_image_of_injOn]
  exact h.mono (Finset.filter_subset _ _)

theorem image_disagreement_eq (l r : L → V) (M N : Finset L) (W : Finset V)
    (h : Set.InjOn (endpointLabel l r) (↑(M∪N) : Set L)) :
    disagreement Prod.fst W (M.image (endpointLabel l r)) (N.image (endpointLabel l r))=
      disagreement l W M N := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxW,e,hee,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp hee
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_filter.mpr ⟨hxW,a,Finset.mem_sdiff.mpr
      ⟨ha,fun h => hm (Finset.mem_image.mpr ⟨a,h,rfl⟩)⟩,hl⟩
  · intro hx
    obtain ⟨hxW,e,hee,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp hee
    refine Finset.mem_filter.mpr ⟨hxW,endpointLabel l r e,Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨e,hn,rfl⟩,?_⟩,hl⟩
    intro he
    obtain ⟨a,ha,hq⟩ := Finset.mem_image.mp he
    exact hm (h (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hn) hq ▸ ha)

def readEndpointLabels (l r : L → V) (S : Finset L) (M : Finset (ShoreEdge V)) : Finset L :=
  S.filter (fun e => endpointLabel l r e∈M)

theorem readEndpointLabels_image (l r : L → V) (S : Finset L) (M : Finset (ShoreEdge V))
    (h : M⊆S.image (endpointLabel l r)) :
    (readEndpointLabels l r S M).image (endpointLabel l r)=M := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ha).2
  · intro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (h he)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩,rfl⟩

theorem readEndpointLabels_inverse (l r : L → V) (S M : Finset L)
    (hM : M⊆S) (h : Set.InjOn (endpointLabel l r) (↑S : Set L)) :
    readEndpointLabels l r S (M.image (endpointLabel l r))=M := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    exact h (hM ha) (Finset.mem_filter.mp he).1 heq ▸ ha
  · intro he
    exact Finset.mem_filter.mpr ⟨hM he,Finset.mem_image.mpr ⟨e,he,rfl⟩⟩

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {l r : E → V} {side : V → Bool} {n : I → ℕ}

private theorem undirected_adjacent_indices {m : ℕ} (a b : Fin m)
    (h : ({a.castSucc,a.succ} : Finset (Fin (m+1)))={b.castSucc,b.succ}) : a=b := by
  have ha : a.castSucc∈({b.castSucc,b.succ} : Finset (Fin (m+1))) := h ▸ (by simp)
  have hb : a.succ∈({b.castSucc,b.succ} : Finset (Fin (m+1))) := h ▸ (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha
  · exact Fin.ext (congrArg Fin.val ha)
  · rcases hb with hb|hb
    · have h₁ := congrArg Fin.val ha
      have h₂ := congrArg Fin.val hb
      simp at h₁ h₂
      omega
    · have h₁ := congrArg Fin.val ha
      have h₂ := congrArg Fin.val hb
      simp at h₁ h₂
      omega

theorem endpointLabels_injective_on_short_paths (P : ∀ i, SuffixPath l r (n i))
    (hP : Pairwise (fun i j => Disjoint (Set.range (P i).vertex) (Set.range (P j).vertex))) :
    Set.InjOn (endpointLabel (shortGraphLeft l r side n P) (shortGraphRight l r side n P))
      (↑(Finset.univ.biUnion (fun i => (shortGraphPath l r side n P i).edges)) :
        Set (ShortGraphEdge E I n)) := by
  classical
  intro e he f hf hEq
  obtain ⟨i,_,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨j,_,hf⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hf
  let R := shortGraphPath l r side n P
  have heL := congrArg Prod.fst hEq
  have heR := congrArg Prod.snd hEq
  have hLeft (z : I) (k : Fin (n z%2+1)) :
      shortGraphLeft l r side n P ((R z).edge k)∈Set.range (P z).vertex := by
    rcases (R z).endpoints k with h|h
    · exact ⟨shortcutPosition (n z) k.castSucc,h.1.symm⟩
    · exact ⟨shortcutPosition (n z) k.succ,h.1.symm⟩
  have hij : i=j := by
    by_contra hn
    exact Set.disjoint_left.mp (hP hn) (hLeft i a) (heL.symm ▸ hLeft j b)
  subst j
  have hSet (k : Fin (n i%2+1)) : ({shortGraphLeft l r side n P ((R i).edge k),
      shortGraphRight l r side n P ((R i).edge k)} : Finset V)=
        {((R i).vertex k.castSucc),((R i).vertex k.succ)} := by
    rcases (R i).endpoints k with ⟨h,h'⟩|⟨h,h'⟩ <;>
      simp [h,h',Finset.insert_comm]
  have hEq' : ({(R i).vertex a.castSucc,(R i).vertex a.succ}:Finset V)=
      {(R i).vertex b.castSucc,(R i).vertex b.succ} := by
    rw [← hSet a,← hSet b,show shortGraphLeft l r side n P ((R i).edge a)=
      shortGraphLeft l r side n P ((R i).edge b) from heL,
      show shortGraphRight l r side n P ((R i).edge a)=
      shortGraphRight l r side n P ((R i).edge b) from heR]
  have hEq'' : ({a.castSucc,a.succ}:Finset (Fin (n i%2+2)))={b.castSucc,b.succ} := by
    apply Finset.map_injective ((R i).vertex)
    simpa using hEq'
  rw [undirected_adjacent_indices a b hEq'']

end PmrLogGap.Boundary
