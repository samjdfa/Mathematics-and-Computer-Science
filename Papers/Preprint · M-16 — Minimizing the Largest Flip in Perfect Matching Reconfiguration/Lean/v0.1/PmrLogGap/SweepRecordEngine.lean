import PmrLogGap.SweepGuessLists

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V]
  [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]

def recordAt (P : Finset V) (f : PrefRecord V) : PrefRecord V :=
  (prefixEdges Prod.fst Prod.snd P f.1,prefixEdges Prod.fst Prod.snd P f.2)

def recordState (P : Finset V) (f : PrefRecord V) : PrefRecord V :=
  (crossingEdges Prod.fst Prod.snd P f.1,crossingEdges Prod.fst Prod.snd P f.2)

def recordCost (P W : Finset V) (f : PrefRecord V) : ℕ :=
  (disagreement Prod.fst (W∩P) f.1 f.2).card

def acceptedRecord (P : Finset V) (C : ℕ) (f : PrefRecord V) : Prop :=
  (recordState P f).1.card≤C ∧ (recordState P f).2.card≤C

instance (P : Finset V) (C : ℕ) (f : PrefRecord V) : Decidable (acceptedRecord P C f) := by
  unfold acceptedRecord
  infer_instance

structure OriginalRecord {side : V → Bool} (H : SweepInstance side)
    (P A B : Finset V) (f : PrefRecord V) : Prop where
  leftSubset : f.1⊆H.edges
  rightSubset : f.2⊆H.edges
  leftPrefix : PrefixMatching Prod.fst Prod.snd P (H.absent A) f.1
  rightPrefix : PrefixMatching Prod.fst Prod.snd P (H.absent B) f.2

structure SolvedPair {side : V → Bool} (H : SweepInstance side) (A B : Finset V) where
  pair : PrefRecord V
  leftCover : H.feasible A pair.1
  rightCover : H.feasible B pair.2

/-- One concrete transition through one guessed shortened
instance. An accepted answer keeps precisely its own state. -/
def blockRecord {side : V → Bool} (H : SweepInstance side) (P U F A B : Finset V)
    (C : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C)
    (child : Option (SolvedPair (shortenedInstance H P U F (A∪B) C r g) A B)) :
    Finset (PrefRecord V) :=
  match child with
  | none => ∅
  | some p => let f := recordAt U p.pair
    if acceptedRecord U C f then {f} else ∅

theorem blockRecord_member {side : V → Bool} (H : SweepInstance side) (P U F A B : Finset V)
    (C : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C)
    (child : Option (SolvedPair (shortenedInstance H P U F (A∪B) C r g) A B)) (f : PrefRecord V) :
    f∈blockRecord H P U F A B C r g child ↔
      ∃ p, child=some p ∧ f=recordAt U p.pair ∧ acceptedRecord U C f := by
  cases child with
  | none => simp [blockRecord]
  | some p =>
    unfold blockRecord
    dsimp only
    split <;> simp_all

theorem blockRecord_original {side : V → Bool} (H : SweepInstance side) (P U F A B : Finset V)
    (C : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C)
    (child : Option (SolvedPair (shortenedInstance H P U F (A∪B) C r g) A B))
    (hU : U⊆H.vertices) (f : PrefRecord V) (hf : f∈blockRecord H P U F A B C r g child) :
    OriginalRecord H U A B f ∧ acceptedRecord U C f := by
  obtain ⟨p,_,rfl,hCap⟩ := (blockRecord_member H P U F A B C r g child f).mp hf
  obtain ⟨hL,hLC⟩ := shortened_return_prefix H P U F (A∪B) A C r g p.pair.1 p.leftCover hU
  obtain ⟨hR,hRC⟩ := shortened_return_prefix H P U F (A∪B) B C r g p.pair.2 p.rightCover hU
  exact ⟨⟨hL,hR,hLC,hRC⟩,hCap⟩

def generateBlockRecords {side : V → Bool} (H : SweepInstance side) (P U F A B : Finset V)
    (C : ℕ) (old : Finset (PrefRecord V))
    (child : ∀ r : PrefRecord V,
      (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C) →
        Option (SolvedPair (shortenedInstance H P U F (A∪B) C r g) A B)) : Finset (PrefRecord V) :=
  old.biUnion (fun r =>
    (blockGuesses Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C).biUnion
      (fun g => blockRecord H P U F A B C r g (child r g)))

theorem generateBlockRecords_spec {side : V → Bool} (H : SweepInstance side) (P U F A B : Finset V)
    (C : ℕ) (old : Finset (PrefRecord V))
    (child : ∀ r : PrefRecord V,
      (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd (H.vertices \ U) F (A∪B) side C) →
        Option (SolvedPair (shortenedInstance H P U F (A∪B) C r g) A B)) (f : PrefRecord V) :
    f∈generateBlockRecords H P U F A B C old child ↔
      ∃ r∈old, ∃ g p, child r g=some p ∧ f=recordAt U p.pair ∧ acceptedRecord U C f := by
  unfold generateBlockRecords
  simp only [Finset.mem_biUnion,blockGuesses_complete,true_and,blockRecord_member]

private def ofState (P : Finset V) (records : Finset (PrefRecord V)) (state : PrefRecord V) :
    Finset (PrefRecord V) :=
  records.filter (fun f => recordState P f=state)

def chooseStateRecord (P W : Finset V) (records : Finset (PrefRecord V)) (state : PrefRecord V) :
    PrefRecord V := by
  let S := ofState P records state
  by_cases h : S.Nonempty
  · let scores := S.image (recordCost P W)
    let best := scores.min' (h.image _)
    let T := S.filter (fun f => recordCost P W f=best)
    have hT : T.Nonempty := by
      obtain ⟨f,hf,he⟩ := Finset.mem_image.mp (Finset.min'_mem scores (h.image _))
      exact ⟨f,Finset.mem_filter.mpr ⟨hf,he⟩⟩
    exact T.min' hT
  · exact (∅,∅)

theorem chooseStateRecord_spec (P W : Finset V) (records : Finset (PrefRecord V)) (state : PrefRecord V)
    (hs : state∈records.image (recordState P)) :
    let f := chooseStateRecord P W records state
    f∈records ∧ recordState P f=state ∧
      ∀ r∈records, recordState P r=state → recordCost P W f≤recordCost P W r := by
  let S := ofState P records state
  have h : S.Nonempty := by
    obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hs
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,he⟩⟩
  let scores := S.image (recordCost P W)
  let best := scores.min' (h.image _)
  let T := S.filter (fun f => recordCost P W f=best)
  have hT : T.Nonempty := by
    obtain ⟨f,hf,he⟩ := Finset.mem_image.mp (Finset.min'_mem scores (h.image _))
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,he⟩⟩
  have hf := Finset.mem_filter.mp (Finset.min'_mem T hT)
  obtain ⟨hMem,hState⟩ := Finset.mem_filter.mp hf.1
  change (if h : S.Nonempty then _ else _)∈records ∧ _
  rw [dif_pos h]
  change T.min' hT∈records ∧ recordState P (T.min' hT)=state ∧ _
  refine ⟨hMem,hState,fun r hr he => ?_⟩
  rw [hf.2]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩,rfl⟩)

def pruneRecords (P W : Finset V) (records : Finset (PrefRecord V)) : Finset (PrefRecord V) :=
  (records.image (recordState P)).image (chooseStateRecord P W records)

theorem pruneRecords_subset (P W : Finset V) (records : Finset (PrefRecord V)) :
    pruneRecords P W records⊆records := by
  intro f hf
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
  exact (chooseStateRecord_spec P W records s hs).1

theorem pruneRecords_cheapest (P W : Finset V) (records : Finset (PrefRecord V)) (f : PrefRecord V)
    (hf : f∈records) :
    ∃ r∈pruneRecords P W records, recordState P r=recordState P f ∧ recordCost P W r≤recordCost P W f := by
  let s := recordState P f
  have hs : s∈records.image (recordState P) := Finset.mem_image.mpr ⟨f,hf,rfl⟩
  have h := chooseStateRecord_spec P W records s hs
  exact ⟨chooseStateRecord P W records s,Finset.mem_image.mpr ⟨s,hs,rfl⟩,h.2.1,h.2.2 f hf rfl⟩

theorem pruneRecords_unique (P W : Finset V) (records : Finset (PrefRecord V)) :
    Set.InjOn (recordState P) (↑(pruneRecords P W records) : Set (PrefRecord V)) := by
  intro f g hf hg he
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨s',hs',rfl⟩ := Finset.mem_image.mp hg
  exact congrArg (chooseStateRecord P W records)
    (((chooseStateRecord_spec P W records s hs).2.1).symm.trans
      (he.trans (chooseStateRecord_spec P W records s' hs').2.1))

end PmrLogGap.Boundary
