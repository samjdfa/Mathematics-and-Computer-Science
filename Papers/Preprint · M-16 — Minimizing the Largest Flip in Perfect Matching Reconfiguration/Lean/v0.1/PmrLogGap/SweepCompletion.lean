import PmrLogGap.SweepCanonicalRealization

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {J : SweepJob side}

def solutionCost (J : SweepJob side) (f : SolvedPair J.graph J.leftDelete J.rightDelete) : ℚ :=
  (disagreement Prod.fst J.charged f.pair.1 f.pair.2).card

def localAllowance (plan : CutPlan J) (i : ℕ) : ℚ :=
  ((plan.recursiveCharges i).card:ℚ)/plan.nextAccuracy

theorem localAllowance_sum (plan : CutPlan J) :
    (∑ i∈Finset.range plan.blockCount, localAllowance plan i)≤J.allowance := by
  obtain h := sweep_error_budget (Finset.range plan.blockCount) J.charged.card plan.chargedAtCuts.card
    J.accuracy plan.nonempty plan.positive (Finset.card_le_card plan.cutCharge_subset)
    (fun i => (plan.recursiveCharges i).card) plan.total_recursive_charge
  by_cases hS : plan.chargedAtCuts.card=J.charged.card
  · have hz : plan.nextAccuracy=0 := by simp [CutPlan.nextAccuracy,hS]
    simp [localAllowance,hz,SweepJob.allowance,J.accuracyNonneg]
  · simp only [hS,if_false] at h
    exact le_of_eq (by simpa [localAllowance,CutPlan.nextAccuracy,SweepJob.allowance] using h.2)

theorem recordAt_cost (J : SweepJob side) (P : Finset V) (q : SolvedPair J.graph J.leftDelete J.rightDelete) :
    recordCost P J.charged (recordAt P q.pair)=recordCost P J.charged q.pair := by
  unfold recordCost recordAt
  rw [prefix_disagreement]

theorem recordAt_state (P : Finset V) (f : PrefRecord V) :
    recordState P (recordAt P f)=recordState P f := by simp [recordAt,recordState,crossingEdges_prefix]

theorem final_record_empty_state (plan : CutPlan J) (f : PrefRecord V)
    (h : OriginalRecord J.graph (plan.prefix plan.blockCount) J.leftDelete J.rightDelete f) :
    recordState (plan.prefix plan.blockCount) f=(∅,∅) := by
  have hEmpty (M : Finset (ShoreEdge V)) (hm : M⊆J.graph.edges) :
      crossingEdges Prod.fst Prod.snd J.graph.vertices M=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hM,hCross⟩ := Finset.mem_filter.mp he
    obtain ⟨hl,hr⟩ := J.graph.ends e (hm hM)
    exact hCross.elim (fun h => h.2 hr) (fun h => h.1 hl)
  rw [recordState,plan.prefix_last,hEmpty f.1 h.leftSubset,hEmpty f.2 h.rightSubset]

theorem final_record_is_full (plan : CutPlan J)
    (q : SolvedPair J.graph J.leftDelete J.rightDelete) :
    recordAt (plan.prefix plan.blockCount) q.pair=q.pair := by
  have hFull (M : Finset (ShoreEdge V)) (hM : M⊆J.graph.edges) :
      prefixEdges Prod.fst Prod.snd J.graph.vertices M=M :=
    Finset.filter_eq_self.mpr (fun e he => Or.inl (J.graph.ends e (hM he)).1)
  rw [recordAt,plan.prefix_last,hFull _ q.leftCover.1,hFull _ q.rightCover.1]

def replaceRecord (P : Finset V) (q : SolvedPair J.graph J.leftDelete J.rightDelete) (r : PrefRecord V) :
    PrefRecord V :=
  (replacePrefix Prod.fst Prod.snd P r.1 q.pair.1,replacePrefix Prod.fst Prod.snd P r.2 q.pair.2)

/-- A cheaper record replaces both prefixes within their actual
common state, without increasing the completed disagreement. -/
theorem replaceRecord_complete (P : Finset V)
    (q : SolvedPair J.graph J.leftDelete J.rightDelete) (r : PrefRecord V)
    (hR : OriginalRecord J.graph P J.leftDelete J.rightDelete r)
    (hs : recordState P r=recordState P (recordAt P q.pair))
    (hc : recordCost P J.charged r≤recordCost P J.charged (recordAt P q.pair)) :
    ∃ q' : SolvedPair J.graph J.leftDelete J.rightDelete,
      q'.pair=replaceRecord P q r ∧ recordAt P q'.pair=r ∧ solutionCost J q'≤solutionCost J q := by
  rw [recordAt_state] at hs
  rw [recordAt_cost] at hc
  have hCL : crossingEdges Prod.fst Prod.snd P r.1=
      crossingEdges Prod.fst Prod.snd P q.pair.1 := congrArg Prod.fst hs
  have hCR : crossingEdges Prod.fst Prod.snd P r.2=
      crossingEdges Prod.fst Prod.snd P q.pair.2 := congrArg Prod.snd hs
  obtain ⟨hL,hRightCover,heL,heR,hCost⟩ := cheaper_prefix_record Prod.fst Prod.snd P J.charged
    q.pair.1 q.pair.2 r.1 r.2 (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete)
    q.leftCover.2 q.rightCover.2 hR.leftPrefix hR.rightPrefix hCL hCR hc
  have hSubset (m M : Finset (ShoreEdge V)) (hm : m⊆J.graph.edges) (hM : M⊆J.graph.edges) :
      replacePrefix Prod.fst Prod.snd P m M⊆J.graph.edges :=
    Finset.union_subset hm ((Finset.filter_subset _ _).trans hM)
  let q' : SolvedPair J.graph J.leftDelete J.rightDelete :=
    ⟨replaceRecord P q r,
      ⟨hSubset _ _ hR.leftSubset q.leftCover.1,hL⟩,
      ⟨hSubset _ _ hR.rightSubset q.rightCover.1,hRightCover⟩⟩
  exact ⟨q',rfl,Prod.ext heL heR,by exact_mod_cast hCost⟩

theorem nextTable_retains_completion (plan : CutPlan J) (oracle : PlanOracle plan) (i : ℕ)
    (prev : PrefixTable plan i) (q : SolvedPair J.graph J.leftDelete J.rightDelete)
    (hGen : recordAt (plan.prefix (i+1)) q.pair∈
      generateBlockRecords J.graph (plan.prefix i) (plan.prefix (i+1)) (plan.finalCharges i)
        J.leftDelete J.rightDelete plan.capacity prev.records (oracle i)) :
    ∃ q' : SolvedPair J.graph J.leftDelete J.rightDelete,
      recordAt (plan.prefix (i+1)) q'.pair∈(nextTable plan oracle i prev).records ∧
      solutionCost J q'≤solutionCost J q := by
  let U := plan.prefix (i+1)
  let G := generateBlockRecords J.graph (plan.prefix i) U (plan.finalCharges i)
    J.leftDelete J.rightDelete plan.capacity prev.records (oracle i)
  obtain ⟨r,hr,hState,hCost⟩ := pruneRecords_cheapest U J.charged G (recordAt U q.pair) hGen
  have hr' : r∈(nextTable plan oracle i prev).records := hr
  obtain ⟨q',_,hrq,h⟩ := replaceRecord_complete U q r ((nextTable plan oracle i prev).original r hr') hState hCost
  exact ⟨q',hrq.symm ▸ hr',h⟩

theorem processTables_has_completion (plan : CutPlan J) (oracle : PlanOracle plan)
    (q : SolvedPair J.graph J.leftDelete J.rightDelete)
    (hLift : ∀ i<plan.blockCount, ∀ a : SolvedPair J.graph J.leftDelete J.rightDelete,
      recordAt (plan.prefix i) a.pair∈(processTables plan oracle i).records →
      ∃ b : SolvedPair J.graph J.leftDelete J.rightDelete,
        recordAt (plan.prefix (i+1)) b.pair∈
          generateBlockRecords J.graph (plan.prefix i) (plan.prefix (i+1)) (plan.finalCharges i)
            J.leftDelete J.rightDelete plan.capacity (processTables plan oracle i).records (oracle i) ∧
        solutionCost J b≤solutionCost J a+localAllowance plan i) :
    ∀ i≤plan.blockCount, ∃ a : SolvedPair J.graph J.leftDelete J.rightDelete,
      recordAt (plan.prefix i) a.pair∈(processTables plan oracle i).records ∧
      solutionCost J a≤solutionCost J q+∑ j∈Finset.range i, localAllowance plan j := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨q,?_,by simp⟩
    simp [processTables,initialTable,recordAt,plan.prefix_zero,prefixEdges]
  | succ i ih =>
    obtain ⟨a,ha,hC⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨b,hGenerated,hB⟩ := hLift i (Nat.lt_of_succ_le hi) a ha
    obtain ⟨c,hc,hCost⟩ := nextTable_retains_completion plan oracle i (processTables plan oracle i) b hGenerated
    refine ⟨c,hc,?_⟩
    rw [Finset.sum_range_succ,← add_assoc]
    exact hCost.trans (hB.trans (add_le_add_right hC _))

theorem finishTables_approximate (plan : CutPlan J) (oracle : PlanOracle plan)
    (q : SolvedPair J.graph J.leftDelete J.rightDelete)
    (hLift : ∀ i<plan.blockCount, ∀ a : SolvedPair J.graph J.leftDelete J.rightDelete,
      recordAt (plan.prefix i) a.pair∈(processTables plan oracle i).records →
      ∃ b : SolvedPair J.graph J.leftDelete J.rightDelete,
        recordAt (plan.prefix (i+1)) b.pair∈
          generateBlockRecords J.graph (plan.prefix i) (plan.prefix (i+1)) (plan.finalCharges i)
            J.leftDelete J.rightDelete plan.capacity (processTables plan oracle i).records (oracle i) ∧
        solutionCost J b≤solutionCost J a+localAllowance plan i) :
    ∃ a, finishTables plan oracle=some a ∧ solutionCost J a≤solutionCost J q+J.allowance := by
  obtain ⟨a,ha,hCost⟩ := processTables_has_completion plan oracle q hLift plan.blockCount le_rfl
  rw [final_record_is_full plan a] at ha
  let t := processTables plan oracle plan.blockCount
  have ht : t.records.Nonempty := ⟨a.pair,ha⟩
  have hm := Finset.min'_mem t.records ht
  let last := solvedOfFinalRecord plan (t.records.min' ht) (t.original _ hm)
  have hUnique : Set.InjOn (recordState (plan.prefix plan.blockCount)) (↑t.records : Set (PrefRecord V)) := by
    change Set.InjOn (recordState (plan.prefix (plan.levels.card+1))) (↑t.records : Set (PrefRecord V))
    exact pruneRecords_unique _ _ _
  have he : last.pair=a.pair := by
    apply hUnique hm ha
    exact (final_record_empty_state plan _ (t.original _ hm)).trans
      (final_record_empty_state plan _ (t.original _ ha)).symm
  refine ⟨last,?_,?_⟩
  · unfold finishTables
    rw [dif_pos ht]
  · have h : solutionCost J last=solutionCost J a := by simp only [solutionCost,he]
    exact h ▸ hCost.trans (add_le_add_left (localAllowance_sum plan) _)

end PmrLogGap.Boundary
