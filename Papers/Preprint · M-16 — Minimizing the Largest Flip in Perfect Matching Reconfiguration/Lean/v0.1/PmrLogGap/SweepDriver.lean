import PmrLogGap.SweepCutPlan

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool} {J : SweepJob side}

abbrev PlanOracle (plan : CutPlan J) :=
  ∀ (i : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (J.graph.vertices \ plan.prefix (i+1)) (plan.finalCharges i)
      (J.leftDelete∪J.rightDelete) side plan.capacity),
    Option (SolvedPair (plan.subjob i r g).graph J.leftDelete J.rightDelete)

structure PrefixTable (plan : CutPlan J) (i : ℕ) where
  records : Finset (PrefRecord V)
  original : ∀ f∈records, OriginalRecord J.graph (plan.prefix i) J.leftDelete J.rightDelete f
  crossing : ∀ f∈records, acceptedRecord (plan.prefix i) plan.capacity f

def initialTable (plan : CutPlan J) : PrefixTable plan 0 := by
  refine ⟨{(∅,∅)},?_,?_⟩
  · intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    have h (A : Finset V) : PrefixMatching Prod.fst Prod.snd (plan.prefix 0) (J.graph.absent A) ∅ := by
      rw [plan.prefix_zero]
      exact ⟨by simp,by simp⟩
    exact ⟨Finset.empty_subset _,Finset.empty_subset _,h _,h _⟩
  · intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    simp [acceptedRecord,recordState,crossingEdges]

def nextTable (plan : CutPlan J) (oracle : PlanOracle plan) (i : ℕ) (prev : PrefixTable plan i) :
    PrefixTable plan (i+1) := by
  let P := plan.prefix i
  let U := plan.prefix (i+1)
  let child := oracle i
  let candidates := generateBlockRecords J.graph P U (plan.finalCharges i) J.leftDelete J.rightDelete
    plan.capacity prev.records child
  let best := pruneRecords U J.charged candidates
  have hU : U⊆J.graph.vertices := Finset.filter_subset _ _
  have hOriginal (f : PrefRecord V) (hf : f∈best) :
      OriginalRecord J.graph U J.leftDelete J.rightDelete f ∧ acceptedRecord U plan.capacity f := by
    have hCandidate := pruneRecords_subset U J.charged candidates hf
    obtain ⟨old,hOld,g,p,hp,hf',hCap⟩ := (generateBlockRecords_spec J.graph P U (plan.finalCharges i)
      J.leftDelete J.rightDelete plan.capacity prev.records child f).mp hCandidate
    exact blockRecord_original J.graph P U (plan.finalCharges i) J.leftDelete J.rightDelete
      plan.capacity old g (child old g) hU f
      ((blockRecord_member J.graph P U (plan.finalCharges i) J.leftDelete J.rightDelete
        plan.capacity old g (child old g) f).mpr ⟨p,hp,hf',hCap⟩)
  exact ⟨best,fun f hf => (hOriginal f hf).1,fun f hf => (hOriginal f hf).2⟩

def processTables (plan : CutPlan J) (oracle : PlanOracle plan) : (i : ℕ) → PrefixTable plan i
  | 0 => initialTable plan
  | i+1 => nextTable plan oracle i (processTables plan oracle i)

/-- A record at the final prefix is a genuine solution on the
parent instance, even if some guesses used artificial suffixes. -/
def solvedOfFinalRecord (plan : CutPlan J) (f : PrefRecord V)
    (h : OriginalRecord J.graph (plan.prefix plan.blockCount) J.leftDelete J.rightDelete f) :
    SolvedPair J.graph J.leftDelete J.rightDelete := by
  have cover (M : Finset (ShoreEdge V)) (A : Finset V) (hM : M⊆J.graph.edges)
      (hC : PrefixMatching Prod.fst Prod.snd (plan.prefix plan.blockCount) (J.graph.absent A) M) :
      J.graph.feasible A M := by
    refine ⟨hM,fun x => ?_⟩
    by_cases hx : x∈J.graph.vertices
    · exact hC.covered x (plan.prefix_last.symm ▸ hx)
    · have he : incident Prod.fst Prod.snd M x=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he'
        obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he'
        obtain ⟨hl,hr⟩ := J.graph.ends e (hM hm)
        exact ht.elim (fun h => hx (h ▸ hl)) (fun h => hx (h ▸ hr))
      simp [he,SweepInstance.absent,hx]
  exact ⟨f,cover f.1 _ h.leftSubset h.leftPrefix,cover f.2 _ h.rightSubset h.rightPrefix⟩

def finishTables (plan : CutPlan J) (oracle : PlanOracle plan) :
    Option (SolvedPair J.graph J.leftDelete J.rightDelete) :=
  let t := processTables plan oracle plan.blockCount
  if h : t.records.Nonempty then
    some (solvedOfFinalRecord plan (t.records.min' h) (t.original _ (Finset.min'_mem _ h)))
  else none

def seedSolution (M : J.First) (N : J.Second) : SolvedPair J.graph J.leftDelete J.rightDelete := by
  let X := firstCover Prod.fst Prod.snd side J.graph.edges (J.graph.absent J.leftDelete) M
  let free := responseFree Prod.fst J.graph.edges J.charged X
  let Y := perfectLabels Prod.fst Prod.snd side J.graph.edges free (J.graph.absent J.rightDelete) N
  have hL (e : ShoreEdge V) (he : e∈J.graph.edges) : side e.1=true := (J.graph.bipartite e he).1
  have hR (e : ShoreEdge V) (he : e∈J.graph.edges) : side e.2=false := (J.graph.bipartite e he).2
  obtain ⟨hx,hx'⟩ := perfectLabels_covers Prod.fst Prod.snd side J.graph.edges J.graph.edges
    (J.graph.absent J.leftDelete) hL hR M
  obtain ⟨hy,hy'⟩ := perfectLabels_covers Prod.fst Prod.snd side J.graph.edges free
    (J.graph.absent J.rightDelete) hL hR N
  exact ⟨(X,Y),⟨hx',hx⟩,⟨hy',hy⟩⟩

theorem seedSolution_cost (M : J.First) (N : J.Second) :
    ((disagreement Prod.fst J.charged (seedSolution M N).pair.1
        (seedSolution M N).pair.2).card:ℚ)=
      ∑ x, (J.cost M x (N.val x):ℚ) := by
  have hW (x : V) (hx : x∈J.charged) : side x=true ∧ ¬ J.graph.absent J.rightDelete x := by
    obtain ⟨hSide,hGraph,hRight⟩ := J.chargeValid x hx
    exact ⟨hSide,fun h => h.elim (fun hn => hn hGraph) hRight⟩
  have h := selected_response_cost Prod.fst Prod.snd side J.graph.edges J.charged
    (firstCover Prod.fst Prod.snd side J.graph.edges (J.graph.absent J.leftDelete) M)
    (J.graph.absent J.rightDelete) (fun e he => (J.graph.bipartite e he).1)
    (fun e he => (J.graph.bipartite e he).2) hW N
  unfold assignmentCost at h
  exact_mod_cast h

/-- Execute the complete sweep by well-founded recursion on
the number of charged vertices. The recursive case processes
the numeric seed's actual cut plan and uses its child instances. -/
def runSweep (J : SweepJob side) : Option (SolvedPair J.graph J.leftDelete J.rightDelete) := by
  let K := J.graph.edges
  let a := J.graph.absent J.leftDelete
  let b := J.graph.absent J.rightDelete
  rcases findPerfect (availableAdj Prod.fst Prod.snd side K a) with M|h
  · rcases solveBinaryAssignment (adj := availableAdj Prod.fst Prod.snd side K b) (J.cost M)
      (fun x y => responseCost_binary Prod.fst Prod.snd side K J.charged _ b x y) with ⟨N,hOpt⟩|h
    · by_cases hm : J.charged.card=0
      · exact some (seedSolution M N)
      · by_cases hStop : (∑ x, (J.cost M x (N.val x):ℚ))≤J.allowance
        · exact some (seedSolution M N)
        · have hz : 0<J.accuracy := by
            by_contra hn
            have he : J.accuracy=0 := le_antisymm (le_of_not_gt hn) J.accuracyNonneg
            exact hm (by simp [J.accuracyZero he])
          let plan : CutPlan J := ⟨M,N,hOpt,hz,Nat.pos_of_ne_zero hm,lt_of_not_ge hStop⟩
          exact finishTables plan (fun i r g => runSweep (plan.subjob i r g))
    · exact none
  · exact none
termination_by J.charged.card
decreasing_by exact plan.subjob_charge_lt i r g

end PmrLogGap.Boundary
