import ConditionalKolmogorov.CircuitView
import ConditionalKolmogorov.ComputablePosterior

namespace ConditionalKolmogorov

abbrev CircuitData := ℕ × List (ℕ × ℕ) × List ℕ

def SamplingCircuit.data (C : SamplingCircuit) : CircuitData :=
  (C.inputs,C.gates,C.outputs)

def frameStep (state : Option (List Str × Str)) (_ : Unit) : Option (List Str × Str) := do
  let (xs,s) ← state
  let (x,s) ← unframe s
  pure (xs++[x],s)

def framesByIteration (n : ℕ) (s : Str) : Option (List Str × Str) :=
  (List.replicate n ()).foldl frameStep (some ([],s))

theorem frameStep_iterates (n : ℕ) (xs : List Str) (s : Str) :
    (List.replicate n ()).foldl frameStep (some (xs,s)) =
      (unframes n s).map fun (ys,t) => (xs++ys,t) := by
  induction n generalizing xs s with
  | zero => simp [unframes]
  | succ n ih =>
      have hnone : (List.replicate n ()).foldl frameStep none = none := by
        induction n with
        | zero => rfl
        | succ n ih => simpa [List.replicate_succ,frameStep] using ih
      simp only [List.replicate_succ,List.foldl_cons,frameStep,unframes,Option.bind_some]
      cases hf : unframe s with
      | none => simp [hf,hnone]
      | some r =>
          obtain ⟨x,t⟩ := r
          simp only [hf,Option.bind_some]
          rw [ih]
          cases unframes n t <;> simp [List.append_assoc]

theorem framesByIteration_eq (n : ℕ) (s : Str) :
    framesByIteration n s = unframes n s := by
  unfold framesByIteration
  rw [frameStep_iterates]
  cases unframes n s <;> simp

def readCircuitData (s : Str) : Option (CircuitData × Str) := do
  let (nin,rest) ← unframe s
  let (ng,rest) ← unframe rest
  let (G,rest) ← likelihoodsByIteration ng.length rest
  let (nout,rest) ← unframe rest
  let (O,rest) ← framesByIteration nout.length rest
  pure ((nin.length,G,O.map List.length),rest)

theorem readCircuitData_eq (s : Str) :
    readCircuitData s = (readCircuit s).map fun (c,t) => (c.data,t) := by
  unfold readCircuitData readCircuit
  simp only [likelihoodsByIteration_eq,framesByIteration_eq]
  cases unframe s with
  | none => rfl
  | some r =>
      obtain ⟨n,t⟩ := r
      simp only [Option.bind_some]
      cases unframe t with
      | none => rfl
      | some r =>
          obtain ⟨g,t⟩ := r
          simp only [Option.bind_some]
          cases readLikelihoods g.length t with
          | none => rfl
          | some r =>
              obtain ⟨G,t⟩ := r
              simp only [Option.bind_some]
              cases unframe t with
              | none => rfl
              | some r =>
                  obtain ⟨o,t⟩ := r
                  simp only [Option.bind_some]
                  cases unframes o.length t <;> rfl

def circuitDataTable (C : CircuitData) : List Str :=
  (wordsByIteration C.1).map fun tape =>
    let w := C.2.1.foldl (fun w g => w++[!(w[g.1]?.getD false && w[g.2]?.getD false)]) tape
    C.2.2.map fun j => w[j]?.getD false

theorem circuitDataTable_eq (C : SamplingCircuit) : circuitDataTable C.data = C.table := by
  simp [circuitDataTable,SamplingCircuit.data,SamplingCircuit.table,SamplingCircuit.eval,wordsByIteration_eq]

def distinctOutputs (xs : List Str) : List Str :=
  xs.foldr (fun x ys => if x ∈ ys then ys else x::ys) []

theorem distinctOutputs_spec (xs : List Str) :
    (distinctOutputs xs).Nodup ∧ (∀ o, o ∈ distinctOutputs xs ↔ o ∈ xs) := by
  induction xs with
  | nil => simp [distinctOutputs]
  | cons x xs ih =>
      change (if x ∈ distinctOutputs xs then distinctOutputs xs else x::distinctOutputs xs).Nodup ∧ _
      by_cases h : x ∈ distinctOutputs xs
      · simp only [if_pos h,ih.1,true_and]
        intro o
        have hx := (ih.2 x).mp h
        simp [distinctOutputs,h,← distinctOutputs,ih.2,show o = x → o ∈ xs from fun he => he ▸ hx]
      · exact ⟨by simp [h,ih.1],by simp [distinctOutputs,h,← distinctOutputs,ih.2]⟩

theorem sum_map_of_nodup {X : Type*} [DecidableEq X] (xs : List X) (f : X → ℕ)
    (hs : xs.Nodup) : (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
      rw [ih ht,Finset.sum_insert (fun h => hn (List.mem_toFinset.mp h))]

def tableVariation (z o : List Str) : ℕ :=
  ((distinctOutputs (z++o)).map (fun v =>
    let l := z.count v*o.length
    let r := o.count v*z.length
    (l-r)+(r-l))).sum

theorem tableVariation_eq (T : OutputTables) :
    tableVariation T.zeros T.ones = T.variationNumerator := by
  obtain ⟨hn,hm⟩ := distinctOutputs_spec (T.zeros++T.ones)
  unfold tableVariation OutputTables.variationNumerator
  rw [sum_map_of_nodup _ _ hn]
  have hset : (distinctOutputs (T.zeros++T.ones)).toFinset = (T.zeros++T.ones).toFinset := by
    ext x
    simp [hm]
  rw [hset]
  rfl

def rawVisibleScores (exponent : ℕ) (z o : List Str) (obs : List Str) : List BitLikelihood :=
  let V := tableVariation z o
  let D := 2*z.length*o.length
  if 2^exponent*V ≤ D then List.replicate obs.length (1,1)
  else if 2^exponent*(D-V) ≤ D then obs.map fun x =>
    if z.count x*o.length < o.count x*z.length then (0,1) else (1,0)
  else obs.map fun x => (z.count x*o.length,o.count x*z.length)

theorem rawVisibleScores_eq (exponent : ℕ) (R : CircuitRecord) :
    rawVisibleScores exponent R.first.table R.second.table R.observations = R.modifiedScores exponent := by
  let T : OutputTables := ⟨R.first.table,R.second.table⟩
  have he := tableVariation_eq T
  change rawVisibleScores exponent T.zeros T.ones R.observations = _
  unfold rawVisibleScores CircuitRecord.modifiedScores
  change (if 2^exponent*tableVariation T.zeros T.ones ≤ T.variationDenominator then _
    else if 2^exponent*(T.variationDenominator-tableVariation T.zeros T.ones) ≤
      T.variationDenominator then _ else _) =
    match T.classify exponent with
    | .low => _
    | .middle => _
    | .high => _
  rw [he]
  unfold OutputTables.classify
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h' <;> simp [h,h',CircuitRecord.scores,observedLikelihood,T]

def readRawGroupScores (exponent : ℕ) (s : Str) : Option (List BitLikelihood × Str) :=
  match s with
  | [] => none
  | false::s => do
      let (len,t) ← unframe s
      pure (List.replicate len.length (1,1),t)
  | true::s => do
      let (C,s) ← readCircuitData s
      let (D,s) ← readCircuitData s
      let (n,s) ← unframe s
      let (obs,s) ← framesByIteration n.length s
      pure (rawVisibleScores exponent (circuitDataTable C) (circuitDataTable D) obs,s)

theorem readRawGroupScores_append (e : ℕ) (g : ViewGroup) (s : Str) :
    readRawGroupScores e (encodeViewGroup g++s) = some (modifiedGroupScores e g,s) := by
  cases g with
  | hidden n => simp [readRawGroupScores,encodeViewGroup_hidden_unary,modifiedGroupScores,unframe_unary_append]
  | visible R =>
      simp [readRawGroupScores,encodeViewGroup,encodeCircuitRecord_unary,readCircuitData_eq,
        List.append_assoc,readCircuit_append,unframe_unary_append,framesByIteration_eq,
        unframes_frameList_append,circuitDataTable_eq,rawVisibleScores_eq,modifiedGroupScores]

def rawGroupStep (e : ℕ) (state : Option (List BitLikelihood × Str)) (_ : Unit) :
    Option (List BitLikelihood × Str) := do
  let (rs,s) ← state
  let (r,s) ← readRawGroupScores e s
  pure (rs++r,s)

def decodeRawModifiedView (view prog : Str) : Option Str := do
  let (e,t) ← unframe view
  let (n,t) ← unframe t
  let (rs,_) ← (List.replicate n.length ()).foldl (rawGroupStep e.length) (some ([],t))
  posteriorDecode rs prog

theorem rawGroupStep_encode (e : ℕ) (gs : List ViewGroup) (rs : List BitLikelihood) (tail : Str) :
    (List.replicate gs.length ()).foldl (rawGroupStep e)
      (some (rs,(gs.map encodeViewGroup).flatten++tail)) =
        some (rs++gs.flatMap (modifiedGroupScores e),tail) := by
  induction gs generalizing rs with
  | nil => simp
  | cons g gs ih =>
      simp [rawGroupStep,readRawGroupScores_append,List.append_assoc,ih]

theorem decodeRawModifiedView_correct (e : ℕ) (gs : List ViewGroup) (prog : Str) :
    decodeRawModifiedView (encodeModifiedView e gs) prog =
      posteriorDecode (gs.flatMap (modifiedGroupScores e)) prog := by
  rw [encodeModifiedView_unary]
  unfold decodeRawModifiedView
  simp [List.append_assoc,unframe_unary_append,rawGroupStep_encode]

/-- UNCHECKED. The typed circuit wrappers are bypassed by using tuples
and lists throughout the executable parser and evaluator. -/
theorem computable_decodeRawModifiedView : Computable₂ decodeRawModifiedView := by
  have hu := computable_unframe
  have hl := computable_likelihoodsByIteration
  have hw := computable_wordsByIteration
  have hp := computable_posteriorDecode
  unfold decodeRawModifiedView rawGroupStep readRawGroupScores readCircuitData
    framesByIteration frameStep circuitDataTable rawVisibleScores tableVariation distinctOutputs
  computability

end ConditionalKolmogorov
