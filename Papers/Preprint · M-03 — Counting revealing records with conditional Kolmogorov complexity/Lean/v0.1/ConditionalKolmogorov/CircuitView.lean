import ConditionalKolmogorov.RecordEncoding

namespace ConditionalKolmogorov

/-- UNCHECKED. A Boolean circuit in NAND basis, with gates listed in
topological order and explicit output wire selectors. -/
structure SamplingCircuit where
  inputs : ℕ
  gates : List (ℕ × ℕ)
  outputs : List ℕ

def SamplingCircuit.eval (C : SamplingCircuit) (tape : Str) : Str :=
  let wires := C.gates.foldl (fun w g => w ++ [!(w[g.1]?.getD false && w[g.2]?.getD false)]) tape
  C.outputs.map fun j => wires[j]?.getD false

def SamplingCircuit.table (C : SamplingCircuit) : List Str :=
  (posteriorWords C.inputs).map C.eval

lemma posteriorWords_length (n : ℕ) : (posteriorWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [posteriorWords,ih,pow_succ,two_mul]

theorem SamplingCircuit.table_length (C : SamplingCircuit) : C.table.length = 2^C.inputs := by
  simp [SamplingCircuit.table,posteriorWords_length]

/-- UNCHECKED. All tapes of the required length occur once, so table
multiplicities count the exact fair-tape output probabilities. -/
theorem mem_SamplingCircuit_table (C : SamplingCircuit) (out : Str) :
    out ∈ C.table ↔ ∃ tape : Str, tape.length = C.inputs ∧ C.eval tape = out := by
  unfold SamplingCircuit.table
  simp [List.mem_map,mem_posteriorWords]

private def numFrame (n : ℕ) : Str := frame (List.replicate n true)

private lemma numFrame_read (n : ℕ) (tail : Str) :
    unframe (numFrame n ++ tail) = some (List.replicate n true,tail) :=
  unframe_frame_append _ _

def encodeCircuit (C : SamplingCircuit) : Str :=
  numFrame C.inputs ++ encodeLikelihoods C.gates ++ numFrame C.outputs.length ++
    frameList (C.outputs.map (fun j => List.replicate j true))

def readCircuit (data : Str) : Option (SamplingCircuit × Str) := do
  let (nin,rest) ← unframe data
  let (ng,rest) ← unframe rest
  let (G,rest) ← readLikelihoods ng.length rest
  let (nout,rest) ← unframe rest
  let (O,rest) ← unframes nout.length rest
  pure (⟨nin.length,G,O.map List.length⟩,rest)

theorem readCircuit_append (C : SamplingCircuit) (tail : Str) :
    readCircuit (encodeCircuit C ++ tail) = some (C,tail) := by
  unfold readCircuit encodeCircuit encodeLikelihoods
  simp only [List.append_assoc,numFrame_read,unframe_frame_append,Option.bind_some,
    List.length_replicate,List.length_map,readLikelihoods_encode_body,unframes_frameList_append]
  simp [List.map_map,Function.comp_def]

/-- The observed outputs and the two circuit descriptions visible in a record. -/
structure CircuitRecord where
  first : SamplingCircuit
  second : SamplingCircuit
  observations : List Str

def encodeCircuitRecord (R : CircuitRecord) : Str :=
  encodeCircuit R.first ++ encodeCircuit R.second ++ numFrame R.observations.length ++ frameList R.observations

def readCircuitRecord (s : Str) : Option (CircuitRecord × Str) := do
  let (C,s) ← readCircuit s
  let (D,s) ← readCircuit s
  let (len,s) ← unframe s
  let (obs,s) ← unframes len.length s
  pure (⟨C,D,obs⟩,s)

theorem readCircuitRecord_append (R : CircuitRecord) (tail : Str) :
    readCircuitRecord (encodeCircuitRecord R ++ tail) = some (R,tail) := by
  unfold readCircuitRecord encodeCircuitRecord
  simp [List.append_assoc,readCircuit_append,numFrame_read,unframes_frameList_append]

def CircuitRecord.scores (R : CircuitRecord) : List BitLikelihood :=
  let T : OutputTables := ⟨R.first.table,R.second.table⟩
  R.observations.map (observedLikelihood T)

/-- UNCHECKED. Interpret a view as a sequence of hidden or visible groups.
Every hidden group stores only its public length, and every visible group
stores the two finite circuits and their observed outputs. -/
inductive ViewGroup where
  | hidden (len : ℕ)
  | visible (record : CircuitRecord)

def encodeViewGroup : ViewGroup → Str
  | .hidden n => false :: numFrame n
  | .visible r => true :: encodeCircuitRecord r

def readViewGroup : Str → Option (ViewGroup × Str)
  | [] => none
  | false :: s => do
      let (len,s) ← unframe s
      pure (.hidden len.length,s)
  | true :: s => do
      let (r,s) ← readCircuitRecord s
      pure (.visible r,s)

theorem readViewGroup_append (g : ViewGroup) (tail : Str) :
    readViewGroup (encodeViewGroup g ++ tail) = some (g,tail) := by
  cases g <;> simp [readViewGroup,encodeViewGroup,numFrame_read,readCircuitRecord_append]

def viewGroupScores : ViewGroup → List BitLikelihood
  | .hidden n => List.replicate n (1,1)
  | .visible r => r.scores

def readGroups : ℕ → Str → Option (List ViewGroup × Str)
  | 0,s => some ([],s)
  | n+1,s => do
      let (g,s) ← readViewGroup s
      let (gs,s) ← readGroups n s
      pure (g::gs,s)

def encodeGroups (gs : List ViewGroup) : Str :=
  numFrame gs.length ++ (gs.map encodeViewGroup).flatten

lemma readGroups_body (gs : List ViewGroup) (tail : Str) :
    readGroups gs.length ((gs.map encodeViewGroup).flatten ++ tail) = some (gs,tail) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp [readGroups,readViewGroup_append,List.append_assoc,ih]

/-- UNCHECKED. A concrete posterior interpreter operating on serialized
circuit descriptions, observed outputs and lengths of unseen blocks. -/
def decodeCircuitPosterior (view p : Str) : Option Str := do
  let (len,rest) ← unframe view
  let (gs,_) ← readGroups len.length rest
  posteriorDecode (gs.flatMap viewGroupScores) p

theorem decodeCircuitPosterior_correct (gs : List ViewGroup) (p : Str) :
    decodeCircuitPosterior (encodeGroups gs) p = posteriorDecode (gs.flatMap viewGroupScores) p := by
  unfold decodeCircuitPosterior encodeGroups
  rw [numFrame_read]
  simp only [Option.bind_some,List.length_replicate]
  simpa using congrArg (fun x => x >>= fun r => posteriorDecode (r.1.flatMap viewGroupScores) p)
    (readGroups_body gs [])

/-- UNCHECKED. Exact total variation counts on the finite union of the two
circuit output tables, after bringing the two laws to a common denominator. -/
def OutputTables.variationNumerator (T : OutputTables) : ℕ :=
  ∑ o ∈ (T.zeros ++ T.ones).toFinset,
    let r := observedLikelihood T o
    (r.1-r.2)+(r.2-r.1)

def OutputTables.variationDenominator (T : OutputTables) : ℕ :=
  2*T.zeros.length*T.ones.length

/-- Public classification of a transformed pair. Low and high requests
use the exact rational cutoff, including equality. -/
inductive ChannelClass where
  | low | middle | high
  deriving DecidableEq

def OutputTables.classify (T : OutputTables) (p : ℕ) : ChannelClass :=
  let V := T.variationNumerator
  let D := T.variationDenominator
  if 2^p*V ≤ D then .low
  else if 2^p*(D-V) ≤ D then .high else .middle

lemma classify_low_iff (T : OutputTables) (p : ℕ) (hd : 0 < T.variationDenominator) :
    T.classify p = .low ↔ (T.variationNumerator : ℝ)/T.variationDenominator ≤ 1/(2:ℝ)^p := by
  have hdR : (0 : ℝ) < T.variationDenominator := by exact_mod_cast hd
  rw [div_le_div_iff₀ hdR (by positivity),one_mul]
  have he : ((T.variationNumerator : ℝ)*(2:ℝ)^p ≤ T.variationDenominator) ↔
      2^p*T.variationNumerator ≤ T.variationDenominator := by
    rw [mul_comm]
    exact_mod_cast (Iff.rfl : (2^p*T.variationNumerator ≤ T.variationDenominator) ↔ _)
  rw [he]
  unfold OutputTables.classify
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

lemma classify_high_iff (T : OutputTables) (p : ℕ)
    (hd : 0 < T.variationDenominator) (hV : T.variationNumerator ≤ T.variationDenominator)
    (hlow : T.classify p ≠ .low) :
    T.classify p = .high ↔ 1-1/(2:ℝ)^p ≤
      (T.variationNumerator : ℝ)/T.variationDenominator := by
  have hdR : (0 : ℝ) < T.variationDenominator := by exact_mod_cast hd
  have h₂ : (0 : ℝ) < (2:ℝ)^p := by positivity
  have hn : ¬ 2^p*T.variationNumerator ≤ T.variationDenominator := by
    intro h
    exact hlow (by simp [OutputTables.classify,h])
  have he : (1-1/(2:ℝ)^p ≤ (T.variationNumerator : ℝ)/T.variationDenominator) ↔
      2^p*(T.variationDenominator-T.variationNumerator) ≤ T.variationDenominator := by
    rw [sub_le_iff_le_add,← sub_le_iff_le_add,← div_sub_div_same,
      div_le_div_iff₀ hdR h₂,one_mul,mul_comm,← Nat.cast_sub hV]
    exact_mod_cast (Iff.rfl :
      (2^p*(T.variationDenominator-T.variationNumerator) ≤ T.variationDenominator) ↔ _)
  rw [he]
  simp [OutputTables.classify,hn]
  split <;> simp_all

/-- UNCHECKED. Transform a block of concrete observations into the
likelihood layout of the modified experiment in thm:window. -/
def CircuitRecord.modifiedScores (R : CircuitRecord) (exponent : ℕ) : List BitLikelihood :=
  let T : OutputTables := ⟨R.first.table,R.second.table⟩
  match T.classify exponent with
  | .low => List.replicate R.observations.length (1,1)
  | .middle => R.scores
  | .high => R.observations.map fun o =>
      let a := observedLikelihood T o
      if a.1 < a.2 then (0,1) else (1,0)

/-- UNCHECKED. The common-denominator numerator gives the exact total
variation of two output tables on a common finite output space. -/
theorem observed_variation_eq (T : OutputTables) (S : Finset Str)
    (hs : (T.zeros ++ T.ones).toFinset ⊆ S)
    (hz : 0 < T.zeros.length) (ho : 0 < T.ones.length) :
    variation (fun x : ↥S => (T.zeros.count x.val : ℝ)/T.zeros.length)
      (fun x : ↥S => (T.ones.count x.val : ℝ)/T.ones.length) =
    (T.variationNumerator : ℝ)/T.variationDenominator := by
  classical
  let D : ℝ := (T.zeros.length : ℝ)*T.ones.length
  have hD : 0 < D := by
    apply mul_pos <;> exact_mod_cast (by assumption)
  have he (o : Str) :
      |(T.zeros.count o : ℝ)/T.zeros.length - (T.ones.count o : ℝ)/T.ones.length| =
        (((observedLikelihood T o).1-(observedLikelihood T o).2)+
          ((observedLikelihood T o).2-(observedLikelihood T o).1) : ℕ)/D := by
    obtain ⟨h₁,h₂⟩ := observedLikelihood_eq T o hz ho
    rw [← h₁,← h₂,← sub_div,abs_div,abs_of_pos hD]
    congr 1
    let a := (observedLikelihood T o).1
    let b := (observedLikelihood T o).2
    change |(a : ℝ)-b| = ((a-b)+(b-a) : ℕ)
    rcases le_total a b with h | h
    · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr h'),Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
      ring
    · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr h'),Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  unfold variation OutputTables.variationNumerator OutputTables.variationDenominator
  simp only [he,← Finset.sum_div,Finset.sum_coe_sort,Nat.cast_sum]
  have hsum :
      (∑ o ∈ S, (((observedLikelihood T o).1-(observedLikelihood T o).2)+
          ((observedLikelihood T o).2-(observedLikelihood T o).1) : ℕ) : ℝ) =
      ∑ o ∈ (T.zeros ++ T.ones).toFinset,
        (((observedLikelihood T o).1-(observedLikelihood T o).2)+
          ((observedLikelihood T o).2-(observedLikelihood T o).1) : ℕ) := by
    symm
    apply Finset.sum_subset hs
    intro o _ ho'
    have h₀ : o ∉ T.zeros := fun h => ho' (by simp [h])
    have h₁ : o ∉ T.ones := fun h => ho' (by simp [h])
    simp [observedLikelihood,List.count_eq_zero_of_not_mem h₀,List.count_eq_zero_of_not_mem h₁]
  rw [hsum]
  push_cast
  dsimp [D]
  ring

/-- UNCHECKED. Dyadic variation of fair-tape circuit laws cannot meet the
two exceptional rational cutoffs in sec:model. -/
theorem dyadic_ne_polarization_cutoffs (a k : ℕ) :
    (a : ℝ)/(2:ℝ)^k ≠ 1/3 ∧ (a : ℝ)/(2:ℝ)^k ≠ 2/3 := by
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  constructor <;> intro h
  · have he : 3*a = 2^k := by
      have hr : 3*(a : ℝ) = (2 : ℝ)^k := by field_simp at h; linarith
      exact_mod_cast hr
    have hz := congrArg (fun n : ℕ => (n : ZMod 3)) he
    simp at hz
    exact pow_ne_zero _ htwo hz.symm
  · have he : 3*a = 2^(k+1) := by
      have hr : 3*(a : ℝ) = (2 : ℝ)^k*2 := by field_simp at h; linarith
      rw [pow_succ]
      exact_mod_cast hr
    have hz := congrArg (fun n : ℕ => (n : ZMod 3)) he
    simp at hz
    exact pow_ne_zero _ htwo hz.symm

/-- UNCHECKED. The modified experiment's public cutoff is supplied in
the same unary framing as the block counts. -/
def modifiedGroupScores (exponent : ℕ) : ViewGroup → List BitLikelihood
  | .hidden n => List.replicate n (1,1)
  | .visible R => R.modifiedScores exponent

def decodeModifiedPosterior (view prog : Str) : Option Str := do
  let (exp,rest) ← unframe view
  let (len,rest) ← unframe rest
  let (gs,_) ← readGroups len.length rest
  posteriorDecode (gs.flatMap (modifiedGroupScores exp.length)) prog

theorem decodeModifiedPosterior_correct (exponent : ℕ) (gs : List ViewGroup) (prog : Str) :
    decodeModifiedPosterior (numFrame exponent ++ encodeGroups gs) prog =
      posteriorDecode (gs.flatMap (modifiedGroupScores exponent)) prog := by
  unfold decodeModifiedPosterior
  rw [numFrame_read]
  simp only [Option.bind_some,List.length_replicate]
  unfold encodeGroups
  rw [numFrame_read]
  simp only [Option.bind_some,List.length_replicate]
  simpa using congrArg (fun x => x >>= fun r =>
    posteriorDecode (r.1.flatMap (modifiedGroupScores exponent)) prog) (readGroups_body gs [])

/-- UNCHECKED. The posterior of one high-channel observation is a point
mass at the maximum-likelihood label; integer ties choose zero. -/
theorem productPosterior_determined (b a : Bool) :
    productPosterior [posteriorBitLikelihood (.determined a)] [b] =
      if b = a then 1 else 0 := by
  cases b <;> cases a <;> simp [productPosterior,posteriorBitLikelihood]

theorem productPosterior_hidden (b : Bool) :
    productPosterior [(1,1)] [b] = 1/2 := by
  cases b <;> norm_num [productPosterior]

/-- UNCHECKED. Clearing the fair tape denominators leaves exactly the
one-bit posterior used by a middle-channel row. -/
theorem productPosterior_observation (T : OutputTables) (o : Str) (b : Bool)
    (hz : 0 < T.zeros.length) (ho : 0 < T.ones.length) :
    productPosterior [observedLikelihood T o] [b] =
      ((if b then (T.ones.count o : ℝ)/T.ones.length else
          (T.zeros.count o : ℝ)/T.zeros.length)) /
        ((T.zeros.count o : ℝ)/T.zeros.length + (T.ones.count o : ℝ)/T.ones.length) := by
  obtain ⟨h0,h1⟩ := observedLikelihood_eq T o hz ho
  rw [← h0,← h1,← div_add_div_same]
  have hD : (T.zeros.length : ℝ)*T.ones.length ≠ 0 := mul_ne_zero
    (by exact_mod_cast (Nat.ne_of_gt hz)) (by exact_mod_cast (Nat.ne_of_gt ho))
  cases b <;>
    simp [productPosterior,div_div_div_cancel_right₀,hD]

/-- UNCHECKED. Public serializer for the cutoff and view group list. -/
def encodeModifiedView (exponent : ℕ) (gs : List ViewGroup) : Str :=
  numFrame exponent ++ encodeGroups gs

theorem unframe_unary_append (n : ℕ) (t : Str) :
    unframe (frame (List.replicate n true)++t) = some (List.replicate n true,t) :=
  numFrame_read n t

theorem encodeModifiedView_unary (exponent : ℕ) (gs : List ViewGroup) :
    encodeModifiedView exponent gs =
      frame (List.replicate exponent true)++frame (List.replicate gs.length true)++
        (gs.map encodeViewGroup).flatten := by
  simp [encodeModifiedView,encodeGroups,numFrame,List.append_assoc]

theorem encodeViewGroup_hidden_unary (n : ℕ) :
    encodeViewGroup (.hidden n) = false :: frame (List.replicate n true) := rfl

theorem encodeCircuitRecord_unary (R : CircuitRecord) :
    encodeCircuitRecord R = encodeCircuit R.first++encodeCircuit R.second++
      frame (List.replicate R.observations.length true)++frameList R.observations := rfl

end ConditionalKolmogorov
