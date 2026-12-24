import ConditionalKolmogorov.RecordEncoding
import ConditionalKolmogorov.FixedCatalogue

namespace ConditionalKolmogorov

/-- UNCHECKED. The same exact scorer as posteriorScore, expressed using
a zip, a finite product and an explicit length test. -/
def foldedScore (r : List BitLikelihood) (b : Str) : ℕ :=
  if r.length = b.length then
    ((r.zip b).map fun (a,b) => if b then a.2 else a.1).prod
  else 0

theorem foldedScore_eq (r : List BitLikelihood) (b : Str) :
    foldedScore r b = posteriorScore r b := by
  induction r generalizing b with
  | nil => cases b <;> simp [foldedScore,posteriorScore]
  | cons a r ih =>
      cases b with
      | nil => simp [foldedScore,posteriorScore]
      | cons b bs =>
          by_cases h : r.length = bs.length
          · simpa [foldedScore,posteriorScore,h] using
              congrArg ((if b then a.2 else a.1)*·) (ih bs)
          · simp [foldedScore,h,posteriorScore,← ih]

/-- UNCHECKED. Insert after the strictly larger prefix. The tail may
contain equal scores, preserving the original stable tie order. -/
def insertAtScore (score : Str → ℕ) (b : Str) (l : List Str) : List Str :=
  let larger := fun x => decide (score b < score x)
  l.takeWhile larger ++ b :: l.dropWhile larger

theorem insertAtScore_eq (score : Str → ℕ) (b : Str) (l : List Str) :
    insertAtScore score b l = insertByScore score b l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : score b < score x
      · simp [insertAtScore,insertByScore,List.takeWhile,List.dropWhile,h,
          not_le.mpr h,← ih]
      · simp [insertAtScore,insertByScore,List.takeWhile,List.dropWhile,h,le_of_not_gt h]

theorem posterior_sort_fold (score : Str → ℕ) (l : List Str) :
    l.foldr (insertAtScore score) [] = sortByScore score l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ih,sortByScore,insertAtScore_eq]

/-- UNCHECKED. Enumerating words is a fixed finite iteration of a list
operation, with neither a code search nor an unbounded stopping rule. -/
def wordsByIteration (n : ℕ) : List Str :=
  (List.replicate n ()).foldl
    (fun l _ => l.map (List.cons false) ++ l.map (List.cons true)) [[]]

theorem wordsByIteration_eq (n : ℕ) : wordsByIteration n = posteriorWords n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have he : List.replicate (n+1) () = List.replicate n () ++ [()] := by
        simp [← List.replicate_add]
      unfold wordsByIteration
      rw [he,List.foldl_append]
      change (wordsByIteration n).map (List.cons false) ++ (wordsByIteration n).map (List.cons true) = _
      rw [ih]
      rfl

/-- UNCHECKED. The parser step consumes two unary frames and accumulates
one row. Failure is an absorbing state. -/
def likelihoodStep (state : Option (List BitLikelihood × Str)) (_ : Unit) :
    Option (List BitLikelihood × Str) := do
  let (rows,s) ← state
  let (a,s) ← unframe s
  let (b,s) ← unframe s
  pure (rows++[(a.length,b.length)],s)

def likelihoodsByIteration (n : ℕ) (s : Str) : Option (List BitLikelihood × Str) :=
  (List.replicate n ()).foldl likelihoodStep (some ([],s))

theorem likelihoodStep_iterates (n : ℕ) (s : Str) (prefix : List BitLikelihood) :
    (List.replicate n ()).foldl likelihoodStep (some (prefix,s)) =
      (readLikelihoods n s).map fun (rows,rest) => (prefix++rows,rest) := by
  induction n generalizing s prefix with
  | zero => simp [readLikelihoods]
  | succ n ih =>
      have hnone : (List.replicate n ()).foldl likelihoodStep none = none := by
        induction n with
        | zero => rfl
        | succ n ih => simpa [List.replicate_succ,likelihoodStep] using ih
      simp only [List.replicate_succ,List.foldl_cons,likelihoodStep,readLikelihoods,Option.bind_some]
      cases ha : unframe s with
      | none => simp [ha,hnone]
      | some as =>
          obtain ⟨a,s'⟩ := as
          cases hb : unframe s' with
          | none => simp [ha,hb,hnone]
          | some bs =>
              obtain ⟨b,s''⟩ := bs
              simp only [ha,hb,Option.bind_some]
              rw [ih]
              cases readLikelihoods n s'' <;> simp [List.append_assoc]

theorem likelihoodsByIteration_eq (n : ℕ) (s : Str) :
    likelihoodsByIteration n s = readLikelihoods n s := by
  unfold likelihoodsByIteration
  rw [likelihoodStep_iterates]
  cases readLikelihoods n s <;> simp

/-- UNCHECKED. All steps in the exact score-list interpreter are
computable on products, options and lists of natural numbers or bits. -/
theorem computable_foldedScore : Computable₂ foldedScore := by
  unfold foldedScore
  computability

theorem computable_wordsByIteration : Computable wordsByIteration := by
  unfold wordsByIteration
  computability

theorem computable_unframe : Computable unframe := by
  unfold unframe
  computability

theorem computable_likelihoodsByIteration : Computable₂ likelihoodsByIteration := by
  have h := computable_unframe
  unfold likelihoodsByIteration likelihoodStep
  computability

theorem computable_posteriorDecode : Computable₂ posteriorDecode := by
  have h₁ := computable_foldedScore
  have h₂ := computable_wordsByIteration
  have he : posteriorDecode = fun r p =>
      (List.foldr (insertAtScore (foldedScore r)) [] (wordsByIteration r.length))[decodeRank p-1]? := by
    funext r p
    rw [posterior_sort_fold,wordsByIteration_eq]
    simp [posteriorDecode,decodeOrdered,foldedScore_eq]
  rw [he]
  unfold insertAtScore decodeRank
  computability

/-- UNCHECKED. The exact finite rational-list decoder is uniform in the
serialized likelihood layout and in the rank program. -/
theorem computable_decodeEncodedPosterior : Computable₂ decodeEncodedPosterior := by
  have h₁ := computable_unframe
  have h₂ := computable_likelihoodsByIteration
  have h₃ := computable_posteriorDecode
  unfold decodeEncodedPosterior
  simp only [← likelihoodsByIteration_eq]
  computability

end ConditionalKolmogorov
