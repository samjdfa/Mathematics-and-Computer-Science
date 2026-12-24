import ConditionalKolmogorov.PosteriorDecoder

namespace ConditionalKolmogorov

/-- UNCHECKED. A self-delimiting frame uses a unary length and a zero
separator. The payload is literal. -/
def frame (p : Str) : Str := List.replicate p.length true ++ false :: p

def unframe (s : Str) : Option (Str × Str) :=
  let n := (s.takeWhile id).length
  let payload := s.drop (n+1)
  if s[n]? = some false ∧ n ≤ payload.length then
    some (payload.take n,payload.drop n)
  else none

private lemma takeWhile_unary (n : ℕ) (rest : Str) :
    (List.replicate n true ++ false :: rest).takeWhile id = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih,List.takeWhile]

private lemma unary_separator (n : ℕ) (rest : Str) :
    (List.replicate n true ++ false :: rest)[n]? = some false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private lemma unary_drop (n : ℕ) (rest : Str) :
    (List.replicate n true ++ false :: rest).drop (n+1) = rest := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

theorem unframe_frame_append (p rest : Str) : unframe (frame p ++ rest) = some (p,rest) := by
  simp [unframe,frame,List.append_assoc,takeWhile_unary,unary_separator,unary_drop,
    List.take_left,List.drop_left]

/-- UNCHECKED. The decoder can read any specified number of consecutive
frames, returning the unused suffix. Fuel is the number of frames. -/
def unframes : ℕ → Str → Option (List Str × Str)
  | 0, s => some ([],s)
  | n+1, s => do
      let (x,rest) ← unframe s
      let (xs,last) ← unframes n rest
      pure (x::xs,last)

def frameList (xs : List Str) : Str := (xs.map frame).flatten

theorem unframes_frameList_append (xs : List Str) (rest : Str) :
    unframes xs.length (frameList xs ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [frameList,unframes,List.append_assoc,unframe_frame_append,← frameList,ih]

/-- UNCHECKED. Serialize each relative likelihood numerator by its unary
payload; the outer frame counts positions, and each position has two frames.
This is a concrete computable input layout for the posterior decoder once
the circuit-output counts have been produced. -/
def encodeLikelihoods (ps : List BitLikelihood) : Str :=
  frame (List.replicate ps.length true) ++ frameList
    (ps.flatMap fun p => [List.replicate p.1 true,List.replicate p.2 true])

def readLikelihoods : ℕ → Str → Option (List BitLikelihood × Str)
  | 0, s => some ([],s)
  | n+1,s => do
      let (a,s) ← unframe s
      let (b,s) ← unframe s
      let (ps,s) ← readLikelihoods n s
      pure ((a.length,b.length)::ps,s)

lemma readLikelihoods_encode_body (ps : List BitLikelihood) (rest : Str) :
    readLikelihoods ps.length
      (frameList (ps.flatMap fun p => [List.replicate p.1 true,List.replicate p.2 true]) ++ rest) =
      some (ps,rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [readLikelihoods,frameList,List.flatMap_cons,List.append_assoc,
        unframe_frame_append,← frameList,ih]

def decodeEncodedPosterior (s p : Str) : Option Str := do
  let (len,s) ← unframe s
  let (ps,_) ← readLikelihoods len.length s
  posteriorDecode ps p

/-- UNCHECKED. The framed interpreter exactly recovers the ordered
posterior for every likelihood layout. -/
theorem decodeEncodedPosterior_correct (ps : List BitLikelihood) (p : Str) :
    decodeEncodedPosterior (encodeLikelihoods ps) p = posteriorDecode ps p := by
  unfold decodeEncodedPosterior encodeLikelihoods
  rw [unframe_frame_append]
  simp only [Option.bind_some,List.length_replicate]
  simpa using congrArg (fun q => q >>= fun r => posteriorDecode r.1 p)
    (readLikelihoods_encode_body ps [])

end ConditionalKolmogorov
