import SmoothEntropyRelease.FiberSATSize

namespace SmoothEntropyRelease

abbrev OracleTrace := List (List Bool)

/-- Store all numeric replies before making repeated median comparisons. -/
structure ReplyTable (n : ℕ) where
  entries : List ℕ
  size_eq : entries.length = n
  trace : OracleTrace

def ReplyTable.atIndex {n : ℕ} (s : ReplyTable n) (i : Fin n) : ℕ :=
  s.entries[i.val]'(s.size_eq.symm ▸ i.isLt)

def collectReplies : (n : ℕ) → (Fin n → ℕ × OracleTrace) → ReplyTable n
  | 0, _ => ⟨[],rfl,[]⟩
  | n+1, f =>
    let head := f 0
    let rest := collectReplies n (fun i => f i.succ)
    ⟨head.1 :: rest.entries,by simp [rest.size_eq],head.2 ++ rest.trace⟩

theorem collectReplies_atIndex (n : ℕ) (f : Fin n → ℕ × OracleTrace) (i : Fin n) :
    (collectReplies n f).atIndex i = (f i).1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun t => f t.succ) j

theorem collectReplies_trace (n : ℕ) (f : Fin n → ℕ × OracleTrace) (bound : ℕ)
    (h : ∀ i, (f i).2.length ≤ bound) :
    (collectReplies n f).trace.length ≤ n*bound := by
  induction n with
  | zero => simp [collectReplies]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    simpa [collectReplies,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h 0) ht

theorem collectReplies_mem (n : ℕ) (f : Fin n → ℕ × OracleTrace) (w : List Bool) :
    w ∈ (collectReplies n f).trace ↔ ∃ i, w ∈ (f i).2 := by
  induction n with
  | zero => simp [collectReplies]
  | succ n ih => simp [collectReplies,ih,Fin.exists_fin_succ]

noncomputable section

def medianReply {N m i n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (A : Fin n → AffineSeed N i) (cap fuel : ℕ) : ℕ × OracleTrace :=
  let s := collectReplies n (fun j => capWithOracle oracle C x (A j) cap fuel)
  (boundedMedian cap fuel s.atIndex,s.trace)

theorem medianReply_value {N m i n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (A : Fin n → AffineSeed N i) (cap fuel : ℕ) :
    (medianReply oracle C x A cap fuel).1 = boundedMedian cap fuel
      (fun j => (capWithOracle oracle C x (A j) cap fuel).1) := by
  unfold medianReply
  exact congrArg (boundedMedian cap fuel) (funext (collectReplies_atIndex _ _))

def estimatorTranscript {N m n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (B fuel : ℕ) (tape : FiberTapes N n) : ℕ × OracleTrace :=
  let direct := capWithOracle oracle C x (noHash N) (8*B) fuel
  if direct.1 < 8*B then direct else
    let s := collectReplies N (fun i => medianReply oracle C x (tape i) (8*B) fuel)
    let value := match firstIndex N (fun i => decide (B≤s.atIndex i ∧ s.atIndex i≤6*B)) with
      | none => 0
      | some i => s.atIndex i * 2^(i.val+1)
    (value,direct.2 ++ s.trace)

theorem estimatorTranscript_value {N m n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (B fuel : ℕ) (tape : FiberTapes N n) :
    (estimatorTranscript oracle C x B fuel tape).1 = runFiberEstimator oracle C x B fuel tape := by
  unfold estimatorTranscript runFiberEstimator
  split
  · rfl
  · simp only [collectReplies_atIndex,medianReply_value]

theorem estimatorTranscript_length {N m n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (B fuel : ℕ) (tape : FiberTapes N n) :
    (estimatorTranscript oracle C x B fuel tape).2.length ≤ (1+N*n)*fuel := by
  have hd := (capWithOracle_trace oracle C x (noHash N) (8*B) fuel).1
  have hr (i : Fin N) : (medianReply oracle C x (tape i) (8*B) fuel).2.length ≤ n*fuel :=
    collectReplies_trace _ _ _ (fun j => (capWithOracle_trace oracle C x (tape i j) (8*B) fuel).1)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  unfold estimatorTranscript
  split
  · exact hd.trans (Nat.le_add_right _ _)
  · rw [List.length_append]
    exact Nat.add_le_add hd (collectReplies_trace _ _ _ hr)

def estimatorQueryWidth (N m G cap : ℕ) :=
  N+m+N+cap+G+5+G*(2*(N+G)+4)+m*(N+G+1)+m+N*N+N

theorem estimatorTranscript_width {N m n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (B fuel : ℕ) (tape : FiberTapes N n) :
    ∀ s ∈ (estimatorTranscript oracle C x B fuel tape).2,
      s.length ≤ estimatorQueryWidth N m C.gates.length (8*B) := by
  have single {i : ℕ} (hi : i≤N) (A : AffineSeed N i) (s : List Bool)
      (hs : s∈(capWithOracle oracle C x A (8*B) fuel).2) :
      s.length≤estimatorQueryWidth N m C.gates.length (8*B) := by
    obtain ⟨j,_,hj,rfl⟩ := (capWithOracle_trace oracle C x A (8*B) fuel).2 s hs
    have h := clippedQuery_bit_budget (thresholdQuery C x A j)
    dsimp [thresholdQuery] at h
    have hm := Nat.mul_le_mul_right N hi
    unfold estimatorQueryWidth
    omega
  intro s hs
  unfold estimatorTranscript at hs
  split at hs
  · exact single (Nat.zero_le _) _ _ hs
  · rcases List.mem_append.mp hs with hs | hs
    · exact single (Nat.zero_le _) _ _ hs
    · obtain ⟨i,hi⟩ := (collectReplies_mem _ _ _).mp hs
      obtain ⟨j,hj⟩ := (collectReplies_mem _ _ _).mp hi
      exact single (Nat.succ_le_of_lt i.isLt) (tape i j) _ hj

theorem estimatorTranscript_sat {N m n B fuel : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (hn : 0<n) (hf : 8*B+1≤2^fuel) (tape : FiberTapes N n) :
    (estimatorTranscript askSAT C x B fuel tape).1 =
      truncatedFiberEstimate (B := B) (labeledFiber C.result x) hn tape :=
  (estimatorTranscript_value ..).trans (sat_estimator_correct C x hn hf tape)

end
end SmoothEntropyRelease
