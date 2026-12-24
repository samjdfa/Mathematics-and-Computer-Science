import SmoothEntropyRelease.EstimatorTranscript

namespace SmoothEntropyRelease

open scoped Classical

/-- For failure probability 1/D, use the bit length of ND. -/
def integerRepeats (N D : ℕ) := 8*((N*D).log2+1)+1

theorem integerRepeats_tail (N D : ℕ) (hD : 0<D) :
    (N:ℝ)*Real.exp (-(integerRepeats N D:ℝ)/8) ≤ 1/(D:ℝ) := by
  let u := (N*D).log2+1
  have h₁ : (N:ℝ)*D ≤ (2:ℝ)^u := by exact_mod_cast (Nat.lt_two_pow_succ_log2 (N*D)).le
  have h₂ : (2:ℝ)^u ≤ Real.exp (u:ℝ) := by
    rw [show (u:ℝ)=(u:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have h₃ : Real.exp (-(integerRepeats N D:ℝ)/8) ≤ (Real.exp (u:ℝ))⁻¹ := by
    rw [←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    change -((8*u+1:ℕ):ℝ)/8 ≤ -(u:ℝ)
    push_cast
    linarith
  apply (mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤(N:ℝ))).trans
  rw [←div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by exact_mod_cast hD)).mpr (by simpa using h₁.trans h₂)

def doubledDraws (N : ℕ) := 20*N^4
def doubledCapBase (N : ℕ) := 2048*N^4
def doubledRepeats (N : ℕ) := integerRepeats N (6*doubledDraws N)
def doubledFuel (N : ℕ) := (8*doubledCapBase N+1).log2+1

noncomputable section

def sampledTranscript {N m n k : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (B fuel d t : ℕ) (mid : ℚ) (s : SampledDecisionTape N (fiberTapeBits N n) k) :
    Bool × OracleTrace :=
  let table := collectReplies k (fun j => estimatorTranscript oracle C (C.result (s.1 j)) B fuel
    (fiberTapeEncoding N n (s.2 j)))
  (scanDualGrid d m t mid (fun i => min 1 ((table.atIndex i:ℚ)/(2:ℚ)^N)),table.trace)

theorem sampledTranscript_value {N m n k : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (B fuel d t : ℕ) (mid : ℚ) (s : SampledDecisionTape N (fiberTapeBits N n) k) :
    (sampledTranscript oracle C B fuel d t mid s).1=sampledOracleLow oracle C B fuel d t mid s := by
  simp only [sampledTranscript,collectReplies_atIndex,estimatorTranscript_value,
    sampledOracleLow,oracleRationalMass]

theorem sampledTranscript_budget {N m n k : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (B fuel d t : ℕ) (mid : ℚ) (s : SampledDecisionTape N (fiberTapeBits N n) k) :
    let trace := (sampledTranscript oracle C B fuel d t mid s).2
    trace.length≤k*((1+N*n)*fuel) ∧
      ∀ w∈trace, w.length≤estimatorQueryWidth N m C.gates.length (8*B) := by
  refine ⟨collectReplies_trace _ _ _ (fun j => estimatorTranscript_length ..),?_⟩
  intro w hw
  obtain ⟨j,hj⟩ := (collectReplies_mem _ _ _).mp hw
  exact estimatorTranscript_width oracle C _ B fuel _ w hj

def doubledSATRun {N m : ℕ} (C : GateSampler N m) (t : ℕ)
    (s : SampledDecisionTape N (fiberTapeBits N (doubledRepeats N)) (doubledDraws N)) :=
  sampledTranscript askSAT C (doubledCapBase N) (doubledFuel N) (N^2) t (3/(2*(N:ℚ)^2)) s

theorem doubledSATRun_error {N m t : ℕ} (C : GateSampler N m) (hN : 2≤N) (ht : t<m) :
    let δ := inverseSquare N
    let τ := 1/(2:ℝ)^t
    (collisionPromiseHigh (circuitLaw C.result) δ τ →
      finiteEventMass sampledDecisionLaw (fun s => (doubledSATRun C t s).1=true)≤1/3) ∧
    (collisionPromiseLow (circuitLaw C.result) (2*δ) τ →
      finiteEventMass sampledDecisionLaw (fun s => (doubledSATRun C t s).1=false)≤1/3) := by
  intro δ τ
  let n := doubledRepeats N
  let k := doubledDraws N
  let B := doubledCapBase N
  let β := 1/(6*(k:ℝ))
  have hN₀ : 0<N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hN₀
  have hsq : 2<N^2 := by nlinarith
  have hk : 0<k := by dsimp [k,doubledDraws]; positivity
  have hn : 0<n := by dsimp [n,doubledRepeats,integerRepeats]; omega
  have ho : n%2=1 := by dsimp [n,doubledRepeats,integerRepeats]; omega
  have hB : 0<B := by dsimp [B,doubledCapBase]; positivity
  have hfu : 8*B+1≤2^doubledFuel N := (Nat.lt_two_pow_succ_log2 _).le
  have hδ : 0<δ := by dsimp [δ,inverseSquare]; positivity
  have hλ : δ/4≤1 := by
    dsimp [δ,inverseSquare]
    rw [inv_eq_one_div]
    have hh : (1:ℝ)≤(N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1≤N by omega))
    linarith [one_div_le_one_div_of_le zero_lt_one hh]
  have hnum : 128≤(δ/4)^2*(B:ℝ) := by
    dsimp [δ,B,inverseSquare,doubledCapBase]
    push_cast
    field_simp [hNr.ne']
    nlinarith
  have hr : (2:ℝ)/(N^2:ℕ)=2*δ := by dsimp [δ,inverseSquare]; push_cast; ring
  have hg : (2:ℝ)/(N^2:ℕ)-δ=δ := by rw [hr]; ring
  have hs : δ<(2:ℝ)/(N^2:ℕ) := by rw [hr]; linarith
  let est := probabilityEstimate (B := B) C.result hn
  have hf (x) : badCoins (uniformLaw (BitStrings (fiberTapeBits N n))) (circuitLaw C.result x)
      (1+((2:ℝ)/(N^2:ℕ)-δ)/4) (est x) ≤ β := by
    rw [hg,←fiberCount_law C.result]
    apply (probabilityEstimate_tail C.result hn ho hB (by positivity) hλ hnum x).trans
    simpa [n,k,β,doubledRepeats] using integerRepeats_tail N (6*k) (by omega)
  obtain ⟨stop,hyes,hno⟩ := separated_finite_grid_errors (c := 2) (d := N^2)
    C.result hk (by decide) hsq ht est hs hf
  let E (s : SampledDecisionTape N (fiberTapeBits N n) k) :=
    ∃ j<gridLength (2/3) _ stop, τ<empiricalDual (fun i => est (C.result (s.1 i)) (s.2 i))
      ((δ+2*δ)/2) ((2/3:ℝ)^j)
  have hmid : ((3/(2*(N:ℚ)^2):ℚ):ℝ)=(δ+2*δ)/2 := by
    dsimp [δ,inverseSquare]; push_cast; ring
  have he (s) : (doubledSATRun C t s).1=true ↔ E s := by
    unfold doubledSATRun
    rw [sampledTranscript_value,askSAT_eq]
    unfold sampledOracleLow
    rw [scanDualGrid_spec (by positivity) _ _ stop]
    simpa only [E,τ,hmid,oracleRationalMass_cast C hn hfu,est,B]
  dsimp only at hyes hno
  rw [hg,hr] at hyes hno
  have htail := doubled_radius_sample_budget hN₀
  change 2*Real.exp (-(k:ℝ)*δ^2/8)<1/6 at htail
  have hsplit : (k:ℝ)*β=1/6 := by dsimp [β]; field_simp [(by exact_mod_cast hk.ne' : (k:ℝ)≠0)]
  constructor
  · intro h
    simp_rw [he]
    apply (hyes h).trans
    linarith only [htail,hsplit]
  · intro h
    have he' (s) : (doubledSATRun C t s).1=false ↔ ¬E s := by rw [Bool.eq_false_iff,he]
    simp_rw [he']
    apply (hno h).trans
    linarith only [htail,hsplit,Real.exp_pos (-(k:ℝ)*δ^2/8)]

end
end SmoothEntropyRelease
