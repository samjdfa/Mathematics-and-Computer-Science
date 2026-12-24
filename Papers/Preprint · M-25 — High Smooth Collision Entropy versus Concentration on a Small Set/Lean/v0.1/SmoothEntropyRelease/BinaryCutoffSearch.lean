import SmoothEntropyRelease.BinaryTrialCost

namespace SmoothEntropyRelease.BinaryArithmetic

def oneWord : Word := [true]

@[simp] theorem oneWord_value : value oneWord=1 := rfl

def half (s : Word) := s.tail

@[simp] theorem half_value (s : Word) : value (half s)=value s/2 := by
  cases s with
  | nil => rfl
  | cons b v => cases b <;> simp [half,value,digit] <;> omega

@[simp] theorem mid_width (a b : Word) : (half (plus a b)).length=max a.length b.length := by
  simp [half,List.length_tail]

def wordSearch (test : Word → Bool × ℕ) : ℕ → Word → Word → Word × ℕ
  | 0,a,_ => (a,1)
  | k+1,a,b =>
    let near := plus a oneWord
    let guard := max b.length near.length+1
    if atMost b near then (a,near.length+guard)
    else
      let m := half (plus a b)
      let q := test m
      let r := if q.1 then wordSearch test k a m else wordSearch test k m b
      (r.1,near.length+guard+m.length+2+q.2+r.2)

theorem wordSearch_result (P : ℕ → Bool) (test : Word → Bool × ℕ)
    (hs : ∀ v, (test v).1=P (value v)) (k : ℕ) (a b : Word) :
    value (wordSearch test k a b).1=(firstTrueSearch P k (value a) (value b)).1 := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    by_cases h : value b≤value a+1
    · have hn := (atMost_spec b (plus a oneWord)).mpr (by simpa using h)
      simp [wordSearch,firstTrueSearch,hn,h]
    · have hn : atMost b (plus a oneWord)=false := Bool.eq_false_iff.mpr (by simpa using h)
      simp only [wordSearch,hn,Bool.false_eq_true,if_false,firstTrueSearch,if_neg h]
      let mid := half (plus a b)
      have he : value mid=(value a+value b)/2 := by simp [mid]
      cases hp : P ((value a+value b)/2)
      · have hq : (test mid).1=false := by rw [hs,he,hp]
        simpa [mid,hq,he,hp] using ih mid b
      · have hq : (test mid).1=true := by rw [hs,he,hp]
        simpa [mid,hq,he,hp] using ih a mid

theorem wordSearch_visits (test : Word → Bool × ℕ) {W K : ℕ} (hW : 1≤W)
    (hk : ∀ v : Word, v.length≤W → (test v).2≤K)
    (k : ℕ) (a b : Word) (ha : a.length≤W) (hb : b.length≤W) :
    (wordSearch test k a b).2≤1+k*(K+3*W+6) := by
  induction k generalizing a b with
  | zero => simp [wordSearch]
  | succ k ih =>
    let mid := half (plus a b)
    have hm : mid.length≤W := by rw [mid,mid_width]; exact max_le ha hb
    have hne : (plus a oneWord).length≤W+1 := by
      rw [plus_width]; change max a.length 1+1≤W+1; omega
    have htest := hk mid hm
    have hleft := ih a mid ha hm
    have hright := ih mid b hm hb
    rw [wordSearch,Nat.succ_mul]
    change (if _ then (_,_) else ((if (test mid).1 then _ else _).1,_)).2≤_
    split
    · dsimp only; omega
    · cases h : (test mid).1 <;> simp only [h,Bool.false_eq_true,if_false,if_true] <;> omega

def collisionTestWithCost (m N t : ℕ) (u v h : Word) : Bool × ℕ :=
  let env := trialEnv m N t u v h
  (atMost (trialComparands.1.eval env) (trialComparands.2.eval env),
    compareVisits trialComparands.1 trialComparands.2 env)

/-- Encode the two sentinels without signed binary subtraction. Only an
ordinary interior midpoint reaches the collision arithmetic. -/
def rejectPosition (m N t : ℕ) (u v j : Word) : Bool × ℕ :=
  let limit := plus (powerOfTwo N) oneWord
  let guard := j.length+max j.length limit.length+limit.length+3
  if atMost j [] then (false,guard)
  else if atMost j limit then
    let h := minus j oneWord
    let r := collisionTestWithCost m N t u v h
    (!r.1,guard+max j.length 1+1+r.2)
  else (true,guard)

theorem rejectPosition_spec {m N t : ℕ} (hm : 0<m) (u v : Word) (hv : 0<value v) (j : Word) :
    (rejectPosition m N t u v j).1=cutoffReject (2^N)
      (familyTrial (2^m) (2^N) t ((value u:ℚ)/(value v:ℚ))) (value j) := by
  by_cases h₀ : value j=0
  · have hbit : atMost j []=true := (atMost_spec _ _).mpr (by simp [h₀,value])
    simp [rejectPosition,hbit,cutoffReject,h₀]
  · have hbit : atMost j []=false := Bool.eq_false_iff.mpr (by simp [atMost_spec,value,h₀])
    by_cases hi : value j≤2^N+1
    · have hc : atMost j (plus (powerOfTwo N) oneWord)=true := by simpa [atMost_spec] using hi
      have hh : value (minus j oneWord)≤2^N := by simp; omega
      have h := collisionTrial_spec (N := N) (t := t) hm u v (minus j oneWord) hv hh
      simp only [minus_value,oneWord_value] at h
      simp [rejectPosition,collisionTestWithCost,hbit,hc,cutoffReject,h₀,not_lt_of_ge hi,
        trialComparands_eval,h,minus_value]
    · have hc : atMost j (plus (powerOfTwo N) oneWord)=false := Bool.eq_false_iff.mpr (by
        simpa [atMost_spec] using hi)
      simp [rejectPosition,hbit,hc,cutoffReject,h₀,lt_of_not_ge hi]

def computePadding (m N t : ℕ) (u v : Word) : Word × ℕ :=
  wordSearch (rejectPosition m N t u v) (N+2) [] (plus (powerOfTwo N) (powerOfTwo 1))

theorem computePadding_spec {m N t : ℕ} (hm : 0<m) (u v : Word) (hv : 0<value v) :
    value (computePadding m N t u v).1 =
      cutoffPadding N (familyTrial (2^m) (2^N) t ((value u:ℚ)/(value v:ℚ))) := by
  unfold computePadding cutoffPadding
  rw [wordSearch_result _ _ (rejectPosition_spec hm u v hv)]
  simp [value]

theorem minus_width (u v : Word) : (minus u v).length≤max u.length v.length := by
  have h := (subWith_spec u v false).1
  unfold minus
  split <;> simp [h]

theorem computePadding_cubic :
    ∃ C : ℕ, ∀ (m N t : ℕ) (u v : Word),
      let L := m+N+t+u.length+v.length+5
      (computePadding m N t u v).2≤C*L^3 := by
  obtain ⟨K,hK⟩ := collision_trial_quadratic
  refine ⟨4*K+22,?_⟩
  intro m N t u v L
  let W := N+3
  have hW : 1≤W := by dsimp [W]; omega
  have hW' : W≤L := by dsimp [W,L]; omega
  have hL : 5≤L := by dsimp [L]; omega
  have hsteps : N+2≤L := by dsimp [L]; omega
  have guard (j : Word) (hj : j.length≤W) :
      (rejectPosition m N t u v j).2≤K*(2*L)^2+6*L := by
    have hl : (plus (powerOfTwo N) oneWord).length≤W := by
      simp [W,oneWord]; omega
    have hh := minus_width j oneWord
    change (minus j oneWord).length≤max j.length 1 at hh
    have he : m+N+t+u.length+v.length+(minus j oneWord).length+3≤2*L := by dsimp [L,W] at *; omega
    have hc := (hK m N t u v (minus j oneWord)).trans
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left he 2))
    unfold rejectPosition
    split
    · dsimp only; omega
    · split <;> dsimp only [collisionTestWithCost] <;> omega
  have htop : (plus (powerOfTwo N) (powerOfTwo 1)).length≤W := by simp [W]; omega
  have h := wordSearch_visits _ hW guard (N+2) [] _ (by simp) htop
  have h₁ := Nat.mul_le_mul hsteps
    (show K*(2*L)^2+6*L+3*W+6 ≤ K*(2*L)^2+10*L+1 by omega)
  have h₂ : L^2≤L^3 := by
    rw [pow_succ L 2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : L≤L^2 := by nlinarith [Nat.mul_le_mul_left L (by omega : 1≤L)]
  change (wordSearch _ _ _ _).2 ≤ _
  nlinarith only [h,h₁,h₂,h₃,hL]

end SmoothEntropyRelease.BinaryArithmetic
