import Saf.OrderedWitnessWeights

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

/-- Signed weight sum of the central edge after integrating out
the 2r independent incoming and outgoing paths. -/
noncomputable def decoratedTreeWeight (r : ℕ) (z : ℝ) : ℝ :=
  ∑ x : Q, ∑ y : Q,
    edgeFactor z x y*(incomingShift z x)^(2*r)*(outgoingShift z y)^(2*r)

theorem decoratedTree_at_zero_positive (r : ℕ) : 0<decoratedTreeWeight (Q := Q) r 0 := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  let x : Q := Classical.choice inferInstance
  let W (a b : Q) := edgeFactor 0 a b*(incomingShift 0 a)^(2*r)*(outgoingShift 0 b)^(2*r)
  have hNon (a b : Q) : 0≤W a b := by
    have hA := (lowerSize_pos a).le.trans (incoming_ge_size a)
    have hB := (upperSize_pos b).le.trans (outgoing_ge_size b)
    unfold W edgeFactor incomingShift outgoingShift
    by_cases h : a≤b <;> simp [h] <;> positivity
  have hPos : 0<W x x := by
    have hA := (lowerSize_pos x).trans_le (incoming_ge_size x)
    have hB := (upperSize_pos x).trans_le (outgoing_ge_size x)
    simp [W,edgeFactor,incomingShift,outgoingShift,hs,hA,hB,pow_pos]
  exact hPos.trans_le ((Finset.single_le_sum (fun y _ => hNon x y) (Finset.mem_univ x)).trans
    (Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun z _ => hNon y z)) (Finset.mem_univ x)))

theorem decoratedTree_at_epsilon_negative (r : ℕ) (hr : 1≤r) (z : ℝ)
    (hZ : z≤1/16) (hStrict : ∃ x y : Q, x<y)
    (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<z) :
    decoratedTreeWeight (Q := Q) r z<0 := by
  classical
  let s : ℝ := Fintype.card Q
  let F := incomingMax (Q := Q)
  let G := outgoingMax (Q := Q)
  let f := incomingShift (Q := Q) z
  let g := outgoingShift (Q := Q) z
  let p := 2*r
  let K := (4/9:ℝ)*F*G
  let J := ((1-2*z)*F)*((1-2*z)*G)
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hz : 0<z := (by positivity : 0≤8*s^3*(2/3:ℝ)^r).trans_lt hSmall
  have hF (a : Q) : incoming a≤F := value_le_max incoming a
  have hG (a : Q) : outgoing a≤G := value_le_max outgoing a
  obtain ⟨a,ha⟩ := maxValue_attained (incoming (Q := Q))
  obtain ⟨b,hb⟩ := maxValue_attained (outgoing (Q := Q))
  have hFa : 0<F := (lowerSize_pos a).trans_le (incoming_ge_size a) |>.trans_eq ha
  have hGb : 0<G := (upperSize_pos b).trans_le (outgoing_ge_size b) |>.trans_eq hb
  have hPos : 0<1-2*z := by linarith
  have hJ : 0<J := by dsimp [J]; positivity
  have hFa' : (1-2*z)*F≤f a := by
    have h := (incomingShift_bounds z hz.le (by linarith) F hF a).1
    change incoming a=F at ha
    dsimp [f]
    rw [ha] at h
    linarith
  have hGb' : (1-2*z)*G≤g b := by
    have h := (outgoingShift_bounds z hz.le (by linarith) G hG b).1
    change outgoing b=G at hb
    dsimp [g]
    rw [hb] at h
    linarith
  have hEven (a b : Q) : 0≤f a^p*g b^p := by
    dsimp [p]
    rw [pow_mul,pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
  have hComparable (a b : Q) (h : a≤b) : f a^p*g b^p≤K^p := by
    rw [← mul_pow]
    have hG' := shifted_comparable_gap z hz.le hZ hStrict F G hF hG le_rfl le_rfl a b h
    exact (pow_le_pow_left₀ (abs_nonneg _) hG' p).trans_eq'
      (by dsimp [p]; rw [pow_mul,pow_mul,sq_abs])
  have hSumBound :
      (∑ x : Q, ∑ y : Q, if x≤y then s*(f x^p*g y^p) else 0)≤s^3*K^p := by
    calc
      _ ≤ ∑ _x : Q, ∑ _y : Q, s*K^p := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        by_cases h : x≤y
        · exact if_pos h ▸ mul_le_mul_of_nonneg_left (hComparable x y h) hs.le
        · rw [if_neg h]; dsimp [K]; positivity
      _ = _ := by simp [s,nsmul_eq_mul]; ring
  have hSumLower : J^p≤∑ x : Q, ∑ y : Q, f x^p*g y^p := by
    have hExp : J^p≤f a^p*g b^p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hJ.le
        (mul_le_mul hFa' hGb' (by positivity) ((mul_pos hPos hFa).le.trans hFa')) p
    exact hExp.trans ((Finset.single_le_sum (fun y _ => hEven a y) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => hEven x y)) (Finset.mem_univ a)))
  have hRatio : K≤(2/3:ℝ)*J := by
    have hBase : (4/9:ℝ)≤(2/3:ℝ)*(1-2*z)^2 := by
      have h₀ : (7/8:ℝ)≤1-2*z := by linarith
      nlinarith [mul_nonneg (show 0≤1-2*z-7/8 by linarith) (show 0≤1-2*z+7/8 by linarith)]
    have hMult := mul_le_mul_of_nonneg_right hBase (mul_pos hFa hGb).le
    dsimp [K,J]
    nlinarith only [hMult]
  have hGap : s^3*K^p<z*J^p := by
    have hPow : K^p≤((2/3:ℝ)*J)^p := pow_le_pow_left₀ (by dsimp [K]; positivity) hRatio p
    have hR : (2/3:ℝ)^p≤(2/3:ℝ)^r := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [p]; omega)
    have hSmall' : s^3*(2/3:ℝ)^r<z := by
      have hq : 0≤s^3*(2/3:ℝ)^r := by positivity
      change 8*s^3*(2/3:ℝ)^r<z at hSmall
      nlinarith
    calc
      _ ≤ s^3*((2/3:ℝ)*J)^p := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = s^3*(2/3:ℝ)^p*J^p := by rw [mul_pow,mul_assoc]
      _ ≤ s^3*(2/3:ℝ)^r*J^p := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
      _ < _ := mul_lt_mul_of_pos_right hSmall' (by positivity)
  have hDecompose : decoratedTreeWeight (Q := Q) r z =
      (∑ x : Q, ∑ y : Q, if x≤y then s*(f x^p*g y^p) else 0)-
        z*(∑ x : Q, ∑ y : Q, f x^p*g y^p) := by
    unfold decoratedTreeWeight
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    unfold edgeFactor
    by_cases h : x≤y <;> simp [h,s,f,g,p] <;> ring
  rw [hDecompose]
  have hLeft := mul_le_mul_of_nonneg_left hSumLower hz.le
  linarith

theorem decoratedTree_continuous (r : ℕ) :
    Continuous (decoratedTreeWeight (Q := Q) r) := by
  classical
  let e (x y : Q) := if x≤y then (1:ℝ) else 0
  have hEdge (x y : Q) : Continuous (fun z => edgeFactor z x y) :=
    continuous_const.sub continuous_id
  have hIn (x : Q) : Continuous (fun z => incomingShift z x) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).add (continuous_id.pow 2)
  have hOut (x : Q) : Continuous (fun z => outgoingShift z x) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).add (continuous_id.pow 2)
  unfold decoratedTreeWeight
  exact continuous_finset_sum _ (fun x _ =>
    continuous_finset_sum _ (fun y _ => (hEdge x y).mul ((hIn x).pow _).mul ((hOut y).pow _)))

theorem decoratedTree_positive_root (r : ℕ) (hr : 1≤r) (ε : ℝ)
    (hε : ε≤1/16) (hStrict : ∃ x y : Q, x<y)
    (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    ∃ z∈Set.Ioo 0 ε, decoratedTreeWeight (Q := Q) r z=0 := by
  let f := decoratedTreeWeight (Q := Q) r
  have h₀ : 0<f 0 := decoratedTree_at_zero_positive r
  have h₁ : f ε<0 := decoratedTree_at_epsilon_negative r hr ε hε hStrict hSmall
  have hε₀ : 0<ε := (by positivity : 0≤8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r).trans_lt hSmall
  have hC : ContinuousOn (fun z => -f z) (Set.Icc 0 ε) :=
    (decoratedTree_continuous (Q := Q) r).neg.continuousOn
  have hMid : (0:ℝ)∈Set.Icc (-f 0) (-f ε) := ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,hEq⟩ := intermediate_value_Icc hε₀.le hC hMid
  have hZero : f z=0 := by linarith
  refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,hZero⟩
  · intro h
    rw [← h] at hZero
    linarith
  · intro h
    rw [h] at hZero
    linarith

end Saf.OrderedWitness
