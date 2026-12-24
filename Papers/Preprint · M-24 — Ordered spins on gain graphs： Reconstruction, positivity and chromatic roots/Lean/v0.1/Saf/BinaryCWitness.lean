import Saf.BinaryWitnessEvaluation

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

variable {G Q : Type*} [Group G] [Fintype Q] [PartialOrder Q] [Nonempty Q] [DecidableLE Q]

theorem binaryCSign_sum (h : ℕ) (z : ℝ) :
    binaryCSign (Q := Q) h z=
      ∑ x : Q, ∑ y : Q, binaryKernel z x y*signedBinaryProfile z h x*signedBinaryOut z h y := by
  classical
  let f := signedBinaryProfile (Q := Q) z h
  let g := signedBinaryOut (Q := Q) z h
  let k : ℝ := z/(Fintype.card Q:ℝ)
  have h (x y : Q) : binaryKernel z x y*f x*g y =
      (if x≤y then f x*g y else 0)-k*f x*g y := by
    unfold binaryKernel fSpinComparison k
    by_cases he : x≤y <;> simp [he] <;> ring
  change (∑ x : Q, ∑ y∈above x,f x*g y)-k*(∑ x : Q, f x)*(∑ y : Q, g y)=_
  simp_rw [h,Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.mul_sum]
  rfl

theorem joinedBinary_C_negative (A : RightAction G Q) (h : ℕ) (z : ℝ)
    [LinearOrder (JoinedBinaryEdge h)] (hz : 0≤z) (hz' : z≤1/2) (hNeg : binaryCSign (Q := Q) h z<0) :
    oneLevelReal A (joinedBinary G h) z<0 := by
  obtain ⟨a,ha,hA⟩ := binaryConditional_pos_scale (Q := Q) z hz hz' h true
  obtain ⟨b,hb,hB⟩ := binaryConditional_pos_scale (Q := Q) z hz hz' h false
  have hEval := joinedBinary_C_evaluation A h z
  simp only [hA,hB,if_true,if_false,Bool.false_eq_true] at hEval
  have hEq (x y : Q) : binaryKernel z x y*(a*signedBinaryProfile z h x)*(b*signedBinaryOut z h y)=
      (a*b)*(binaryKernel z x y*signedBinaryProfile z h x*signedBinaryOut z h y) := by ring
  simp_rw [hEq] at hEval
  rw [← Finset.mul_sum,← Finset.mul_sum,← binaryCSign_sum] at hEval
  have hn : (Fintype.card Q:ℝ)*oneLevelReal A (joinedBinary G h) z<0 :=
    hEval ▸ mul_neg_of_pos_of_neg (mul_pos ha hb) hNeg
  exact neg_of_mul_neg_right hn (by positivity)

theorem joinedBinary_C_at_zero (A : RightAction G Q) (h : ℕ)
    [LinearOrder (JoinedBinaryEdge h)] :
    0<oneLevelReal A (joinedBinary G h) 0 := by
  classical
  let D := joinedBinary G h
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  rw [oneLevel_tree_product A _ (joinedBinary_forest G h _) (joinedBinary_order h).2]
  apply div_pos _ (pow_pos hs _)
  let x : Q := Classical.choice inferInstance
  let f : JoinedBinaryVertex h → Q := fun _ => x
  let weight (a : JoinedBinaryVertex h → Q) :=
    ∏ e : JoinedBinaryEdge h, edgeFactor 0 (A.act (a (D.tail e)) (D.gain e)) (a (D.head e))
  have hNon (a : JoinedBinaryVertex h → Q) : 0≤weight a := by
    apply Finset.prod_nonneg
    intro e _
    unfold edgeFactor
    split <;> simp [hs.le]
  have hPos : 0<weight f := by
    unfold weight
    apply Finset.prod_pos
    intro e _
    simpa [D,joinedBinary,edgeFactor,A.act_one,f] using hs
  exact hPos.trans_le (Finset.single_le_sum (fun a _ => hNon a) (Finset.mem_univ f))

/-- A single choice of constants gives positive roots on all
sufficiently tall joined binary trees. Each witness is a
reduced bipartite tree of maximum degree three. -/
theorem joinedBinary_C_roots (A : RightAction G Q) (hStrict : ∃ x y : Q, x<y)
    (ord : ∀ h, LinearOrder (JoinedBinaryEdge h)) :
    ∃ c>0, ∃ H : ℕ, ∀ h≥H,
      letI := ord h
      ∃ z∈Set.Ioo (0:ℝ) (Real.exp (-c*2^h/3)), oneLevelReal A (joinedBinary G h) z=0 := by
  obtain ⟨c,hc,H,hSamples⟩ := binaryC_negative_sample hStrict
  obtain ⟨H',hH⟩ := eventually_power_comparison 1 (c/3) 2 le_rfl (by positivity) (by norm_num)
  refine ⟨c,hc,max H H',fun h hh => ?_⟩
  letI := ord h
  let D := joinedBinary G h
  let f := oneLevelReal A D
  let a := Real.exp (-c*2^h/3)
  have ha : 0<a := Real.exp_pos _
  have hHalf : a≤1/2 := by
    have hTwo := (hH h ((le_max_right _ _).trans hh)).2
    have he : a=(Real.exp (c/3*2^h))⁻¹ := by dsimp [a]; rw [← Real.exp_neg]; congr 1; ring
    rw [he]
    apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    linarith
  have h₀ : 0<f 0 := joinedBinary_C_at_zero A h
  have h₁ : f a<0 := joinedBinary_C_negative A h a ha.le hHalf (hSamples h ((le_max_left _ _).trans hh))
  have hc' : Continuous (fun z => -f z) := by
    change Continuous (fun z : ℝ => -eval₂ (Rat.castHom ℝ) (-z) (negativeC A D))
    rw [← show (fun z : ℝ => ((negativeC A D).map (Rat.castHom ℝ)).eval (-z)) =
      (fun z : ℝ => eval₂ (Rat.castHom ℝ) (-z) (negativeC A D)) by
        funext z
        rw [Polynomial.eval_map]]
    exact (((negativeC A D).map (Rat.castHom ℝ)).continuous.comp continuous_neg).neg
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ha.le hc'.continuousOn
    (show (0:ℝ)∈Set.Icc (-f 0) (-f a) from ⟨by linarith,by linarith⟩)
  have hRoot : f z=0 := by linarith
  exact ⟨z,⟨lt_of_le_of_ne hz.1 (fun h => h₀.ne' (h.symm ▸ hRoot)),
    lt_of_le_of_ne hz.2 (fun h => h₁.ne (h ▸ hRoot))⟩,hRoot⟩

theorem joinedBinary_C_rate (A : RightAction G Q) (hStrict : ∃ x y : Q, x<y)
    (ord : ∀ h, LinearOrder (JoinedBinaryEdge h)) :
    ∃ c>0, ∃ N₀ : ℕ, ∀ N≥N₀, ∃ h : ℕ,
      Fintype.card (JoinedBinaryVertex h)≤N ∧
      letI := ord h
      ∃ z∈Set.Ioo (0:ℝ) (Real.exp (-c*N)), oneLevelReal A (joinedBinary G h) z=0 := by
  obtain ⟨c,hc,H,hRoots⟩ := joinedBinary_C_roots A hStrict ord
  let size (h : ℕ) := Fintype.card (JoinedBinaryVertex h)
  have hSize (h : ℕ) : size h+2=2^(h+2) := by
    have hn := (joinedBinary_order h).1
    have hp : 0<2^(h+1) := by positivity
    rw [pow_succ]
    change size h=2*(2^(h+1)-1) at hn
    omega
  have size_mono : Monotone size := by
    intro x y h
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right h 2)
    rw [← hSize x,← hSize y] at hp
    omega
  refine ⟨c/24,by positivity,size H,fun N hN => ?_⟩
  have hAny : ∃ h, N<size h := by
    refine ⟨N+1,?_⟩
    have h := Nat.lt_two_pow_self (N+3)
    rw [show N+3=N+1+2 by omega,← hSize] at h
    omega
  let k := Nat.find hAny
  have hk : N<size k := Nat.find_spec hAny
  have hpos : 0<k := by
    by_contra h
    have he := Nat.eq_zero_of_not_pos h
    have hne := size_mono (Nat.zero_le H)
    rw [he] at hk
    omega
  let h := k-1
  have hk' : h+1=k := by dsimp [h]; omega
  have hh : size h≤N := le_of_not_gt (Nat.find_min hAny (by dsimp [h]; omega))
  have hH : H≤h := by
    by_contra hn
    have hm := size_mono (show k≤H by omega)
    omega
  obtain ⟨z,hz,hz'⟩ := hRoots h hH
  have hN' : (N:ℝ)<8*(2:ℝ)^h := by
    have hs := hSize (h+1)
    have ht : N<2^(h+1+2) := by rw [← hs,hk']; omega
    have ht' : (N:ℝ)<(2:ℝ)^(h+1+2) := by exact_mod_cast ht
    simpa [pow_add,mul_comm,mul_left_comm,mul_assoc] using ht'
  have he : Real.exp (-c*2^h/3)≤Real.exp (-(c/24)*N) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN'.le hc.le])
  exact ⟨h,hh,z,⟨hz.1,hz.2.trans_le he⟩,hz'⟩

end Saf.OrderedWitness
