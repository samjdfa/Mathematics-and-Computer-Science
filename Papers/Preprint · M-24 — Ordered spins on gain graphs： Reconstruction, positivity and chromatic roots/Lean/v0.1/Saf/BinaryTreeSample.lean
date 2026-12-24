import Saf.BinaryTreeStability
import Saf.OrderedFRoot

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

private theorem supAbs_div_positive (f : Q → ℝ) {c : ℝ} (hc : 0<c) :
    supAbs (fun x => f x/c)=supAbs f/c := by
  obtain ⟨a,ha⟩ := maxValue_attained (fun x => |f x|)
  obtain ⟨b,hb⟩ := maxValue_attained (fun x => |f x/c|)
  change |f a|=supAbs f at ha
  change |f b/c|=supAbs (fun x => f x/c) at hb
  apply le_antisymm
  · rw [← hb,abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (value_le_max (fun x => |f x|) b) hc.le
  · rw [← ha,← abs_of_pos hc,← abs_div]
    exact value_le_max (fun x => |f x/c|) a

theorem maxValue_square_nonneg (f : Q → ℝ) (hf : ∀ x, 0≤f x) :
    maxValue (fun x => f x^2)=(supAbs f)^2 := by
  obtain ⟨a,ha⟩ := maxValue_attained (fun x => |f x|)
  obtain ⟨b,hb⟩ := maxValue_attained (fun x => f x^2)
  rw [abs_of_nonneg (hf a)] at ha
  change f a=supAbs f at ha
  apply le_antisymm
  · rw [← hb]
    exact pow_le_pow_left₀ (hf b) (by simpa [abs_of_nonneg (hf b),supAbs] using value_le_max (fun x => |f x|) b) 2
  · rw [← ha]
    exact value_le_max (fun x => f x^2) a

theorem signedBinaryProfile_zero (h : ℕ) (x : Q) :
    signedBinaryProfile 0 h x=normalizedBinaryIn h x := by
  induction h generalizing x with
  | zero =>
    obtain ⟨a,ha⟩ := maxValue_attained (fun _ : Q => (1:ℝ))
    have he : maxValue (fun _ : Q => (1:ℝ))=1 := ha.symm
    simp [signedBinaryProfile,normalizedBinaryIn,binaryIn,he]
  | succ h ih =>
    classical
    let M := maxValue (binaryIn Q h)
    have hM : 0<M := (binaryIn_pos h x).trans_le (value_le_max _ x)
    let F (x : Q) := ∑ y∈below x,binaryIn Q h y
    have hF (x : Q) : 0<F x := (binaryIn_pos h x).trans_le
      (Finset.single_le_sum (fun y _ => (binaryIn_pos h y).le) (by simp [below]))
    have hs : signedChildSum 0 (signedBinaryProfile 0 h)=(fun x => F x/M) := by
      funext x
      unfold signedChildSum
      simp only [ih,normalizedBinaryIn,zero_div,zero_mul,sub_zero]
      exact Finset.sum_div _ _ _
    have hNorm : maxValue (binaryIn Q (h+1))=(supAbs F)^2 := maxValue_square_nonneg F (fun x => (hF x).le)
    rw [signedBinaryProfile,childProfile,hs,supAbs_div_positive F hM,abs_of_nonneg (div_nonneg (hF x).le hM.le),
      normalizedBinaryIn,hNorm]
    change (F x/M/(supAbs F/M))^2=(F x)^2/(supAbs F)^2
    have hB : 0<supAbs F := (hF x).trans_le ((le_abs_self _).trans (value_le_max _ x))
    field_simp

noncomputable def signedBinaryOut (z : ℝ) (h : ℕ) (x : Q) : ℝ :=
  signedBinaryProfile (Q := Qᵒᵈ) z h x

noncomputable def binaryCSign (h : ℕ) (z : ℝ) : ℝ :=
  (∑ x : Q, ∑ y∈above x, signedBinaryProfile z h x*signedBinaryOut z h y)-
    z/(Fintype.card Q:ℝ)*(∑ x : Q, signedBinaryProfile z h x)*(∑ y : Q, signedBinaryOut z h y)

private theorem quadratic_le_two_pow (h : ℕ) : (1:ℝ)+(h:ℝ)*((h:ℝ)+1)/2≤2^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [pow_succ,Nat.cast_succ]
    by_cases hz : h=0
    · subst h
      norm_num
    · have hh : (1:ℝ)≤h := by exact_mod_cast Nat.pos_of_ne_zero hz
      nlinarith [mul_nonneg (show 0≤(h:ℝ)-1 by linarith) (show 0≤(h:ℝ) by positivity)]

theorem eventually_power_comparison (K a b : ℝ) (hK : 1≤K) (ha : 0<a) (hb : 0<b) :
    ∃ H : ℕ, ∀ h≥H, K^h≤Real.exp (a*2^h) ∧ b<Real.exp (a*2^h) := by
  have hKp : 0<K := by linarith
  obtain ⟨H,hH⟩ := exists_nat_gt (max (2*Real.log K/a) (max (Real.log b/a) 1))
  refine ⟨H,fun h hh => ?_⟩
  have hLarge : max (2*Real.log K/a) (max (Real.log b/a) 1)<(h:ℝ) :=
    hH.trans_le (by exact_mod_cast hh)
  have h₁ : 2*Real.log K/a<(h:ℝ) := (le_max_left _ _).trans_lt hLarge
  have h₂ : Real.log b/a<(h:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hLarge
  have hN : (h:ℝ)≤2^h := by exact_mod_cast (Nat.lt_two_pow_self h).le
  have hMultip := (div_lt_iff₀ ha).mp h₁
  have hQ := quadratic_le_two_pow h
  constructor
  · rw [← Real.exp_nat_mul,Real.exp_log hKp]
    apply Real.exp_le_exp.mpr
    have hk := mul_le_mul_of_nonneg_left hMultip.le (show 0≤(h:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hQ ha.le]
  · rw [← Real.exp_log hb]
    apply Real.exp_lt_exp.mpr
    exact ((div_lt_iff₀ ha).mp h₂).trans_le (by nlinarith [mul_le_mul_of_nonneg_left hN ha.le])

/-- The manuscript's exact exponential sample for the signed
binary-tree root sum yields a negative value eventually. -/
theorem binaryC_negative_sample (hStrict : ∃ x y : Q, x<y) :
    ∃ c>0, ∃ H : ℕ, ∀ h≥H, binaryCSign (Q := Q) h (Real.exp (-c*2^h/3))<0 := by
  classical
  obtain ⟨H₀,c,hc,hCon⟩ := binary_root_concentration hStrict
  let s : ℝ := Fintype.card Q
  let K : ℝ := 16*(s+1)
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  obtain ⟨H₁,hH⟩ := eventually_power_comparison K (c/12) (max 2 (4*s^3))
    (by dsimp [K]; linarith) (by positivity) (by positivity)
  refine ⟨c,hc,max H₀ H₁,fun h hh => ?_⟩
  let z := Real.exp (-c*2^h/3)
  let e := Real.exp (-c*2^h/4)
  have hZ : 0<z := Real.exp_pos _
  obtain ⟨hK,hBig⟩ := hH h ((le_max_right _ _).trans hh)
  have hHalf : z≤1/2 := by
    have hTwo := (le_max_left (2:ℝ) (4*s^3)).trans_lt hBig
    have hMono : Real.exp (c/12*2^h)≤Real.exp (c*2^h/3) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0≤(2:ℝ)^h by positivity])
    have hInv : z=(Real.exp (c*2^h/3))⁻¹ := by
      dsimp [z]
      rw [show -c*2^h/3=-(c*2^h/3) by ring,Real.exp_neg]
    rw [hInv]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hDelta : K^h*z≤e := by
    apply (mul_le_mul_of_nonneg_right hK hZ.le).trans_eq
    dsimp [z,e]
    rw [← Real.exp_add]
    congr 1
    ring
  have hSqrt : Real.sqrt (Real.exp (-c*2^h))≤e := by
    rw [← Real.exp_half]
    exact Real.exp_le_exp.mpr (by dsimp [e]; nlinarith [show 0≤(2:ℝ)^h by positivity])
  have hIn := signedBinaryProfile_stability (Q := Q) z hZ.le hHalf h
  have hOut := signedBinaryProfile_stability (Q := Qᵒᵈ) z hZ.le hHalf h
  have hFin (x y : Q) (hxy : x≤y) :
      signedBinaryProfile z h x*signedBinaryOut z h y≤4*e^2 := by
    have hmin := hCon h ((le_max_left _ _).trans hh) x y hxy
    have hx := (signedBinaryProfile_unit z hZ.le hHalf h).1 x
    have hy := (signedBinaryProfile_unit (Q := Qᵒᵈ) z hZ.le hHalf h).1 y
    rw [min_le_iff] at hmin
    rcases hmin with h₁|h₂
    · have hS := hIn.2 x
      rw [signedBinaryProfile_zero] at hS
      have hRoot : Real.sqrt (signedBinaryProfile z h x)≤2*e := by
        have hA := (Real.sqrt_le_sqrt h₁).trans hSqrt
        have hB := (le_abs_self _).trans hS
        change _≤K^h*z at hB
        linarith
      have hBound := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot 2
      rw [Real.sq_sqrt hx.1] at hBound
      exact (mul_le_of_le_one_right hx.1 hy.2).trans (by convert hBound using 1 <;> ring)
    · have hS := hOut.2 y
      rw [signedBinaryProfile_zero] at hS
      have hRoot : Real.sqrt (signedBinaryOut z h y)≤2*e := by
        have hA := (Real.sqrt_le_sqrt h₂).trans hSqrt
        have hB := (le_abs_self _).trans hS
        change Real.sqrt (signedBinaryOut z h y)-Real.sqrt (normalizedBinaryOut h y)≤K^h*z at hB
        linarith
      have hBound := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot 2
      rw [Real.sq_sqrt hy.1] at hBound
      exact (mul_le_of_le_one_left hy.1 hx.2).trans (by convert hBound using 1 <;> ring)
  have hSum : (∑ x : Q, ∑ y∈above x,signedBinaryProfile z h x*signedBinaryOut z h y)≤4*s^2*e^2 := by
    calc
      _ ≤ ∑ x : Q, ∑ _y∈above x, 4*e^2 :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y hy => hFin x y (Finset.mem_filter.mp hy).2))
      _ ≤ ∑ _x : Q, ∑ _y : Q, 4*e^2 := Finset.sum_le_sum (fun x _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
      _ = _ := by simp [s,nsmul_eq_mul]; ring
  have hAll (f : Q → ℝ) (hf : UnitProfile f) : 1≤∑ x : Q, f x := by
    obtain ⟨x,hx⟩ := hf.2
    rw [← hx]
    exact Finset.single_le_sum (fun y _ => (hf.1 y).1) (Finset.mem_univ x)
  have hf := hAll _ (signedBinaryProfile_unit z hZ.le hHalf h)
  have hg := hAll (signedBinaryOut z h) (signedBinaryProfile_unit (Q := Qᵒᵈ) z hZ.le hHalf h)
  have hNeg : 4*s^2*e^2<z/s := by
    apply (lt_div_iff₀ hs).mpr
    have hRatio : z/e^2=Real.exp (c*2^h/6) := by
      dsimp [z,e]
      rw [← Real.exp_nat_mul,← Real.exp_sub]
      congr 1
      ring
    have hBig' : 4*s^3<Real.exp (c*2^h/6) :=
      ((le_max_right _ _).trans_lt hBig).trans_le (Real.exp_le_exp.mpr (by
        nlinarith [show 0≤(2:ℝ)^h by positivity]))
    rw [← hRatio] at hBig'
    have h := (lt_div_iff₀ (by positivity : 0<e^2)).mp hBig'
    nlinarith
  have hProd : (1:ℝ)≤(∑ x : Q, signedBinaryProfile z h x)*(∑ y : Q, signedBinaryOut z h y) := by
    simpa only [one_mul] using mul_le_mul hf hg zero_le_one (by linarith)
  have hLower := mul_le_mul_of_nonneg_left hProd (div_nonneg hZ.le hs.le)
  unfold binaryCSign
  change _ - z/s*(∑ x : Q, signedBinaryProfile z h x)*(∑ y : Q, signedBinaryOut z h y)<0
  nlinarith

end Saf.OrderedWitness
