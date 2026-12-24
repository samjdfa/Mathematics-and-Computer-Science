import Saf.BinaryTreeConcentration

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

noncomputable def supAbs (f : Q → ℝ) : ℝ := maxValue (fun x => |f x|)

noncomputable def signedChildSum (z : ℝ) (f : Q → ℝ) (x : Q) : ℝ :=
  (∑ y∈below x, f y)-z/(Fintype.card Q:ℝ)*(∑ y : Q, f y)

noncomputable def childProfile (z : ℝ) (f : Q → ℝ) (x : Q) : ℝ :=
  |signedChildSum z f x|/supAbs (signedChildSum z f)

def UnitProfile (f : Q → ℝ) : Prop :=
  (∀ x, f x∈Set.Icc 0 1) ∧ ∃ x, f x=1

theorem supAbs_nonneg (f : Q → ℝ) : 0≤supAbs f := by
  let x : Q := Classical.choice inferInstance
  exact (abs_nonneg (f x)).trans (value_le_max (fun x => |f x|) x)

theorem supAbs_difference (f g : Q → ℝ) (e : ℝ) (h : ∀ x, |f x-g x|≤e) :
    |supAbs f-supAbs g|≤e := by
  obtain ⟨a,ha⟩ := maxValue_attained (fun x => |f x|)
  obtain ⟨b,hb⟩ := maxValue_attained (fun x => |g x|)
  have hA := (abs_abs_sub_abs_le_abs_sub (f a) (g a)).trans (h a)
  have hB := (abs_abs_sub_abs_le_abs_sub (f b) (g b)).trans (h b)
  have ha' : |f a|=supAbs f := ha
  have hb' : |g b|=supAbs g := hb
  have hGa : |g a|≤supAbs g := value_le_max _ a
  have hFb : |f b|≤supAbs f := value_le_max _ b
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hB).1],by linarith [(abs_le.mp hA).2]⟩

theorem signedChildSum_max_lower (z : ℝ) (hz : 0≤z) (f : Q → ℝ) (hf : UnitProfile f) :
    1-z≤supAbs (signedChildSum z f) := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  obtain ⟨a,ha⟩ := hf.2
  have hOne : 1≤∑ y∈below a,f y := by
    rw [← ha]
    exact Finset.single_le_sum (fun y _ => (hf.1 y).1) (by simp [below])
  have hAll : (∑ y : Q, f y)≤s := by
    calc
      _ ≤ ∑ _y : Q, (1:ℝ) := Finset.sum_le_sum (fun y _ => (hf.1 y).2)
      _ = _ := by simp [s]
  have hSub : z/s*(∑ y : Q, f y)≤z := by
    have h := mul_le_mul_of_nonneg_left hAll (div_nonneg hz hs.le)
    rwa [div_mul_cancel₀ _ hs.ne'] at h
  have hA : 1-z≤signedChildSum z f a := by
    unfold signedChildSum
    change 1-z≤(∑ y∈below a,f y)-z/s*(∑ y : Q, f y)
    linarith
  exact hA.trans ((le_abs_self _).trans (value_le_max (fun x => |signedChildSum z f x|) a))

theorem childProfile_unit (z : ℝ) (hz : 0≤z) (hz' : z≤1/2)
    (f : Q → ℝ) (hf : UnitProfile f) : UnitProfile (childProfile z f) := by
  have hM : 0<supAbs (signedChildSum z f) :=
    (by linarith : 0<1-z).trans_le (signedChildSum_max_lower z hz f hf)
  refine ⟨fun x => ⟨div_nonneg (abs_nonneg _) hM.le,
    (div_le_one hM).mpr (value_le_max _ x)⟩,?_⟩
  obtain ⟨x,hx⟩ := maxValue_attained (fun x => |signedChildSum z f x|)
  exact ⟨x,by unfold childProfile; change _=supAbs (signedChildSum z f) at hx; rw [hx,div_self hM.ne']⟩

theorem signedChildSum_difference (z : ℝ) (hz : 0≤z) (f g : Q → ℝ) (hf : UnitProfile f)
    (e : ℝ) (he : 0≤e) (h : ∀ x, |f x-g x|≤e) (x : Q) :
    |signedChildSum z f x-signedChildSum 0 g x|≤(Fintype.card Q:ℝ)*e+z := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hSum : |∑ y∈below x,f y-g y|≤s*e := calc
    _ ≤ ∑ y∈below x, |f y-g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y∈below x, e := Finset.sum_le_sum (fun y _ => h y)
    _ ≤ s*e := by
      have hC : ((below x).card:ℝ)≤s := by exact_mod_cast Finset.card_le_univ (below x)
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hC he
  have hZ : |z/s*(∑ y : Q, f y)|≤z := by
    have hPos : 0≤z/s*(∑ y : Q, f y) := mul_nonneg (div_nonneg hz hs.le)
      (Finset.sum_nonneg (fun y _ => (hf.1 y).1))
    rw [abs_of_nonneg hPos]
    have hAll : (∑ y : Q, f y)≤s := by
      simpa [s] using Finset.sum_le_sum (fun y (_ : y∈Finset.univ) => (hf.1 y).2)
    simpa [div_mul_cancel₀ _ hs.ne'] using mul_le_mul_of_nonneg_left hAll (div_nonneg hz hs.le)
  have hEq : signedChildSum z f x-signedChildSum 0 g x =
      (∑ y∈below x,f y-g y)-z/s*(∑ y : Q, f y) := by
    rw [signedChildSum,signedChildSum,Finset.sum_sub_distrib]
    simp [s]
    ring
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add hSum hZ)

/-- The two normalized child factors differ by at most four
times the raw error, with the denominator of the signed
factor bounded below by one half. -/
theorem childProfile_difference (z : ℝ) (hz : 0≤z) (hz' : z≤1/2)
    (f g : Q → ℝ) (hf : UnitProfile f) (hg : UnitProfile g)
    (e : ℝ) (he : 0≤e) (h : ∀ x, |f x-g x|≤e) (x : Q) :
    |childProfile z f x-childProfile 0 g x|≤4*((Fintype.card Q:ℝ)*e+z) := by
  let U := signedChildSum z f
  let V := signedChildSum 0 g
  let A := supAbs U
  let B := supAbs V
  let err : ℝ := (Fintype.card Q:ℝ)*e+z
  have hRaw := signedChildSum_difference z hz f g hf e he h
  have hN := supAbs_difference U V err hRaw
  have hA' : 1-z≤A := signedChildSum_max_lower z hz f hf
  have hB' : 1≤B := by simpa using signedChildSum_max_lower 0 le_rfl g hg
  have hA : 0<A := by linarith
  have hB : 0<B := by linarith
  have hAbs := (abs_abs_sub_abs_le_abs_sub (U x) (V x)).trans (hRaw x)
  have hFrac : |V x|/B≤1 := (div_le_one hB).mpr (value_le_max _ x)
  have hFrag : 0≤|V x|/B := div_nonneg (abs_nonneg _) hB.le
  have he' : |U x|/A-|V x|/B = (|U x|-|V x|)/A+(|V x|/B)*((B-A)/A) := by
    field_simp
    ring
  have hTerm : |(|V x|/B)*((B-A)/A)|≤err/A := by
    rw [abs_mul,abs_of_nonneg hFrag,abs_div,abs_of_pos hA,abs_sub_comm B A]
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hA.le) hFrac).trans
      (div_le_div_of_nonneg_right hN hA.le)
  change |(|U x|/A-|V x|/B)|≤4*err
  rw [he']
  calc
    _ ≤ |(|U x|-|V x|)/A|+|(|V x|/B)*((B-A)/A)| := abs_add_le _ _
    _ ≤ err/A+err/A := by rw [abs_div,abs_of_pos hA]; exact add_le_add
      (div_le_div_of_nonneg_right hAbs hA.le) hTerm
    _ = (2*err)/A := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hA).mpr
      have hE : 0≤err := by dsimp [err]; positivity
      have hH : 1/2≤A := by linarith
      nlinarith [mul_nonneg hE (show 0≤A-1/2 by linarith)]

noncomputable def signedBinaryProfile (z : ℝ) : ℕ → Q → ℝ
  | 0 => fun _ => 1
  | h+1 => fun x => (childProfile z (signedBinaryProfile z h) x)^2

theorem signedBinaryProfile_unit (z : ℝ) (hz : 0≤z) (hz' : z≤1/2) (h : ℕ) :
    UnitProfile (signedBinaryProfile (Q := Q) z h) := by
  induction h with
  | zero =>
    exact ⟨fun _ => ⟨zero_le_one,le_rfl⟩,⟨Classical.choice inferInstance,rfl⟩⟩
  | succ h ih =>
    obtain ⟨hr,x,hx⟩ := childProfile_unit z hz hz' _ ih
    exact ⟨fun x => ⟨sq_nonneg _,pow_le_one₀ (hr x).1 (hr x).2⟩,
      x,by simp [signedBinaryProfile,hx]⟩

/-- The normalized signed iterates have the manuscript's
(K^h z) error bound, including the intermediate square roots
needed to estimate comparable root pairs. -/
theorem signedBinaryProfile_stability (z : ℝ) (hz : 0≤z) (hz' : z≤1/2) :
    ∀ h, (∀ x, |signedBinaryProfile z h x-signedBinaryProfile 0 h x|≤
        (16*((Fintype.card Q:ℝ)+1))^h*z) ∧
      (∀ x, |Real.sqrt (signedBinaryProfile z h x)-Real.sqrt (signedBinaryProfile 0 h x)|≤
        (16*((Fintype.card Q:ℝ)+1))^h*z) := by
  let s : ℝ := Fintype.card Q
  let K := 16*(s+1)
  have hK : 1≤K := by dsimp [K,s]; positivity
  induction h with
  | zero => exact ⟨fun _ => by simp [signedBinaryProfile,hz],fun _ => by simp [signedBinaryProfile,hz]⟩
  | succ h ih =>
    let e := K^h*z
    have hE : 0≤e := by dsimp [e]; positivity
    have hze : z≤e := le_mul_of_one_le_left hz (one_le_pow₀ hK)
    let f := signedBinaryProfile (Q := Q) z h
    let g := signedBinaryProfile (Q := Q) 0 h
    have hf : UnitProfile f := signedBinaryProfile_unit z hz hz' h
    have hg : UnitProfile g := signedBinaryProfile_unit 0 le_rfl (by norm_num) h
    have hUF := (childProfile_unit z hz hz' f hf).1
    have hUG := (childProfile_unit 0 le_rfl (by norm_num) g hg).1
    have hChild (x : Q) := childProfile_difference z hz hz' f g hf hg e hE ih.1 x
    have hBudget : 8*(s*e+z)≤K^(h+1)*z := by
      have h : 8*(s*e+z)≤16*(s+1)*e := by nlinarith
      exact h.trans_eq (by dsimp [K,e]; rw [pow_succ]; ring)
    constructor
    · intro x
      change |childProfile z f x^2-childProfile 0 g x^2|≤K^(h+1)*z
      rw [show childProfile z f x^2-childProfile 0 g x^2 =
        (childProfile z f x-childProfile 0 g x)*(childProfile z f x+childProfile 0 g x) by ring,
        abs_mul,abs_of_nonneg (add_nonneg (hUF x).1 (hUG x).1)]
      exact (mul_le_mul (hChild x) (show childProfile z f x+childProfile 0 g x≤2 by
        linarith [(hUF x).2,(hUG x).2]) (add_nonneg (hUF x).1 (hUG x).1) (by positivity)).trans
        (by convert hBudget using 1 <;> ring)
    · intro x
      change |Real.sqrt (childProfile z f x^2)-Real.sqrt (childProfile 0 g x^2)|≤K^(h+1)*z
      rw [Real.sqrt_sq (hUF x).1,Real.sqrt_sq (hUG x).1]
      exact (hChild x).trans ((show 4*(s*e+z)≤8*(s*e+z) by nlinarith).trans hBudget)

end Saf.OrderedWitness
