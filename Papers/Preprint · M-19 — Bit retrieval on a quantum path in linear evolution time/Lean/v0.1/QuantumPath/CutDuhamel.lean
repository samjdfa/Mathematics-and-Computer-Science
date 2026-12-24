import QuantumPath.EndpointComparison
import QuantumPath.ObservableFlow
import QuantumPath.HalfLineVirial

namespace QuantumPath

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

/-- The L2 norm of an entrywise time integral is bounded by the
integral of the L2 norms. The proof tests against the integral vector
itself, so no ambient infinite-dimensional operator is needed. -/
theorem state_integral_triangle {V : Type} [Fintype V] (f : ℝ → V → ℂ)
    (cont : ∀ i, Continuous (fun t => f t i)) {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (stateEnergy (fun i => ∫ t in (0 : ℝ)..z, f t i)) ≤
      ∫ t in (0 : ℝ)..z, Real.sqrt (stateEnergy (f t)) := by
  classical
  let v (i : V) := ∫ t in (0 : ℝ)..z, f t i
  let a := Real.sqrt (stateEnergy v)
  let g (t : ℝ) := Real.sqrt (stateEnergy (f t))
  have nonneg (u : V → ℂ) : 0 ≤ stateEnergy u :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a2 : a^2 = stateEnergy v := Real.sq_sqrt (nonneg v)
  have integral_nonneg : 0 ≤ ∫ t in (0 : ℝ)..z, g t :=
    intervalIntegral.integral_nonneg hz fun t _ => Real.sqrt_nonneg _
  by_cases az : a = 0
  · simpa only [v, a, g, az] using integral_nonneg
  let test (t : ℝ) : ℂ := ∑ i, conj (v i) * f t i
  have ct : Continuous test :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (cont i)
  have cg : Continuous g :=
    (continuous_finset_sum _ fun i _ => (cont i).norm.pow 2).sqrt
  have cs (t : ℝ) :
      ∑ i, ‖v i‖ * ‖f t i‖ ≤ a * g t := by
    have non : 0 ≤ ∑ i, ‖v i‖ * ‖f t i‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h : (∑ i, ‖v i‖ * ‖f t i‖)^2 ≤
        (∑ i, ‖v i‖^2) * (∑ i, ‖f t i‖^2) := by
      first | exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _ | exact?
    have rhs : (a * g t)^2 = (∑ i, ‖v i‖^2) * (∑ i, ‖f t i‖^2) := by
      rw [mul_pow, a2, Real.sq_sqrt (nonneg (f t))]
      rfl
    rw [← rhs] at h
    by_contra! fail
    nlinarith [mul_pos (sub_pos.mpr fail)
      (show 0 < (∑ i, ‖v i‖ * ‖f t i‖) + a * g t by positivity)]
  have testBound (t : ℝ) : ‖test t‖ ≤ a * g t := by
    unfold test
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul, Complex.norm_conj] using cs t)
  have eq : (∫ t in (0 : ℝ)..z, test t) = ↑(stateEnergy v) := by
    unfold test stateEnergy
    rw [intervalIntegral.integral_finset_sum]
    · push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
      change conj (v i) * v i = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · exact fun i _ => (continuous_const.mul (cont i)).intervalIntegrable
  have sqle : a^2 ≤ a * (∫ t in (0 : ℝ)..z, g t) := calc
    _ = ‖∫ t in (0 : ℝ)..z, test t‖ := by rw [eq, a2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonneg v)]
    _ ≤ ∫ t in (0 : ℝ)..z, ‖test t‖ := intervalIntegral.norm_integral_le_integral_norm hz
    _ ≤ ∫ t in (0 : ℝ)..z, a*g t :=
      intervalIntegral.integral_mono_on hz ct.norm.intervalIntegrable
        (continuous_const.mul cg).intervalIntegrable (fun t _ => testBound t)
    _ = _ := intervalIntegral.integral_const_mul
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using sqle)
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm az))

def siteInclusion {N M : ℕ} (le : N ≤ M) (i : Site N) : Site M :=
  ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ le)⟩

private theorem generator_entry_left {N M : ℕ} (le : N ≤ M) (i j : Site N) :
    generator M (siteInclusion le i) (siteInclusion le j) = generator N i j := rfl

/-- Rectangular inclusion in the larger path produces precisely the
one transition from the smaller right endpoint to the first site
across the cut. -/
theorem generator_cut_entry {N M : ℕ} (lt : N < M) (i : Site M) (j : Site N) :
    generator M i (siteInclusion lt.le j) -
      (if hi : i.val ≤ N then generator N ⟨i.val, Nat.lt_succ_of_le hi⟩ j else 0) =
        if i.val = N+1 ∧ j.val = N then (1/2 : ℂ) else 0 := by
  by_cases hi : i.val ≤ N
  · have hin : i.val ≠ N+1 := by omega
    rw [dif_pos hi, if_neg (fun h => hin h.1)]
    exact sub_eq_zero.mpr (generator_entry_left lt.le ⟨i.val, Nat.lt_succ_of_le hi⟩ j)
  · have ij : j.val ≤ N := Nat.le_of_lt_succ j.isLt
    have edge : separation i (siteInclusion lt.le j) = 1 ↔ i.val = N+1 ∧ j.val = N := by
      rw [separation_eq_one]
      change j.val + 1 = i.val ∨ i.val + 1 = j.val ↔ _
      omega
    simp [hi, generator, edge]

noncomputable def paddedColumn {N M : ℕ} (le : N ≤ M) (v : Site N → ℂ) (i : Site M) : ℂ :=
  if h : i.val ≤ N then v ⟨i.val, Nat.lt_succ_of_le h⟩ else 0

private theorem sum_padded {N M : ℕ} (le : N ≤ M) (f : Site M → ℂ) (v : Site N → ℂ) :
    ∑ i, f i * paddedColumn le v i = ∑ j, f (siteInclusion le j) * v j := by
  classical
  let e : Site N ↪ Site M := ⟨siteInclusion le, fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
  rw [← Finset.sum_map (f := fun i => f i * paddedColumn le v i) (s := Finset.univ) e]
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ out
    have no : ¬ i.val ≤ N := by
      intro h
      exact out (Finset.mem_map.mpr ⟨⟨i.val, Nat.lt_succ_of_le h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [paddedColumn, no]
  · simp [paddedColumn, e, siteInclusion, Nat.le_of_lt_succ]

/-- Duhamel through a rectangular inclusion. The comparison propagates
the finite state to the cut, then uses the larger path for the
remaining interval. -/
theorem cut_duhamel_entry {N M : ℕ} (lt : N < M) (b : Site N) (i : Site M) (z : ℝ) :
    spectralFlow M z i (siteInclusion lt.le b) -
      paddedColumn lt.le (fun j => spectralFlow N z j b) i =
    ∫ t in (0 : ℝ)..z, (-Complex.I / 2) *
      spectralFlow M ((z-t : ℝ) : ℂ) i ⟨N+1, Nat.succ_lt_succ lt⟩ *
      spectralFlow N t (Fin.last N) b := by
  classical
  let e := siteInclusion lt.le
  let cut : Site M := ⟨N+1, Nat.succ_lt_succ lt⟩
  let L (t : ℂ) := spectralFlow M (z-t)
  let V (t : ℂ) := spectralFlow N t
  let F (t : ℂ) := ∑ j : Site N, L t i (e j) * V t j b
  let D (t : ℂ) := (-Complex.I / 2) * L t i cut * V t (Fin.last N) b
  have derivative (t : ℂ) : HasDerivAt F (-D t) t := by
    have lefter (j : Site N) : HasDerivAt (fun v => L v i (e j))
        (-(∑ k, L t i k * (-Complex.I * generator M k (e j)))) t := by
      have inner : HasDerivAt (fun v : ℂ => (z : ℂ)-v) (-1) t := by
        simpa using (hasDerivAt_const t (z : ℂ)).sub (hasDerivAt_id t)
      simpa [L, Function.comp_def] using (spectralFlow_right_derivative M (z-t) i (e j)).comp t inner
    have righter (j : Site N) : HasDerivAt (fun v => V v j b)
        (∑ k, (-Complex.I * generator N j k) * V t k b) t := by
      simpa only [V, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul] using
        spectralFlow_derivative N t j b
    have raw : HasDerivAt F
        (∑ j, -(∑ k, L t i k * (-Complex.I * generator M k (e j))) * V t j b +
          L t i (e j) * (∑ k, (-Complex.I * generator N j k) * V t k b)) t := by
      unfold F
      first | exact HasDerivAt.sum (fun j _ => (lefter j).mul (righter j)) | exact?
    convert raw using 1
    have left : (∑ j, -(∑ k, L t i k * (-Complex.I * generator M k (e j))) * V t j b) =
        ∑ j, ∑ k, -(L t i k * (-Complex.I * generator M k (e j))) * V t j b := by
      simp only [← Finset.sum_neg_distrib, Finset.sum_mul]
    have right : (∑ j, L t i (e j) * (∑ k, (-Complex.I * generator N j k) * V t k b)) =
        ∑ j, ∑ k, L t i k * (-Complex.I *
          (if hk : k.val ≤ N then generator N ⟨k.val, Nat.lt_succ_of_le hk⟩ j else 0)) * V t j b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      let v : Site N → ℂ := fun k => (-Complex.I * generator N k j) * V t j b
      rw [← sum_padded lt.le (L t i) v]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val ≤ N <;> simp [paddedColumn, hk, v]
    rw [Finset.sum_add_distrib, left, right, ← Finset.sum_add_distrib]
    have entry (j : Site N) (k : Site M) :
        -(L t i k * (-Complex.I * generator M k (e j))) * V t j b +
          L t i k * (-Complex.I *
            (if hk : k.val ≤ N then generator N ⟨k.val, Nat.lt_succ_of_le hk⟩ j else 0)) * V t j b =
          if k = cut ∧ j = Fin.last N then Complex.I / 2 * L t i k * V t j b else 0 := by
      rw [show - (L t i k * (-Complex.I * generator M k (e j))) * V t j b +
          L t i k * (-Complex.I *
            (if hk : k.val ≤ N then generator N ⟨k.val, Nat.lt_succ_of_le hk⟩ j else 0)) * V t j b =
          Complex.I * (generator M k (e j) -
            (if hk : k.val ≤ N then generator N ⟨k.val, Nat.lt_succ_of_le hk⟩ j else 0)) *
            L t i k * V t j b by ring, generator_cut_entry lt]
      by_cases atCut : k = cut ∧ j = Fin.last N
      · rcases atCut with ⟨rfl, rfl⟩
        simp [cut, div_eq_mul_inv]
        ring
      · have no : ¬ (k.val = N+1 ∧ j.val = N) := fun h =>
          atCut ⟨Fin.ext h.1, Fin.ext h.2⟩
        simp [atCut, no]
    simp_rw [← Finset.sum_add_distrib, entry]
    rw [Finset.sum_eq_single (Fin.last N)]
    · rw [Finset.sum_eq_single cut]
      · simp [D]; ring
      · intro k _ ne
        simp [ne]
      · simp
    · intro j _ ne
      simp [ne]
    · simp
  have contin : Continuous (fun t : ℝ => -D t) := by unfold D L V spectralFlow; fun_prop
  have eq : (∫ t in (0 : ℝ)..z, -D t) = F z - F 0 := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => restrict_complex_curve (derivative t)) contin.intervalIntegrable | exact?
  have start : F 0 = spectralFlow M z i (e b) := by
    simp only [F, L, V, sub_zero, spectralFlow_zero_matrix, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ ne
      simp [ne]
    · simp
  have finish : F z = paddedColumn lt.le (fun j => spectralFlow N z j b) i := by
    have f (k : Site M) : spectralFlow M 0 i k = if i = k then 1 else 0 := by
      rw [spectralFlow_zero_matrix, Matrix.one_apply]
    simp only [F, L, sub_self, f]
    rw [← sum_padded lt.le (fun k => if i = k then 1 else 0) (fun j => V z j b)]
    rw [Finset.sum_eq_single i]
    · simp [V]
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
  rw [start, finish, intervalIntegral.integral_neg] at eq
  have eq' := congrArg Neg.neg eq
  simpa [D, L, V, cut, e, Complex.ofReal_sub] using eq'.symm

theorem cut_column_norm {N M : ℕ} (lt : N < M) (b : Site N) {z θ : ℝ}
    (hz : 0 ≤ z) (hθ : 0 < θ) :
    Real.sqrt (stateEnergy fun i => spectralFlow M z i (siteInclusion lt.le b) -
      paddedColumn lt.le (fun j => spectralFlow N z j b) i) ≤
      Real.exp (-θ * ((N - b.val : ℕ) : ℝ) + z * Real.sinh θ) /
        (Real.sqrt 2 * Real.sinh θ) := by
  let cut : Site M := ⟨N+1, Nat.succ_lt_succ lt⟩
  let f (t : ℝ) (i : Site M) := (-Complex.I/2) *
    spectralFlow M ((z-t : ℝ) : ℂ) i cut * spectralFlow N t (Fin.last N) b
  have cont (i : Site M) : Continuous (fun t => f t i) := by unfold f spectralFlow; fun_prop
  have pin (i : Site M) :
      spectralFlow M z i (siteInclusion lt.le b) -
        paddedColumn lt.le (fun j => spectralFlow N z j b) i =
      ∫ t in (0 : ℝ)..z, f t i := cut_duhamel_entry lt b i z
  have en (t : ℝ) : stateEnergy (f t) = (‖spectralFlow N t (Fin.last N) b‖/2)^2 := by
    have factor (i : Site M) : ‖f t i‖^2 =
        (‖spectralFlow N t (Fin.last N) b‖/2)^2 *
          ‖spectralFlow M ((z-t : ℝ) : ℂ) i cut‖^2 := by
      simp [f, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      ring
    simp only [stateEnergy, factor, ← Finset.mul_sum, ← amplitudeSeries_spectral,
      amplitudeSeries_mass, mul_one]
  have point (t : ℝ) (ht : t ∈ Icc 0 z) : Real.sqrt (stateEnergy (f t)) ≤
      Real.exp (-θ * ((N-b.val : ℕ) : ℝ) + t*Real.sinh θ) / Real.sqrt 2 := by
    rw [en, Real.sqrt_sq (by positivity)]
    have nonneg := norm_nonneg (spectralFlow N t (Fin.last N) b)
    have prop := finite_path_propagation N hθ ht.1 (Fin.last N) b
    have reb : |(N : ℝ) - b.val| = ((N-b.val : ℕ) : ℝ) := by
      have hb := Nat.le_of_lt_succ b.isLt
      rw [Nat.cast_sub hb, abs_of_nonneg (by exact_mod_cast Nat.sub_nonneg_of_le hb)]
    rw [amplitudeSeries_spectral] at prop
    simp only [Fin.val_last, reb] at prop
    have root : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    calc
      _ ≤ Real.exp (-θ * ((N-b.val : ℕ) : ℝ) + t*Real.sinh θ)/2 :=
        div_le_div_of_nonneg_right prop (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) root
  simp only [pin]
  calc
    _ ≤ ∫ t in (0 : ℝ)..z, Real.sqrt (stateEnergy (f t)) :=
      state_integral_triangle f cont hz
    _ ≤ ∫ t in (0 : ℝ)..z, Real.exp (-θ * ((N-b.val : ℕ) : ℝ) + t*Real.sinh θ) /
          Real.sqrt 2 :=
      intervalIntegral.integral_mono_on hz
        ((continuous_finset_sum _ fun i _ => (cont i).norm.pow 2).sqrt.intervalIntegrable)
        (by fun_prop) point
    _ ≤ _ := edge_integral_bound _ _ _ (Real.sinh_pos_iff.mpr hθ)

private theorem finite_weighted_compare {V : Type} [Fintype V] (f : V → ℝ)
    (nf : ∀ i, 0 ≤ f i) (u v : V → ℂ) :
    |(∑ i, f i * ‖u i‖^2) - (∑ i, f i * ‖v i‖^2)| ≤
      (Real.sqrt (∑ i, f i^2 * ‖u i‖^2) + Real.sqrt (∑ i, f i^2 * ‖v i‖^2)) *
      Real.sqrt (stateEnergy fun i => u i-v i) := by
  let d := Real.sqrt (stateEnergy fun i => u i - v i)
  have point (i : V) :
      |f i * ‖u i‖^2 - f i * ‖v i‖^2| ≤
      f i * ‖u i‖ * ‖u i-v i‖ + f i * ‖v i‖ * ‖u i-v i‖ := by
    have normDiff : |‖u i‖ - ‖v i‖| ≤ ‖u i-v i‖ := by
      first | exact abs_norm_sub_norm_le _ _ | exact?
    rw [← mul_sub, show ‖u i‖^2 - ‖v i‖^2 =
      (‖u i‖-‖v i‖)*(‖u i‖+‖v i‖) by ring, abs_mul, abs_mul,
      abs_of_nonneg (nf i), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ f i * (‖u i-v i‖ * (‖u i‖+‖v i‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right normDiff (add_nonneg (norm_nonneg _) (norm_nonneg _))) (nf i)
      _ = _ := by ring
  have cs (w : V → ℂ) :
      (∑ i, f i * ‖w i‖ * ‖u i-v i‖) ≤
        Real.sqrt (∑ i, f i^2 * ‖w i‖^2) * d := by
    have aNon : 0 ≤ ∑ i, f i^2 * ‖w i‖^2 := by positivity
    have bNon : 0 ≤ stateEnergy (fun i => u i-v i) := by unfold stateEnergy; positivity
    have h : (∑ i, f i * ‖w i‖ * ‖u i-v i‖)^2 ≤
        (∑ i, (f i * ‖w i‖)^2) * (∑ i, ‖u i-v i‖^2) := by
      first | exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _ | exact?
    simp only [mul_pow] at h
    have sq : (Real.sqrt (∑ i, f i^2 * ‖w i‖^2) * d)^2 =
        (∑ i, f i^2 * ‖w i‖^2) * (∑ i, ‖u i-v i‖^2) := by
      rw [mul_pow, Real.sq_sqrt aNon, show d^2 = _ from Real.sq_sqrt bNon]
      rfl
    rw [← sq] at h
    have nonnegative : 0 ≤ ∑ i, f i * ‖w i‖ * ‖u i-v i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (nf i) (norm_nonneg _)) (norm_nonneg _)
    by_contra! fail
    nlinarith [mul_pos (sub_pos.mpr fail)
      (show 0 < (∑ i, f i * ‖w i‖ * ‖u i-v i‖) + Real.sqrt (∑ i, f i^2 * ‖w i‖^2)*d by positivity)]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => point i)
  rw [Finset.sum_add_distrib] at h
  simpa only [add_mul] using h.trans (add_le_add (cs u) (cs v))

noncomputable def pathPotential (N : ℕ) (b : Site N) (target : ℕ) (z : ℝ) : ℝ :=
  ∑ i : Site N, Real.sqrt (displacement i.val target) * ‖spectralFlow N z i b‖^2

private theorem potentialVector_bound (N : ℕ) (b : Site N) (target : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ i : Site N, (Real.sqrt (displacement i.val target))^2 * ‖spectralFlow N z i b‖^2 ≤
      displacement b.val target + z := by
  let d := displacement b.val target
  have each (i : Site N) : displacement i.val target ≤ displacement i.val b.val + d := by
    unfold displacement d
    convert abs_add_le ((i.val : ℝ)-(b.val : ℝ)) ((b.val : ℝ)-(target : ℝ)) using 2 <;> ring
  have le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (each i) (sq_nonneg ‖spectralFlow N z i b‖)
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← amplitudeSeries_spectral,
    amplitudeSeries_mass, mul_one] at le
  have spatial := (finite_path_displacement N b hz).2
  simp only [Real.sq_sqrt (abs_nonneg _), ← amplitudeSeries_spectral]
  have drift : (∑ i, displacement i.val b.val * ‖amplitudeSeries N (generator N) z i b‖^2) ≤ z := by
    simpa only [displacement, mul_comm] using spatial
  linarith

theorem finite_remote_endpoint {N M d : ℕ} (lt : N < M) (b : Site N)
    (hd : 0 < d) (inPath : b.val+d ≤ N) :
    |(pathPotential M (siteInclusion lt.le b) (b.val+d) ((d : ℝ)/4) -
      pathPotential N b (b.val+d) ((d : ℝ)/4)) / Real.sqrt d| ≤ (1/2 : ℝ)^(d+1) := by
  let z := (d : ℝ)/4
  let tgt := b.val+d
  let w (i : Site M) := Real.sqrt (displacement i.val tgt)
  let u := fun i => spectralFlow M z i (siteInclusion lt.le b)
  let v := paddedColumn lt.le (fun i => spectralFlow N z i b)
  let diff := Real.sqrt (stateEnergy fun i => u i - v i)
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have root : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have padded_sum (f : Site M → ℝ) : ∑ i, f i * ‖v i‖^2 =
      ∑ j : Site N, f (siteInclusion lt.le j) * ‖spectralFlow N z j b‖^2 := by
    have h := sum_padded lt.le (fun i => (f i : ℂ)) (fun j => (‖spectralFlow N z j b‖^2 : ℝ))
    have eq (i : Site M) : (‖v i‖^2 : ℝ) = (paddedColumn lt.le
        (fun j => (‖spectralFlow N z j b‖^2 : ℝ)) i).re := by
      unfold v paddedColumn
      by_cases hi : i.val ≤ N <;> simp [hi]
    have re := congrArg Complex.re h
    simpa [Complex.re_sum, Complex.mul_re, ← eq] using re
  have exactD : displacement b.val tgt = d := by
    unfold displacement tgt
    push_cast
    rw [show (b.val : ℝ)-((b.val : ℝ)+(d : ℝ)) = -(d : ℝ) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have ub : ∑ i, w i^2 * ‖u i‖^2 ≤ (d : ℝ)+z := by
    simpa [u, w, siteInclusion, exactD] using potentialVector_bound M (siteInclusion lt.le b) tgt zpos
  have vb : ∑ i, w i^2 * ‖v i‖^2 ≤ (d : ℝ)+z := by
    rw [padded_sum]
    simpa [w, siteInclusion, exactD] using potentialVector_bound N b tgt zpos
  have cauchy := finite_weighted_compare w (fun i => Real.sqrt_nonneg _) u v
  have ratioEq : (Real.sqrt ((d : ℝ)+z) + Real.sqrt ((d : ℝ)+z))/Real.sqrt d =
      2 * Real.sqrt (5/4 : ℝ) := by
    have h : (d : ℝ)+z = (5/4 : ℝ)*d := by dsimp [z]; ring
    rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5/4)]
    field_simp [root.ne'] <;> ring
  have compare :
      |(pathPotential M (siteInclusion lt.le b) tgt z - pathPotential N b tgt z) / Real.sqrt d| ≤
        2 * Real.sqrt (5/4 : ℝ) * diff := by
    rw [abs_div, abs_of_nonneg root.le]
    have first : pathPotential M (siteInclusion lt.le b) tgt z = ∑ i, w i * ‖u i‖^2 := rfl
    have second : pathPotential N b tgt z = ∑ i, w i * ‖v i‖^2 := by rw [padded_sum]; rfl
    rw [first, second]
    apply (div_le_div_of_nonneg_right cauchy root.le).trans
    have upper := add_le_add (Real.sqrt_le_sqrt ub) (Real.sqrt_le_sqrt vb)
    unfold diff
    have non := Real.sqrt_nonneg (stateEnergy fun i => u i - v i)
    calc
      _ ≤ ((Real.sqrt ((d : ℝ)+z)+Real.sqrt ((d : ℝ)+z)) *
        Real.sqrt (stateEnergy fun i => u i-v i))/Real.sqrt d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right upper non) root.le
      _ = _ := by rw [mul_div_right_comm, ratioEq]
  have logpos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  exact remote_endpoint_finish d (N-b.val) (by omega) hd _ diff
    (cut_column_norm lt b zpos logpos) compare

noncomputable def halfPotential (b target : ℕ) (z : ℝ) : ℝ :=
  (halfMoment b z (fun j => (Real.sqrt (displacement j target) : ℂ))).re

theorem remote_endpoint_comparison (N : ℕ) (b : Site N) (d : ℕ)
    (hd : 0 < d) (inPath : b.val+d ≤ N) :
    |(halfPotential b.val (b.val+d) ((d : ℝ)/4) -
      pathPotential N b (b.val+d) ((d : ℝ)/4)) / Real.sqrt d| ≤ (1/2 : ℝ)^(d+1) := by
  let z := (d : ℝ)/4
  let t := b.val+d
  let g (j : ℕ) : ℂ := Real.sqrt (displacement j t)
  have grow (j : ℕ) : ‖g j‖ ≤ ((d : ℝ)+2) * (1+displacement j b.val^2) := by
    have triangle : displacement j t ≤ displacement j b.val + d := by
      unfold displacement t
      push_cast
      convert abs_add_le ((j : ℝ)-(b.val : ℝ)) (-(d : ℝ)) using 2 <;>
        simp [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ d by positivity)] <;> ring
    have non := abs_nonneg ((j : ℝ)-(t : ℝ))
    have root := Real.sq_sqrt non
    have q : Real.sqrt (displacement j t) ≤ displacement j t+1 := by
      nlinarith [sq_nonneg (Real.sqrt (displacement j t)-1/2)]
    have one : displacement j b.val ≤ 1+displacement j b.val^2 := by
      nlinarith [sq_nonneg (displacement j b.val-1/2)]
    rw [show ‖g j‖ = Real.sqrt (displacement j t) by
      simp [g, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_nonneg]]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d by positivity) (sq_nonneg (displacement j b.val))]
  have convComplex := halfMoment_tendsto b.val (z := z) (by positivity) g (by positivity) grow
  have conv := Complex.continuous_re.continuousAt.tendsto.comp convComplex
  have upper := (((conv.sub tendsto_const_nhds).div_const (Real.sqrt (d : ℝ))).abs)
  apply le_of_tendsto upper
  filter_upwards [eventually_gt_atTop N] with M hM
  have hb : b.val ≤ M := (Nat.le_of_lt_succ b.isLt).trans hM.le
  have e : (paddedMoment M b.val z g).re = pathPotential M (siteInclusion hM.le b) t z := by
    rw [paddedMoment_sum M b.val hb]
    simp [g, pathPotential, siteInclusion, Complex.re_sum, Complex.mul_re]
  simpa only [Function.comp_def, e] using finite_remote_endpoint hM b hd inPath

end QuantumPath
