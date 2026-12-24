import QuantumPath.HalfContraction

namespace QuantumPath

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

variable {V : Type} [Fintype V]

def RowBound (A : Matrix V V ℂ) (a : ℝ) : Prop := ∀ i, ∑ j, ‖A i j‖ ≤ a

def SchurBound (A : Matrix V V ℂ) (a : ℝ) : Prop :=
  RowBound A a ∧ RowBound A.transpose a

private theorem row_bound_mul {A B : Matrix V V ℂ} {a b : ℝ}
    (hA : RowBound A a) (hB : RowBound B b) (b0 : 0 ≤ b) : RowBound (A*B) (a*b) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, ‖A i k‖*‖B k j‖ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, norm_mul] using
        norm_sum_le Finset.univ (fun k => A i k*B k j)
    _ = ∑ k, ‖A i k‖*(∑ j, ‖B k j‖) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ k, ‖A i k‖*b := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) b0

private theorem row_bound_sub {A B : Matrix V V ℂ} {a b : ℝ}
    (hA : RowBound A a) (hB : RowBound B b) : RowBound (A-B) (a+b) := by
  intro i
  exact (Finset.sum_le_sum fun j _ => norm_sub_le (A i j) (B i j)).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add (hA i) (hB i))

private theorem schur_commutator {A B : Matrix V V ℂ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : SchurBound A a) (hb : SchurBound B b) : SchurBound (Complex.I • commutator A B) (2*a*b) := by
  have eq : a*b+b*a = 2*a*b := by ring
  have h₁ := row_bound_sub (row_bound_mul ha.1 hb.1 b0) (row_bound_mul hb.1 ha.1 a0)
  have h₂ := row_bound_sub (row_bound_mul hb.2 ha.2 a0) (row_bound_mul ha.2 hb.2 b0)
  refine ⟨?_, ?_⟩
  · intro i
    simpa [commutator, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, eq] using h₁ i
  · intro i
    simpa [commutator, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, eq, mul_comm b a] using h₂ i

theorem generator_schur (N : ℕ) : SchurBound (generator N) 1 := by
  have rows : RowBound (generator N) 1 := by
    intro i
    have entry (j : Site N) : ‖generator N i j‖ =
        if separation i j = 1 then (1/2 : ℝ) else 0 := by
      by_cases edge : separation i j = 1 <;> simp [generator, edge]
    simp only [entry]
    rw [adjacent_sum (fun _ => (1/2 : ℝ)) i]
    split <;> split <;> norm_num
  exact ⟨rows, fun i => by simpa [Matrix.transpose_apply, generator_symmetric N i] using rows i⟩

noncomputable def potentialMatrix (N target : ℕ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal fun j => (Real.sqrt (displacement j.val target) : ℂ)

noncomputable def observableRate {N : ℕ} (A : Matrix (Site N) (Site N) ℂ) :
    Matrix (Site N) (Site N) ℂ := Complex.I • commutator (generator N) A

theorem potential_rate_schur (N target : ℕ) :
    SchurBound (observableRate (potentialMatrix N target)) 1 := by
  have edgeBound (j k : Site N) :
      ‖observableRate (potentialMatrix N target) j k‖ ≤
        if separation j k = 1 then (1/2 : ℝ) else 0 := by
    simp only [observableRate, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul,
      potentialMatrix, commutator_diag_entry]
    by_cases adj : separation j k = 1
    · rw [if_pos adj, generator, if_pos adj, show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h := sqrt_abs_potential_lipschitz (k.val : ℝ) (j.val : ℝ) target
      have one : |(k.val : ℝ)-j.val| = 1 := by
        rcases separation_eq_one.mp adj with l | r
        · have eq : (k.val : ℝ)+1 = j.val := by exact_mod_cast l
          rw [show (k.val : ℝ)-j.val = -1 by linarith]; norm_num
        · have eq : (j.val : ℝ)+1 = k.val := by exact_mod_cast r
          rw [show (k.val : ℝ)-j.val = 1 by linarith]; norm_num
      rw [one, Real.sqrt_one] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
    · simp [generator, adj]
  have deg (j : Site N) : (∑ k, if separation j k = 1 then (1/2 : ℝ) else 0) ≤ 1 := by
    rw [adjacent_sum (fun _ => (1/2 : ℝ)) j]
    split <;> split <;> norm_num
  exact ⟨fun j => (Finset.sum_le_sum (fun k _ => edgeBound j k)).trans (deg j),
    fun j => (Finset.sum_le_sum (fun k _ => by
      simpa only [Matrix.transpose_apply, separation_comm k j] using edgeBound k j)).trans (deg j)⟩

theorem evolved_schur_real_le (N : ℕ) (A : Matrix (Site N) (Site N) ℂ) (a : ℝ)
    (ha : 0 < a) (bound : SchurBound A a) (b : Site N) (t : ℝ) :
    (evolvedObservable N A b t).re ≤ a := by
  let v : Site N → ℂ := fun j => spectralFlow N t j b
  let B : Matrix (Site N) (Site N) ℂ := ((a⁻¹ : ℝ) : ℂ) • A
  have scale (i j : Site N) : ‖B i j‖ = a⁻¹ * ‖A i j‖ := by
    simp [B, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
  have row (i : Site N) : ∑ j, ‖B i j‖ ≤ 1 := by
    simp only [scale, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (bound.1 i) (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  have col (j : Site N) : ∑ i, ‖B i j‖ ≤ 1 := by
    simp only [scale, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (bound.2 j) (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  have normV : (∑ i, ‖v i‖^2) = 1 := by
    simpa only [v, ← amplitudeSeries_spectral] using amplitudeSeries_mass N t b
  have normB := matrix_euclidean_contraction B row col v
  rw [normV] at normB
  have q : ‖∑ i, conj (v i)*(B.mulVec v) i‖ ≤ 1 := by
    have cs : (∑ i, ‖v i‖*‖(B.mulVec v) i‖)^2 ≤ 1 := by
      have h : (∑ i, ‖v i‖*‖(B.mulVec v) i‖)^2 ≤
          (∑ i, ‖v i‖^2) * ∑ i, ‖(B.mulVec v) i‖^2 := by
        first | exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _ | exact?
      simpa only [normV, one_mul] using h.trans (by simpa [normV] using normB)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    have positive : 0 ≤ ∑ i, ‖v i‖*‖(B.mulVec v) i‖ := by positivity
    nlinarith
  have eq : evolvedObservable N A b t = (a : ℂ) * ∑ i, conj (v i)*(B.mulVec v) i := by
    have rescale : (a : ℂ) • B = A := by
      simp [B, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']
    rw [← rescale, evolved_scale]
    congr 1
    unfold evolvedObservable v Matrix.mulVec dotProduct
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      evolvedObservable_neg_conj, spectralFlow_symm N t b]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans q) ha.le).trans_eq (mul_one _)

private theorem odd_rate_diagonal {N : ℕ} (A : Matrix (Site N) (Site N) ℂ)
    (symm : A.transpose = A) (b : Site N) : observableRate A b b = 0 := by
  have st : (observableRate A).transpose = -observableRate A := by
    unfold observableRate commutator
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, symm]
    rw [show (generator N).transpose = generator N by
      ext i j; exact generator_symmetric N j i]
    rw [← smul_neg, neg_sub]
  have eq := congrArg (fun M : Matrix (Site N) (Site N) ℂ => M b b) st
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at eq
  linear_combination eq / 2

private theorem even_rate_symmetric {N : ℕ} (A : Matrix (Site N) (Site N) ℂ)
    (symm : A.transpose = A) : (observableRate (observableRate A)).transpose = observableRate (observableRate A) := by
  have gt : (generator N).transpose = generator N := by ext i j; exact generator_symmetric N j i
  unfold observableRate commutator
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, symm, gt]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  congr 1
  noncomm_ring

/-- Integrated fourth-order Taylor formula with an upper bound on the
fourth derivative. This form uses real time only on [0,z]. -/
theorem taylor_fourth_upper (f p q r s : ℝ → ℝ)
    (d1 : ∀ t, HasDerivAt f (p t) t) (d2 : ∀ t, HasDerivAt p (q t) t)
    (d3 : ∀ t, HasDerivAt q (r t) t) (d4 : ∀ t, HasDerivAt r (s t) t)
    (cs : Continuous s) (bound : ∀ t, s t ≤ 8) {z : ℝ} (hz : 0 ≤ z) :
    f z ≤ f 0 + z*p 0 + z^2/2*q 0 + z^3/6*r 0 + z^4/3 := by
  let L (t : ℝ) := f t+(z-t)*p t+(z-t)^2/2*q t+(z-t)^3/6*r t
  have der (t : ℝ) : HasDerivAt L ((z-t)^3/6*s t) t := by
    have l : HasDerivAt (fun t : ℝ => z-t) (-1) t := by
      simpa using (hasDerivAt_const t z).sub (hasDerivAt_id t)
    convert ((((d1 t).add (l.mul (d2 t))).add ((l.pow 2 |>.div_const 2).mul (d3 t))).add
      ((l.pow 3 |>.div_const 6).mul (d4 t))) using 1
    simp [L]
    ring
  have integrable : IntervalIntegrable (fun t => (z-t)^3/6*s t) volume 0 z :=
    (((continuous_const.sub continuous_id).pow 3).div_const 6 |>.mul cs).intervalIntegrable
  have eq : (∫ t in (0 : ℝ)..z, (z-t)^3/6*s t) = L z-L 0 := by
    first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) integrable | exact?
  have high : (∫ t in (0 : ℝ)..z, (z-t)^3/6*(8 : ℝ)) = z^4/3 := by
    have prim (t : ℝ) : HasDerivAt (fun x : ℝ => -(z-x)^4/3) ((z-t)^3/6*8) t := by
      have l : HasDerivAt (fun t : ℝ => z-t) (-1) t := by
        simpa using (hasDerivAt_const t z).sub (hasDerivAt_id t)
      convert ((l.pow 4).neg.div_const 3) using 1 <;> ring
    have eq' : (∫ t in (0 : ℝ)..z, (z-t)^3/6*(8 : ℝ)) = -(z-z)^4/3-(-(z-0)^4/3) := by
      first | exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => prim t)
        (by fun_prop : Continuous (fun t : ℝ => (z-t)^3/6*(8 : ℝ))).intervalIntegrable | exact?
    rw [eq']
    ring
  have cmp := intervalIntegral.integral_mono_on hz integrable
    (by fun_prop : Continuous (fun t : ℝ => (z-t)^3/6*(8 : ℝ))).intervalIntegrable
    (fun t ht => mul_le_mul_of_nonneg_left (bound t) (by have h := ht.2; positivity))
  rw [eq, high] at cmp
  simp only [L, sub_self, zero_pow, Nat.ofNat_pos, zero_div, zero_mul, add_zero, sub_zero] at cmp
  linarith

theorem finite_potential_taylor (N target : ℕ) (b : Site N) {z : ℝ} (hz : 0 ≤ z) :
    pathPotential N b target z ≤ Real.sqrt (displacement b.val target) +
      z^2/4 * ((if 0 < b.val then Real.sqrt (displacement (b.val-1) target) -
        Real.sqrt (displacement b.val target) else 0) +
        (if b.val < N then Real.sqrt (displacement (b.val+1) target) -
        Real.sqrt (displacement b.val target) else 0)) + z^4/3 := by
  let A := potentialMatrix N target
  let B := observableRate A
  let C := observableRate B
  let D := observableRate C
  let E := observableRate D
  let val (U : Matrix (Site N) (Site N) ℂ) (t : ℝ) := (evolvedObservable N U b t).re
  have deriv (U : Matrix (Site N) (Site N) ℂ) (t : ℝ) :
      HasDerivAt (val U) (val (observableRate U) t) t := by
    have h := restrict_complex_curve (evolvedObservable_derivative N U b (t : ℂ))
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)
  have bndB := potential_rate_schur N target
  have bndC : SchurBound C 2 := by simpa [C, observableRate] using
    schur_commutator (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      (generator_schur N) bndB
  have bndD : SchurBound D 4 := by simpa [D, observableRate] using
    schur_commutator (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (generator_schur N) bndC
  have bndE : SchurBound E 8 := by simpa [E, observableRate] using
    schur_commutator (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4)
      (generator_schur N) bndD
  have up := taylor_fourth_upper (val A) (val B) (val C) (val D) (val E)
    (deriv A) (deriv B) (deriv C) (deriv D)
    (by unfold val evolvedObservable spectralFlow; fun_prop)
    (evolved_schur_real_le N E 8 (by norm_num) bndE b) hz
  have symA : A.transpose = A := by simp [A, potentialMatrix]
  have first : val B 0 = 0 := by simp [val, evolvedObservable_zero, B, odd_rate_diagonal A symA b]
  have third : val D 0 = 0 := by
    simp [val, evolvedObservable_zero, D, odd_rate_diagonal C (even_rate_symmetric A symA) b]
  have second : C = -commutator (generator N) (commutator (generator N) A) := by
    unfold C B observableRate commutator
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  have c0 := double_commutator_diagonal N (fun k => (Real.sqrt (displacement k target) : ℂ)) b
  have p : val A z = pathPotential N b target z := by
    simp [val, A, potentialMatrix, evolvedObservable_diagonal, pathPotential,
      Complex.re_sum, Complex.mul_re]
  rw [p, first, third, mul_zero, mul_zero, add_zero, add_zero] at up
  unfold val at up
  rw [evolvedObservable_zero, evolvedObservable_zero, second, show A = potentialMatrix N target by rfl,
    potentialMatrix, c0] at up
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, Complex.div_ofReal_re, Complex.ofNat_re] at up
  convert up using 1 <;> push_cast <;> ring

private theorem left_neighbor_distance {b target : ℕ} (hb : 0 < b) :
    displacement (b-1) target =
      if target < b then displacement b target - 1 else displacement b target + 1 := by
  have cast : ((b-1 : ℕ) : ℝ) = (b : ℝ)-1 := by rw [Nat.cast_sub hb, Nat.cast_one]
  by_cases h : target < b
  · have b₁ : (target : ℝ)+1 ≤ b := by exact_mod_cast h
    rw [if_pos h, displacement, displacement, cast, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · have b₁ : (b : ℝ) ≤ target := by exact_mod_cast (le_of_not_gt h)
    rw [if_neg h, displacement, displacement, cast, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring

private theorem right_neighbor_distance (b target : ℕ) :
    displacement (b+1) target =
      if b < target then displacement b target - 1 else displacement b target + 1 := by
  by_cases h : b < target
  · have b₁ : (b : ℝ)+1 ≤ target := by exact_mod_cast h
    simp only [if_pos h, displacement, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have b₁ : (target : ℝ) ≤ b := by exact_mod_cast (le_of_not_gt h)
    simp only [if_neg h, displacement, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem short_laplacian (N : ℕ) (b target : Site N)
    (lo : 1 ≤ displacement b.val target.val) (hi : displacement b.val target.val ≤ 15) :
    ((if 0 < b.val then Real.sqrt (displacement (b.val-1) target.val) -
      Real.sqrt (displacement b.val target.val) else 0) +
      (if b.val < N then Real.sqrt (displacement (b.val+1) target.val) -
      Real.sqrt (displacement b.val target.val) else 0)) ≤ -1/256 := by
  let d := displacement b.val target.val
  have ne : b.val ≠ target.val := by
    intro eq
    simp [displacement, eq] at lo
  have bN : b.val ≤ N := Nat.le_of_lt_succ b.isLt
  have targetN : target.val ≤ N := Nat.le_of_lt_succ target.isLt
  by_cases left : 0 < b.val
  · rw [if_pos left, left_neighbor_distance left]
    by_cases right : b.val < N
    · rw [if_pos right, right_neighbor_distance]
      rcases lt_or_gt_of_ne ne with small | large
      · rw [if_neg (Nat.not_lt_of_ge small.le), if_pos small]
        linarith only [sqrt_laplacian_short d lo hi]
      · rw [if_pos large, if_neg (Nat.not_lt_of_ge large.le)]
        linarith only [sqrt_laplacian_short d lo hi]
    · have larger : target.val < b.val := by omega
      rw [if_neg right, if_pos larger, add_zero]
      exact sqrt_endpoint_short d lo hi
  · have small : b.val < target.val := by omega
    have right : b.val < N := small.trans_le targetN
    rw [if_neg left, if_pos right, right_neighbor_distance, if_pos small, zero_add]
    exact sqrt_endpoint_short d lo hi

theorem finite_short_contraction (N : ℕ) (b target : Site N)
    (lo : 1 ≤ displacement b.val target.val) (hi : displacement b.val target.val ≤ 15) :
    pathPotential N b target.val (1/64) ≤
      (1-(2 : ℝ)^(-(26 : ℤ))) * Real.sqrt (displacement b.val target.val) := by
  let d := displacement b.val target.val
  let l := (if 0 < b.val then Real.sqrt (displacement (b.val-1) target.val) -
      Real.sqrt d else 0) + (if b.val < N then Real.sqrt (displacement (b.val+1) target.val) -
      Real.sqrt d else 0)
  let R := pathPotential N b target.val (1/64) - (Real.sqrt d+(1/64 : ℝ)^2/4*l)
  have t := finite_potential_taylor N target.val b (z := (1/64 : ℝ)) (by norm_num)
  have remainder : R ≤ 3*(1/64 : ℝ)^4 := by dsimp [R,l]; linarith
  exact short_wait_arithmetic d _ l R lo hi (short_laplacian N b target lo hi)
    remainder (by dsimp [R]; ring)

private def reflectSite (N : ℕ) : Site N ≃ Site N where
  toFun x := ⟨N-x.val, by omega⟩
  invFun x := ⟨N-x.val, by omega⟩
  left_inv x := Fin.ext (by have h := x.isLt; dsimp; omega)
  right_inv x := Fin.ext (by have h := x.isLt; dsimp; omega)

private theorem reflected_distance {N : ℕ} (u v : Site N) :
    displacement (reflectSite N u).val (reflectSite N v).val = displacement u.val v.val := by
  have hu := Nat.le_of_lt_succ u.isLt
  have hv := Nat.le_of_lt_succ v.isLt
  unfold displacement reflectSite
  simp only [Equiv.coe_fn_mk, Nat.cast_sub hu, Nat.cast_sub hv]
  rw [show (N : ℝ)-u.val-((N : ℝ)-v.val) = -((u.val : ℝ)-v.val) by ring, abs_neg]

private theorem reflected_generator (N : ℕ) (u v : Site N) :
    generator N (reflectSite N u) (reflectSite N v) = generator N u v := by
  have eq : separation (reflectSite N u) (reflectSite N v) = separation u v := by
    have hu := Nat.le_of_lt_succ u.isLt
    have hv := Nat.le_of_lt_succ v.isLt
    unfold reflectSite separation
    simp only [Equiv.coe_fn_mk, Int.natCast_sub hu, Int.natCast_sub hv]
    rw [show (N : ℤ)-u.val-((N : ℤ)-v.val) = -((u.val : ℤ)-v.val) by ring, abs_neg]
  simp [generator, eq]

theorem reflected_pathPotential (N : ℕ) (b t : Site N) (z : ℝ) :
    pathPotential N (reflectSite N b) (reflectSite N t).val z =
      pathPotential N b t.val z := by
  let e := reflectSite N
  have power (n : ℕ) (u v : Site N) :
      (generator N^n) (e u) (e v) = (generator N^n) u v := by
    induction n generalizing u v with
    | zero => simp [Matrix.one_apply, e.injective.eq_iff]
    | succ n ih =>
      simp only [pow_succ', Matrix.mul_apply]
      rw [← e.sum_comp (fun x => generator N (e u) x * (generator N^n) x (e v))]
      exact Finset.sum_congr rfl (fun j _ => by rw [reflected_generator, ih])
  have amp (u v : Site N) : spectralFlow N z (e u) (e v) = spectralFlow N z u v := by
    simp only [← amplitudeSeries_spectral, amplitudeSeries, power]
  unfold pathPotential
  rw [← e.sum_comp (fun x => Real.sqrt (displacement x.val (e t).val)*‖spectralFlow N z x (e b)‖^2)]
  exact Finset.sum_congr rfl (fun u _ => by rw [reflected_distance, amp])

/-- The feedback wait and contraction in Theorem 3.1 hold on every
finite path from every measured site. -/
noncomputable def feedbackWait (d : ℕ) : ℝ :=
  if d ≤ 15 then 1/64 else (d : ℝ)/4

theorem finite_feedback_contraction (N : ℕ) (b target : Site N) (different : b ≠ target) :
    pathPotential N b target.val (feedbackWait ((b.val : ℤ)-target.val).natAbs) ≤
      (1-(2 : ℝ)^(-(26 : ℤ))) * Real.sqrt (displacement b.val target.val) := by
  let d := ((b.val : ℤ)-target.val).natAbs
  have dpos : 0 < d := Int.natAbs_pos.mpr (by
    intro eq; apply different; apply Fin.ext; omega)
  have exactD : displacement b.val target.val = (d : ℝ) := by
    unfold displacement d
    rw [Int.cast_natAbs]
    push_cast
    rfl
  by_cases short : d ≤ 15
  · rw [feedbackWait, if_pos short]
    exact finite_short_contraction N b target (by rw [exactD]; exact_mod_cast dpos)
      (by rw [exactD]; exact_mod_cast short)
  · rw [feedbackWait, if_neg short, exactD]
    have long : 16 ≤ d := by omega
    have one : (1-1/4096 : ℝ) ≤ 1-(2 : ℝ)^(-(26 : ℤ)) := by norm_num
    have main : pathPotential N b target.val ((d : ℝ)/4) ≤ (1-1/4096)*Real.sqrt d := by
      by_cases right : b.val ≤ target.val
      · have eq : b.val + d = target.val := by unfold d; omega
        have bound := finite_long_contraction N b d long (eq ▸ Nat.le_of_lt_succ target.isLt)
        rwa [eq] at bound
      · let e := reflectSite N
        have eq : (e b).val + d = (e target).val := by
          dsimp [e, reflectSite, d]
          have hb := b.isLt
          have ht := target.isLt
          omega
        have bound := finite_long_contraction N (e b) d long
          (eq ▸ Nat.le_of_lt_succ (e target).isLt)
        rw [eq, reflected_pathPotential] at bound
        exact bound
    exact main.trans (mul_le_mul_of_nonneg_right one (Real.sqrt_nonneg _))

end QuantumPath
