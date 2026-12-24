import SmoothEntropyRelease.RobustSampler
import SmoothEntropyRelease.CountingQueries

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

abbrev AffineSeed (N i : ℕ) := (Fin i → Fin N → F₂) × BitStrings i

def affineHash {N i : ℕ} (s : AffineSeed N i) (x : BitStrings N) : BitStrings i :=
  fun j => (∑ k, s.1 j k * x k) + s.2 j

private def affineEval {N i : ℕ} (x : BitStrings N) : AffineSeed N i →ₗ[F₂] BitStrings i where
  toFun s := affineHash s x
  map_add' a b := by
    funext j
    simp only [affineHash, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' c a := by
    funext j
    simp only [affineHash, Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum, ← mul_add]

private theorem affine_pair_surjective {N i : ℕ} {x y : BitStrings N} (hne : x ≠ y) :
    Function.Surjective ((affineEval (i := i) x).prod (affineEval y)) := by
  have hx : ∃ k, x k - y k ≠ 0 := by
    by_contra! he
    exact hne (funext fun k => sub_eq_zero.mp (he k))
  obtain ⟨k, hk⟩ := hx
  rintro ⟨u, v⟩
  let A (j : Fin i) : Fin N → F₂ := Pi.single k ((u j - v j) / (x k - y k))
  let b (j : Fin i) : F₂ := v j - ∑ l, A j l * y l
  have mul_sub_dot (j : Fin i) :
      (∑ l, A j l * x l) - (∑ l, A j l * y l) = u j - v j := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [sum_eq_single k]
    · simp [A, hk]
    · intro j _ hj
      simp [A, Pi.single_apply, hj]
    · simp
  refine ⟨(A, b), Prod.ext ?_ ?_⟩
  · funext j
    change (∑ l, A j l * x l) + b j = u j
    have e := mul_sub_dot j
    dsimp [b]
    linear_combination e
  · funext j
    change (∑ l, A j l * y l) + b j = v j
    dsimp [b]
    abel

private theorem uniform_linear_output {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module F₂ V] [Module F₂ W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (f : V →ₗ[F₂] W) (surj : Function.Surjective f) (y : W) :
    pushLaw f (uniformLaw V) y = uniformHeight W := by
  have he (z : W) : fiberCount f z = fiberCount f y := by
    simpa [Fintype.card_subtype, fiberCount] using equal_linear_fibers f surj z y
  have h := total_fiber_counts f
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at h
  have h' : (Fintype.card W : ℝ) * (fiberCount f y : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h
  unfold pushLaw uniformLaw uniformHeight
  rw [← sum_filter]
  have hV : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hW : (Fintype.card W : ℝ) ≠ 0 := by positivity
  simp only [sum_const, nsmul_eq_mul]
  change (fiberCount f y : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 / (Fintype.card W : ℝ)
  field_simp
  nlinarith only [h']

theorem affine_hash_uniform {N i : ℕ} (x : BitStrings N) (y : BitStrings i) :
    pushLaw (fun s : AffineSeed N i => affineHash s x) (uniformLaw _) y =
      uniformHeight (BitStrings i) := by
  apply uniform_linear_output (affineEval x)
  intro z
  exact ⟨(0, z), by funext j; simp [affineEval, affineHash]⟩

theorem affine_hash_pair_uniform {N i : ℕ} {x y : BitStrings N} (h : x ≠ y)
    (u v : BitStrings i) :
    pushLaw (fun s : AffineSeed N i => (affineHash s x, affineHash s y)) (uniformLaw _) (u, v) =
      uniformHeight (BitStrings i) ^ 2 := by
  have he := uniform_linear_output ((affineEval x).prod (affineEval y)) (affine_pair_surjective h) (u, v)
  simpa [uniformHeight, Fintype.card_prod, Nat.cast_mul, pow_two, one_div_mul_one_div] using he

def hashFiberCount {N i : ℕ} (A : Finset (BitStrings N)) (s : AffineSeed N i) : ℕ :=
  (A.filter fun x => affineHash s x = 0).card

/-- The exact first and second centered moments for a hashed fiber.
The off-diagonal contributions cancel because affine images of
distinct inputs are pairwise uniform. -/
theorem hash_fiber_moments {N i : ℕ} (A : Finset (BitStrings N)) :
    let μ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ i
    (∑ s : AffineSeed N i, uniformLaw _ s * hashFiberCount A s) = μ ∧
      (∑ s : AffineSeed N i, uniformLaw _ s * ((hashFiberCount A s : ℝ) - μ) ^ 2) =
        μ * (1 - 1 / (2 : ℝ) ^ i) := by
  intro μ
  let w := uniformLaw (AffineSeed N i)
  let q : ℝ := 1 / (2 : ℝ) ^ i
  let hit (s : AffineSeed N i) (x : BitStrings N) : ℝ := if affineHash s x = 0 then 1 else 0
  have count (s : AffineSeed N i) : (hashFiberCount A s : ℝ) = ∑ x ∈ A, hit s x := by
    simp [hashFiberCount, card_filter, hit, Nat.cast_sum, Nat.cast_ite]
  have one (x : BitStrings N) : (∑ s, w s * hit s x) = q := by
    simpa [w, hit, pushLaw, q, uniformHeight, BitStrings, F₂, Fintype.card_pi, Nat.cast_pow, mul_ite] using
      affine_hash_uniform (i := i) x 0
  have two (x y : BitStrings N) (hne : x ≠ y) : (∑ s, w s * (hit s x * hit s y)) = q ^ 2 := by
    have he (s : AffineSeed N i) :
        w s * (hit s x * hit s y) =
          if (affineHash s x, affineHash s y) = (0, 0) then w s else 0 := by
      by_cases hx : affineHash s x = 0 <;> by_cases hy : affineHash s y = 0 <;> simp [hit, hx, hy]
    simp_rw [he]
    simpa [pushLaw, w, uniformHeight, q, BitStrings, F₂, Fintype.card_pi, Nat.cast_pow] using
      affine_hash_pair_uniform (i := i) hne 0 0
  have first : (∑ s, w s * hashFiberCount A s) = μ := by
    simp_rw [count, mul_sum]
    rw [sum_comm]
    simp [one, μ, q, div_eq_mul_inv]
  refine ⟨first, ?_⟩
  have term (x y : BitStrings N) :
      (∑ s, w s * (hit s x * hit s y)) = q ^ 2 + if x = y then q - q ^ 2 else 0 := by
    by_cases h : x = y
    · subst y
      have hid (s : AffineSeed N i) : hit s x * hit s x = hit s x := by
        unfold hit
        split <;> norm_num
      simp_rw [hid, one, if_pos rfl]
      ring
    · rw [two x y h, if_neg h, add_zero]
  have second : (∑ s, w s * (hashFiberCount A s : ℝ) ^ 2) =
      ((A.card : ℝ) * q) ^ 2 + (A.card : ℝ) * (q - q ^ 2) := by
    simp_rw [count, pow_two, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (AffineSeed N i))), term]
    have each (x : BitStrings N) (hx : x ∈ A) :
        (∑ y ∈ A, (q * q) + if x = y then q - q * q else 0) =
          (A.card : ℝ) * (q * q) + (q - q * q) := by
      rw [sum_add_distrib]
      simp [hx, eq_comm]
    rw [sum_congr rfl each]
    simp [nsmul_eq_mul]
    ring
  have norm : ∑ s, w s = 1 := (uniformLaw_probability _).2
  have point (s : AffineSeed N i) :
      w s * ((hashFiberCount A s : ℝ) - μ) ^ 2 =
        w s * (hashFiberCount A s : ℝ) ^ 2 - (w s * hashFiberCount A s) * (2 * μ) +
          w s * μ ^ 2 := by ring
  simp_rw [point]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, second, first, norm]
  dsimp [μ, q]
  ring

end
end SmoothEntropyRelease
