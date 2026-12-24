import Saf.ScalarIsolates

open scoped BigOperators
open Polynomial

namespace Saf.Scalar.GridPoly

variable {R : Type*} [Field R]

noncomputable def monomial : {n : ℕ} → (Fin n → ℕ) → R → GridPoly R n
  | 0,_,a => a
  | n+1,s,a => Polynomial.monomial (s (Fin.last n)) (monomial (s ∘ Fin.castSucc) a)

noncomputable def coefficient : {n : ℕ} → (Fin n → ℕ) → GridPoly R n →+ R
  | 0,_ => AddMonoidHom.id R
  | n+1,s => (coefficient (s ∘ Fin.castSucc)).comp (Polynomial.lcoeff _ (s (Fin.last n))).toAddMonoidHom

theorem coefficient_monomial {n : ℕ} (s t : Fin n → ℕ) (a : R) :
    coefficient s (monomial t a) = if s=t then a else 0 := by
  classical
  induction n with
  | zero =>
    have h : s=t := funext (fun i => Fin.elim0 i)
    simp [coefficient,monomial,h]
  | succ n ih =>
    change coefficient (s ∘ Fin.castSucc)
      (Polynomial.monomial (t (Fin.last n)) (monomial (t ∘ Fin.castSucc) a)).coeff
        (s (Fin.last n)) = _
    rw [Polynomial.coeff_monomial]
    by_cases h : t (Fin.last n)=s (Fin.last n)
    · rw [if_pos h,ih]
      have he : s ∘ Fin.castSucc = t ∘ Fin.castSucc ↔ s=t := by
        constructor
        · intro H
          funext i
          exact Fin.lastCases h.symm (fun j => congrFun H j) i
        · exact fun h => h ▸ rfl
      rwa [he]
    · rw [if_neg h,map_zero,if_neg fun he => h (by rw [he])]

theorem degree_monomial {n : ℕ} (s : Fin n → ℕ) (a : R) :
    TotalDegreeLE (monomial s a) (∑ i, s i) := by
  classical
  induction n with
  | zero => trivial
  | succ n ih =>
    intro k hk
    change (Polynomial.monomial (s (Fin.last n)) (monomial (s ∘ Fin.castSucc) a)).coeff k ≠ 0 at hk
    rw [Polynomial.coeff_monomial] at hk
    have he : s (Fin.last n)=k := by by_contra h; simp [h] at hk
    subst k
    refine ⟨Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ _),?_⟩
    change TotalDegreeLE ((Polynomial.monomial (s (Fin.last n)) (monomial (s ∘ Fin.castSucc) a)).coeff
      (s (Fin.last n))) _
    rw [Polynomial.coeff_monomial,if_pos rfl,Fin.sum_univ_castSucc,Nat.add_sub_cancel]
    exact ih _

theorem degree_mono {n : ℕ} {P : GridPoly R n} {d D : ℕ}
    (h : TotalDegreeLE P d) (hle : d ≤ D) : TotalDegreeLE P D := by
  induction n generalizing d D with
  | zero => trivial
  | succ n ih =>
    intro k hk
    obtain ⟨hk',hP⟩ := h k hk
    exact ⟨hk'.trans hle,ih hP (Nat.sub_le_sub_right hle k)⟩

theorem degree_zero (n d : ℕ) : TotalDegreeLE (0 : GridPoly R n) d := by
  cases n with
  | zero => trivial
  | succ n => exact fun k h => (h (Polynomial.coeff_zero k)).elim

theorem degree_add {n : ℕ} (P Q : GridPoly R n) (d : ℕ)
    (hp : TotalDegreeLE P d) (hq : TotalDegreeLE Q d) :
    TotalDegreeLE (P+Q) d := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro k hk
    let A := (P : Polynomial (GridPoly R n)).coeff k
    let B := (Q : Polynomial (GridPoly R n)).coeff k
    change (P+Q : Polynomial (GridPoly R n)).coeff k ≠ 0 at hk
    rw [Polynomial.coeff_add] at hk
    have hK : k ≤ d := by
      by_contra h
      have hA : A=0 := by by_contra ha; exact h (hp k ha).1
      have hB : B=0 := by by_contra hb; exact h (hq k hb).1
      exact hk (by simp [A,B,hA,hB])
    have ha : TotalDegreeLE A (d-k) := by
      by_cases H : A=0
      · rw [H]; exact degree_zero n _
      · exact (hp k H).2
    have hb : TotalDegreeLE B (d-k) := by
      by_cases H : B=0
      · rw [H]; exact degree_zero n _
      · exact (hq k H).2
    refine ⟨hK,?_⟩
    change TotalDegreeLE ((P+Q : Polynomial (GridPoly R n)).coeff k) _
    rw [Polynomial.coeff_add]
    exact ih A B _ ha hb

theorem evaluate_monomial {n : ℕ} (x : Fin n → R) (s : Fin n → ℕ) (a : R) :
    evaluate x (monomial s a) = a*∏ i, (x i)^(s i) := by
  induction n with
  | zero => simp [evaluate,monomial]
  | succ n ih =>
    change Polynomial.eval₂ (evaluate (x ∘ Fin.castSucc)) (x (Fin.last n))
      (Polynomial.monomial (s (Fin.last n)) (monomial (s ∘ Fin.castSucc) a)) = _
    rw [Polynomial.eval₂_monomial,ih,Fin.prod_univ_castSucc,mul_assoc]
    rfl

/-- Coordinates for a finitely supported multivariate polynomial,
defined by its exact monomial list. -/
noncomputable def fromMv (n : ℕ) (P : MvPolynomial (Fin n) R) : GridPoly R n :=
  ∑ s ∈ P.support, monomial s (MvPolynomial.coeff s P)

theorem fromMv_coeff (n : ℕ) (P : MvPolynomial (Fin n) R) (s : Fin n →₀ ℕ) :
    coefficient s (fromMv n P) = MvPolynomial.coeff s P := by
  classical
  unfold fromMv
  rw [map_sum]
  simp_rw [coefficient_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      have h : (s : Fin n → ℕ) ≠ t := fun he => ht (Finsupp.ext (congrFun he.symm))
      simp [h]
    · exact fun H => (H hs).elim
  · rw [show MvPolynomial.coeff s P = 0 from MvPolynomial.notMem_support_iff.mp hs]
    exact Finset.sum_eq_zero (fun t ht => if_neg fun he => hs (Finsupp.ext (congrFun he) ▸ ht))

theorem fromMv_nonzero (n : ℕ) (P : MvPolynomial (Fin n) R) (hn : P ≠ 0) :
    fromMv n P ≠ 0 := by
  intro h
  apply hn
  ext s
  rw [← fromMv_coeff n P s,h,map_zero,MvPolynomial.coeff_zero]

theorem fromMv_degree (n d : ℕ) (P : MvPolynomial (Fin n) R)
    (h : ∀ s ∈ P.support, (∑ i, s i) ≤ d) :
    TotalDegreeLE (fromMv n P) d := by
  classical
  unfold fromMv
  generalize he : P.support = S at h ⊢
  clear he
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact degree_zero _ _
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    exact degree_add _ _ _ (degree_mono (degree_monomial s _) (h s (Finset.mem_insert_self _ _)))
      (ih (fun s hs => h s (Finset.mem_insert_of_mem hs)))

/-- The finite Schwartz–Zippel estimate for the actual multivariate
coefficients, as needed by the scalar trial calculation. -/
theorem mv_grid_bound {Ω : Type*} [Fintype Ω] (x : Ω → R) (hx : Function.Injective x) (n d : ℕ)
    (P : MvPolynomial (Fin n) R) (hP : P ≠ 0)
    (hD : ∀ s ∈ P.support, (∑ i, s i) ≤ d) :
    Fintype.card Ω * Nat.card {a : Fin n → Ω // MvPolynomial.eval (x ∘ a) P = 0} ≤
      d*(Fintype.card Ω)^n := by
  classical
  have he (a : Fin n → Ω) : evaluate (x ∘ a) (fromMv n P) = MvPolynomial.eval (x ∘ a) P := by
    unfold fromMv
    rw [map_sum]
    conv_rhs => rw [← MvPolynomial.sum_monomial_eq P]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [evaluate_monomial,MvPolynomial.eval_monomial]
    congr 1
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  have h := grid_zero_bound x hx n d (fromMv n P) (fromMv_nonzero n P hP) (fromMv_degree n d P hD)
  simpa only [he] using h

end Saf.Scalar.GridPoly
