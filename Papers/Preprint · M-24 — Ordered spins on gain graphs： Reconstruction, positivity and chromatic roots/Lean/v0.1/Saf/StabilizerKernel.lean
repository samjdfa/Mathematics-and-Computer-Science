import Saf.StabilizerMoments

open scoped BigOperators
open Submodule Module

namespace Saf

variable {r : ℕ}

noncomputable def chainBasisFn (p : Fin r → ℝ) (j i : Fin r) : ℝ :=
  if j.val=0 then 1 else chainMode p j i

noncomputable def chainInner (p f g : Fin r → ℝ) : ℝ :=
  ∑ i, p i*f i*g i

noncomputable def chainInnerMap (p g : Fin r → ℝ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun f := chainInner p f g
  map_add' f h := by
    unfold chainInner
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by change _*(_+_)*_=_; ring)
  map_smul' a f := by
    unfold chainInner
    rw [smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by change _*(_*_)*_=_; ring)

noncomputable def chainNormSq (p : Fin r → ℝ) (j : Fin r) : ℝ :=
  chainInner p (chainBasisFn p j) (chainBasisFn p j)

theorem chainInner_comm (p f g : Fin r → ℝ) : chainInner p f g=chainInner p g f := by
  unfold chainInner
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem chainNormSq_const (p : Fin r → ℝ) (hp : (∑ i, p i)=1)
    (j : Fin r) (hj : j.val=0) : chainNormSq p j=1 := by
  simpa [chainNormSq,chainInner,chainBasisFn,hj] using hp

theorem chainNormSq_positive (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (j : Fin r) :
    0<chainNormSq p j := by
  by_cases hj : j.val=0
  · have h := Finset.single_le_sum (fun i (_ : i∈Finset.univ) => (hp i).le) (Finset.mem_univ j)
    simpa [chainNormSq,chainInner,chainBasisFn,hj] using (hp j).trans_le h
  · have h := chainMode_norm p hp j (Nat.pos_of_ne_zero hj)
    unfold chainNormSq chainInner
    simp only [chainBasisFn,if_neg hj,pow_two] at h ⊢
    simpa [mul_assoc] using h

theorem chainBasis_inner (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (j k : Fin r) :
    chainInner p (chainBasisFn p j) (chainBasisFn p k) =
      if j=k then chainNormSq p k else 0 := by
  classical
  by_cases he : j=k
  · subst k
    simp [chainNormSq]
  · rw [if_neg he]
    have ordered (a b : Fin r) (hab : a<b) :
        chainInner p (chainBasisFn p a) (chainBasisFn p b)=0 := by
      have hb : b.val≠0 := by have := show a.val<b.val from hab; omega
      by_cases ha : a.val=0
      · simpa [chainInner,chainBasisFn,ha,hb] using chainMode_mean_zero p b (hp b).ne'
      · simpa [chainInner,chainBasisFn,ha,hb,mul_assoc] using chainMode_orthogonal p hab (hp a).ne'
    rcases lt_or_gt_of_ne he with h|h
    · exact ordered j k h
    · rw [chainInner_comm]
      exact ordered k j h

theorem chainBasis_linearIndependent (p : Fin r → ℝ) (hp : ∀ i, 0<p i) :
    LinearIndependent ℝ (chainBasisFn p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h j
  have hPair := congrArg (chainInnerMap p (chainBasisFn p j)) h
  rw [map_sum,map_zero] at hPair
  simp_rw [map_smul] at hPair
  change (∑ i, c i*chainInner p (chainBasisFn p i) (chainBasisFn p j))=0 at hPair
  simp_rw [chainBasis_inner p hp] at hPair
  have hAt : (∑ i, c i*(if i=j then chainNormSq p j else 0))=c j*chainNormSq p j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [hAt] at hPair
  exact (mul_eq_zero.mp hPair).resolve_right (chainNormSq_positive p hp j).ne'

theorem chainBasis_spans (p : Fin r → ℝ) (hp : ∀ i, 0<p i) :
    span ℝ (Set.range (chainBasisFn p))=⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,finrank_span_eq_card (chainBasis_linearIndependent p hp),Module.finrank_pi]
  simp

theorem chainBasis_reconstruct (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (f : Fin r → ℝ) :
    (∑ j, (chainInner p f (chainBasisFn p j)/chainNormSq p j) • chainBasisFn p j)=f := by
  classical
  let a := f-∑ j, (chainInner p f (chainBasisFn p j)/chainNormSq p j) • chainBasisFn p j
  have hOrtho (j : Fin r) : chainInner p a (chainBasisFn p j)=0 := by
    change chainInnerMap p (chainBasisFn p j) a=0
    unfold a
    rw [map_sub,map_sum]
    simp_rw [map_smul]
    change chainInner p f (chainBasisFn p j) -
      (∑ i, (chainInner p f (chainBasisFn p i)/chainNormSq p i)*
        chainInner p (chainBasisFn p i) (chainBasisFn p j))=0
    simp_rw [chainBasis_inner p hp]
    rw [Finset.sum_eq_single j]
    · simp [div_mul_cancel₀ _ (chainNormSq_positive p hp j).ne']
    · intro i _ h
      simp [h]
    · simp
  have hKernel : span ℝ (Set.range (chainBasisFn p))≤LinearMap.ker (chainInnerMap p a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (chainInner_comm p (chainBasisFn p j) a).trans (hOrtho j)
  rw [chainBasis_spans p hp] at hKernel
  have ha : chainInner p a a=0 := hKernel (show a∈(⊤ : Submodule ℝ (Fin r → ℝ)) from trivial)
  have hZero (j : Fin r) : a j=0 := by
    have hl := Finset.single_le_sum (fun i (_ : i∈Finset.univ) =>
      show 0≤p i*a i*a i by rw [mul_assoc]; exact mul_nonneg (hp i).le (mul_self_nonneg _))
      (Finset.mem_univ j)
    change p j*a j*a j≤chainInner p a a at hl
    rw [ha,mul_assoc] at hl
    by_contra hn
    exact (not_lt_of_ge hl) (mul_pos (hp j) (mul_self_pos.mpr hn))
  have he : a=0 := funext hZero
  exact (sub_eq_zero.mp he).symm

noncomputable def normalizedChainFn (p : Fin r → ℝ) (j i : Fin r) : ℝ :=
  chainBasisFn p j i/Real.sqrt (chainNormSq p j)

theorem chain_delta_expansion (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (i k : Fin r) :
    (if i=k then 1/p i else 0)=∑ j : Fin r, normalizedChainFn p j i*normalizedChainFn p j k := by
  classical
  let delta (x : Fin r) : ℝ := if x=k then 1/p x else 0
  have hDelta (j : Fin r) : chainInner p delta (chainBasisFn p j)=chainBasisFn p j k := by
    unfold chainInner
    rw [Finset.sum_eq_single k]
    · simp [delta,(hp k).ne']
    · intro b _ hb
      simp [delta,hb]
    · simp
  have h := congrFun (chainBasis_reconstruct p hp delta) i
  change _ = delta i at h
  rw [← h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hDelta]
  apply Finset.sum_congr rfl
  intro j _
  unfold normalizedChainFn
  rw [div_mul_div_comm,← sq,Real.sq_sqrt (chainNormSq_positive p hp j).le]
  ring

theorem chain_delta_const_split (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (hSum : (∑ i, p i)=1)
    (i k : Fin r) :
    (if i=k then 1/p i else 0)=1+
      ∑ j∈Finset.univ.filter (fun j : Fin r => 0<j.val), normalizedChainFn p j i*normalizedChainFn p j k := by
  classical
  let j₀ : Fin r := ⟨0,by have := i.isLt; omega⟩
  have hz : (Finset.univ : Finset (Fin r)).filter (fun j => 0<j.val)=Finset.univ.erase j₀ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact ⟨fun h he => by subst j; exact Nat.lt_irrefl 0 h,
      fun h => Nat.pos_of_ne_zero (fun he => h (Fin.ext he))⟩
  have ho (x : Fin r) : normalizedChainFn p j₀ x=1 := by
    simp [normalizedChainFn,chainNormSq_const p hSum j₀ rfl,chainBasisFn,j₀]
  rw [chain_delta_expansion p hp,hz,← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),ho,ho]
  ring

/-- Positive normalization preserves the prefix mixed moments. -/
theorem normalizedChain_mixed_prefix (p : Fin r → ℝ) (hp : ∀ i, 0<p i)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix p j.val≤p j) (b : ℕ)
    (js : List (Fin r)) (hLevels : ∀ j∈js, 0<j.val) :
    0≤∑ i∈Finset.univ.filter (fun i : Fin r => i.val<b),
      p i*(js.map (fun j => normalizedChainFn p j i)).prod := by
  classical
  let D := (js.map (fun j => (Real.sqrt (chainNormSq p j))⁻¹)).prod
  have prod_eq (i : Fin r) :
      (js.map (fun j => normalizedChainFn p j i)).prod =
        D*(js.map (fun j => chainMode p j i)).prod := by
    unfold D
    induction js with
    | nil => simp
    | cons j js ih =>
      have hj := hLevels j List.mem_cons_self
      have hi := ih (fun s hs => hLevels s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons,List.prod_cons,hi,normalizedChainFn,chainBasisFn,
        if_neg (Nat.ne_of_gt hj),div_eq_mul_inv]
      ring
  simp_rw [prod_eq,show ∀ x y : ℝ, x*(D*y)=D*(x*y) by intro x y; ring,← Finset.mul_sum]
  have hD : 0≤D := by
    unfold D
    induction js with
    | nil => simp
    | cons j js ih =>
      have h := ih (fun k hk => hLevels k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons,List.prod_cons]
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) h
  exact mul_nonneg hD (chainMode_mixed_prefix p hp hMass b js hLevels)

end Saf
