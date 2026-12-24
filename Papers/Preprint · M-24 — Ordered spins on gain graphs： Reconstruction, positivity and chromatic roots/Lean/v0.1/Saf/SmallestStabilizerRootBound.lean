import Saf.LeastJoinCoefficientRate
import Saf.RootBounds

open Polynomial
open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def MinimalPointStabilizer (A : RightAction G Q) (x : Q) : Prop :=
  ∀ y, pointStabilizer A y≤pointStabilizer A x → pointStabilizer A x=pointStabilizer A y

theorem minimalPointStabilizer_below (A : RightAction G Q) (x : Q) :
    ∃ y, MinimalPointStabilizer A y ∧ pointStabilizer A y≤pointStabilizer A x := by
  classical
  let S (x : Q) : Finset G := Finset.univ.filter (fun g => g∈pointStabilizer A x)
  have hStrict (a b : Q) (hle : pointStabilizer A a≤pointStabilizer A b)
      (hne : pointStabilizer A b≠pointStabilizer A a) : (S a).card<(S b).card := by
    apply Finset.card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle (Finset.mem_filter.mp hg).2⟩,
      fun he => hne ?_⟩
    ext g
    have h := congrArg (fun T : Finset G => g∈T) he
    simpa [S] using h.symm
  induction hcard : (S x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : MinimalPointStabilizer A x
    · exact ⟨x,hx,le_rfl⟩
    · unfold MinimalPointStabilizer at hx
      push_neg at hx
      obtain ⟨y,hy,hne⟩ := hx
      obtain ⟨z,hz,hzy⟩ := ih (S y).card ((hStrict y x hy hne).trans_eq hcard) y rfl
      exact ⟨z,hz,hzy.trans hy⟩

theorem unique_minimal_kernelSpins_pos (A : RightAction G Q) (q : Q)
    (hUnique : ∀ x, MinimalPointStabilizer A x → pointStabilizer A x=pointStabilizer A q) :
    0<((kernelSpins A).card:ℝ)/Fintype.card Q := by
  classical
  have hle (x) : pointStabilizer A q≤pointStabilizer A x := by
    obtain ⟨y,hy,hle⟩ := minimalPointStabilizer_below A x
    rwa [hUnique y hy] at hle
  have hq := minimal_stabilizer_kernel A q hle
  apply div_pos _ (by positivity)
  exact_mod_cast Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩

theorem realNormalized_antichain_ratio (useDijoins : Bool) (A : RightAction G Q)
    (D : GainDigraph V E G) (hD : Connected D) (hAnti : ∀ x y : Q, x≤y → x=y)
    (j : ℕ) (hj : j<Fintype.card V-1) :
    let P := realNormalized useDijoins A D
    let d := Fintype.card V-1
    (((kernelSpins A).card:ℝ)/Fintype.card Q)*(j+1)*P.coeff (j+1)≤
      ((d:ℝ)-j)*P.coeff j := by
  have hCast : (((Fintype.card V-1)-j:ℕ):ℝ)=((Fintype.card V-1:ℕ):ℝ)-j :=
    Nat.cast_sub hj.le
  cases useDijoins
  · simpa [realNormalized,negativeC,hCast] using antichain_neighboring_coefficients D hD A hAnti
      (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => Iff.rfl) j hj
  · simpa [realNormalized,negativeF,hCast] using antichain_neighboring_coefficients D hD A hAnti
      (fun J => Dijoin D (↑J)) (fun J e h U hU => by
        obtain ⟨f,hf,ht,hh⟩ := h U hU
        exact ⟨f,Finset.mem_insert_of_mem hf,ht,hh⟩)
      (fun J e h => toggle_dijoin D J e h) j hj

theorem normalized_coeff_vanish_past_order (A : RightAction G Q) (D : GainDigraph V E G)
    (allowed : Finset E → Prop)
    (hToggle : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (i : ℕ) (hi : Fintype.card V-1<i) :
    ((normalizedNegative D allowed (successOn A D)).map (Rat.castHom ℝ)).coeff i=0 := by
  classical
  rw [normalized_forest_polynomial D A allowed hToggle,finset_sum_coeff]
  exact Finset.sum_eq_zero (fun J _ => by
    simp [coeff_C_mul_X_pow,show Fintype.card V-1-J.card≠i by omega])

theorem realNormalized_sum_range (useDijoins : Bool) (A : RightAction G Q)
    (D : GainDigraph V E G) :
    realNormalized useDijoins A D=∑ j∈Finset.range (Fintype.card V),
      C ((realNormalized useDijoins A D).coeff j)*X^j := by
  classical
  ext i
  rw [finset_sum_coeff]
  by_cases hi : i<Fintype.card V
  · rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul_X_pow]
    · exact fun j _ h => by simp [coeff_C_mul_X_pow,h]
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · have h : Fintype.card V-1<i := by
      have hn := Fintype.card_pos (α := V)
      omega
    have hz : (realNormalized useDijoins A D).coeff i=0 := by
      cases useDijoins
      · exact normalized_coeff_vanish_past_order A D _ (fun _ _ _ => Iff.rfl) i h
      · exact normalized_coeff_vanish_past_order A D _ (fun J e h => toggle_dijoin D J e h) i h
    rw [hz]
    exact (Finset.sum_eq_zero (fun j hj => by
      have hne : j≠i := fun he => hi (he ▸ Finset.mem_range.mp hj)
      simp [coeff_C_mul_X_pow,hne])).symm

theorem realNormalized_eval₂_as_evaluations (useDijoins : Bool) (A : RightAction G Q)
    (D : GainDigraph V E G) (z : ℂ) :
    (realNormalized useDijoins A D).eval₂ (algebraMap ℝ ℂ) z =
      RootBounds.evaluations (realNormalized useDijoins A D).coeff (Fintype.card V-1) z := by
  conv_lhs => rw [realNormalized_sum_range]
  have h : Fintype.card V-1+1=Fintype.card V := by
    have hp := Fintype.card_pos (α := V)
    omega
  simp [RootBounds.evaluations,h,eval₂_finset_sum]

/-- In the single-minimal-stabilizer case the whole complex
open disk of radius θ/(n-1) is root-free for both polynomials. -/
theorem smallest_stabilizer_root_disk (useDijoins : Bool) (A : RightAction G Q)
    (D : GainDigraph V E G) (hD : Connected D) (hLoop : ∀ e, D.tail e≠D.head e)
    (hAnti : ∀ x y : Q, x≤y → x=y) (q : Q)
    (hUnique : ∀ x, MinimalPointStabilizer A x → pointStabilizer A x=pointStabilizer A q)
    (hd : 0<Fintype.card V-1) (z : ℂ)
    (hz : ‖z‖ < (((kernelSpins A).card:ℝ)/Fintype.card Q)/((Fintype.card V-1:ℕ):ℝ)) :
    (realNormalized useDijoins A D).eval₂ (algebraMap ℝ ℂ) (-z)≠0 := by
  rw [realNormalized_eval₂_as_evaluations]
  exact RootBounds.ratio_excludes_disk _ _ _ hd (unique_minimal_kernelSpins_pos A q hUnique)
    (realNormalized_constant_pos useDijoins A D hD hLoop)
    (fun j _ => (realNormalized_coeff_nonneg useDijoins A D j).elim le_of_lt (fun h => h.symm.le))
    (fun j hj => realNormalized_antichain_ratio useDijoins A D hD hAnti j hj) (-z)
    (by simpa using hz)

end Saf
