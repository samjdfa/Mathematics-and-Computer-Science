import Saf.TableInformation

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]
  [DecidableLE Q]

noncomputable def negativeC (A : RightAction G Q) (D : GainDigraph V E G) : ℚ[X] :=
  normalizedNegative D (fun _ => True) (successOn A D)

private theorem normalized_term (s x N : ℚ) (d j c : ℕ) (hc : 0 < c) :
    (-x) * (((-1:ℚ)^(d+j+(c-1))*N/s^c)*x^(c-1)) =
      (-1:ℚ)^d * ((-1:ℚ)^j * ((-x)/s)^c * N) := by
  obtain ⟨k,rfl⟩ : ∃ k, c = k+1 := ⟨c-1,by omega⟩
  rw [Nat.add_sub_cancel,div_pow,neg_pow,pow_succ (-1 : ℚ) k,pow_succ x k,
      pow_add,pow_add]
  ring

theorem normalized_negative_evaluation (A : RightAction G Q) (D : GainDigraph V E G)
    (allowed : Finset E → Prop) (x : ℚ) :
    (-x) * (normalizedNegative D allowed (successOn A D)).eval x =
      (-1 : ℚ)^(Fintype.card V-1) *
        ∑ J ∈ (Finset.univ : Finset E).powerset.filter allowed,
          (-1 : ℚ)^J.card * ((-x)/(Fintype.card Q : ℚ))^componentsCard D J *
            ((successfulSubsets (successOn A D) J).card : ℚ) := by
  classical
  simp only [normalizedNegative,eval_finset_sum,eval_monomial,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have hpos : 0 < componentsCard D J := Fintype.card_pos_iff.mpr
    ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
  exact normalized_term _ _ _ _ _ _ hpos

/-- Normalization at outer level one, including the polynomial
identity asserting divisibility by the number of colors. -/
theorem C_normalization (A : RightAction G Q) (D : GainDigraph V E G) (x : ℚ) :
    (-x) * (negativeC A D).eval x = (-1 : ℚ)^(Fintype.card V-1) *
      (avoidanceLevels A D ((-x)/(Fintype.card Q : ℚ))).eval 1 := by
  classical
  rw [negativeC,normalized_negative_evaluation]
  simp [avoidanceLevels,levelPolynomial_one]

/-- Normalization at outer level minus one. The sign is exactly
the manuscript's (-1)^n and the selected sets are the dijoins. -/
theorem F_normalization (A : RightAction G Q) (D : GainDigraph V E G) (hD : Connected D) (x : ℚ) :
    (-x) * (negativeF A D).eval x = (-1 : ℚ)^Fintype.card V *
      (avoidanceLevels A D ((-x)/(Fintype.card Q : ℚ))).eval (-1) := by
  classical
  rw [negativeF,normalized_negative_evaluation,avoidanceLevels_neg_one A D hD]
  have hn : 0 < Fintype.card V := Fintype.card_pos
  conv_rhs => rw [show Fintype.card V = (Fintype.card V-1)+1 by omega,pow_succ]
  ring

/-- Translation by a rational constant preserves degree and the top
coefficient, so the leading formula holds at every translated origin. -/
theorem translated_degree_top (p : ℚ[X]) (a : ℚ) (hp : p ≠ 0) :
    (p.comp (X-C a)).natDegree = p.natDegree ∧
      (p.comp (X-C a)).coeff p.natDegree = p.coeff p.natDegree := by
  have hMonic : Monic (X-C a : ℚ[X]) := monic_X_sub_C a
  have hDeg : (X-C a : ℚ[X]).natDegree = 1 := natDegree_X_sub_C a
  have hDeg' : (p.comp (X-C a)).natDegree = p.natDegree := by
    rw [natDegree_comp,hDeg,mul_one]
  refine ⟨hDeg',?_⟩
  rw [← hDeg',← leadingCoeff,leadingCoeff_comp]
  · rw [hMonic.leadingCoeff,one_pow,mul_one,hDeg',leadingCoeff]
  · rw [hDeg]
    decide

theorem F_leading_at_shift (A : RightAction G Q) (D : GainDigraph V E G) (a : ℚ)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (hanti : ∀ e f, D.tail e = D.head f → D.head e ≠ D.tail f) :
    let b := Fintype.card V-1-dijoinNumber D
    ((negativeF A D).comp (X-C a)).natDegree = b ∧
      ((negativeF A D).comp (X-C a)).coeff b =
        (∑ J ∈ (Finset.univ : Finset E).powerset.filter
          (fun J => Dijoin D (↑J) ∧ J.card = dijoinNumber D),
          ((successfulSubsets (successOn A D) J).card : ℚ)) / (Fintype.card Q : ℚ)^(b+1) := by
  classical
  obtain ⟨hdeg,hc⟩ := dijoin_leading A D hloop hsimple hanti
  have hn : negativeF A D ≠ 0 := by
    intro he
    rw [he,coeff_zero] at hc
    obtain ⟨J,hJ,hcard⟩ := dijoinNumber_spec D
    have hF := (dijoin_degree_data D hloop hsimple hanti J hJ hcard).1
    have hcount := forest_success_count A D J hF
    have hPos : 0 < ((successfulSubsets (successOn A D) J).card : ℚ) := by
      have hb : 0 < Fintype.card Q ^ componentsCard D J := pow_pos Fintype.card_pos _
      exact_mod_cast hb.trans_le hcount
    have hMem : J ∈ (Finset.univ : Finset E).powerset.filter
          (fun J => Dijoin D (↑J) ∧ J.card = dijoinNumber D) :=
      Finset.mem_filter.mpr ⟨by simp,hJ,hcard⟩
    have hSum := hPos.trans_le (Finset.single_le_sum (fun a _ => by positivity) hMem)
    have hDiv := div_pos hSum (show 0 < (Fintype.card Q : ℚ)^(Fintype.card V-1-dijoinNumber D+1) by positivity)
    exact hDiv.ne' hc.symm
  obtain ⟨hd,hc'⟩ := translated_degree_top (negativeF A D) a hn
  rw [hdeg] at hd hc'
  exact ⟨hd,hc'.trans hc⟩

end Saf
