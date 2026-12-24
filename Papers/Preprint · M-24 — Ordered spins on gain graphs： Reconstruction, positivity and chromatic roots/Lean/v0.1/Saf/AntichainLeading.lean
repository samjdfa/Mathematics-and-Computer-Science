import Saf.NormalizedAvoidance

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

theorem antichain_forest_count (A : RightAction G Q) (D : GainDigraph V E G)
    (antichain : ∀ a b : Q, a ≤ b → a = b) (J : Finset E) (hJ : SpanningForest D J) :
    (successfulSubsets (successOn A D) J).card = (Fintype.card Q)^componentsCard D J := by
  classical
  let e : successfulSubsets (successOn A D) J ≃ {b : V → Q // EqualTransport A D J b} :=
    Equiv.subtypeEquivRight (by
      intro b
      simp only [successfulSubsets,successOn,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.subset_iff,EqualTransport]
      constructor <;> intro h g hg
      · exact antichain _ _ (h hg)
      · exact (h g hg).le)
  have hc := Fintype.card_congr (e.trans (forestSpinEquiv A D J hJ))
  simpa [componentsCard] using hc

/-- For antichains, the leading coefficient is the number of
minimum dijoins, without an action or balance hypothesis. -/
theorem antichain_leading (A : RightAction G Q) (D : GainDigraph V E G)
    (antichain : ∀ a b : Q, a ≤ b → a = b)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (hanti : ∀ e f, D.tail e = D.head f → D.head e ≠ D.tail f) :
    (negativeF A D).leadingCoeff =
      (((Finset.univ : Finset E).powerset.filter
        (fun J => Dijoin D (↑J) ∧ J.card = dijoinNumber D)).card : ℚ) := by
  classical
  obtain ⟨hdeg,hc⟩ := dijoin_leading A D hloop hsimple hanti
  let b := Fintype.card V-1-dijoinNumber D
  change (negativeF A D).coeff (negativeF A D).natDegree = _
  rw [hdeg,hc]
  have hterm (J : Finset E) (hJ : Dijoin D (↑J)) (hN : J.card = dijoinNumber D) :
      ((successfulSubsets (successOn A D) J).card : ℚ) = (Fintype.card Q : ℚ)^(b+1) := by
    obtain ⟨hF,hB,_⟩ := dijoin_degree_data D hloop hsimple hanti J hJ hN
    rw [antichain_forest_count A D antichain J hF,hB,Nat.cast_pow]
  rw [Finset.sum_congr rfl (fun J hJ =>
    hterm J (Finset.mem_filter.mp hJ).2.1 (Finset.mem_filter.mp hJ).2.2)]
  rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel_right₀]
  positivity

end Saf
