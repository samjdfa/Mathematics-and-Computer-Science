import Saf.FullRowCoefficient

open scoped BigOperators

namespace Saf.Scalar

variable {V E G : Type*} [Group G] [Fintype G] [Fintype V] [Fintype E] {L : ℕ}

/-- The manuscript's homogeneous polynomial for one component. -/
noncomputable def componentPolynomial (D : GainDigraph V E G) (L p : ℕ) :
    MvPolynomial (RowType L G) (ZMod p) :=
  ∑ f : RowEncoding D L, MvPolynomial.monomial f.monomial 1

theorem componentPolynomial_coeff (D : GainDigraph V E G) (p : ℕ)
    (a : RowType L G →₀ ℕ) :
    MvPolynomial.coeff a (componentPolynomial D L p) =
      (Nat.card {f : RowEncoding D L // f.monomial = a} : ZMod p) := by
  classical
  letI : Fintype {f : RowEncoding D L // f.monomial = a} := Fintype.ofFinite _
  unfold componentPolynomial
  rw [MvPolynomial.coeff_sum,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [MvPolynomial.coeff_monomial,Finset.card_eq_sum_ones,Finset.sum_filter,eq_comm]

theorem componentPolynomial_top_coeff (D : GainDigraph V E G) (p : ℕ)
    (hp : p.Prime) (hq : Fintype.card G < p) (hv : Fintype.card V < p)
    (hD : RowEncoding.NoIsolates D) (hSimple : SimpleArcs D)
    (f : RowEncoding D L) (hf : Function.Injective f.row) :
    MvPolynomial.coeff f.monomial (componentPolynomial D L p) ≠ 0 := by
  rw [componentPolynomial_coeff]
  exact f.fullRowCoefficient_ne_zero hf hD hSimple p hp hq hv

theorem monomial_row_bound (D : GainDigraph V E G) (hD : RowEncoding.NoIsolates D)
    (f : RowEncoding D L) : (RowEncoding.usedRows f.monomial).card ≤ Fintype.card V := by
  classical
  rw [f.usedRows_eq hD]
  exact Finset.card_image_le.trans (by simp)

/-- The maximal-row monomial of a component cannot occur in a
component on fewer vertices or an inequivalent component of the
same order. -/
theorem componentPolynomial_top_exclusive {V' E' : Type*} [Fintype V'] [Fintype E']
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G)
    (hD : RowEncoding.NoIsolates D) (hD' : RowEncoding.NoIsolates D')
    (hSize : Fintype.card V' ≤ Fintype.card V)
    (hDifferent : ¬ ∃ (φ : V ≃ V') (ψ : E ≃ E') (η : V → G),
      ∀ e, D'.tail (ψ e) = φ (D.tail e) ∧ D'.head (ψ e) = φ (D.head e) ∧
        D'.gain (ψ e) = (η (D.tail e))⁻¹*D.gain e*η (D.head e))
    (f : RowEncoding D L) (hf : Function.Injective f.row) (p : ℕ) :
    MvPolynomial.coeff f.monomial (componentPolynomial D' L p) = 0 := by
  classical
  have he : IsEmpty {g : RowEncoding D' L // g.monomial = f.monomial} := ⟨fun g => by
    have hCard := (f.maximal_rows_iff hD).mpr hf
    have hcard' := monomial_row_bound D' hD' g.val
    rw [g.property,hCard] at hcard'
    have hFull : (RowEncoding.usedRows g.val.monomial).card = Fintype.card V' := by
      rw [g.property,hCard]
      exact Nat.le_antisymm hcard' hSize
    have hg := (g.val.maximal_rows_iff hD').mp hFull
    exact hDifferent (f.maximal_monomial_switching g.val hD hD' hf hg g.property.symm)⟩
  letI := he
  rw [componentPolynomial_coeff,Nat.card_eq_zero_of_isEmpty,Nat.cast_zero]

/-- The finite list of inequivalent component polynomials has
independent coefficients over F_p. A maximal-order nonzero summand
has a full-row monomial that no other active summand contributes. -/
theorem componentPolynomials_independent {I : Type*} [Fintype I]
    {V E : I → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    (D : ∀ i, GainDigraph (V i) (E i) G) (L p : ℕ) (hp : p.Prime)
    (hq : Fintype.card G < p) (hn : ∀ i, Fintype.card (V i) < p)
    (hD : ∀ i, RowEncoding.NoIsolates (D i)) (hSimple : ∀ i, SimpleArcs (D i))
    (hTopo : ∀ i, ∃ f : RowEncoding (D i) L, Function.Injective f.row)
    (hDifferent : ∀ i j, i ≠ j → ¬ ∃ (φ : V i ≃ V j) (ψ : E i ≃ E j) (η : V i → G),
      ∀ e, (D j).tail (ψ e) = φ ((D i).tail e) ∧ (D j).head (ψ e) = φ ((D i).head e) ∧
        (D j).gain (ψ e) = (η ((D i).tail e))⁻¹*(D i).gain e*η ((D i).head e))
    (c : I → ZMod p) (hc : (∑ i : I, c i • componentPolynomial (D i) L p) = 0) :
    ∀ i, c i = 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  intro j
  by_contra hj
  let active := (Finset.univ : Finset I).filter (fun i => c i ≠ 0)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image active (fun i => Fintype.card (V i))
    (show active.Nonempty from ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)
  obtain ⟨f,hf⟩ := hTopo i
  have hcoef := congrArg (MvPolynomial.coeff f.monomial) hc
  rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single i] at hcoef
  · have hNonzero := componentPolynomial_top_coeff (D i) p hp hq (hn i) (hD i) (hSimple i) f hf
    have hc' : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact (mul_ne_zero hc' hNonzero) (by simpa using hcoef)
  · intro l _ hli
    by_cases h : c l = 0
    · simp [h]
    · have hl : l ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hx := componentPolynomial_top_exclusive (D i) (D l) (hD i) (hD l)
        (hmax l hl) (hDifferent i l hli.symm) f hf p
      simp [hx]
  · simp

end Saf.Scalar
