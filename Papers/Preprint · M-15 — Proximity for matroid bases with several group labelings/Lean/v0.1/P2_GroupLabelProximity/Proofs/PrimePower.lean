import P2_GroupLabelProximity.Proofs.Cyclic
import P2_GroupLabelProximity.Proofs.Optimal

namespace BasisExchange.P2

open Finset

/-- The finite quotient step after decomposition into cyclic prime-power
factors. A nonzero element has a nonzero coordinate, and projecting onto
that coordinate cannot increase the order. -/
theorem separate_in_prime_power_factor {A ι : Type} [Fintype A] [AddCommGroup A]
    [Fintype ι] {p e : ι → ℕ} (prime : ∀ i, Nat.Prime (p i)) (exp : ∀ i, 0 < e i)
    (factor : A ≃+ (∀ i, ZMod (p i ^ e i))) (x : A) (hx : x ≠ 0) :
    ∃ m : ℕ, (∃ q a, Nat.Prime q ∧ 0 < a ∧ m = q ^ a) ∧
      m ≤ Fintype.card A ∧ ∃ φ : A →+ ZMod m, φ x ≠ 0 := by
  classical
  have witness : ∃ i, factor x i ≠ 0 := by
    by_contra! no
    apply hx
    apply factor.injective
    rw [map_zero]
    funext i
    exact no i
  obtain ⟨i, hi⟩ := witness
  let m := p i ^ e i
  let φ : A →+ ZMod m :=
    { toFun := fun a => factor a i
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have onto : Function.Surjective φ := by
    intro y
    let f : ∀ j, ZMod (p j ^ e j) := Function.update 0 i y
    refine ⟨factor.symm f, ?_⟩
    change factor (factor.symm f) i = y
    rw [factor.apply_symm_apply]
    exact Function.update_self _ _ _
  haveI : NeZero m := ⟨pow_ne_zero _ (prime i).ne_zero⟩
  have card := Fintype.card_le_of_surjective φ onto
  refine ⟨m, ⟨p i, e i, prime i, exp i, rfl⟩, ?_, φ, hi⟩
  first | simpa [ZMod.card] using card | exact?

/-- Compose the quotient projection with a component detecting the image
of the incidence vector. This is the termination of the in-span case. -/
theorem lift_finite_quotient_separator {E A ι : Type}
    [AddCommGroup A] [Fintype A] [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (π : (E → ℤ) →+ A) (v : E → ℤ)
    (kernel : ∀ x ∈ L, π x = 0) (outside : π v ≠ 0)
    {p e : ι → ℕ} (prime : ∀ i, Nat.Prime (p i)) (exp : ∀ i, 0 < e i)
    (factor : A ≃+ (∀ i, ZMod (p i ^ e i))) (D : ℕ) (index : Fintype.card A ≤ D) :
    ∃ m : ℕ, (∃ q a, Nat.Prime q ∧ 0 < a ∧ m = q ^ a) ∧ m ≤ D ∧
      ∃ φ : (E → ℤ) →+ ZMod m, (∀ x ∈ L, φ x = 0) ∧ φ v ≠ 0 := by
  obtain ⟨m, power, order, proj, nonzero⟩ :=
    separate_in_prime_power_factor prime exp factor (π v) outside
  exact ⟨m, power, order.trans index, proj.comp π,
    fun x hx => by change proj (π x) = 0; rw [kernel x hx, map_zero], nonzero⟩

/-- Turn bounded cyclic separators for the integer spans into the labels
of Theorem 5.2(iii), still with zero as every forbidden value. -/
theorem labels_of_bounded_separators {k r : ℕ} (certificate : SpanCertificate k r)
    (separate : letI := certificate.finite; letI := certificate.eqE
      ∀ i, ∃ m : ℕ, (∃ q a, Nat.Prime q ∧ 0 < a ∧ m = q ^ a) ∧ m ≤ 2 * r ^ r ∧
        ∃ φ : (certificate.E → ℤ) →+ ZMod m,
          (∀ x ∈ colorSpan certificate.color i, φ x = 0) ∧ φ (incidence certificate.B) ≠ 0) :
    letI := certificate.finite
    letI := certificate.eqE
    ∃ (m : Fin k → ℕ) (ψ : certificate.E → (i : Fin k) → ZMod (m i)),
      (∀ i, (∃ q a, Nat.Prime q ∧ 0 < a ∧ m i = q ^ a) ∧ m i ≤ 2 * r ^ r) ∧
        Feasible certificate.matroid univ ψ 0 certificate.B ∧
        ∀ T, Feasible certificate.matroid univ ψ 0 T → T = certificate.B := by
  classical
  letI := certificate.finite
  letI := certificate.eqE
  choose m primePower bound φ kernel outside using separate
  let ψ := fun x i => φ i (incidence ({x} : Finset certificate.E))
  have eq (T : Finset certificate.E) (i : Fin k) :
      (∑ e ∈ T, ψ e i) = φ i (incidence T) := by
    rw [← incidence_as_sum T, map_sum]
    rfl
  refine ⟨m, ψ, fun i => ⟨primePower i, bound i⟩,
    ⟨certificate.B_base, ?_⟩, ?_⟩
  · intro i _ fail
    rw [eq] at fail
    exact outside i fail
  · intro T ok
    by_contra ne
    let t : OtherBasis certificate.matroid certificate.B := ⟨T, ok.1, ne⟩
    let i := certificate.color t
    have mem : incidence T ∈ colorSpan certificate.color i :=
      Submodule.subset_span ⟨T, ⟨t, rfl, rfl⟩, rfl⟩
    exact ok.2 i (mem_univ _) ((eq T i).trans (kernel i _ mem))

/-- A bounded-prime-power example of Theorem 5.2(iii). -/
structure CyclicCertificate (k r : ℕ) where
  E : Type
  finite : Fintype E
  eqE : DecidableEq E
  matroid : Matroid E
  modulus : Fin k → ℕ
  prime_power : ∀ i, ∃ q a, Nat.Prime q ∧ 0 < a ∧ modulus i = q ^ a
  order_bound : ∀ i, modulus i ≤ 2 * r ^ r
  labels : E → (i : Fin k) → ZMod (modulus i)
  A B : Finset E
  rank : A.card = r
  pair : letI := eqE; UniquePair matroid univ labels 0 A B

/-- The last implication in Theorem 5.2 uses the actual cyclic instance
as a witness against every smaller distance. -/
theorem dStar_ge_of_cyclic {k r : ℕ} (hk : 0 < k) (certificate : CyclicCertificate k r) :
    r ≤ dStar k hk := by
  letI := certificate.finite
  letI := certificate.eqE
  let p : ProximityInstance k :=
    ⟨certificate.E, certificate.finite, certificate.eqE, (fun i => ZMod (certificate.modulus i)),
      inferInstance, certificate.matroid, certificate.labels, 0, certificate.A,
      certificate.pair.first_base, ⟨certificate.B, certificate.pair.feasible⟩⟩
  obtain ⟨B, feasible, near⟩ := universal_dStar k hk p
  change Feasible certificate.matroid univ certificate.labels 0 B at feasible
  change (certificate.A \ B).card ≤ dStar k hk at near
  rw [certificate.pair.unique B feasible, sdiff_eq_self_of_disjoint certificate.pair.disjoint,
    certificate.rank] at near
  exact near

theorem cyclic_certificate_of_separators {k r : ℕ} (c : SpanCertificate k r)
    (separate : letI := c.finite; letI := c.eqE
      ∀ i, ∃ m : ℕ, (∃ q a, Nat.Prime q ∧ 0 < a ∧ m = q ^ a) ∧ m ≤ 2 * r ^ r ∧
        ∃ φ : (c.E → ℤ) →+ ZMod m,
          (∀ x ∈ colorSpan c.color i, φ x = 0) ∧ φ (incidence c.B) ≠ 0) :
    Nonempty (CyclicCertificate k r) := by
  letI := c.finite
  letI := c.eqE
  obtain ⟨m, ψ, powers, ok, unique⟩ := labels_of_bounded_separators c separate
  exact ⟨⟨c.E, c.finite, c.eqE, c.matroid, m, fun i => (powers i).1,
    fun i => (powers i).2, ψ, c.A, c.B, c.rank,
    ⟨c.disjoint, c.ground, c.A_base, ok, unique⟩⟩⟩

end BasisExchange.P2
