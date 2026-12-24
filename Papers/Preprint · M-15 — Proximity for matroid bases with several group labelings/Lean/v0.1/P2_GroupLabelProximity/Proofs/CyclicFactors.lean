import P2_GroupLabelProximity.Proofs.PrimePower

namespace BasisExchange.P2

/-- A failed divisibility test is witnessed by one of the prime
powers in the factorization of the modulus. -/
theorem prime_power_obstructs_dvd {m t : ℕ} (hm : m ≠ 0) (fail : ¬ m ∣ t) :
    ∃ p a, Nat.Prime p ∧ 0 < a ∧ p^a ∣ m ∧ ¬ p^a ∣ t := by
  have ht : t ≠ 0 := fun zero => fail (zero ▸ dvd_zero m)
  have criterion : m ∣ t ↔ m.factorization ≤ t.factorization := by
    first | exact Nat.factorization_le_iff_dvd hm ht | exact (Nat.factorization_le_iff_dvd hm ht).symm
  have desc : ∃ p, t.factorization p < m.factorization p := by
    by_contra! all
    exact fail (criterion.mpr all)
  obtain ⟨p, lt⟩ := desc
  let a := m.factorization p
  have apos : 0 < a := (Nat.zero_le _).trans_lt lt
  have prime : Nat.Prime p := by
    by_contra not
    have zero : m.factorization p = 0 := by
      first | exact Nat.factorization_eq_zero_of_not_prime m not | exact?
    omega
  have own : p^a ∣ m := by
    first
    | exact Nat.ordProj_dvd m p
    | exact (Nat.pow_dvd_iff_le_factorization prime hm).mpr le_rfl
    | exact?
  have other : ¬ p^a ∣ t := by
    intro yes
    have le : a ≤ t.factorization p := by
      first | exact (Nat.pow_dvd_iff_le_factorization prime ht).mp yes | exact?
    exact not_lt_of_ge le lt
  exact ⟨p, a, prime, apos, own, other⟩

/-- Reduction along a prime-power divisor detects any nonzero element
of a finite cyclic group. This can also be used with diagonal integer
lattice presentations without refining them to elementary divisors. -/
theorem cyclic_to_prime_power {m : ℕ} [NeZero m] (x : ZMod m) (hx : x ≠ 0) :
    ∃ p a, Nat.Prime p ∧ 0 < a ∧ p^a ∣ m ∧ p^a ≤ m ∧
      ∃ f : ZMod m →+ ZMod (p^a), f x ≠ 0 := by
  have mx : x.val < m := ZMod.val_lt x
  have valnz : x.val ≠ 0 := by
    intro h
    exact hx (ZMod.val_injective m (by simpa using h))
  have ndvd : ¬ m ∣ x.val := fun h =>
    valnz (Nat.eq_zero_of_dvd_of_lt h mx)
  obtain ⟨p, a, prime, apos, d, separates⟩ := prime_power_obstructs_dvd (NeZero.ne m) ndvd
  letI : NeZero (p^a) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let f : ZMod m →+* ZMod (p^a) := ZMod.castHom d _
  have cast : (x.val : ZMod m) = x := ZMod.natCast_zmod_val x
  have nz : f x ≠ 0 := by
    intro zero
    rw [← cast, map_natCast] at zero
    apply separates
    first | exact (ZMod.natCast_eq_zero_iff _ _).mp zero | exact?
  exact ⟨p, a, prime, apos, d, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) d,
    f.toAddMonoidHom, nz⟩

theorem separate_in_cyclic_coordinates {A ι : Type} [Fintype A] [AddCommGroup A]
    [Fintype ι] (m : ι → ℕ) (positive : ∀ i, 0 < m i)
    (factor : A ≃+ (∀ i, ZMod (m i))) (x : A) (hx : x ≠ 0) :
    ∃ p a, Nat.Prime p ∧ 0 < a ∧ p^a ≤ Fintype.card A ∧
      ∃ f : A →+ ZMod (p^a), f x ≠ 0 := by
  classical
  have found : ∃ i, factor x i ≠ 0 := by
    by_contra! no
    apply hx
    apply factor.injective
    rw [map_zero]
    exact funext no
  obtain ⟨i, hi⟩ := found
  letI : NeZero (m i) := ⟨Nat.ne_of_gt (positive i)⟩
  let projection : A →+ ZMod (m i) :=
    { toFun := fun x => factor x i
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have surj : Function.Surjective projection := by
    intro y
    refine ⟨factor.symm (Function.update 0 i y), ?_⟩
    change factor (factor.symm (Function.update 0 i y)) i = y
    simp
  obtain ⟨p, a, prime, apos, _, small, f, detects⟩ := cyclic_to_prime_power (factor x i) hi
  exact ⟨p, a, prime, apos, small.trans (by simpa [ZMod.card] using
    Fintype.card_le_of_surjective projection surj), f.comp projection, detects⟩

end BasisExchange.P2
