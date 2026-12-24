import P2_GroupLabelProximity.Proofs.GramColumns
import P2_GroupLabelProximity.Proofs.GeneratorBasis
import P2_GroupLabelProximity.Proofs.DeterminantIndex
import P2_GroupLabelProximity.Proofs.CyclicExtension

namespace BasisExchange.P2

open Finset
open scoped DirectSum

/-- Extend a character into the cyclic group of order equal to
the quotient order, then reduce to a prime-power divisor. -/
theorem finite_cyclic_detect {A : Type} [Fintype A] [AddCommGroup A] (x : A) (hx : x ≠ 0) :
    ∃ m : ℕ, (∃ p a, Nat.Prime p ∧ 0 < a ∧ m = p ^ a) ∧
      m ≤ Fintype.card A ∧ ∃ f : A →+ ZMod m, f x ≠ 0 := by
  haveI : NeZero (Fintype.card A) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  obtain ⟨f, nonzero⟩ := finite_character_detect x hx
  obtain ⟨p,a,hp,ha,_,bound,g,hit⟩ := cyclic_to_prime_power (f x) nonzero
  exact ⟨p^a,⟨p,a,hp,ha,rfl⟩,bound,g.comp f,hit⟩

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem incidence_rows {n : ℕ} (ground : Finset E) (C : Fin n → Finset E)
    (inside : ∀ j, C j ⊆ ground)
    (independent : ColumnIndependent (K := ℚ) (fun j e => (incidence (C j) e : ℚ))) :
    ∃ rows : Fin n ↪ E, (∀ i, rows i ∈ ground) ∧ n ≤ ground.card ∧
      (fun i j => incidence (C j) (rows i) : IntMatrix n).det ≠ 0 := by
  have cut : ColumnIndependent (K := ℚ)
      (fun j (e : {e // e ∈ ground}) => (incidence (C j) e.val : ℚ)) := by
    intro c vanishes
    apply independent c
    intro e
    by_cases h : e ∈ ground
    · exact vanishes ⟨e, h⟩
    · apply sum_eq_zero
      intro j _
      have no : e ∉ C j := fun he => h (inside j he)
      simp [incidence, no]
  obtain ⟨rows, nonzero⟩ := select_nonzero_minor n _ cut
  let lift : Fin n ↪ E := rows.trans ⟨Subtype.val, Subtype.val_injective⟩
  have width : n ≤ ground.card := by simpa using Fintype.card_le_of_injective rows rows.injective
  refine ⟨lift, fun i => (rows i).property, width, ?_⟩
  intro det
  apply nonzero
  let Z : IntMatrix n := fun i j => incidence (C j) (lift i)
  have cast : (Z.det : ℚ) =
      (fun i j => (incidence (C j) (lift i) : ℚ) : Matrix (Fin n) (Fin n) ℚ).det := by
    first | exact (Int.castRingHom ℚ).map_det Z |
      simp [Matrix.det_apply, Z, Int.cast_sum, Int.cast_prod, Int.cast_mul]
  rw [← cast, show Z.det = 0 from det, Int.cast_zero]

private theorem incidence_hadamard {n : ℕ} (rows : Fin n ↪ E) (C : Fin n → Finset E) :
    (((fun i j => incidence (C j) (rows i) : IntMatrix n).det).natAbs : ℝ) ≤
      ∏ j, Real.sqrt (∑ i, (incidence (C j) (rows i) : ℝ) ^ 2) := by
  let Z : IntMatrix n := fun i j => incidence (C j) (rows i)
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => Z i j
  have cast : (Z.det : ℝ) = A.det := by
    first | exact (Int.castRingHom ℝ).map_det Z |
      simp [Matrix.det_apply, A, Z, Int.cast_sum, Int.cast_prod, Int.cast_mul]
  have abs : (Z.det.natAbs : ℝ) = |(Z.det : ℝ)| := by
    first | exact Int.cast_natAbs _ | exact?
  rw [abs, cast]
  exact hadamard_columns A

/-- The two determinant cases for one color of the span test. -/
theorem bounded_incidence_separator (ground B : Finset E) (r : ℕ)
    (hr : 0 < r) (hB : B.card = r) (subB : B ⊆ ground) (groundSize : ground.card = 2 * r)
    (F : Finset (Finset E)) (family : ∀ T ∈ F, T ⊆ ground ∧ T.card = r)
    (outside : incidence B ∉ Submodule.span ℤ (incidence '' (F : Set (Finset E)))) :
    ∃ m : ℕ, (∃ p a, Nat.Prime p ∧ 0 < a ∧ m = p ^ a) ∧ m ≤ 2 * r ^ r ∧
      ∃ f : (E → ℤ) →+ ZMod m,
        (∀ x ∈ Submodule.span ℤ (incidence '' (F : Set (Finset E))), f x = 0) ∧
        f (incidence B) ≠ 0 := by
  classical
  let generators := incidence '' (F : Set (Finset E))
  let L := Submodule.span ℤ generators
  obtain ⟨n, C, selected, independent, spans⟩ := select_generator_basis F.toList incidence
  have inside (j : Fin n) : C j ∈ F := by simpa using selected j
  have generated : ∀ v ∈ generators, RationallyGenerated (fun j => incidence (C j)) v := by
    rintro v ⟨T, hT, rfl⟩
    exact spans T (by simpa using hT)
  by_cases rational : RationallyGenerated (fun j => incidence (C j)) (incidence B)
  · obtain ⟨rows, _, width, minor⟩ := incidence_rows ground C
      (fun j => (family _ (inside j)).1) independent
    let A : IntMatrix n := fun i j => incidence (C j) (rows i)
    have detQ : IsUnit (fun i j => (A i j : ℚ) : Matrix (Fin n) (Fin n) ℚ).det := by
      apply isUnit_iff_ne_zero.mpr
      have eq : (A.det : ℚ) = (fun i j => (A i j : ℚ) : Matrix (Fin n) (Fin n) ℚ).det := by
        first | exact (Int.castRingHom ℚ).map_det A |
          simp [Matrix.det_apply, Int.cast_sum, Int.cast_prod, Int.cast_mul]
      rw [← eq]
      exact_mod_cast minor
    let π : (E → ℤ) →ₗ[ℤ] IntVector n :=
      { toFun := fun x i => x (rows i); map_add' := by intros; rfl; map_smul' := by intros; rfl }
    have separates : π (incidence B) ∉ L.map π :=
      integral_projection_separates rows (fun j => incidence (C j)) detQ
        (fun x hx => rational_span_of_integer_span _ generated hx) rational outside
    have sub : (latticeMap A).range ≤ L.map π := generator_lattice_le_projected rows
      (fun j => incidence (C j)) (fun j => ⟨C j, inside j, rfl⟩)
    obtain ⟨finite, finiteSize⟩ := lattice_index_eq_det n A minor
    letI := finite
    have small : A.det.natAbs ≤ r ^ r := incidence_minor_bound hr
      (by rwa [groundSize] at width) rows C (fun j => (family _ (inside j)).2)
      A.det (incidence_hadamard rows C)
    obtain ⟨finite', size, f, kills, hit⟩ :=
      finite_projected_quotient π (latticeMap A).range sub separates (r ^ r)
        (finiteSize.trans small)
    letI := finite'
    obtain ⟨m, power, card, detect, yes⟩ := finite_cyclic_detect _ hit
    exact ⟨m, power, card.trans (size.trans (by omega)), detect.comp f,
      fun v hv => by change detect (f v) = 0; rw [kills v hv, map_zero], yes⟩
  · let C' := Fin.cons B C
    obtain ⟨rows, _, width, minor⟩ := incidence_rows ground C'
      (fun j => by cases j using Fin.cases
                  · exact subB
                  · exact (family _ (inside _)).1)
      (rational_add_column _ _ independent rational)
    have cleared : ∀ x ∈ generators, ∃ d : ℤ, d ≠ 0 ∧ ∃ coeff : Fin n → ℤ,
        d • x = ∑ j, coeff j • incidence (C j) := by
      intro x hx
      obtain ⟨c, eq⟩ := generated x hx
      exact clear_span_denominators _ x c eq
    obtain ⟨a, pos, size, f, kills, hit⟩ := incidence_separator_bound hr
      (by rwa [groundSize] at width) rows B hB C
      (fun j => (family _ (inside j)).2) cleared minor (incidence_hadamard rows C')
    exact ⟨2 ^ a, ⟨2, a, Nat.prime_two, pos, rfl⟩, size, f, kills, hit⟩

theorem bounded_cyclic_characterization {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    r ≤ dStar k hk ↔ Nonempty (CyclicCertificate k r) := by
  classical
  constructor
  · intro big
    obtain ⟨c⟩ := (dStar_ge_iff_span_certificate hk hr).mp big
    letI := c.finite
    letI := c.eqE
    apply cyclic_certificate_of_separators c
    intro i
    let G := c.A ∪ c.B
    let F := univ.filter (fun T => T ∈ colorFamily c.color i)
    have eq : (F : Set (Finset c.E)) = colorFamily c.color i := by ext T; simp [F]
    have rB : c.B.card = r := (bases_card_eq c.B_base c.A_base).trans c.rank
    have ambient : G.card = 2 * r := by rw [card_union_of_disjoint c.disjoint, c.rank, rB]; omega
    have family (T : Finset c.E) (mem : T ∈ F) : T ⊆ G ∧ T.card = r := by
      obtain ⟨t, rfl, _⟩ := (mem_filter.mp mem).2
      exact ⟨fun e he => by have h := t.property.1.subset_ground he; rwa [c.ground] at h,
        (bases_card_eq t.property.1 c.A_base).trans c.rank⟩
    have outside : incidence c.B ∉ Submodule.span ℤ (incidence '' (F : Set (Finset c.E))) := by
      rw [eq]
      exact c.certified i
    simpa only [eq, colorSpan] using bounded_incidence_separator G c.B r hr rB
      subset_union_right ambient F family outside
  · rintro ⟨c⟩
    exact dStar_ge_of_cyclic hk c

end BasisExchange.P2
