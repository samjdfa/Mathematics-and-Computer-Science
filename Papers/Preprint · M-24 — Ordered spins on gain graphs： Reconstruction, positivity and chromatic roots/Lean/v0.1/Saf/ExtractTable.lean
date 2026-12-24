import Saf.Table

open scoped BigOperators Polynomial

namespace Saf

universe u

variable {G : Type*} [Group G]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (P : I → Type u) [∀ i, PartialOrder (P i)] [∀ i, Fintype (P i)]
variable (A : ∀ i, RightAction G (P i))

/-- Recover the number attached to each omission count in each
equivariant type. The input weights can be signed differences of
the level counts from two graphs. -/
theorem extract_profile_table (arcCount omissions : I → ℕ) (weight : I → ℚ) (N : ℕ)
    (hfree : ∀ i, Free (A i)) (hsize : ∀ i, Fintype.card (P i) ≤ N)
    (harcs : ∀ i j, Nonempty (SpinIso (A i) (A j)) → arcCount i = arcCount j)
    (htest : ∀ (t : ℚ) (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T ≤ N →
      (∑ i : I, ((t-1)^arcCount i * t^omissions i * weight i) *
        (Fintype.card (SpinHom (A i) B) : ℚ)) = 0) :
    ∀ (q : Types P A) (j : ℕ),
      ∑ i ∈ Finset.univ.filter
        (fun i => Quotient.mk (typeSetoid P A) i = q ∧ omissions i = j), weight i = 0 := by
  classical
  intro q j
  let rep := Quotient.out q
  let fiber := Finset.univ.filter (fun i => Quotient.mk (typeSetoid P A) i = q)
  let poly : ℚ[X] := ∑ i ∈ fiber, C (weight i) * X ^ omissions i
  have hcard (i : I) (hi : i ∈ fiber) : arcCount i = arcCount rep := by
    have he := (Finset.mem_filter.mp hi).2
    have hr : Quotient.mk (typeSetoid P A) rep = q := Quotient.out_eq q
    exact harcs i rep (Quotient.exact (he.trans hr.symm))
  have hpoly : (X-1)^arcCount rep * poly = (X-1)^arcCount rep * 0 := by
    apply Polynomial.funext
    intro t
    have hsum := grouped_profile_injective P A
      (fun i => (t-1)^arcCount i * t^omissions i * weight i) N hfree hsize
      (fun T _ _ B hB hT => htest t T B hB hT) q
    have ht :
        (t-1)^arcCount rep * (∑ i ∈ fiber, weight i * t^omissions i) = 0 := by
      rw [Finset.mul_sum, ← hsum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcard i hi]
      ring
    simpa only [poly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,mul_zero,Polynomial.eval_finset_sum,
      Polynomial.eval_C] using ht
  have hcoeff := table_coefficients (arcCount rep) poly 0 hpoly j
  have he : fiber.filter (fun i => omissions i = j) =
      (Finset.univ : Finset I).filter
        (fun i => Quotient.mk (typeSetoid P A) i = q ∧ omissions i = j) := by
    ext i
    simp [fiber]
  rw [← he,Finset.sum_filter]
  simpa only [poly,Polynomial.coeff_zero,Polynomial.coeff_sum,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,eq_comm] using hcoeff

variable {V E : Type*} [Fintype E] [DecidableEq E]

theorem reduced_has_no_omissions (D : GainDigraph V E G) (h : Reduced D Set.univ)
    (B : Finset E) : Reduced D (↑B) ∧ impliedOmissions D B = ∅ := by
  have hno (e : E) : ¬ BalancedShortcut D (↑B) e := by
    rintro ⟨n,hn,p⟩
    have hmono : GainWalk D Set.univ (D.tail e) (D.head e) (D.gain e) n := by
      induction p with
      | nil => exact .nil _
      | @cons f y g n hf p ih => exact .cons f trivial ih
    exact h e trivial ⟨n,hn,hmono⟩
  refine ⟨fun e _ => hno e,?_⟩
  classical
  ext e
  simp [impliedOmissions,hno]

/-- A reduced input is the unique surviving subgraph with the largest
number of arcs. This is the last step of recovery from avoidance. -/
theorem maximal_reduced_whole (D : GainDigraph V E G) (h : Reduced D Set.univ) :
    Reduced D (↑(Finset.univ : Finset E)) ∧
    impliedOmissions D (Finset.univ : Finset E) = ∅ ∧
    ∀ B : Finset E, Fintype.card E ≤ B.card → B = Finset.univ := by
  obtain ⟨hr,ho⟩ := reduced_has_no_omissions D h Finset.univ
  exact ⟨hr,ho,fun B hB => Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hB)⟩

end Saf
