import P2_GroupLabelProximity.Proofs.Main
import P2_GroupLabelProximity.Proofs.SpanTest

namespace BasisExchange.P2

open Finset

/-- A finite input to the universal proximity bound. -/
structure ProximityInstance (k : ℕ) where
  E : Type
  finite : Fintype E
  eqE : DecidableEq E
  G : Fin k → Type
  groups : ∀ i, AddCommGroup (G i)
  matroid : Matroid E
  label : E → (i : Fin k) → G i
  forbidden : (i : Fin k) → G i
  start : Finset E
  startBase : matroid.IsBase (start : Set E)
  existsFeasible : letI := eqE; letI := groups
    ∃ B, Feasible matroid univ label forbidden B

namespace ProximityInstance

def Near {k : ℕ} (p : ProximityInstance k) (d : ℕ) : Prop :=
  letI := p.eqE
  letI := p.groups
  ∃ B, Feasible p.matroid univ p.label p.forbidden B ∧ (p.start \ B).card ≤ d

theorem near_mono {k : ℕ} (p : ProximityInstance k) {d d' : ℕ} (h : d ≤ d') :
    p.Near d → p.Near d' := by
  letI := p.eqE
  letI := p.groups
  rintro ⟨B, feasible, near⟩
  exact ⟨B, feasible, near.trans h⟩

theorem near_bound {k : ℕ} (p : ProximityInstance k) (positive : 0 < k) :
    p.Near (proximityBound k) := by
  letI := p.finite
  letI := p.eqE
  letI := p.groups
  simpa using group_label_proximity (s := (univ : Finset (Fin k)))
    (by simpa using positive) p.startBase p.existsFeasible

end ProximityInstance

def Universal (k d : ℕ) : Prop := ∀ p : ProximityInstance k, p.Near d

/-- The least universal bound in §1, finite by Theorem 1.1. -/
noncomputable def dStar (k : ℕ) (positive : 0 < k) : ℕ :=
  Nat.find (show ∃ d, Universal k d from ⟨proximityBound k, fun p => p.near_bound positive⟩)

theorem universal_dStar (k : ℕ) (positive : 0 < k) : Universal k (dStar k positive) :=
  Nat.find_spec _

theorem dStar_le_iff (k : ℕ) (positive : 0 < k) (d : ℕ) :
    dStar k positive ≤ d ↔ Universal k d := by
  constructor
  · exact fun le p => p.near_mono le (universal_dStar k positive p)
  · exact Nat.find_min' _

structure SpanCertificate (k r : ℕ) where
  E : Type
  finite : Fintype E
  eqE : DecidableEq E
  matroid : Matroid E
  A B : Finset E
  disjoint : Disjoint A B
  ground : letI := eqE; matroid.E = (↑(A ∪ B) : Set E)
  A_base : matroid.IsBase (A : Set E)
  B_base : matroid.IsBase (B : Set E)
  rank : A.card = r
  color : OtherBasis matroid B → Fin k
  certified : letI := finite; letI := eqE
    ∀ i, incidence B ∉ colorSpan color i

/-- The first two equivalent conditions in Theorem 5.2. The reverse
direction uses the unrestricted quotient groups, before any finite
cyclic group reduction. -/
theorem dStar_ge_iff_span_certificate {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    r ≤ dStar k hk ↔ Nonempty (SpanCertificate k r) := by
  classical
  constructor
  · intro large
    have no : ¬ Universal k (r - 1) := by
      intro yes
      have small := (dStar_le_iff k hk (r - 1)).mpr yes
      omega
    have instanceFar : ∃ p : ProximityInstance k, ¬ p.Near (r - 1) := by
      simpa only [Universal, not_forall] using no
    obtain ⟨p, far⟩ := instanceFar
    letI := p.finite
    letI := p.eqE
    letI := p.groups
    let F := univ.filter (Feasible p.matroid univ p.label p.forbidden)
    obtain ⟨D, hD⟩ := p.existsFeasible
    have nonempty : F.Nonempty := ⟨D, mem_filter.mpr ⟨mem_univ _, hD⟩⟩
    obtain ⟨B, hBF, min⟩ := exists_min_image F (fun T => (T \ p.start).card) nonempty
    have hB := (mem_filter.mp hBF).2
    have size : r ≤ (p.start \ B).card := by
      by_contra! h
      exact far ⟨B, hB, by omega⟩
    let M := p.matroid
    let A := p.start
    obtain ⟨_,pair⟩ := nearest_pair_exists p.startBase hB (fun T ok =>
      min T (mem_filter.mpr ⟨mem_univ _, ok⟩))
    obtain ⟨S, sub, rank⟩ : ∃ S ⊆ A \ B, S.card = r := by
      first | exact exists_subset_card_eq size | exact?
    obtain ⟨C, hC, _, pair'⟩ := retain_first_exists pair sub
    have rankB := bases_card_eq pair'.feasible.1 pair'.first_base
    rw [rank] at rankB
    obtain ⟨color, certified⟩ := color_span_of_unique p.label _
      (by rwa [rankB]) pair'.feasible pair'.unique
    exact ⟨⟨p.E, p.finite, p.eqE, _, S, (B \ A) \ C, pair'.disjoint,
      pair'.ground, pair'.first_base, pair'.feasible.1, rank, color, certified⟩⟩
  · rintro ⟨c⟩
    letI := c.finite
    letI := c.eqE
    obtain ⟨ψ, feasible, unique⟩ := unique_of_color_span c.B_base c.color c.certified
    let p : ProximityInstance k :=
      ⟨c.E, c.finite, c.eqE, (fun i => (c.E → ℤ) ⧸ colorSpan c.color i), inferInstance,
        c.matroid, ψ, 0, c.A, c.A_base, ⟨c.B, feasible⟩⟩
    obtain ⟨T, hT, near⟩ := universal_dStar k hk p
    change Feasible c.matroid univ ψ 0 T at hT
    change (c.A \ T).card ≤ dStar k hk at near
    rw [unique T hT, sdiff_eq_self_of_disjoint c.disjoint, c.rank] at near
    exact near

end BasisExchange.P2
