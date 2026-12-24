import P2_GroupLabelProximity.Proofs.PrimePower

namespace BasisExchange.P2

open Finset

/-- The bounded maximum used in the computation of d*. Rank zero is
included to make the maximum total even when every test fails. -/
def certifiedMaximum (bound : ℕ) (test : ℕ → Bool) : ℕ :=
  ((range (bound + 1)).filter fun r => test r).sup id

theorem certifiedMaximum_le (bound : ℕ) (test : ℕ → Bool) :
    certifiedMaximum bound test ≤ bound := by
  apply Finset.sup_le
  intro r hr
  have h := mem_range.mp (mem_filter.mp hr).1
  omega

theorem certifiedMaximum_eq_dStar {k : ℕ} (hk : 0 < k) (test : ℕ → Bool)
    (correct : ∀ r, 0 < r → r ≤ proximityBound k →
      (test r = true ↔ Nonempty (SpanCertificate k r))) :
    certifiedMaximum (proximityBound k) test = dStar k hk := by
  classical
  have upper : dStar k hk ≤ proximityBound k :=
    (dStar_le_iff k hk _).mpr (fun x => x.near_bound hk)
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    by_cases positive : 0 < r
    · have data := mem_filter.mp hr
      have rb : r ≤ proximityBound k := by have h := mem_range.mp data.1; omega
      exact (dStar_ge_iff_span_certificate hk positive).mpr ((correct r positive rb).mp data.2)
    · omega
  · by_cases positive : 0 < dStar k hk
    · have witness := (dStar_ge_iff_span_certificate hk positive).mp le_rfl
      have accepted := (correct _ positive upper).mpr witness
      have mem : dStar k hk ∈ (range (proximityBound k + 1)).filter (fun r => test r) :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), accepted⟩
      exact Finset.le_sup (f := id) mem
    · omega

end BasisExchange.P2
