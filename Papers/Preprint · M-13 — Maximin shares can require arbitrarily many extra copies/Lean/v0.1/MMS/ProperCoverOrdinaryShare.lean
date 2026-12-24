import MMS.ProperCovering

open scoped BigOperators

namespace MMS.Paper

def HasRationalShare (r m : ℕ) (v : Utility) (s : ℚ) : Prop :=
  ∃ B : Allocation, IsPartition r m B ∧ ∀ b ∈ B, s≤total v b

def IsRationalMMS (r m : ℕ) (v : Utility) (s : ℚ) : Prop :=
  HasRationalShare r m v s ∧ ∀ t>s, ¬ HasRationalShare r m v t

private theorem valid_partition_for_cover {r m : ℕ} {B : Allocation} (hB : IsPartition r m B) :
    validAllocation m B=true ∧ (flatten B).Nodup := by
  have hND : (flatten B).Nodup := hB.2.nodup_iff.mpr List.nodup_range
  refine ⟨List.all_eq_true.mpr ?_,hND⟩
  intro b hb
  have hSub : b <+ flatten B := by
    obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp hb
    rw [flat_app]
    exact (List.sublist_append_left b (flatten ys)).trans
      (List.sublist_append_right (b ++ flatten ys) (flatten xs))
  exact valid_of_nodup m b (hSub.nodup hND)
    (fun g hg => List.mem_range.mp (hB.2.mem_iff.mp (hSub.subset hg)))

private theorem flatten_empty_replicates (r : ℕ) : flatten (List.replicate r [])=[] := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [List.replicate_succ,flatten] using ih

theorem exists_rational_mms (r m : ℕ) (hr : 0<r) (v : Utility) :
    ∃ s, IsRationalMMS r m v s := by
  classical
  let values := (Finset.range m).powerset.image (fun B => ∑ i ∈ B, v i)
  let levels := values.filter (HasRationalShare r m v)
  have hBound (B : Allocation) (hB : IsPartition r m B) :
      ∃ s ∈ levels, ∃ b ∈ B, s=total v b ∧ ∀ c ∈ B, s≤total v c := by
    let W := B.toFinset.image (total v)
    have hNonempty : W.Nonempty := by
      have hB' : B ≠ [] := by
        intro he
        have hLen := hB.1
        rw [he,List.length_nil] at hLen
        omega
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil hB'
      exact ⟨total v b,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hb)⟩
    let t := W.min' hNonempty
    obtain ⟨b,hb',ht⟩ := Finset.mem_image.mp (Finset.min'_mem W hNonempty)
    have hb : b∈B := List.mem_toFinset.mp hb'
    have hValid := List.all_eq_true.mp (valid_partition_for_cover hB).1 b hb
    obtain ⟨hND,hRange⟩ := valid_mem hValid
    have hLower (c : Bundle) (hc : c∈B) : t≤total v c :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hc))
    have hSub : b.toFinset⊆Finset.range m :=
      fun i hi => Finset.mem_range.mpr (hRange _ (List.mem_toFinset.mp hi))
    have htV : t∈values := Finset.mem_image.mpr
      ⟨b.toFinset,Finset.mem_powerset.mpr hSub,(sum_list_finset v b hND).symm.trans ht⟩
    exact ⟨t,Finset.mem_filter.mpr ⟨htV,B,hB,hLower⟩,b,hb,ht.symm,hLower⟩
  let B₀ : Allocation := List.range m :: List.replicate (r-1) []
  have hB₀ : IsPartition r m B₀ := by
    have hR : r-1+1=r := by omega
    refine ⟨by simp [B₀,hR],?_⟩
    simp [B₀,flatten,flatten_empty_replicates]
  obtain ⟨t,ht,_⟩ := hBound B₀ hB₀
  let s := levels.max' ⟨t,ht⟩
  have hs : s∈levels := Finset.max'_mem _ _
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  rintro u hU ⟨B,hB,hU'⟩
  obtain ⟨t,ht,b,hb,he,_⟩ := hBound B hB
  have hUt : u≤t := he.symm ▸ hU' b hb
  exact hU.not_ge (hUt.trans (Finset.le_max' levels t ht))

/-- Proper covering instances with fewer integral covers than
agents have APS at least one and an attained ordinary MMS below
one. A single maximizing partition serves all equal valuations. -/
theorem proper_covering_separates_shares (r m K : ℕ) (hr : 0<r) (hK : K<r)
    (v : Utility) (hC : ProperCoverBound m v K)
    (hA : AnyPriceAtLeast m v (1/(r:ℝ)) 1) :
    ∃ s<1, IsRationalMMS r m v s ∧
      AnyPriceAtLeast m v (1/(r:ℝ)) 1 ∧
      ∃ B : Allocation, B.length=r ∧ validAllocation m B=true ∧ (flatten B).Nodup ∧
        (∀ b ∈ B, s≤total v b) ∧ copyCost m B=0 := by
  obtain ⟨s,hs⟩ := exists_rational_mms r m hr v
  obtain ⟨B,hB,hValue⟩ := hs.1
  have hValid := valid_partition_for_cover hB
  have hs₁ : s<1 := by
    by_contra hn
    have hV (b : Bundle) (hb : b∈B) : 1≤(total v b:ℝ) := by
      exact_mod_cast (le_of_not_gt hn).trans (hValue b hb)
    exact hK.not_ge (hB.1 ▸ hC B hValid.1 hValid.2 hV)
  refine ⟨s,hs₁,hs,hA,B,hB.1,hValid.1,hValid.2,hValue,?_⟩
  rw [cost_eq,extra_of_nodup _ _ hValid.2 (flat_valid hValid.1)]

end MMS.Paper
