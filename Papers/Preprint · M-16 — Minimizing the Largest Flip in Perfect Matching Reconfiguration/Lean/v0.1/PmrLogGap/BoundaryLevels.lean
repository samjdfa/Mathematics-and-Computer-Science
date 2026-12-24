import PmrLogGap.SignatureWeights

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {B W : Type*} [Fintype B] [Fintype W]

noncomputable def above (π : B → ℤ) (t : ℤ) : Finset B := by
  classical
  exact Finset.univ.filter (fun b => t ≤ π b)

noncomputable def drops (π : B → ℤ) (cost : B → ℕ) (t : ℤ) : Finset B := by
  classical
  exact Finset.univ.filter (fun b => π b = t ∧ cost b = 1)

/-- The covered imbalance across a tight assignment level is exactly
the number of cost-one matched edges dropping from that level. -/
theorem level_imbalance (N : B ≃ W) (πL : B → ℤ) (πR : W → ℤ)
    (cost : B → ℕ) (hc : ∀ b, cost b ≤ 1)
    (tight : ∀ b, πL b = πR (N b) + (cost b : ℤ)) (t : ℤ) :
    (above πL t).card = (above πR t).card + (drops πL cost t).card := by
  classical
  let P := above πL t
  let Q := above πR t
  let D := drops πL cost t
  let I := Finset.univ.filter (fun b : B => t ≤ πR (N b))
  have hI : I.map N.toEmbedding = Q := by
    ext w
    constructor
    · rintro hw
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hb)
    · intro hw
      exact Finset.mem_map.mpr ⟨N.symm w,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hw).2⟩,N.apply_symm_apply _⟩
  have hD : P \ I = D := by
    ext b
    simp only [P,I,D,above,drops,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    have hh := tight b
    have hC := hc b
    constructor
    · rintro ⟨h₁,h₂⟩
      have h₃ : cost b = 1 := by
        by_contra hn
        have hz : cost b = 0 := by omega
        rw [hz,Int.natCast_zero,add_zero] at hh
        exact h₂ (hh ▸ h₁)
      rw [h₃,Int.natCast_one] at hh
      exact ⟨by omega,h₃⟩
    · rintro ⟨rfl,h₃⟩
      rw [h₃,Int.natCast_one] at hh
      exact ⟨le_rfl,by omega⟩
  have hIP : I ⊆ P := by
    intro b hb
    have hh := tight b
    have hm := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hCard := Finset.card_sdiff_add_card_eq_card hIP
  have hEq := congrArg Finset.card hI
  rw [Finset.card_map] at hEq
  rw [hD,hEq] at hCard
  omega

/-- A partial zero-cost first matching shows that the above-threshold
imbalance is bounded by its exceptional left endpoints. -/
theorem level_imbalance_bound (N : B ≃ W) (πL : B → ℤ) (πR : W → ℤ)
    (cost : B → ℕ) (hc : ∀ b, cost b ≤ 1)
    (tight : ∀ b, πL b = πR (N b) + (cost b : ℤ))
    (bad : Finset B) (u : ℕ) (hbad : bad.card ≤ u)
    (partner : B → W)
    (hinj : ∀ a b, a ∉ bad → b ∉ bad → partner a = partner b → a = b)
    (zero : ∀ b ∉ bad, πL b ≤ πR (partner b)) (t : ℤ) :
    (drops πL cost t).card ≤ u := by
  classical
  let S := (above πL t) \ bad
  have hMap : S.image partner ⊆ above πR t := by
    intro w hw
    obtain ⟨b,hB,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hA,hN⟩ := Finset.mem_sdiff.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hA).2).trans (zero b hN)⟩
  have hs := Finset.card_le_card hMap
  rw [Finset.card_image_of_injOn (fun a ha b hb he =>
    hinj a b (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2 he)] at hs
  have hc' := level_imbalance N πL πR cost hc tight t
  have hCover : above πL t ⊆ S ∪ bad := by
    intro b hb
    by_cases h : b ∈ bad
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,h⟩)
  have ht := (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  omega

theorem edge_crosses_one_level {l r t : ℤ} (hle : l-r ≤ 1) (h₁ : t ≤ l) (h₂ : r < t) :
    l=t ∧ r=t-1 := by omega

/-- At a boundary with one small adjacent level, all covered edges
are sparse. The two directions cost at most L+u and L+2u. -/
theorem small_level_crossing (F : B ≃ W) (insideB : Finset B) (insideW : Finset W)
    (πL : B → ℤ) (πR : W → ℤ) (t : ℤ) (bad : Finset B)
    (L u : ℕ) (hbad : bad.card ≤ u)
    (hedge : ∀ b ∈ insideB, F b ∉ insideW → b ∉ bad →
      πL b-πR (F b) ≤ 1 ∧ t ≤ πL b ∧ πR (F b) < t)
    (small : ((Finset.univ : Finset B).filter (fun b => πL b=t)).card ≤ L ∨
      ((Finset.univ : Finset W).filter (fun w => πR w=t-1)).card ≤ L)
    (hΔ : insideW.card ≤ insideB.card+u) :
    (insideB.filter (fun b => F b ∉ insideW)).card +
      ((Finset.univ \ insideB).filter (fun b => F b ∈ insideW)).card ≤ 2*L+3*u := by
  classical
  let A := insideB.filter (fun b => F b ∉ insideW)
  let B' := (Finset.univ \ insideB).filter (fun b => F b ∈ insideW)
  let C := insideB.filter (fun b => F b ∈ insideW)
  have hGood : (A \ bad).card ≤ L := by
    rcases small with hL | hR
    · apply le_trans (Finset.card_le_card ?_) hL
      intro b hb
      obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hBin,hWout⟩ := Finset.mem_filter.mp ha
      obtain ⟨he,h₁,h₂⟩ := hedge b hBin hWout hb'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edge_crosses_one_level he h₁ h₂).1⟩
    · rw [← Finset.card_image_of_injective (A \ bad) F.injective]
      apply le_trans (Finset.card_le_card ?_) hR
      intro w hw
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hBin,hWout⟩ := Finset.mem_filter.mp ha
      obtain ⟨he,h₁,h₂⟩ := hedge b hBin hWout hb'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edge_crosses_one_level he h₁ h₂).2⟩
  have hA : A.card ≤ L+u := by
    have hsub : A ⊆ (A \ bad) ∪ bad := by
      intro b hb
      by_cases h : b ∈ bad
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,h⟩)
    have hCard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hL : C.card+A.card = insideB.card := by
    have hU : C ∪ A = insideB := by ext b; simp [C,A]; tauto
    have hd : Disjoint C A := Finset.disjoint_left.mpr
      (fun _ hc ha => (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
    rw [← Finset.card_union_of_disjoint hd,hU]
  have hR : C.card+B'.card = insideW.card := by
    have hU : (C ∪ B').map F.toEmbedding = insideW := by
      ext w
      constructor
      · intro hw
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
        exact (Finset.mem_union.mp hb).elim (fun h => (Finset.mem_filter.mp h).2)
          (fun h => (Finset.mem_filter.mp h).2)
      · intro hw
        obtain ⟨b,rfl⟩ := F.surjective w
        refine Finset.mem_map.mpr ⟨b,?_,rfl⟩
        by_cases hb : b ∈ insideB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hb⟩,hw⟩)
    have hd : Disjoint C B' := Finset.disjoint_left.mpr (fun _ hc hb =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2 (Finset.mem_filter.mp hc).1)
    rw [← Finset.card_union_of_disjoint hd,← Finset.card_map F.toEmbedding,hU]
  change A.card+B'.card ≤ 2*L+3*u
  omega

/-- The induction on accuracy uses an exact linear error recurrence. -/
theorem merged_block_error (j : ℕ) (m s : ℚ) (hm : 0 ≤ m)
    (hs : s ≤ m-m/(j+2)) :
    2*s/(j+1) ≤ 2*m/(j+2) := by
  have hj₁ : (0:ℚ)<j+1 := by positivity
  have hj₂ : (0:ℚ)<j+2 := by positivity
  have he : m-m/(j+2) = m*(j+1)/(j+2) := by field_simp; ring
  rw [he] at hs
  apply (div_le_iff₀ hj₁).mpr
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ)≤2)).trans_eq (by ring)

end PmrLogGap.Boundary
