import MMS.CoveringAsymptotic

open scoped BigOperators

namespace MMS.Paper

private theorem rational_reserve {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∃ η : ℚ, 0<η ∧ ∀ i ∈ s, 0<f i → η≤f i := by
  classical
  let P := insert (1:ℚ) ((s.image f).filter (fun x => 0<x))
  have hP : P.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let η := P.min' hP
  have hη : η ∈ P := Finset.min'_mem P hP
  refine ⟨η,?_,fun i hi hp => P.min'_le _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hi,hp⟩))⟩
  rcases Finset.mem_insert.mp hη with he | hm
  · simpa [he]
  · exact (Finset.mem_filter.mp hm).2

private theorem three_cover_same (m : ℕ) (v : Utility) (θ : ℚ) (hθ : 0<θ) (hθ₁ : θ≤1)
    (hv : ∀ i<m, (1:ℚ)/4<v i ∧ v i<(1:ℚ)/2)
    (B : Finset ℕ) (hB : B⊆Finset.range m) :
    (1≤∑ i ∈ B, v i) ↔ 1≤∑ i ∈ B, (1/3+θ*(v i-1/3)) := by
  let f (i : ℕ) : ℚ := 1/3+θ*(v i-1/3)
  have hF (i : ℕ) (hi : i ∈ B) : (1:ℚ)/4<f i ∧ f i<(1:ℚ)/2 := by
    have hp := hv i (Finset.mem_range.mp (hB hi))
    dsimp [f]
    constructor <;> nlinarith [mul_pos hθ (show 0<v i-1/4 by linarith),
      mul_pos hθ (show 0<1/2-v i by linarith)]
  have hVRange (f : ℕ → ℚ) (h : ∀ i ∈ B, (1:ℚ)/4<f i ∧ f i<(1:ℚ)/2) :
      (B.card≤2 → ¬ 1≤∑ i ∈ B, f i) ∧ (4≤B.card → 1≤∑ i ∈ B, f i) := by
    constructor
    · intro hc
      by_cases hempty : B.Nonempty
      · have hLt := Finset.sum_lt_sum_of_nonempty hempty (fun i hi => (h i hi).2)
        have hcard : (B.card:ℚ)≤2 := by exact_mod_cast hc
        simp only [Finset.sum_const,nsmul_eq_mul] at hLt
        linarith
      · have he := Finset.not_nonempty_iff_eq_empty.mp hempty
        simp [he]
    · intro hc
      have hLe := Finset.sum_le_sum (s := B) (fun i hi => (h i hi).1.le)
      have hcard : (4:ℚ)≤B.card := by exact_mod_cast hc
      simp only [Finset.sum_const,nsmul_eq_mul] at hLe
      linarith
  have hA := hVRange v (fun i hi => hv _ (Finset.mem_range.mp (hB hi)))
  have hC := hVRange f hF
  by_cases hSmall : B.card≤2
  · exact iff_of_false (hA.1 hSmall) (hC.1 hSmall)
  by_cases hLarge : 4≤B.card
  · exact iff_of_true (hA.2 hLarge) (hC.2 hLarge)
  have hThree : B.card=3 := by omega
  have hSum : (∑ i ∈ B, f i) = 1+θ*((∑ i ∈ B, v i)-1) := by
    simp [f,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hThree,
      nsmul_eq_mul]
    ring
  change _ ↔ 1≤∑ i ∈ B, f i
  rw [hSum]
  constructor <;> intro hh
  · have hp := mul_nonneg hθ.le (show 0≤(∑ i ∈ B, v i)-1 by linarith)
    linarith
  · by_contra hn
    have hp := mul_neg_of_pos_of_neg hθ (show (∑ i ∈ B, v i)-1<0 by linarith)
    linarith

/-- Affine rescaling preserves the threshold for triples. A
uniformly small positive rational perturbation then removes all
ties while preserving every covering subset, including all
threshold equalities. -/
theorem distinct_rational_covers_near_third (m : ℕ) (v : Utility) (ε : ℚ) (hε : 0<ε)
    (hv : ∀ i<m, (1:ℚ)/4<v i ∧ v i<(1:ℚ)/2) :
    ∃ w : Utility, (∀ i<m, 0≤w i ∧ |w i-1/3|<ε) ∧
      (∀ i j, i<m → j<m → i≠j → w i≠w j) ∧
      ∀ B : Finset ℕ, B⊆Finset.range m → (1≤∑ i ∈ B, v i) ↔ 1≤∑ i ∈ B, w i := by
  classical
  let θ := min (1:ℚ) (ε/2)
  have hθ : 0<θ := lt_min (by norm_num) (by positivity)
  let u (i : ℕ) : ℚ := 1/3+θ*(v i-1/3)
  let gap (B : Finset ℕ) : ℚ := 1-∑ i ∈ B, u i
  obtain ⟨δ₀,hδ₀,hGap⟩ := rational_reserve (Finset.range m).powerset gap
  obtain ⟨δ₁,hδ₁,hSep⟩ := rational_reserve ((Finset.range m).product (Finset.range m))
    (fun ij : ℕ×ℕ => |u ij.1-u ij.2|)
  let E := min ε (min δ₀ δ₁)
  have hE : 0<E := lt_min hε (lt_min hδ₀ hδ₁)
  let η := E/(4*((m:ℚ)+1)^2)
  have hη : 0<η := by dsimp [η]; positivity
  have hu (i : ℕ) (hi : i<m) : 0<u i ∧ |u i-1/3|≤ε/2 := by
    obtain ⟨h₁,h₂⟩ := hv i hi
    have hθb : θ≤1 := min_le_left _ _
    have hθε : θ≤ε/2 := min_le_right _ _
    constructor
    · dsimp [u]
      nlinarith [mul_pos hθ (show 0<v i-1/4 by linarith)]
    · rw [show u i-1/3=θ*(v i-1/3) by dsimp [u]; ring,abs_mul,abs_of_pos hθ]
      have hx : |v i-1/3|≤1 := abs_le.mpr (by constructor <;> linarith)
      exact ((mul_le_mul_of_nonneg_left hx hθ.le).trans_eq (mul_one θ)).trans hθε
  let w (i : ℕ) := u i+η*((i:ℚ)+1)
  have hStep : (m:ℚ)+1 ≤ ((m:ℚ)+1)^2 := by nlinarith [show (0:ℚ)≤m by positivity]
  have hTiny (i : ℕ) (hi : i<m) : η*((i:ℚ)+1)≤E/4 := by
    have hLe : (i:ℚ)+1≤((m:ℚ)+1)^2 := (by exact_mod_cast Nat.succ_le_succ hi.le).trans hStep
    calc
      _ ≤ η*((m:ℚ)+1)^2 := mul_le_mul_of_nonneg_left hLe hη.le
      _ = E/4 := by dsimp [η]; field_simp
  have hEε : E≤ε := min_le_left _ _
  have hEδ₀ : E≤δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hEδ₁ : E≤δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨w,?_,?_,?_⟩
  · intro i hi
    have hh := hu i hi
    have hP : 0≤η*((i:ℚ)+1) := by positivity
    refine ⟨by dsimp [w]; linarith,?_⟩
    rw [show w i-1/3=(u i-1/3)+η*((i:ℚ)+1) by dsimp [w]; ring]
    have hAbs := abs_add_le (u i-1/3) (η*((i:ℚ)+1))
    rw [abs_of_nonneg hP] at hAbs
    linarith [hTiny i hi]
  · intro i j hi hj hij he
    have hEq : u i-u j=η*((j:ℚ)-(i:ℚ)) := by dsimp [w] at he; linarith
    by_cases hh : u i=u j
    · rw [hh,sub_self] at hEq
      have heq := (mul_eq_zero.mp hEq.symm).resolve_left hη.ne'
      exact hij (by exact_mod_cast (sub_eq_zero.mp heq).symm)
    · have hP := hSep (i,j) (by simp [hi,hj]) (abs_pos.mpr (sub_ne_zero.mpr hh))
      have hI : 0≤η*((i:ℚ)+1) := by positivity
      have hJ : 0≤η*((j:ℚ)+1) := by positivity
      have hBound : |u i-u j|≤E/4 := by
        apply abs_le.mpr
        constructor <;> nlinarith [hTiny i hi,hTiny j hj]
      linarith
  · intro B hB
    have hCover := three_cover_same m v θ hθ (min_le_left _ _) hv B hB
    change (_ ↔ 1≤∑ i ∈ B, u i) at hCover
    have hPert (i : ℕ) : u i≤w i := by dsimp [w]; positivity
    constructor
    · exact fun h => (hCover.mp h).trans (Finset.sum_le_sum (fun i _ => hPert i))
    · intro hw
      by_contra h
      have hBelow : (∑ i ∈ B, u i)<1 := lt_of_not_ge (fun h' => h (hCover.mpr h'))
      have hh := hGap B (Finset.mem_powerset.mpr hB) (show 0<gap B by dsimp [gap]; linarith)
      have hCount : B.card≤m := (Finset.card_le_card hB).trans_eq Finset.card_range
      have hSum : (∑ i ∈ B, η*((i:ℚ)+1))≤E/4 := by
        calc
          _ ≤ ∑ _i ∈ B, η*((m:ℚ)+1) := Finset.sum_le_sum (fun i hi =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp (hB hi)).le) hη.le)
          _ ≤ η*((m:ℚ)+1)^2 := by
            rw [Finset.sum_const,nsmul_eq_mul]
            have hM : (B.card:ℚ)≤(m:ℚ)+1 := by exact_mod_cast hCount.trans (Nat.le_succ _)
            nlinarith [mul_le_mul_of_nonneg_right hM (show 0≤η*((m:ℚ)+1) by positivity)]
          _ = E/4 := by dsimp [η]; field_simp
      change 1≤∑ i ∈ B, (u i+η*((i:ℚ)+1)) at hw
      rw [Finset.sum_add_distrib] at hw
      dsimp [gap] at hh
      linarith

end MMS.Paper

namespace MMS.Paper

/-- Equality of the threshold families on proper subsets is
exactly what both the price-share witness and the disjoint
covering cap depend on. -/
theorem covering_threshold_transport (m : ℕ) (v w : Utility)
    (h : ∀ S : Finset ℕ, S⊆Finset.range m → (1≤∑ i ∈ S, v i) ↔ 1≤∑ i ∈ S, w i)
    (budget : ℝ) (K : ℕ) :
    (AnyPriceAtLeast m v budget 1 ↔ AnyPriceAtLeast m w budget 1) ∧
    (ProperCoverBound m v K ↔ ProperCoverBound m w K) := by
  have hB (B : Bundle) (hValid : validBundle m B=true) :
      (1≤(total v B:ℝ)) ↔ 1≤(total w B:ℝ) := by
    obtain ⟨hND,hRange⟩ := valid_mem hValid
    have hSub : B.toFinset⊆Finset.range m := fun g hg =>
      Finset.mem_range.mpr (hRange g (List.mem_toFinset.mp hg))
    have hh := h B.toFinset hSub
    have hV : total v B=∑ i ∈ B.toFinset, v i := sum_list_finset v B hND
    have hW : total w B=∑ i ∈ B.toFinset, w i := sum_list_finset w B hND
    constructor <;> intro H
    · have H' : 1≤total v B := by exact_mod_cast H
      rw [hV] at H'
      exact_mod_cast (hW.symm ▸ hh.mp H')
    · have H' : 1≤total w B := by exact_mod_cast H
      rw [hW] at H'
      exact_mod_cast (hV.symm ▸ hh.mpr H')
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hP p
    obtain ⟨B,hV,hPrice,hVal⟩ := hP p
    exact ⟨B,hV,hPrice,(hB B hV).mp hVal⟩
  · intro hP p
    obtain ⟨B,hV,hPrice,hVal⟩ := hP p
    exact ⟨B,hV,hPrice,(hB B hV).mpr hVal⟩
  · intro hC S hV hND hVal
    exact hC S hV hND (fun B hBS =>
      (hB B (List.all_eq_true.mp hV B hBS)).mpr (hVal B hBS))
  · intro hC S hV hND hVal
    exact hC S hV hND (fun B hBS =>
      (hB B (List.all_eq_true.mp hV B hBS)).mp (hVal B hBS))

/-- The quantitative input need only supply rational proper
instances in the normal bin-covering range. The same gap and
required copy count survive in the exact distinct-value
restriction used by Proposition 6. -/
theorem distinct_equal_budget_obstruction (m r K : ℕ) (v : Utility)
    (hRange : ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2)
    (ε : ℚ) (hε : 0<ε)
    (hCover : ProperCoverBound m v K) (hAPS : AnyPriceAtLeast m v (1/(r:ℝ)) 1) :
    ∃ w : Utility, (∀ g<m, 0≤w g ∧ |w g-1/3|<ε) ∧
      (∀ i j, i<m → j<m → i≠j → w i≠w j) ∧
      AnyPriceAtLeast m w (1/(r:ℝ)) 1 ∧ ProperCoverBound m w K ∧
      ∀ B : Allocation, B.length=r → validAllocation m B=true →
        (∀ b ∈ B, 1≤(total w b:ℝ)) → r-K≤copyCost m B := by
  obtain ⟨w,hW,hDistinct,hSame⟩ := distinct_rational_covers_near_third m v ε hε hRange
  obtain ⟨hA,hC⟩ := covering_threshold_transport m v w hSame (1/(r:ℝ)) K
  exact ⟨w,hW,hDistinct,hA.mp hAPS,hC.mp hCover,
    fun B hLen hv hs => proper_covering_copies m r K w (hC.mp hCover) B hLen hv hs⟩

end MMS.Paper

namespace MMS.Paper

/-- The universal cap restricted to equal budgets, one common
valuation, and distinct rational values within ε of one third. -/
def UniformNearThirdSafe (ε : ℚ) (δ κ : ℝ) : Prop :=
  0≤κ ∧ κ≤1 ∧
    ∀ n m : ℕ, 0<m → ∀ (v : Utility) (b s : ℝ),
      (∀ g<m, 0≤v g ∧ |v g-1/3|<ε) →
      (∀ i j, i<m → j<m → i≠j → v i≠v j) →
      0<b → b≤κ → (n:ℝ)*b<1-δ → IsAnyPrice m v b s →
      ∃ A : Allocation, A.length=n ∧ validAllocation m A=true ∧ (flatten A).Nodup ∧
        ∀ B ∈ A, s≤(total v B:ℝ)

noncomputable def uniformNearThirdCap (ε : ℚ) (δ : ℝ) : ℝ :=
  sSup {κ : ℝ | UniformNearThirdSafe ε δ κ}

theorem uniform_near_third_cap_bound (ε : ℚ) (hε : 0<ε)
    (δ : ℝ) (m n r K : ℕ) (hm : 0<m) (hr : 0<r) (hN : K<n)
    (hBudget : (n:ℝ)/(r:ℝ)<1-δ) (v : Utility)
    (hRange : ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2)
    (hCover : ProperCoverBound m v K) (hAPS : AnyPriceAtLeast m v (1/(r:ℝ)) 1) :
    uniformNearThirdCap ε δ≤1/(r:ℝ) := by
  have hNempty : ∃ κ, UniformNearThirdSafe ε δ κ := by
    refine ⟨0,le_rfl,by norm_num,?_⟩
    intro _ _ _ _ b _ _ _ h hle
    exact (h.not_ge hle).elim
  apply csSup_le hNempty
  intro κ hκ
  by_contra hn
  obtain ⟨w,hW,hDistinct,hA,hC,_⟩ :=
    distinct_equal_budget_obstruction m r K v hRange ε hε hCover hAPS
  obtain ⟨s,hs⟩ := exists_anyPrice m hm w (1/(r:ℝ)) (by positivity)
  have hValue : 1≤s := by
    by_contra hn
    exact hs.2 1 (lt_of_not_ge hn) hA
  obtain ⟨B,hLen,hB,hND,hV⟩ := hκ.2.2 n m hm w (1/(r:ℝ)) s hW hDistinct
    (by positivity) (lt_of_not_ge hn).le (by simpa [mul_one_div] using hBudget) hs
  have hBound := hC B hB hND (fun b hb => hValue.trans (hV b hb))
  exact hN.not_ge (hLen ▸ hBound)

theorem uniform_near_third_covering_ratio (ε : ℚ) (hε : 0<ε)
    (δ θ F ρ : ℝ) (hδ : 0<δ) (hθ : 0<θ) (hF : 0<F) (hρ : 0<ρ)
    (hRatio : F≤ρ*(θ*F-δ)) (hRoom : 2*δ+δ*(θ*F+1)≤θ*F-δ)
    (m K : ℕ) (hm : 0<m)
    (hGap : θ*F+1<((⌊θ*F/δ⌋₊-K : ℕ):ℝ)) (v : Utility)
    (hRange : ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2)
    (hCover : ProperCoverBound m v K)
    (hAPS : AnyPriceAtLeast m v (1/(⌊θ*F/δ⌋₊:ℝ)) 1) :
    uniformNearThirdCap ε δ*F/δ≤ρ := by
  let r := ⌊θ*F/δ⌋₊
  let h := ⌊δ*r⌋₊+1
  let n := r-h
  obtain ⟨hrLow,hrHigh,hhLow,hhHigh⟩ := covering_parameters δ θ F hδ hθ hF
  have hR : 0<(r:ℝ) := by
    have hPos : 0<δ*r := by nlinarith [mul_pos hδ (show 0<θ*F+1 by positivity)]
    exact pos_of_mul_pos_right hPos hδ.le
  have hN : h+2≤r := by
    have h := mul_le_mul_of_nonneg_left hhHigh hδ.le
    have he : δ*((h:ℝ)+2)≤δ*r := by linarith
    exact_mod_cast (le_of_mul_le_mul_left he hδ)
  have hn : (n:ℝ)+(h:ℝ)=r := by exact_mod_cast (show n+h=r by dsimp [n]; omega)
  have hKn : K<n := by
    have hh : h<r-K := by exact_mod_cast hhHigh.trans_lt hGap
    dsimp [n]
    omega
  have hBudget : (n:ℝ)/r<1-δ := by apply (div_lt_iff₀ hR).mpr; nlinarith
  have hCap := uniform_near_third_cap_bound ε hε δ m n r K hm (by exact_mod_cast hR)
    hKn hBudget v hRange hCover hAPS
  calc
    _ ≤ (1/(r:ℝ))*F/δ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCap hF.le) hδ.le
    _ = F/(δ*r) := by field_simp
    _ ≤ ρ := (div_le_iff₀ (mul_pos hδ hR)).mpr
      (hRatio.trans (mul_le_mul_of_nonneg_left hrLow.le hρ.le))

end MMS.Paper

namespace MMS.Paper

/-- The near-third restriction has the same eventual bound by
every ratio above eight, using exactly the rational covering
family in the original bins. -/
theorem eventual_uniform_near_third_ratio (ε : ℚ) (hε : 0<ε)
    (hFam : CoveringFamilyWith (fun m v => ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2))
    (ρ : ℝ) (hρ : 8<ρ) :
    ∃ δ₀>0, ∀ δ : ℝ, 0<δ → δ<δ₀ →
      uniformNearThirdCap ε δ*coveringScale (1/δ)/δ≤ρ := by
  apply eventual_covering_application _ hFam ρ hρ
  intro δ θ F K v hδ _ hθ hF hρ' hRatio hRoom hGoods hGap hRange hCover hAPS
  exact uniform_near_third_covering_ratio ε hε δ θ F ρ hδ hθ hF hρ'
    hRatio hRoom _ K hGoods hGap v hRange hCover hAPS

end MMS.Paper
