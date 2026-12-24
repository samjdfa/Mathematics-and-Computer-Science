import MMS.ProperCoverOrdinaryShare

open scoped BigOperators

namespace MMS.Paper

private theorem cover_mass_balance (m : ℕ) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ) :
    (∑ B ∈ P, x B*(∑ g ∈ B, (v g:ℝ))) =
      ∑ g : Fin m, (v g:ℝ)*(∑ B ∈ P with g ∈ B, x B) := by
  classical
  calc
    _ = ∑ B ∈ P, ∑ g : Fin m, if g∈B then x B*(v g:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum,← Finset.sum_filter]
      simp
    _ = ∑ g : Fin m, ∑ B ∈ P, if g∈B then x B*(v g:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      by_cases h : g∈B <;> simp [h,mul_comm]

/-- Every feasible covering certificate is bounded by total value.
The estimate follows from exchanging the two finite sums over
patterns and original goods. -/
theorem fractional_cover_mass_le_value (m : ℕ) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hv : ∀ g<m, 0≤v g) (hx : ∀ B∈P, 0≤x B)
    (hLoad : ∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)≤1)
    (hVal : ∀ B∈P, 1≤∑ g ∈ B, (v g : ℝ)) :
    (∑ B ∈ P, x B)≤∑ g : Fin m, (v g:ℝ) := by
  classical
  calc
    _ ≤ ∑ B ∈ P, x B*(∑ g ∈ B, (v g:ℝ)) :=
      Finset.sum_le_sum (fun B hB => by simpa using mul_le_mul_of_nonneg_left (hVal B hB) (hx B hB))
    _ = ∑ g : Fin m, (v g:ℝ)*(∑ B ∈ P with g ∈ B, x B) :=
      cover_mass_balance m v P x
    _ ≤ _ := Finset.sum_le_sum (fun g _ => by
      simpa using mul_le_mul_of_nonneg_left (hLoad g) (show (0:ℝ)≤v g by exact_mod_cast hv g g.isLt))

private theorem tight_sum_terms {I : Type*} (s : Finset I) (f g : I → ℝ)
    (h : ∀ i∈s, f i≤g i) (he : (∑ i ∈ s, f i)=(∑ i ∈ s, g i)) :
    ∀ i∈s, f i=g i := by
  intro i hi
  by_contra hn
  exact (Finset.sum_lt_sum h ⟨i,hi,lt_of_le_of_ne (h i hi) hn⟩).ne he

/-- In the balanced case, a fractional cover of mass r uses
only unit-valued patterns and fills every positively valued good.
This retains the individual multiplicities of the LP witness. -/
theorem balanced_cover_saturated (m r : ℕ) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hv : ∀ g<m, 0<v g) (hx : ∀ B∈P, 0≤x B)
    (hMass : (∑ B ∈ P, x B)=r) (hTotal : (∑ g : Fin m, (v g:ℝ))=r)
    (hLoad : ∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)≤1)
    (hVal : ∀ B∈P, 1≤∑ g ∈ B, (v g : ℝ)) :
    (∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)=1) ∧
      (∀ B∈P, 0<x B → (∑ g ∈ B, (v g:ℝ))=1) := by
  classical
  let c (B : Finset (Fin m)) := ∑ g ∈ B, (v g:ℝ)
  let load (g : Fin m) := ∑ B ∈ P with g∈B, x B
  have hLow (B : Finset (Fin m)) (hB : B∈P) : x B≤x B*c B := by
    simpa using mul_le_mul_of_nonneg_left (hVal B hB) (hx B hB)
  have hUp (g : Fin m) (_ : g∈(Finset.univ : Finset (Fin m))) :
      (v g:ℝ)*load g≤(v g:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (hLoad g) (show (0:ℝ)≤v g by exact_mod_cast (hv g g.isLt).le)
  have hSandwich : (∑ B ∈ P, x B*c B)=r := by
    apply le_antisymm
    · rw [cover_mass_balance]
      exact (Finset.sum_le_sum hUp).trans_eq hTotal
    · exact hMass.symm.trans_le (Finset.sum_le_sum hLow)
  constructor
  · intro g
    have he : (∑ j : Fin m, (v j:ℝ)*load j)=(∑ j : Fin m, (v j:ℝ)) := by
      rw [← cover_mass_balance,hSandwich,hTotal]
    have hEq := tight_sum_terms Finset.univ _ _ hUp he g (Finset.mem_univ g)
    have hp : (v g:ℝ)≠0 := by exact_mod_cast (hv g g.isLt).ne'
    exact mul_left_cancel₀ hp (hEq.trans (mul_one _).symm)
  · intro B hB hpos
    have hEq := tight_sum_terms P _ _ hLow (hMass.trans hSandwich.symm) B hB
    exact mul_left_cancel₀ hpos.ne' (hEq.symm.trans (mul_one _).symm)

/-- A unit-valued covering pattern in the normal item-size range
is a triple. Thus a balanced optimum is a fractional perfect
matching of the actual unit-valued triples. -/
theorem unit_pattern_three (m : ℕ) (v : Utility)
    (hv : ∀ i<m, (1:ℚ)/4<v i ∧ v i<(1:ℚ)/2) (B : Finset (Fin m))
    (he : (∑ i ∈ B, (v i:ℝ))=1) : B.card=3 := by
  have bh : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at he
    norm_num at he
  have hl := Finset.sum_lt_sum_of_nonempty bh (fun i _ =>
    (show (1:ℝ)/4<v i by exact_mod_cast (hv i i.isLt).1))
  have hh := Finset.sum_lt_sum_of_nonempty bh (fun i _ =>
    (show (v i:ℝ)<1/2 by exact_mod_cast (hv i i.isLt).2))
  rw [he,Finset.sum_const,nsmul_eq_mul] at hl hh
  have hL : 2<(B.card:ℝ) := by linarith
  have hH : (B.card:ℝ)<4 := by linarith
  exact (show 2<B.card ∧ B.card<4 from ⟨by exact_mod_cast hL,by exact_mod_cast hH⟩) |> fun h => by omega

theorem balanced_cover_pattern_support (m r : ℕ) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hv : ∀ g<m, (1:ℚ)/4<v g ∧ v g<(1:ℚ)/2) (hx : ∀ B∈P, 0≤x B)
    (hMass : (∑ B ∈ P, x B)=r) (hTotal : (∑ g : Fin m, (v g:ℝ))=r)
    (hLoad : ∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)≤1)
    (hVal : ∀ B∈P, 1≤∑ g ∈ B, (v g : ℝ)) :
    m=3*r ∧
    (∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)=1) ∧
    (∀ B∈P, 0<x B → B.card=3 ∧ (∑ g ∈ B, (v g:ℝ))=1) := by
  classical
  obtain ⟨hG,hP⟩ := balanced_cover_saturated m r v P x
    (fun g hg => (by norm_num : (0:ℚ)<1/4).trans (hv g hg).1) hx hMass hTotal hLoad hVal
  have hThree (B : Finset (Fin m)) (hB : B∈P) (hp : 0<x B) :
      B.card=3 ∧ (∑ g ∈ B, (v g:ℝ))=1 :=
    ⟨unit_pattern_three m v hv B (hP B hB hp),hP B hB hp⟩
  refine ⟨?_,hG,hThree⟩
  have hCount : (∑ g : Fin m, ∑ B ∈ P with g∈B, x B) =
      ∑ B ∈ P, (B.card:ℝ)*x B := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B _
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hM : (m:ℝ)=3*(r:ℝ) := calc
    _ = ∑ g : Fin m, ∑ B ∈ P with g∈B, x B := by simp [hG]
    _ = _ := hCount
    _ = ∑ B ∈ P, 3*x B := by
      apply Finset.sum_congr rfl
      intro B hB
      by_cases hp : 0<x B
      · simp [(hThree B hB hp).1]
      · have hz : x B=0 := le_antisymm (le_of_not_gt hp) (hx B hB)
        simp [hz]
    _ = _ := by rw [← Finset.mul_sum,hMass]
  exact_mod_cast hM

end MMS.Paper

namespace MMS.Paper

/-- The balanced certificate gives the exact equal-budget AnyPrice
share. The lower inequality uses every feasible price vector and
the upper one uses the valuation-proportional price vector. -/
theorem balanced_cover_exact_anyPrice (m r : ℕ) (hr : 0<r) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hv : ∀ g<m, 0≤v g) (hx : ∀ B∈P, 0≤x B)
    (hMass : (∑ B ∈ P, x B)=r) (hTotal : (∑ g : Fin m, (v g:ℝ))=r)
    (hLoad : ∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)≤1)
    (hVal : ∀ B∈P, 1≤∑ g ∈ B, (v g : ℝ)) :
    IsAnyPrice m v (1/(r:ℝ)) 1 := by
  have hRange : (total v (List.range m):ℝ)=r := by
    let f : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    have he : Finset.univ.map f=(List.range m).toFinset := by
      ext j
      simp only [Finset.mem_map,Finset.mem_univ,true_and,List.mem_toFinset,List.mem_range]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt,fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
    unfold total
    rw [sum_list_finset _ _ List.nodup_range,← he,Finset.sum_map]
    push_cast
    exact hTotal
  have hPos : 0<total v (List.range m) := by
    have h : (0:ℝ)<(total v (List.range m):ℝ) := by rw [hRange]; positivity
    exact_mod_cast h
  refine ⟨fractional_proper_at_least m r hr v P x hx hMass hLoad hVal,?_⟩
  intro s hs hS
  have hCap := proportional_price_upper hv hPos (1/(r:ℝ)) s hS
  rw [hRange,one_div_mul_cancel₀ (by positivity : (r:ℝ)≠0)] at hCap
  exact hs.not_ge hCap

/-- At a balanced common valuation the same exact instance
requires copies for AnyPrice, while one ordinary MMS partition
serves all equal-valued agents. -/
theorem balanced_cover_copy_gap (m r K : ℕ) (hr : 0<r) (hK : K<r) (v : Utility)
    (P : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hv : ∀ g<m, 0≤v g) (hx : ∀ B∈P, 0≤x B)
    (hMass : (∑ B ∈ P, x B)=r) (hTotal : (∑ g : Fin m, (v g:ℝ))=r)
    (hLoad : ∀ g : Fin m, (∑ B ∈ P with g ∈ B, x B)≤1)
    (hVal : ∀ B∈P, 1≤∑ g ∈ B, (v g : ℝ)) (hCover : ProperCoverBound m v K) :
    IsAnyPrice m v (1/(r:ℝ)) 1 ∧
    (∀ A : Allocation, A.length=r → validAllocation m A=true →
      (∀ b ∈ A, 1≤(total v b:ℝ)) → r-K≤copyCost m A) ∧
    ∃ s<1, IsRationalMMS r m v s ∧
      ∃ A : Allocation, IsPartition r m A ∧ (∀ b∈A, s≤total v b) ∧ copyCost m A=0 := by
  obtain ⟨s,hs,hMMS,hAPS,_,_,_,_,_,_⟩ :=
    proper_covering_separates_shares r m K hr hK v hCover
      (fractional_proper_at_least m r hr v P x hx hMass hLoad hVal)
  obtain ⟨A,hA,hS⟩ := hMMS.1
  have hAll : (flatten A).Nodup := hA.2.nodup_iff.mpr List.nodup_range
  have hRange (g : ℕ) (hg : g∈flatten A) : g<m :=
    List.mem_range.mp (hA.2.mem_iff.mp hg)
  refine ⟨balanced_cover_exact_anyPrice m r hr v P x hv hx hMass hTotal hLoad hVal,
    proper_covering_copies m r K v hCover,s,hs,hMMS,A,hA,hS,?_⟩
  rw [cost_eq,extra_of_nodup _ _ hAll hRange]

end MMS.Paper
