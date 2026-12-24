import Saf.OrderedFSpinSum

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

open FArc

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q]

private theorem fMissing_eq_zero {S : Finset FArc} (h : S⊆fCycle) :
    fMissing S=0 ↔ S=fCycle := by
  constructor
  · intro h₀
    have hEmpty : fCycle \ S=∅ := Finset.card_eq_zero.mp h₀
    apply Finset.Subset.antisymm h
    intro e he
    by_contra hn
    have hh : e∈fCycle \ S := Finset.mem_sdiff.mpr ⟨he,hn⟩
    simpa [hEmpty] using hh
  · rintro rfl
    simp [fMissing]

theorem fDecorated_at_zero_positive (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] :
    0<minusOneReal A (fDecorated G r) 0 := by
  classical
  let D := fDecorated G r
  let s : ℝ := Fintype.card Q
  let N := 16*r+8
  let count (S : Finset FArc) : ℝ :=
    (successfulSubsets (successOn A D) (fSelection r S)).card
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hNonneg (S : Finset FArc) : 0≤count S := by unfold count; positivity
  have hMono {S T : Finset FArc} (h : S⊆T) : count T≤count S := by
    have hSel : fSelection r S⊆fSelection r T :=
      Finset.union_subset_union (Finset.map_subset_map.mpr (Finset.union_subset_union
        (Finset.Subset.refl _) h)) (Finset.Subset.refl _)
    have hCount : successfulSubsets (successOn A D) (fSelection r T)⊆
        successfulSubsets (successOn A D) (fSelection r S) := by
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSel.trans (Finset.mem_filter.mp hf).2⟩
    exact_mod_cast Finset.card_le_card hCount
  have hPos : 0<count fCycle := by
    let a : Q := Classical.choice inferInstance
    have h : (fun _ : FDecoratedVertex r => a)∈successfulSubsets (successOn A D) (fSelection r fCycle) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro e _
      simp [successOn,D,fDecorated,A.act_one]
    exact_mod_cast Finset.card_pos.mpr ⟨_,h⟩
  let term (S : Finset FArc) : ℝ := if fMissing S=1 then count S/s else 0
  have hEval : minusOneReal A D 0 =
      (∑ S∈fCycleChoices, ((-1:ℝ)^(N-1+(fSelection r S).card+
        (componentsCard D (fSelection r S)-1))*count S/s^(componentsCard D (fSelection r S)))*
          (0:ℝ)^(componentsCard D (fSelection r S)-1)) := by
    unfold minusOneReal negativeF normalizedNegative
    rw [neg_zero,eval₂_finset_sum,fSelection_image,
      Finset.sum_image (fun J hJ K hK h => fSelection_injective r hJ hK h)]
    apply Finset.sum_congr rfl
    intro S _
    rw [eval₂_monomial,(fDecorated_order r).1]
    push_cast
    rfl
  have hFull : fCycle∈fCycleChoices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),Or.inr ?_⟩
    intro i
    fin_cases i <;> simp [shortPath,fCycle]
  let rest := fCycleChoices.erase fCycle
  have hValue :
      minusOneReal A D 0 = -count fCycle/s+∑ S∈rest, term S := by
    rw [hEval,← Finset.insert_erase hFull,Finset.sum_insert (Finset.notMem_erase _ _)]
    have cFull : componentsCard D (fSelection r fCycle)=1 := by
      simpa [fSelection,fMissing] using (fDecorated_component_number (G := G) r fCycle (Finset.Subset.refl _))
    have nFull : (fSelection r fCycle).card=N := by
      have h := fSelection_card r fCycle (Finset.Subset.refl _)
      simpa [fMissing,N] using h
    rw [cFull,nFull]
    have hOdd : N-1+N+(1-1)=2*(N-1)+1 := by dsimp [N]; omega
    rw [hOdd,pow_add,pow_mul]
    norm_num
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hS' : S∈fCycleChoices := (Finset.mem_erase.mp hS).2
    have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
    have hJ := fSelection_card r S hSub
    have hNot : fMissing S≠0 := fun h₀ => (Finset.mem_erase.mp hS).1 ((fMissing_eq_zero hSub).mp h₀)
    have hc : componentsCard D (fSelection r S)=fMissing S := by
      rw [fSelection,fDecorated_component_number r S hSub,max_eq_right (Nat.pos_of_ne_zero hNot)]
    rw [hc]
    by_cases hOne : fMissing S=1
    · have hParity : N-1+(fSelection r S).card=2*((fSelection r S).card) := by
        change (fSelection r S).card+fMissing S=N at hJ
        omega
      rw [hOne]
      simp [term,hOne,hParity,pow_mul]
    · have hExp : fMissing S-1≠0 := by omega
      simp [term,hOne,zero_pow hExp]
  have hTerm (S : Finset FArc) : 0≤term S := by
    unfold term
    split
    · exact div_nonneg (hNonneg _) hs.le
    · exact le_rfl
  let S₀ := fCycle.erase long₀
  let S₁ := fCycle.erase long₂
  have hInventory : ({S₀,S₁} : Finset (Finset FArc))⊆rest := by
    have h₀ : S₀∈rest := by
      refine Finset.mem_erase.mpr ⟨by decide,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),Or.inr ?_⟩⟩
      intro i
      fin_cases i <;> simp [S₀,shortPath,fCycle]
    have h₁ : S₁∈rest := by
      refine Finset.mem_erase.mpr ⟨by decide,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),Or.inr ?_⟩⟩
      intro i
      fin_cases i <;> simp [S₁,shortPath,fCycle]
    simp [h₀,h₁]
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg hInventory (fun S _ _ => hTerm S)
  have h₀ : fMissing S₀=1 := by decide
  have h₁ : fMissing S₁=1 := by decide
  have hNe : S₀≠S₁ := by decide
  rw [Finset.sum_insert (by simpa using hNe),Finset.sum_singleton] at hLe
  have hL₀ := div_le_div_of_nonneg_right (hMono (Finset.erase_subset long₀ fCycle)) hs.le
  have hL₁ := div_le_div_of_nonneg_right (hMono (Finset.erase_subset long₂ fCycle)) hs.le
  have hLt : 0<count fCycle/s := div_pos hPos hs
  rw [hValue]
  simp only [term,h₀,h₁,if_true] at hLe
  change count fCycle/s≤count S₀/s at hL₀
  change count fCycle/s≤count S₁/s at hL₁
  linarith

/-- The connected bipartite witness with (16r+8) vertices
has an (F) root strictly below the manuscript tolerance. -/
theorem ordered_F_decorated_root (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] (hr : 1≤r)
    (ε : ℝ) (hε : ε≤1/16) (hStrict : ∃ x y : Q, x<y)
    (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    ∃ z∈Set.Ioo 0 ε, minusOneReal A (fDecorated G r) z=0 := by
  let f := minusOneReal A (fDecorated G r)
  have h₀ : 0<f 0 := fDecorated_at_zero_positive A r
  obtain ⟨a,ha,h₁⟩ := fDecorated_negative_sample A r ε hε hStrict hSmall
  have hε₀ : 0<ε := (by positivity : 0≤8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r).trans_lt hSmall
  have ha₀ : 0<a := ha.elim (fun h => by rw [h]; positivity) (fun h => h.symm ▸ hε₀)
  have haε : a≤ε := ha.elim (fun h => by rw [h]; linarith) le_of_eq
  have hc : Continuous (fun z => -f z) := by
    change Continuous (fun z : ℝ => -eval₂ (Rat.castHom ℝ) (-z) (negativeF A (fDecorated G r)))
    rw [← show (fun z : ℝ => ((negativeF A (fDecorated G r)).map (Rat.castHom ℝ)).eval (-z)) =
      (fun z : ℝ => eval₂ (Rat.castHom ℝ) (-z) (negativeF A (fDecorated G r))) by
        funext z
        rw [Polynomial.eval_map]]
    exact (((negativeF A (fDecorated G r)).map (Rat.castHom ℝ)).continuous.comp continuous_neg).neg
  have hMid : (0:ℝ)∈Set.Icc (-f 0) (-f a) := ⟨by linarith,by change f a<0 at h₁; linarith⟩
  obtain ⟨z,hz,hEq⟩ := intermediate_value_Icc ha₀.le hc.continuousOn hMid
  have hz₀ : f z=0 := by linarith
  have hzt : z<a := lt_of_le_of_ne hz.2 (fun h => by
    rw [h] at hz₀
    exact h₁.ne hz₀)
  have hzP : 0<z := lt_of_le_of_ne hz.1 (fun h => by rw [← h] at hz₀; exact h₀.ne' hz₀)
  exact ⟨z,⟨hzP,hzt.trans_le haε⟩,hz₀⟩

end Saf.OrderedWitness
