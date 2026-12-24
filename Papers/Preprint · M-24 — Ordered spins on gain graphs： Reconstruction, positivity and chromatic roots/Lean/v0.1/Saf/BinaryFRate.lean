import Saf.BinaryFSpinWeights

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

open FArc

variable {G Q : Type*} [Group G] [Fintype Q] [PartialOrder Q] [Nonempty Q] [DecidableLE Q]

private theorem fCycle_memChoices : fCycle∈fCycleChoices := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),Or.inr ?_⟩
  intro i
  fin_cases i <;> simp [shortPath,fCycle]

private theorem fUnsigned_zero (s : ℝ) (S : Finset FArc) :
    fUnsignedFactor s 0 S =
      if fMissing S=0 then -1/s else if fMissing S=1 then 1/s else 0 := by
  unfold fUnsignedFactor
  split
  · rfl
  · rename_i h
    by_cases h' : fMissing S=1
    · simp [h']
    · have he : fMissing S-1≠0 := by omega
      simp [h',zero_pow he]

theorem positive_cycle_zero_sum (s : ℝ) (hs : 0<s) (count : Finset FArc → ℝ)
    (hNon : ∀ S, 0≤count S) (hAll : 0<count fCycle)
    (hMono : ∀ S⊆fCycle, count fCycle≤count S) :
    0<∑ S∈fCycleChoices,fUnsignedFactor s 0 S*count S := by
  classical
  let U := fCycleChoices.erase fCycle
  let S₀ := fCycle.erase long₀
  let S₁ := fCycle.erase long₂
  let weight (S : Finset FArc) := fUnsignedFactor s 0 S*count S
  have hRest (S : Finset FArc) (hS : S∈U) : 0≤weight S := by
    obtain ⟨he,hC⟩ := Finset.mem_erase.mp hS
    have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hn : fMissing S≠0 := by
      intro h
      have hEmpty : fCycle \ S=∅ := Finset.card_eq_zero.mp h
      apply he
      exact Finset.Subset.antisymm hSub (fun e he' => by
        by_contra hn
        have hm := Finset.mem_sdiff.mpr ⟨he',hn⟩
        rw [hEmpty] at hm
        exact Finset.notMem_empty _ hm)
    rw [weight,fUnsigned_zero,if_neg hn]
    split
    · exact mul_nonneg (div_nonneg zero_le_one hs.le) (hNon S)
    · simp
  have hS₀ : S₀∈U := by
    refine Finset.mem_erase.mpr ⟨by decide,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),Or.inr ?_⟩⟩
    intro j
    fin_cases j <;> simp [S₀,shortPath,fCycle]
  have hS₁ : S₁∈U := by
    refine Finset.mem_erase.mpr ⟨by decide,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _),Or.inr ?_⟩⟩
    intro j
    fin_cases j <;> simp [S₁,shortPath,fCycle]
  have hKeep : ({S₀,S₁} : Finset (Finset FArc))⊆U := by simp [hS₀,hS₁]
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg hKeep (fun S hS _ => hRest S hS)
  have hNe : S₀≠S₁ := by decide
  rw [Finset.sum_insert (by simpa using hNe),Finset.sum_singleton] at hSum
  have hMiss₀ : fMissing S₀=1 := by decide
  have hMiss₁ : fMissing S₁=1 := by decide
  have hw₀ : weight S₀=count S₀/s := by rw [weight,fUnsigned_zero,hMiss₀]; simp; ring
  have hw₁ : weight S₁=count S₁/s := by rw [weight,fUnsigned_zero,hMiss₁]; simp; ring
  have hEnd : weight fCycle=-(count fCycle/s) := by
    simp [weight,fUnsigned_zero,fMissing]
    ring
  rw [hw₀,hw₁] at hSum
  have hL₀ := div_le_div_of_nonneg_right (hMono S₀ (Finset.erase_subset _ _)) hs.le
  have hL₁ := div_le_div_of_nonneg_right (hMono S₁ (Finset.erase_subset _ _)) hs.le
  have hPos := div_pos hAll hs
  change 0<∑ S∈fCycleChoices,weight S
  rw [← Finset.insert_erase fCycle_memChoices,Finset.sum_insert (Finset.notMem_erase _ _),hEnd]
  linarith

theorem binaryF_at_zero (A : RightAction G Q) (h : ℕ) [LinearOrder FArc] [LinearOrder (BinaryFEdge h)] :
    0<minusOneReal A (binaryFGraph G h) 0 := by
  classical
  let D := binaryFGraph G h
  let N (S : Finset FArc) : ℝ := (successfulSubsets (successOn A D) (binaryFSelection h S)).card
  rw [binaryF_eval_subsets]
  apply positive_cycle_zero_sum _ (by positivity) N (fun _ => by unfold N; positivity)
  · let f : BinaryFVertex h → Q := fun _ => Classical.choice inferInstance
    have hf : f∈successfulSubsets (successOn A D) (binaryFSelection h fCycle) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e _ => ?_⟩
      simp [D,binaryFGraph,successOn,A.act_one,f]
    exact_mod_cast Finset.card_pos.mpr ⟨f,hf⟩
  · intro S hS
    have he : binaryFSelection h S⊆binaryFSelection h fCycle := Finset.union_subset_union
      (Finset.map_subset_map.mpr (Finset.union_subset_union (Finset.Subset.refl _) hS))
      (Finset.Subset.refl _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans (Finset.mem_filter.mp hf).2⟩

theorem binaryF_negative_samples (A : RightAction G Q) (hStrict : ∃ a b : Q, a<b)
    (ord : ∀ h, LinearOrder (BinaryFEdge h)) [LinearOrder FArc] :
    ∃ c>0, ∃ H : ℕ, ∀ h≥H,
      letI := ord h
      let ε := Real.exp (-c*2^h/8)
      ∃ z, (z=ε/2 ∨ z=ε) ∧ minusOneReal A (binaryFGraph G h) z<0 := by
  obtain ⟨H₀,c,hc,hCon⟩ := binary_root_concentration hStrict
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  obtain ⟨H₁,hH⟩ := eventually_power_comparison 1 (c/8) (max 16 (4096*s^12))
    le_rfl (by positivity) (by positivity)
  refine ⟨c,hc,max H₀ H₁,fun h hh => ?_⟩
  letI := ord h
  let ε := Real.exp (-c*2^h/8)
  let p := binaryFAttachment (Q := Q) false h
  let q := binaryFAttachment (Q := Q) true h
  have hε : 0<ε := Real.exp_pos _
  obtain ⟨_,hLarge⟩ := hH h ((le_max_right _ _).trans hh)
  have hSmall : ε≤1/16 := by
    have he : ε=(Real.exp ((c/8)*2^h))⁻¹ := by dsimp [ε]; rw [← Real.exp_neg]; congr 1; ring
    rw [he]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith [le_max_left (16:ℝ) (4096*s^12)])
  have hPair (x y : Q) (hxy : x≤y) : p x*q y≤Real.exp (-c*2^h) := by
    have hc' := hCon (h+1) (by have := le_max_left H₀ H₁; omega) x y hxy
    have hP := (binaryFAttachment_unit (Q := Q) false h).1 x
    have hQ := (binaryFAttachment_unit (Q := Q) true h).1 y
    have hExp : Real.exp (-c*2^(h+1))=(Real.exp (-c*2^h))^2 := by
      rw [← Real.exp_nat_mul,pow_succ]; congr 1; push_cast; ring
    rw [← show p x^2=normalizedBinaryIn (h+1) x from binaryFAttachment_squared false h x,
      ← show q y^2=normalizedBinaryOut (h+1) y from binaryFAttachment_squared true h y,hExp,min_le_iff] at hc'
    rcases hc' with he|he
    · exact (mul_le_of_le_one_right hP.1 hQ.2).trans (by
        nlinarith [sq_nonneg (p x-Real.exp (-c*2^h)),Real.exp_pos (-c*2^h)])
    · exact (mul_le_of_le_one_left hQ.1 hP.2).trans (by
        nlinarith [sq_nonneg (q y-Real.exp (-c*2^h)),Real.exp_pos (-c*2^h)])
  obtain ⟨z,hz,hBound⟩ := fCore_two_test_points p q (binaryFAttachment_unit false h).1
    (binaryFAttachment_unit true h).1 (binaryFAttachment_unit false h).2
    (binaryFAttachment_unit true h).2 (Real.exp (-c*2^h)) (by positivity) hPair ε hε hSmall
  have hErr : 64*s^8*Real.exp (-c*2^h)<ε^4/(64*s^4) := by
    have hPow : ε^4/Real.exp (-c*2^h)=Real.exp (c*2^h/2) := by
      dsimp [ε]
      rw [← Real.exp_nat_mul,← Real.exp_sub]
      congr 1
      push_cast
      ring
    have hL : 4096*s^12<Real.exp (c*2^h/2) :=
      ((le_max_right _ _).trans_lt hLarge).trans_le
        (Real.exp_le_exp.mpr (by nlinarith [show 0≤(2:ℝ)^h by positivity]))
    rw [← hPow] at hL
    have h := (lt_div_iff₀ (Real.exp_pos _)).mp hL
    apply (lt_div_iff₀ (by positivity)).mpr
    convert h using 1 <;> ring
  have hNeg : fCoreTotal p q (z/Fintype.card Q)<0 := hBound.trans_lt (by linarith)
  have hz₀ : 0<z := hz.elim (fun h => by rw [h]; positivity) (fun h => h.symm ▸ hε)
  have hF := binaryF_formula A h z
  have hn : z*minusOneReal A (binaryFGraph G h) z<0 := hF ▸
    mul_neg_of_pos_of_neg (by
      have h₁ := (attachedBinaryRaw_pos (Q := Q) false h (Classical.choice inferInstance)).trans_le
        ((le_abs_self _).trans (value_le_max _ _))
      have h₂ := (attachedBinaryRaw_pos (Q := Q) true h (Classical.choice inferInstance)).trans_le
        ((le_abs_self _).trans (value_le_max _ _))
      exact pow_pos (mul_pos h₁ h₂) _) hNeg
  exact ⟨z,hz,neg_of_mul_neg_right hn hz₀.le⟩

theorem binaryF_positive_roots (A : RightAction G Q) (hStrict : ∃ a b : Q, a<b)
    (ord : ∀ h, LinearOrder (BinaryFEdge h)) [LinearOrder FArc] :
    ∃ c>0, ∃ H : ℕ, ∀ h≥H,
      letI := ord h
      ∃ z∈Set.Ioo (0:ℝ) (Real.exp (-c*2^h/8)), minusOneReal A (binaryFGraph G h) z=0 := by
  obtain ⟨c,hc,H,hNegative⟩ := binaryF_negative_samples A hStrict ord
  refine ⟨c,hc,H,fun h hh => ?_⟩
  letI := ord h
  let D := binaryFGraph G h
  let f := minusOneReal A D
  let ε := Real.exp (-c*2^h/8)
  have hz := hNegative h hh
  obtain ⟨a,ha,h₁⟩ := hz
  have hε : 0<ε := Real.exp_pos _
  have ha₀ : 0<a := ha.elim (fun h => by rw [h]; positivity) (fun h => h.symm ▸ hε)
  have haε : a≤ε := ha.elim (fun h => by rw [h]; linarith) le_of_eq
  have h₀ : 0<f 0 := binaryF_at_zero A h
  have hc' : Continuous (fun z => -f z) := by
    change Continuous (fun z : ℝ => -eval₂ (Rat.castHom ℝ) (-z) (negativeF A D))
    rw [← show (fun z : ℝ => ((negativeF A D).map (Rat.castHom ℝ)).eval (-z)) =
      (fun z : ℝ => eval₂ (Rat.castHom ℝ) (-z) (negativeF A D)) by
        funext z
        rw [Polynomial.eval_map]]
    exact (((negativeF A D).map (Rat.castHom ℝ)).continuous.comp continuous_neg).neg
  have hSign : f a<0 := h₁
  obtain ⟨z,hz,hEq⟩ := intermediate_value_Icc ha₀.le hc'.continuousOn
    (show (0:ℝ)∈Set.Icc (-f 0) (-f a) from ⟨by linarith,by linarith⟩)
  have hp : f z=0 := by linarith
  have hlt : z<a := lt_of_le_of_ne hz.2 (fun h => hSign.ne (h ▸ hp))
  exact ⟨z,⟨lt_of_le_of_ne hz.1 (fun h => h₀.ne' (h.symm ▸ hp)),hlt.trans_le haε⟩,hp⟩

theorem binaryF_root_rate (A : RightAction G Q) (hStrict : ∃ a b : Q, a<b)
    (ord : ∀ h, LinearOrder (BinaryFEdge h)) [LinearOrder FArc] :
    ∃ c>0, ∃ N₀ : ℕ, ∀ N≥N₀, ∃ h : ℕ,
      Fintype.card (BinaryFVertex h)≤N ∧ letI := ord h
      ∃ z∈Set.Ioo (0:ℝ) (Real.exp (-c*N)), minusOneReal A (binaryFGraph G h) z=0 := by
  obtain ⟨c,hc,H,hRoots⟩ := binaryF_positive_roots A hStrict ord
  let size (h : ℕ) := Fintype.card (BinaryFVertex h)
  have hSize (h : ℕ) : size h=2^(h+3)+4 := by
    have he := (binaryF_order h).1
    have hp : 0<2^(h+1) := by positivity
    change size h=8+4*(2^(h+1)-1) at he
    rw [show h+3=(h+1)+2 by omega,pow_add]
    norm_num
    omega
  have hMono : Monotone size := by
    intro a b h
    rw [hSize,hSize]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right h 3)) _
  refine ⟨c/160,by positivity,size H,fun N hN => ?_⟩
  have hAny : ∃ h, N<size h := by
    refine ⟨N,?_⟩
    rw [hSize]
    have hp := Nat.lt_two_pow_self (N+3)
    omega
  let k := Nat.find hAny
  have hk : N<size k := Nat.find_spec hAny
  have hk₀ : 0<k := by
    by_contra hn
    have hh := hMono (Nat.zero_le H)
    rw [Nat.eq_zero_of_not_pos hn] at hk
    omega
  let h := k-1
  have hk' : h+1=k := by dsimp [h]; omega
  have hn : size h≤N := le_of_not_gt (Nat.find_min hAny (by dsimp [h]; omega))
  have hh : H≤h := by
    by_contra hn
    have hq := hMono (show k≤H by omega)
    omega
  obtain ⟨z,hz,hz'⟩ := hRoots h hh
  have hBig : (N:ℝ)≤20*(2:ℝ)^h := by
    have hBound : N<2^(h+1+3)+4 := by rw [← hSize,hk']; exact hk
    have hBound' : (N:ℝ)<(2:ℝ)^(h+1+3)+4 := by exact_mod_cast hBound
    rw [show h+1+3=h+4 by omega,pow_add] at hBound'
    have hp : 1≤(2:ℝ)^h := one_le_pow₀ (by norm_num)
    norm_num at hBound'
    linarith
  have he : Real.exp (-c*2^h/8)≤Real.exp (-(c/160)*N) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hBig hc.le])
  exact ⟨h,hn,z,⟨hz.1,hz.2.trans_le he⟩,hz'⟩

end Saf.OrderedWitness
