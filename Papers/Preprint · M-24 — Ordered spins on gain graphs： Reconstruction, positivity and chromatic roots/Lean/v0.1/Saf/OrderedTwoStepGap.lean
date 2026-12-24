import Saf.ShiftRatio

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q]

noncomputable def below (x : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun y => y≤x)

noncomputable def above (x : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun y => x≤y)

noncomputable def lowerSize (x : Q) : ℝ := (below x).card
noncomputable def upperSize (x : Q) : ℝ := (above x).card

noncomputable def incoming (x : Q) : ℝ := ∑ y ∈ below x, lowerSize y
noncomputable def outgoing (x : Q) : ℝ := ∑ y ∈ above x, upperSize y

theorem lowerSize_pos (x : Q) : 0<lowerSize x := by
  have h : 0<(below x).card := Finset.card_pos.mpr ⟨x,by classical; simp [below]⟩
  exact_mod_cast h

theorem upperSize_pos (x : Q) : 0<upperSize x := by
  have h : 0<(above x).card := Finset.card_pos.mpr ⟨x,by classical; simp [above]⟩
  exact_mod_cast h

private theorem below_mono {x y : Q} (h : x≤y) : below x⊆below y := by
  classical
  intro i hi
  simp only [below,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi.trans h

private theorem lowerSize_mono {x y : Q} (h : x≤y) : lowerSize x≤lowerSize y := by
  exact_mod_cast Finset.card_le_card (below_mono h)

private theorem lowerSize_one_le (x : Q) : 1≤lowerSize x := by
  have h : 1≤(below x).card := Finset.card_pos.mpr ⟨x,by classical; simp [below]⟩
  exact_mod_cast h

private theorem upperSize_one_le (x : Q) : 1≤upperSize x := by
  have h : 1≤(above x).card := Finset.card_pos.mpr ⟨x,by classical; simp [above]⟩
  exact_mod_cast h

theorem incoming_ge_size (x : Q) : lowerSize x≤incoming x := by
  calc
    _ = ∑ _y ∈ below x, (1:ℝ) := by simp [lowerSize]
    _ ≤ _ := Finset.sum_le_sum (fun y _ => lowerSize_one_le y)

theorem outgoing_ge_size (x : Q) : upperSize x≤outgoing x := by
  calc
    _ = ∑ _y ∈ above x, (1:ℝ) := by simp [upperSize]
    _ ≤ _ := Finset.sum_le_sum (fun y _ => upperSize_one_le y)

theorem outgoing_antitone {x y : Q} (h : x≤y) : outgoing y≤outgoing x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (upperSize_pos j).le)
  intro j hj
  simp only [above,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  exact h.trans hj

variable [Nonempty Q]

noncomputable def maxValue (f : Q → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image f).max' ⟨f (Classical.choice inferInstance),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem value_le_max (f : Q → ℝ) (x : Q) : f x≤maxValue f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem maxValue_attained (f : Q → ℝ) : ∃ x, f x=maxValue f := by
  classical
  unfold maxValue
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.max'_mem _ _)
  exact ⟨x,hx⟩

noncomputable def incomingMax : ℝ := maxValue (incoming (Q := Q))
noncomputable def outgoingMax : ℝ := maxValue (outgoing (Q := Q))

noncomputable def interval (x y : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun z => x≤z ∧ z≤y)

private theorem outgoing_pair_count (x : Q) :
    outgoing x=∑ v ∈ above x, ((interval x v).card:ℝ) := by
  classical
  calc
    _ = ∑ u ∈ above x, ∑ v : Q, if u≤v then (1:ℝ) else 0 := by
      unfold outgoing
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter]
      simp [upperSize,above]
    _ = ∑ v : Q, ∑ u ∈ above x, if u≤v then (1:ℝ) else 0 := Finset.sum_comm
    _ = ∑ v : Q, ((interval x v).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [above,interval,Finset.filter_filter]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have hnv : ¬ x≤v := by simpa [above] using hv
      have hz : interval x v=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hh : x≤u ∧ u≤v := by simpa [interval] using hu
        exact hnv (hh.1.trans hh.2)
      simp [hz]

private theorem incoming_interval_increment {x y : Q} (h : x≤y) :
    incoming x+lowerSize x*(((interval x y).card:ℝ)-1)≤incoming y := by
  classical
  let S := (interval x y).erase x
  have hX : x∈interval x y := by simp [interval,h]
  have hS (z : Q) (hz : z∈S) : x≤z ∧ z≤y ∧ z≠x := by
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
    exact ⟨(Finset.mem_filter.mp hz).2.1,(Finset.mem_filter.mp hz).2.2,hn⟩
  have hDis : Disjoint (below x) S := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    exact (hS z ht).2.2 (le_antisymm ((Finset.mem_filter.mp hz).2) (hS z ht).1)
  have hIncl : below x ∪ S⊆below y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact below_mono h hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hS z hz).2.1⟩
  have hCount : (S.card:ℝ)=((interval x y).card:ℝ)-1 := by
    have he := Finset.card_erase_add_one hX
    exact (sub_eq_iff_eq_add).mpr (by exact_mod_cast he)
  calc
    _ = incoming x+∑ z ∈ S, lowerSize x := by rw [Finset.sum_const,nsmul_eq_mul,hCount]; ring
    _ ≤ incoming x+∑ z ∈ S, lowerSize z :=
      add_le_add_left (Finset.sum_le_sum (fun z hz => lowerSize_mono (hS z hz).1)) _
    _ = ∑ z ∈ below x ∪ S, lowerSize z := (Finset.sum_union hDis).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hIncl (fun z _ _ => (lowerSize_pos z).le)

private theorem incoming_increase (x : Q) (h : ∃ y, x<y) :
    incoming x+lowerSize x*max 1 (outgoing x/upperSize x-1)≤incomingMax (Q := Q) := by
  classical
  let T := above x
  have hT : T.Nonempty := ⟨x,by simp [T,above]⟩
  let V := T.image (fun y => (interval x y).card)
  have hV : V.Nonempty := ⟨_,Finset.mem_image_of_mem _ hT.choose_spec⟩
  let m := V.max' hV
  obtain ⟨y,hy,hyM⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
  have hxy : x≤y := (Finset.mem_filter.mp hy).2
  have hAverage : outgoing x/upperSize x≤(m:ℝ) := by
    apply (div_le_iff₀ (upperSize_pos x)).mpr
    rw [outgoing_pair_count]
    calc
      _ ≤ ∑ _t ∈ T, (m:ℝ) := Finset.sum_le_sum (fun t ht =>
        by exact_mod_cast Finset.le_max' V _ (Finset.mem_image_of_mem _ ht))
      _ = _ := by simp [T,upperSize,mul_comm]
  have hTwo : 2≤m := by
    obtain ⟨v,hv⟩ := h
    have ht : v∈T := by simp [T,above,hv.le]
    have hSub : ({x,v} : Finset Q)⊆interval x v := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simp [interval,hv.le]
      · obtain rfl := Finset.mem_singleton.mp ha
        simp [interval,hv.le]
    exact (by simpa [hv.ne] using Finset.card_le_card hSub : 2≤(interval x v).card).trans
      (Finset.le_max' V _ (Finset.mem_image_of_mem _ ht))
  have hBound : max 1 (outgoing x/upperSize x-1)≤(m:ℝ)-1 := by
    have he : (2:ℝ)≤m := by exact_mod_cast hTwo
    exact max_le (by linarith) (by linarith)
  calc
    _ ≤ incoming x+lowerSize x*((m:ℝ)-1) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hBound (lowerSize_pos x).le) _
    _ ≤ incoming y := by rw [← hyM]; exact incoming_interval_increment hxy
    _ ≤ _ := value_le_max incoming y

private theorem incoming_at_least_three (h : ∃ x y : Q, x<y) : 3≤incomingMax (Q := Q) := by
  classical
  obtain ⟨x,y,hxy⟩ := h
  have hY : 2≤lowerSize y := by
    have hs : ({x,y} : Finset Q)⊆below y := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simp [below,hxy.le]
      · obtain rfl := Finset.mem_singleton.mp ha
        simp [below]
    exact_mod_cast (show 2≤(below y).card by simpa [hxy.ne] using Finset.card_le_card hs)
  have hSum : lowerSize x+lowerSize y≤incoming y := by
    have he : ({x,y} : Finset Q)⊆below y := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simp [below,hxy.le]
      · obtain rfl := Finset.mem_singleton.mp ha
        simp [below]
    have hTo := Finset.sum_le_sum_of_subset_of_nonneg he (fun z _ _ => (lowerSize_pos z).le)
    simpa [incoming,hxy.ne] using hTo
  have hx := lowerSize_one_le x
  have h₃ : 3≤incoming y := by linarith
  exact h₃.trans (value_le_max incoming y)

private theorem incoming_minimal (x : Q) (h : ¬ ∃ y, y<x) : incoming x=1 := by
  classical
  have he : below x={x} := by
    ext y
    simp only [below,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun hy => by
      by_contra hn
      exact h ⟨y,lt_of_le_of_ne hy hn⟩,fun he => he ▸ le_rfl⟩
  simp [incoming,lowerSize,he]

private theorem gap_arithmetic (a b : ℝ) (ha : 1≤a) (hb : 1≤b) :
    9*a*b≤4*(a+max 1 (b-1))*(b+max 1 (a-1)) := by
  have hSq := sq_nonneg (a-b)
  by_cases h : a+b≤4
  · have hQuad := mul_nonneg (show 0≤4-(a+b) by linarith) (show 0≤5*(a+b)+4 by linarith)
    have hSmall : 9*a*b≤4*(a+1)*(b+1) := by nlinarith
    exact hSmall.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add_left (le_max_left 1 (b-1)) a) (by norm_num))
      (add_le_add_left (le_max_left 1 (a-1)) b) (by linarith)
      (by linarith [le_max_left (1:ℝ) (b-1)]))
  · have hQuad := mul_nonneg (show 0≤a+b-4 by linarith) (show 0≤7*(a+b)-4 by linarith)
    have hBig : 9*a*b≤4*(a+b-1)*(a+b-1) := by nlinarith
    exact hBig.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (show a+b-1≤a+max 1 (b-1) by linarith [le_max_right (1:ℝ) (b-1)])
        (by norm_num))
      (show a+b-1≤b+max 1 (a-1) by linarith [le_max_right (1:ℝ) (a-1)])
      (by linarith) (by linarith [le_max_left (1:ℝ) (b-1)]))

/-- The two-edge path counts on the ordered target have the
uniform 4/9 separation along every comparable endpoint pair. -/
theorem ordered_two_step_gap (hStrict : ∃ x y : Q, x<y) (x y : Q) (hxy : x≤y) :
    incoming x*outgoing y≤(4/9:ℝ)*incomingMax (Q := Q)*outgoingMax (Q := Q) := by
  have h₁ : 3≤incomingMax (Q := Q) := incoming_at_least_three hStrict
  have h₂ : 3≤outgoingMax (Q := Q) := by
    exact incoming_at_least_three (Q := Qᵒᵈ) (by obtain ⟨a,b,h⟩ := hStrict; exact ⟨b,a,h⟩)
  have hx : 0≤incoming x := (lowerSize_pos x).le.trans (incoming_ge_size x)
  apply (mul_le_mul_of_nonneg_left (outgoing_antitone hxy) hx).trans
  by_cases hMin : ∃ z, z<x
  · by_cases hMax : ∃ z, x<z
    · let a := incoming x/lowerSize x
      let b := outgoing x/upperSize x
      have hL := lowerSize_pos x
      have hU := upperSize_pos x
      have hA : 1≤a := (le_div_iff₀ hL).mpr (by simpa using incoming_ge_size x)
      have hB : 1≤b := (le_div_iff₀ hU).mpr (by simpa using outgoing_ge_size x)
      have hf := incoming_increase x hMax
      have hg : outgoing x+upperSize x*max 1 (a-1)≤outgoingMax (Q := Q) :=
        incoming_increase (Q := Qᵒᵈ) x hMin
      have hFA : lowerSize x*(a+max 1 (b-1))≤incomingMax (Q := Q) := by
        rw [mul_add,show lowerSize x*a=incoming x by dsimp [a]; field_simp]
        exact hf
      have hGB : upperSize x*(b+max 1 (a-1))≤outgoingMax (Q := Q) := by
        rw [mul_add,show upperSize x*b=outgoing x by dsimp [b]; field_simp]
        exact hg
      have hAB := gap_arithmetic a b hA hB
      have hProd := mul_le_mul hFA hGB (by positivity) (by linarith)
      have hSum := mul_le_mul_of_nonneg_left hAB (mul_pos hL hU).le
      have hX : lowerSize x*a=incoming x := by dsimp [a]; field_simp
      have hY : upperSize x*b=outgoing x := by dsimp [b]; field_simp
      nlinarith only [hProd,hSum,hX,hY,
        show (lowerSize x*a)*(upperSize x*b)=incoming x*outgoing x by rw [hX,hY]]
    · have hG : outgoing x=1 := incoming_minimal (Q := Qᵒᵈ) x hMax
      have hF := value_le_max incoming x
      have hFac : 1≤(4/9:ℝ)*outgoingMax (Q := Q) := by linarith
      rw [hG,mul_one]
      exact hF.trans (by
        have h := mul_le_mul_of_nonneg_right hFac (show 0≤incomingMax (Q := Q) by linarith)
        nlinarith)
  · have hF := incoming_minimal x hMin
    have hG := value_le_max outgoing x
    have hFac : 1≤(4/9:ℝ)*incomingMax (Q := Q) := by linarith
    rw [hF,one_mul]
    exact hG.trans (by
      simpa using mul_le_mul_of_nonneg_right hFac (show 0≤outgoingMax (Q := Q) by linarith))

end Saf.OrderedWitness
