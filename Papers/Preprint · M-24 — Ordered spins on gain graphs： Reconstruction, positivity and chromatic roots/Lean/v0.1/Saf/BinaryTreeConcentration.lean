import Saf.OrderedTreeRoot

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

noncomputable def binaryIn (Q : Type*) [Fintype Q] [PartialOrder Q] : ℕ → Q → ℝ
  | 0 => fun _ => 1
  | h+1 => fun x => (∑ y ∈ below x, binaryIn Q h y)^2

noncomputable def binaryOut (Q : Type*) [Fintype Q] [PartialOrder Q] : ℕ → Q → ℝ :=
  binaryIn Qᵒᵈ

theorem binaryIn_pos (h : ℕ) (x : Q) : 0<binaryIn Q h x := by
  classical
  induction h generalizing x with
  | zero => simp [binaryIn]
  | succ h ih =>
    have hx : x∈below x := by simp [below]
    have hSum := (ih x).trans_le (Finset.single_le_sum (fun y _ => (ih y).le) hx)
    exact pow_pos hSum _

private theorem binaryIn_mono (h : ℕ) {x y : Q} (hxy : x≤y) :
    binaryIn Q h x≤binaryIn Q h y := by
  classical
  cases h with
  | zero => exact le_rfl
  | succ h =>
    have hSub : below x⊆below y := by
      intro i hi
      simp only [below,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      exact hi.trans hxy
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => (binaryIn_pos h i).le))
      (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => (binaryIn_pos h i).le)) _

private theorem smaller_lower_card {x y : Q} (h : x<y) :
    (below x).card<(below y).card := by
  classical
  have hSub : below x⊆below y := by
    intro z hz
    simp only [below,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    exact hz.trans h.le
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,?_⟩)
  intro he
  have hy : y∈below y := by simp [below]
  rw [← he] at hy
  exact h.not_ge (by simpa [below] using hy)

/-- Every strict comparison yields a doubly exponential ratio
between the two exact binary-tree count sequences. -/
theorem binaryIn_strict_ratio (x u : Q) (hxu : x<u) :
    ∃ H : ℕ, ∃ c > 0, ∀ h≥H,
      Real.exp (c*2^h)≤binaryIn Q h u/binaryIn Q h x := by
  classical
  induction hn : (below x).card using Nat.strong_induction_on generalizing x u with
  | h n ih =>
    let B := (below x).erase x
    let s : ℝ := Fintype.card Q
    have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
    have hSmall (v : Q) (hv : v∈B) :
        ∃ H : ℕ, ∀ h≥H, binaryIn Q h v/binaryIn Q h x≤1/(4*s) := by
      obtain ⟨hne,hle⟩ := Finset.mem_erase.mp hv
      have hvx : v<x := lt_of_le_of_ne (by simpa [below] using hle) hne
      obtain ⟨H,c,hc,hGrow⟩ := ih (below v).card (by rw [← hn]; exact smaller_lower_card hvx) v x hvx rfl
      obtain ⟨K,hK⟩ := exists_nat_gt (Real.log (4*s)/c)
      refine ⟨max H K,fun h hh => ?_⟩
      have hk : (K:ℝ)≤h := by exact_mod_cast (le_max_right H K).trans hh
      have hPow : (h:ℝ)≤2^h := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self h))
      have hLog : Real.log (4*s)<c*2^h := by
        have hq := (div_lt_iff₀ hc).mp (hK.trans_le (hk.trans hPow))
        simpa [mul_comm] using hq
      have he : 4*s≤Real.exp (c*2^h) := by
        rw [← Real.exp_log (by positivity : 0<4*s)]
        exact Real.exp_le_exp.mpr hLog.le
      have hRatio := he.trans (hGrow h ((le_max_left H K).trans hh))
      have hV := binaryIn_pos h v
      have hX := binaryIn_pos h x
      exact (div_le_div_iff₀ hX (by positivity : 0<4*s)).mpr
        (by nlinarith [(le_div_iff₀ hV).mp hRatio])
    have hEventually : ∃ H : ℕ, ∀ h≥H, ∀ v∈B, binaryIn Q h v/binaryIn Q h x≤1/(4*s) := by
      let cut (v : B) := Classical.choose (hSmall v.val v.property)
      let H := Finset.univ.sup cut
      refine ⟨H,fun h hh v hv => ?_⟩
      have hCut : cut ⟨v,hv⟩≤H := Finset.le_sup (Finset.mem_univ ⟨v,hv⟩)
      exact Classical.choose_spec (hSmall v hv) h (hCut.trans hh)
    obtain ⟨H,hH⟩ := hEventually
    let R (h : ℕ) := binaryIn Q h u/binaryIn Q h x
    let δ (h : ℕ) := ∑ v ∈ B, binaryIn Q h v/binaryIn Q h x
    have hR (h : ℕ) : 1≤R h := (le_div_iff₀ (binaryIn_pos h x)).mpr
      (by simpa using binaryIn_mono h hxu.le)
    have hδ (h : ℕ) (hh : H≤h) : 0≤δ h ∧ δ h≤1/4 := by
      refine ⟨Finset.sum_nonneg (fun v _ => (div_pos (binaryIn_pos h v) (binaryIn_pos h x)).le),?_⟩
      have h := Finset.sum_le_sum (fun v hv => hH h hh v hv)
      have hCard : (B.card:ℝ)≤s := by exact_mod_cast Finset.card_le_univ B
      calc
        δ _ ≤ ∑ _v ∈ B, (1:ℝ)/(4*s) := h
        _ = (B.card:ℝ)/(4*s) := by simp [nsmul_eq_mul]
        _ ≤ _ := (div_le_iff₀ (by positivity : 0<4*s)).mpr (by linarith)
    have hStep (h : ℕ) (hh : H≤h) : (16/25:ℝ)*(1+R h)^2≤R (h+1) := by
      let a := binaryIn Q h x
      let b := binaryIn Q h u
      have ha : 0<a := binaryIn_pos h x
      have hb : 0<b := binaryIn_pos h u
      let S := ∑ v ∈ below x, binaryIn Q h v
      let T := ∑ v ∈ below u, binaryIn Q h v
      have hS : S=a*(1+δ h) := by
        have hx : x∈below x := by simp [below]
        have he : insert x B=below x := Finset.insert_erase hx
        conv_lhs => rw [show S=∑ v ∈ insert x B, binaryIn Q h v from he.symm ▸ rfl]
        rw [Finset.sum_insert (by simp [B]),mul_add,mul_one,← Finset.sum_div]
        change a+∑ v ∈ B, binaryIn Q h v=a+a*((∑ v ∈ B, binaryIn Q h v)/a)
        field_simp
      have hLower : a+b≤T := by
        have hSub : ({x,u} : Finset Q)⊆below u := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl|hv
          · simp [below,hxu.le]
          · obtain rfl := Finset.mem_singleton.mp hv
            simp [below]
        simpa [T,a,b,hxu.ne] using Finset.sum_le_sum_of_subset_of_nonneg hSub
          (fun v _ _ => (binaryIn_pos h v).le)
      have hRatio : (4/5:ℝ)*(1+R h)≤T/S := by
        have hSpos : 0<S := by rw [hS]; positivity [(hδ h hh).1]
        apply (le_div_iff₀ hSpos).mpr
        rw [hS]
        have hδ' := (hδ h hh).2
        have he : a*(1+R h)=a+b := by dsimp [a,b,R]; field_simp; ring
        have hMul := mul_le_mul_of_nonneg_left
          (show (4/5:ℝ)*(1+δ h)≤1 by linarith) (show 0≤a+b by positivity)
        calc
          _ = (4/5:ℝ)*(1+δ h)*(a*(1+R h)) := by ring
          _ ≤ T := by rw [he]; simpa using hMul.trans hLower
      have hSq := pow_le_pow_left₀ (show 0≤(4/5:ℝ)*(1+R h) by linarith [hR h]) hRatio 2
      change (16/25:ℝ)*(1+R h)^2≤T^2/S^2
      simpa [div_pow,mul_pow] using hSq
    have hStart : (3/2:ℝ)≤(16/25:ℝ)*R (H+1) := by
      have h := hStep H le_rfl
      have h₁ := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) (show 2≤1+R H by linarith [hR H]) 2
      nlinarith
    have hSquare (h : ℕ) (hh : H≤h) :
        ((16/25:ℝ)*R h)^2≤(16/25:ℝ)*R (h+1) := by
      have h := mul_le_mul_of_nonneg_left (hStep h hh) (show (0:ℝ)≤16/25 by norm_num)
      nlinarith [hR h]
    have hInd (j : ℕ) : (3/2:ℝ)^(2^j)≤(16/25:ℝ)*R (H+1+j) := by
      induction j with
      | zero => simpa using hStart
      | succ j ih =>
        rw [pow_succ (2:ℕ),pow_mul,← Nat.add_assoc]
        exact (pow_le_pow_left₀ (by positivity) ih 2).trans (hSquare _ (by omega))
    let c := Real.log (3/2)/(2:ℝ)^(H+1)
    have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by positivity)
    refine ⟨H+1,c,hc,fun h hh => ?_⟩
    let j := h-(H+1)
    have hj : H+1+j=h := by dsimp [j]; omega
    have he : Real.exp (c*2^h)=(3/2:ℝ)^(2^j) := by
      rw [← hj,pow_add]
      have hC : c*((2:ℝ)^(H+1)*(2:ℝ)^j)=Real.log (3/2)*(2^j:ℕ) := by
        dsimp [c]
        push_cast
        field_simp
      rw [hC,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [he]
    have hUse := hInd j
    rw [hj] at hUse
    exact hUse.trans (by nlinarith [hR h])

end Saf.OrderedWitness

namespace Saf.OrderedWitness

open scoped BigOperators

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

noncomputable def normalizedBinaryIn (h : ℕ) (x : Q) : ℝ :=
  binaryIn Q h x/maxValue (binaryIn Q h)

noncomputable def normalizedBinaryOut (h : ℕ) (x : Q) : ℝ :=
  normalizedBinaryIn (Q := Qᵒᵈ) h x

private theorem binaryIn_one_le (h : ℕ) (x : Q) : 1≤binaryIn Q h x := by
  classical
  induction h generalizing x with
  | zero => exact le_rfl
  | succ h ih =>
    have hS : 1≤∑ y ∈ below x, binaryIn Q h y :=
      (ih x).trans (Finset.single_le_sum (fun y _ => (binaryIn_pos h y).le) (by simp [below]))
    exact one_le_pow₀ hS

private theorem binaryIn_minimal (x : Q) (hx : ¬ ∃ y, y<x) (h : ℕ) : binaryIn Q h x=1 := by
  classical
  have hBelow : below x={x} := by
    ext y
    simp only [below,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => by by_contra hn; exact hx ⟨y,lt_of_le_of_ne h hn⟩,fun h => h ▸ le_rfl⟩
  induction h with
  | zero => rfl
  | succ h ih => simp [binaryIn,hBelow,ih]

private theorem uniform_positive_exponents {I : Type*} [Fintype I] (P : I → ℕ → ℝ → Prop)
    (h : ∀ i, ∃ H : ℕ, ∃ c>0, ∀ k≥H, P i k c)
    (hMono : ∀ i k {c d : ℝ}, d≤c → P i k c → P i k d) :
    ∃ H : ℕ, ∃ c>0, ∀ i k, H≤k → P i k c := by
  classical
  choose H c hPos hAt using h
  let N := Finset.univ.sup H
  let S := insert (1:ℝ) (Finset.univ.image c)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let γ := S.min' hS
  have hGamma : 0<γ := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with he|he
    · linarith
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      exact hi ▸ hPos i
  refine ⟨N,γ,hGamma,fun i k hk => ?_⟩
  refine hMono i k (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ?_
  exact hAt i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)

private theorem binary_ratio_uniform :
    ∃ H : ℕ, ∃ c>0, ∀ x y : Q, x<y → ∀ h≥H,
      Real.exp (c*2^h)≤binaryIn Q h y/binaryIn Q h x ∧
      Real.exp (c*2^h)≤binaryOut Q h x/binaryOut Q h y := by
  classical
  let I := {p : Q × Q // p.1<p.2} × Bool
  letI : Fintype I := Fintype.ofFinite _
  let P (i : I) (h : ℕ) (c : ℝ) :=
    Real.exp (c*2^h)≤if i.2 then binaryIn Q h i.1.val.2/binaryIn Q h i.1.val.1
      else binaryOut Q h i.1.val.1/binaryOut Q h i.1.val.2
  have hI (i : I) : ∃ H : ℕ, ∃ c>0, ∀ h≥H, P i h c := by
    obtain ⟨⟨⟨x,y⟩,hxy⟩,b⟩ := i
    cases b
    · simpa [P,binaryOut] using binaryIn_strict_ratio (Q := Qᵒᵈ) y x hxy
    · simpa [P] using binaryIn_strict_ratio x y hxy
  have hMono (i : I) (k : ℕ) {c d : ℝ} (hd : d≤c) (h : P i k c) : P i k d :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity))).trans h
  obtain ⟨H,c,hc,h⟩ := uniform_positive_exponents P hI hMono
  exact ⟨H,c,hc,fun x y hxy h' hh =>
    ⟨by simpa [P] using h (⟨(x,y),hxy⟩,true) h' hh,
      by simpa [P] using h (⟨(x,y),hxy⟩,false) h' hh⟩⟩

private theorem ratio_controls_normalized (h : ℕ) (x y : Q) (c : ℝ)
    (hRatio : Real.exp (c*2^h)≤binaryIn Q h y/binaryIn Q h x) :
    normalizedBinaryIn h x≤Real.exp (-c*2^h) := by
  have hx := binaryIn_pos h x
  have hM : 0<maxValue (binaryIn Q h) := (binaryIn_pos h y).trans_le (value_le_max _ y)
  have hR := ((le_div_iff₀ hx).mp hRatio).trans (value_le_max (binaryIn Q h) y)
  apply (div_le_iff₀ hM).mpr
  have he : Real.exp (c*2^h)*Real.exp (-c*2^h)=1 := by rw [← Real.exp_add,show c*2^h+ -c*2^h=0 by ring,Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
  rw [mul_right_comm,he,one_mul] at hm
  simpa [mul_comm] using hm

/-- Uniform root concentration on comparable pairs. Isolated
points are handled by the exponential growth of either maximum
somewhere along a fixed strict comparison. -/
theorem binary_root_concentration (hStrict : ∃ x y : Q, x<y) :
    ∃ H : ℕ, ∃ c>0, ∀ h≥H, ∀ x y : Q, x≤y →
      min (normalizedBinaryIn h x) (normalizedBinaryOut h y)≤Real.exp (-c*2^h) := by
  obtain ⟨H,c,hc,hRatios⟩ := binary_ratio_uniform (Q := Q)
  obtain ⟨a,b,hab⟩ := hStrict
  refine ⟨H,c,hc,fun h hh x y hxy => ?_⟩
  by_cases hUp : ∃ u, x<u
  · obtain ⟨u,hxu⟩ := hUp
    exact (min_le_left _ _).trans (ratio_controls_normalized h x u c (hRatios x u hxu h hh).1)
  by_cases hDown : ∃ v, v<y
  · obtain ⟨v,hvy⟩ := hDown
    exact (min_le_right _ _).trans
      (ratio_controls_normalized (Q := Qᵒᵈ) h y v c (hRatios v y hvy h hh).2)
  have he : x=y := by
    by_contra hn
    exact hUp ⟨y,lt_of_le_of_ne hxy hn⟩
  subst y
  have hX : binaryIn Q h x=1 := binaryIn_minimal x hDown h
  have ha : binaryIn Q h x≤binaryIn Q h a := hX ▸ binaryIn_one_le h a
  have hEx := (le_div_iff₀ (binaryIn_pos h a)).mp (hRatios a b hab h hh).1
  have hEx' : Real.exp (c*2^h)*binaryIn Q h x≤binaryIn Q h b :=
    (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans hEx
  exact (min_le_left _ _).trans
    (ratio_controls_normalized h x b c ((le_div_iff₀ (binaryIn_pos h x)).mpr hEx'))

end Saf.OrderedWitness
