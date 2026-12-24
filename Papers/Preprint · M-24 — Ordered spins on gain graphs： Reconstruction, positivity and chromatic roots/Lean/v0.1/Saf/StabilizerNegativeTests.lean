import Saf.StabilizerKernel

open scoped BigOperators

namespace Saf

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def pointStabilizer (A : RightAction G Q) (x : Q) : Subgroup G where
  carrier := {g | A.act x g=x}
  one_mem' := A.act_one x
  mul_mem' := fun {g h} hg hh => by change A.act x (g*h)=x; rw [← A.act_mul,hg,hh]
  inv_mem' := fun {g} hg => by
    change A.act x g⁻¹=x
    calc
      A.act x g⁻¹ = A.act (A.act x g) g⁻¹ := by rw [hg]
      _ = x := (A.translate g).left_inv x

def movedFor (A : RightAction G Q) (S : Set G) : Set Q :=
  {x | ∀ g∈S, A.act x g≠x}

theorem movedFor_union (A : RightAction G Q) (S T : Set G) :
    movedFor A (S∪T)=movedFor A S∩movedFor A T := by
  ext x
  exact ⟨fun h => ⟨fun g hg => h g (Or.inl hg),fun g hg => h g (Or.inr hg)⟩,
    fun ⟨h₁,h₂⟩ g hg => hg.elim (h₁ g) (h₂ g)⟩

theorem movedFor_stabilizer_prefix (A : RightAction G Q) (H : Subgroup G) :
    movedFor A (↑H : Set G)ᶜ={x | pointStabilizer A x≤H} := by
  classical
  ext x
  exact ⟨fun h g hg => by by_contra hn; exact h g hn hg,
    fun h g hg he => hg (h he)⟩

/-- The two proper differences associated to incomparable
stabilizers are nonempty and disjoint inside the same moved
set. No product or commutativity assumptions on the group
are used. -/
theorem incomparable_stabilizer_marks (A : RightAction G Q) (x y : Q) (g h : G)
    (hg : g∈pointStabilizer A x) (hg' : g∉pointStabilizer A y)
    (hh : h∈pointStabilizer A y) (hh' : h∉pointStabilizer A x) :
    let W := movedFor A ({g*h} : Set G)
    let U := W∩movedFor A ({g} : Set G)
    let V := W∩movedFor A ({h} : Set G)
    x∈W \ U ∧ y∈W \ V ∧ Disjoint (W \ U) (W \ V) := by
  classical
  let W := movedFor A ({g*h} : Set G)
  let U := W∩movedFor A ({g} : Set G)
  let V := W∩movedFor A ({h} : Set G)
  have hx : x∈W := by
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change A.act x (g*h)≠x
    rw [← A.act_mul,show A.act x g=x from hg]
    exact hh'
  have hy : y∈W := by
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    intro hgy
    have he : A.act (A.act y g) h=A.act y h := by rw [A.act_mul,hgy,show A.act y h=y from hh]
    exact hg' ((A.translate h).injective he)
  refine ⟨⟨hx,fun h => h.2 g (by simp) hg⟩,⟨hy,fun h => h.2 h (by simp) hh⟩,?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hzg : A.act z g=z := by
    by_contra hn
    exact hz.2 ⟨hz.1,fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hn⟩
  have hzh : A.act z h=z := by
    by_contra hn
    exact hz'.2 ⟨hz'.1,fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hn⟩
  exact hz.1 (g*h) (by simp) (by rw [← A.act_mul,hzg,hzh])

noncomputable def uniformMean (f : Q → ℝ) : ℝ :=
  (∑ x,f x)/(Fintype.card Q:ℝ)

noncomputable def spinIndicator (S : Finset Q) (x : Q) : ℝ := by
  classical
  exact if x∈S then 1 else 0

noncomputable def spinMass (S : Finset Q) : ℝ :=
  (S.card:ℝ)/Fintype.card Q

noncomputable def restrictSpins (S : Finset Q) (f : Q → ℝ) (x : Q) : ℝ := by
  classical
  exact if x∈S then f x else 0

noncomputable def centerMean (f : Q → ℝ) (x : Q) : ℝ :=
  f x-uniformMean f

theorem mean_restrictSpins (S : Finset Q) (f : Q → ℝ) :
    uniformMean (restrictSpins S f)=(∑ x∈S,f x)/(Fintype.card Q:ℝ) := by
  classical
  unfold uniformMean restrictSpins
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem mean_spinIndicator (S : Finset Q) : uniformMean (spinIndicator S)=spinMass S := by
  rw [show spinIndicator S=restrictSpins S (fun _ => (1:ℝ)) from rfl,mean_restrictSpins]
  simp [spinMass]

noncomputable def centeredArm (W A : Finset Q) : ℕ → Q → ℝ
  | 0 => centerMean (spinIndicator A)
  | i+1 => centerMean (restrictSpins W (centeredArm W A i))

/-- At every retained vertex a conditional centered message
has the exact geometric error in the manuscript's mark test. -/
theorem centeredArm_on_mark (W A : Finset Q) (hA : A⊆W) (hW : W.Nonempty)
    (n : ℕ) (x : Q) (hx : x∈W) :
    let p := spinMass W
    let q := spinMass A/p
    centeredArm W A n x=spinIndicator A x-q+q*(1-p)^(n+1) := by
  classical
  let p := spinMass W
  let q := spinMass A/p
  have hS : (0:ℝ)<Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hp : 0<p := div_pos (by exact_mod_cast Finset.card_pos.mpr hW) hS
  have hq : q*p=spinMass A := div_mul_cancel₀ _ hp.ne'
  have hMean : (∑ y∈W,spinIndicator A y)/(Fintype.card Q:ℝ)=spinMass A := by
    unfold spinIndicator spinMass
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hA]
    simp
  change centeredArm W A n x=spinIndicator A x-q+q*(1-p)^(n+1)
  induction n generalizing x with
  | zero =>
    rw [centeredArm,centerMean,mean_spinIndicator,← hq,pow_one]
    ring
  | succ n ih =>
    have hExpected : uniformMean (restrictSpins W (centeredArm W A n))=p*q*(1-p)^(n+1) := by
      rw [mean_restrictSpins,Finset.sum_congr rfl (fun y hy => ih y hy)]
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,add_div,sub_div,hMean]
      change (spinMass A - (W.card:ℝ)*q/(Fintype.card Q:ℝ))+
        (W.card:ℝ)*(q*(1-p)^(n+1))/(Fintype.card Q:ℝ)=_
      rw [← hq]
      unfold p spinMass
      ring
    rw [centeredArm,centerMean,hExpected,restrictSpins,if_pos hx,ih x hx,pow_succ]
    ring

/-- The conditional third centered moment is negative exactly
in the mass-failure range used by the manuscript. -/
theorem mark_three_arm_negative (W A : Finset Q) (hA : A⊆W)
    (hW : W.Nonempty) (hHalf : (1/2:ℝ)<spinMass A/spinMass W)
    (hStrict : spinMass A<spinMass W) :
    uniformMean (restrictSpins W (fun x => (spinIndicator A x-spinMass A/spinMass W)^3))<0 := by
  classical
  let p := spinMass W
  let q := spinMass A/p
  have hp : 0<p := by
    unfold p spinMass
    have hs : (0:ℝ)<Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hW) hs
  have hq : q<1 := (div_lt_one hp).mpr hStrict
  have hq' : 0<q := by change (1/2:ℝ)<q at hHalf; linarith
  have hqP : q*p=spinMass A := div_mul_cancel₀ _ hp.ne'
  have hSplit : (∑ x∈W,(spinIndicator A x-q)^3) =
      (A.card:ℝ)*(1-q)^3+((W \ A).card:ℝ)*(-q)^3 := by
    have he : A ∪ (W \ A)=W := by ext x; have h := @hA x; simp; tauto
    have hd : Disjoint A (W \ A) := Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_sdiff.mp hb).2 ha
    rw [← he,Finset.sum_union hd,
      Finset.sum_congr rfl (fun x hx => show (spinIndicator A x-q)^3=(1-q)^3 by simp [spinIndicator,hx]),
      Finset.sum_congr rfl (fun x hx => show (spinIndicator A x-q)^3=(-q)^3 by
        simp [spinIndicator,(Finset.mem_sdiff.mp hx).2])]
    simp [nsmul_eq_mul]
  change uniformMean (restrictSpins W (fun x => (spinIndicator A x-q)^3))<0
  rw [mean_restrictSpins,hSplit]
  have hm : ((W \ A).card:ℝ)/(Fintype.card Q:ℝ)=p-spinMass A := by
    rw [Finset.card_sdiff_of_subset hA,Nat.cast_sub (Finset.card_le_card hA),sub_div]
    rfl
  rw [add_div,mul_div_right_comm,mul_div_right_comm,hm,← show spinMass A=(A.card:ℝ)/Fintype.card Q from rfl,← hqP]
  rw [show q*p*(1-q)^3+(p-q*p)*(-q)^3=p*q*(1-q)*(1-2*q) by ring]
  have hN : 1-2*q<0 := by change (1/2:ℝ)<q at hHalf; linarith
  exact mul_neg_of_pos_of_neg (by positivity) hN

theorem spinMass_difference (A W : Finset Q) (h : A⊆W) :
    spinMass (W \ A)=spinMass W-spinMass A := by
  rw [spinMass,spinMass,spinMass,Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h),sub_div]

/-- Inside a conditioning mark, two disjoint nonempty
complementary failures give a strictly negative centered
two-arm moment. The exact value retains the conditioning
mass in its denominator. -/
theorem mark_two_arm_negative (W A B : Finset Q) (hA : A⊆W) (hB : B⊆W)
    (hD : Disjoint (W \ A) (W \ B)) (hA' : (W \ A).Nonempty) (hB' : (W \ B).Nonempty) :
    let p := spinMass W
    let q := spinMass A/p
    let r := spinMass B/p
    let mass := uniformMean (restrictSpins W (fun x => (spinIndicator A x-q)*(spinIndicator B x-r)))
    mass= -(spinMass (W \ A)*spinMass (W \ B))/p ∧ mass<0 := by
  classical
  let p := spinMass W
  let q := spinMass A/p
  let r := spinMass B/p
  let d := spinMass (W \ A)
  let e := spinMass (W \ B)
  have hs : (0:ℝ)<Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hp : 0<p := by
    dsimp [p,spinMass]
    obtain ⟨x,hx⟩ := hA'
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨x,(Finset.mem_sdiff.mp hx).1⟩) hs
  have hd : 0<d := div_pos (by exact_mod_cast Finset.card_pos.mpr hA') hs
  have he : 0<e := div_pos (by exact_mod_cast Finset.card_pos.mpr hB') hs
  have hq : 1-q=d/p := by
    dsimp [q,d,p]
    rw [spinMass_difference A W hA,sub_div,div_self hp.ne']
  have hr : 1-r=e/p := by
    dsimp [r,e,p]
    rw [spinMass_difference B W hB,sub_div,div_self hp.ne']
  have hInd (S : Finset Q) (x : Q) (hx : x∈W) :
      spinIndicator S x=1-spinIndicator (W \ S) x := by
    unfold spinIndicator
    by_cases he : x∈S <;> simp [he,hx]
  have hProd (x : Q) :
      spinIndicator (W \ A) x*spinIndicator (W \ B) x=0 := by
    unfold spinIndicator
    by_cases ha : x∈W \ A <;> by_cases hb : x∈W \ B <;> simp [ha,hb]
    exact (Finset.disjoint_left.mp hD ha hb).elim
  have hSum (S : Finset Q) (h : S⊆W) :
      (∑ x∈W,spinIndicator S x)/(Fintype.card Q:ℝ)=spinMass S := by
    unfold spinIndicator spinMass
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]
    simp
  let mass := uniformMean (restrictSpins W (fun x => (spinIndicator A x-q)*(spinIndicator B x-r)))
  have hMass : mass=-(d*e)/p := by
    unfold mass
    rw [mean_restrictSpins]
    have hPoint (x : Q) (hx : x∈W) :
        (spinIndicator A x-q)*(spinIndicator B x-r)=
          ((d/p)*(e/p)-(d/p)*spinIndicator (W \ B) x)-(e/p)*spinIndicator (W \ A) x := by
      rw [hInd A x hx,hInd B x hx,
        show 1-spinIndicator (W \ A) x-q=(1-q)-spinIndicator (W \ A) x by ring,
        show 1-spinIndicator (W \ B) x-r=(1-r)-spinIndicator (W \ B) x by ring,hq,hr]
      calc
        _ = _ + spinIndicator (W \ A) x*spinIndicator (W \ B) x := by ring
        _ = _ := by rw [hProd,add_zero]
    rw [Finset.sum_congr rfl hPoint]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,sub_div]
    rw [mul_div_right_comm (d/p),mul_div_right_comm (e/p),
      hSum _ Finset.sdiff_subset,hSum _ Finset.sdiff_subset]
    change (W.card:ℝ)*(d/p*(e/p))/(Fintype.card Q:ℝ)-d/p*e-e/p*d=_
    rw [mul_div_right_comm]
    change d/p*(e/p)*p-d/p*e-e/p*d=_
    field_simp
    ring
  exact ⟨hMass,hMass.symm ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hd he)) hp⟩

/-- Abstract normalized square factors converge to the
indicator of spins moved by all marks. The bound holds at
every finite repetition count with its exact geometric base. -/
noncomputable def repeatedSquareMark (A : RightAction G Q) [DecidableEq G] (S : Finset G)
    (α : ℝ) (k : ℕ) (x : Q) : ℝ := by
  classical
  exact ∏ g∈S, (1-(if A.act x g=x then (1:ℝ) else 0)/α)^k

theorem repeated_square_bounds (A : RightAction G Q) [DecidableEq G] (S : Finset G)
    (α : ℝ) (hα : 1≤α) (k : ℕ) (x : Q) :
    repeatedSquareMark A S α k x∈Set.Icc 0 1 ∧
    (x∈movedFor A (↑S : Set G) → repeatedSquareMark A S α k x=1) ∧
    (x∉movedFor A (↑S : Set G) → repeatedSquareMark A S α k x≤(1-1/α)^k) := by
  classical
  let w (g : G) := 1-(if A.act x g=x then (1:ℝ) else 0)/α
  have hα₀ : 0<α := by linarith
  have hW (g : G) : 0≤w g ∧ w g≤1 := by
    unfold w
    by_cases h : A.act x g=x
    · have hc := (div_le_one hα₀).mpr hα
      have hd := div_nonneg (zero_le_one : (0:ℝ)≤1) hα₀.le
      rw [if_pos h]
      exact ⟨by linarith,by linarith⟩
    · simp [h]
  change (∏ g∈S,w g^k)∈_ ∧ _ ∧ _
  refine ⟨⟨Finset.prod_nonneg (fun g _ => pow_nonneg (hW g).1 _),?_⟩,?_,?_⟩
  · exact Finset.prod_le_one (fun g _ => pow_nonneg (hW g).1 _) (fun g _ => pow_le_one₀ (hW g).1 (hW g).2)
  · intro h
    have hW' (g : G) (hg : g∈S) : w g^k=1 := by
      have he : A.act x g≠x := h g hg
      simp [w,he]
    rw [Finset.prod_congr rfl hW']
    simp
  · intro h
    obtain ⟨g,hg,hFix⟩ : ∃ g∈S, A.act x g=x := by
      simpa [movedFor,Set.mem_setOf_eq] using not_forall.mp h
    rw [← Finset.prod_erase_mul _ _ hg]
    have hE : (∏ a∈S.erase g,w a^k)≤1 := Finset.prod_le_one
      (fun a _ => pow_nonneg (hW a).1 _) (fun a _ => pow_le_one₀ (hW a).1 (hW a).2)
    exact (mul_le_of_le_one_left (pow_nonneg (hW g).1 _) hE).trans_eq (by simp [w,hFix])

end Saf
