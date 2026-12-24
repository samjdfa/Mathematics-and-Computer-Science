import PmrLogGap.SweepJobCharges

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool}

structure CutPlan (J : SweepJob side) where
  first : J.First
  second : J.Second
  optimum : ∀ N : J.Second, assignmentCost (fun x y => (J.cost first x y:ℤ)) second≤
    assignmentCost (fun x y => (J.cost first x y:ℤ)) N
  positive : 0<J.accuracy
  nonempty : 0<J.charged.card
  beyond : J.allowance < ∑ x, (J.cost first x (second.val x):ℚ)

variable {J : SweepJob side} (plan : CutPlan J)

def CutPlan.selectedScale : ℕ := J.scale plan.first plan.second plan.positive

def CutPlan.levels : Finset ℤ := selectLevels J.charged (J.level plan.first plan.second) J.u plan.selectedScale

def CutPlan.blockNumber (x : V) : ℕ :=
  sweepBlock plan.levels (J.level plan.first plan.second) (·∈J.rightDelete) x

def CutPlan.blockCount : ℕ := plan.levels.card+1

def CutPlan.prefix (i : ℕ) : Finset V :=
  J.graph.vertices.filter (fun x => plan.blockNumber x<i)

def CutPlan.block (i : ℕ) : Finset V :=
  (plan.prefix (i+1)) \ (plan.prefix i)

def CutPlan.finalCharges (i : ℕ) : Finset V :=
  (J.charged∩plan.block i).filter (fun x => J.level plan.first plan.second x∈plan.levels)

def CutPlan.recursiveCharges (i : ℕ) : Finset V :=
  (J.charged∩plan.block i) \ plan.finalCharges i

def CutPlan.chargedAtCuts : Finset V :=
  selectedCharge J.charged (J.level plan.first plan.second) J.u plan.selectedScale

def CutPlan.nextAccuracy : ℚ :=
  J.accuracy*((J.charged.card-plan.chargedAtCuts.card:ℕ):ℚ)/J.charged.card

def CutPlan.capacity : ℕ := 2*J.u*plan.selectedScale+3*J.u

theorem CutPlan.prefix_zero : plan.prefix 0=∅ := by
  simp [CutPlan.prefix]

theorem CutPlan.prefix_last : plan.prefix plan.blockCount=J.graph.vertices := by
  apply Finset.filter_eq_self.mpr
  intro x _
  have h : plan.blockNumber x≤plan.levels.card := by
    unfold CutPlan.blockNumber sweepBlock
    split
    · exact Nat.zero_le _
    · exact Finset.card_filter_le _ _
  exact Nat.lt_succ_of_le h

theorem CutPlan.prefix_mono : Monotone plan.prefix := by
  intro i j h x hx
  obtain ⟨hV,hNo⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hV,hNo.trans_le h⟩

theorem CutPlan.block_member (i : ℕ) (x : V) :
    x∈plan.block i ↔ x∈J.graph.vertices ∧ plan.blockNumber x=i := by
  simp only [CutPlan.block,CutPlan.prefix,Finset.mem_sdiff,Finset.mem_filter]
  exact ⟨fun ⟨⟨hV,ha⟩,hn⟩ => ⟨hV,by have hb : ¬ plan.blockNumber x<i := fun h => hn ⟨hV,h⟩; omega⟩,
    fun ⟨hV,he⟩ => ⟨⟨hV,by omega⟩,fun h => by have := h.2; omega⟩⟩

theorem CutPlan.recursiveCharges_member (i : ℕ) (x : V) :
    x∈plan.recursiveCharges i ↔ x∈J.charged ∧
      plan.blockNumber x=i ∧ J.level plan.first plan.second x∉plan.levels := by
  rw [CutPlan.recursiveCharges,CutPlan.finalCharges,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_inter,plan.block_member]
  constructor
  · rintro ⟨⟨hx,_,hb⟩,hn⟩
    exact ⟨hx,hb,fun h => hn ⟨⟨hx,(J.chargeValid x hx).2.1,hb⟩,h⟩⟩
  · rintro ⟨hx,hb,hn⟩
    exact ⟨⟨hx,(J.chargeValid x hx).2.1,hb⟩,fun h => hn h.2⟩

theorem CutPlan.cutCharge_subset : plan.chargedAtCuts⊆J.charged := Finset.filter_subset _ _

theorem CutPlan.cutCharge_positive : 0<plan.chargedAtCuts.card := by
  have h := J.scale_density plan.first plan.second plan.positive plan.optimum plan.beyond
  change ((plan.chargedAtCuts.card:ℚ)/(plan.selectedScale:ℚ))>
    (J.charged.card:ℚ)/(4*J.accuracy*harmonic J.cutLimit) at h
  have hH : 0<harmonic J.cutLimit := by
    unfold harmonic
    have ht := J.cutLimit_pos plan.positive
    have h := Finset.single_le_sum (fun j (_ : j∈Finset.range J.cutLimit) =>
      show 0≤(1:ℚ)/(j+1) by positivity) (Finset.mem_range.mpr ht)
    norm_num at h
    linarith
  have hPos : 0<(J.charged.card:ℚ)/(4*J.accuracy*harmonic J.cutLimit) := by
    exact div_pos (by exact_mod_cast plan.nonempty) (by positivity)
  by_contra hn
  have h0 : plan.chargedAtCuts.card=0 := by omega
  rw [h0,Nat.cast_zero,zero_div] at h
  exact (not_lt_of_ge hPos.le) h

theorem CutPlan.recursiveCharges_shrinks (i : ℕ) :
    (plan.recursiveCharges i).card<J.charged.card := by
  have hSub : plan.recursiveCharges i⊆J.charged \ plan.chargedAtCuts := by
    intro x hx
    obtain ⟨h,_,hn⟩ := (plan.recursiveCharges_member i x).mp hx
    exact Finset.mem_sdiff.mpr ⟨h,fun hf => hn (Finset.mem_filter.mp hf).2⟩
  have hc := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset plan.cutCharge_subset] at hc
  have hPos := plan.cutCharge_positive
  have hLe := Finset.card_le_card plan.cutCharge_subset
  omega

theorem CutPlan.total_recursive_charge :
    (∑ i∈Finset.range plan.blockCount, (plan.recursiveCharges i).card)=
      J.charged.card-plan.chargedAtCuts.card := by
  have h (i : ℕ) : plan.recursiveCharges i=
      blockCharges J.charged plan.levels (J.level plan.first plan.second) (·∈J.rightDelete) i := by
    ext x
    rw [plan.recursiveCharges_member]
    simp [blockCharges,CutPlan.blockNumber,and_comm, and_assoc,and_left_comm]
  simp_rw [h]
  exact blockCharges_total J.charged plan.levels (J.level plan.first plan.second) (·∈J.rightDelete)

theorem CutPlan.nextAccuracy_nonneg : 0≤plan.nextAccuracy := by
  unfold CutPlan.nextAccuracy
  positivity

theorem CutPlan.nextAccuracy_zero_charges (i : ℕ) (h : plan.nextAccuracy=0) :
    plan.recursiveCharges i=∅ := by
  have hA : (J.accuracy:ℚ)≠0 := plan.positive.ne'
  have hm : (J.charged.card:ℚ)≠0 := by exact_mod_cast plan.nonempty.ne'
  have hc : J.charged.card-plan.chargedAtCuts.card=0 := by
    unfold CutPlan.nextAccuracy at h
    have hN := (div_eq_zero_iff.mp h).resolve_right hm
    exact_mod_cast (mul_eq_zero.mp hN).resolve_left hA
  apply Finset.card_eq_zero.mp
  have hSub : plan.recursiveCharges i⊆J.charged \ plan.chargedAtCuts := by
    intro x hx
    obtain ⟨h,_,hn⟩ := (plan.recursiveCharges_member i x).mp hx
    exact Finset.mem_sdiff.mpr ⟨h,fun hf => hn (Finset.mem_filter.mp hf).2⟩
  have hLe := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset plan.cutCharge_subset,hc] at hLe
  exact Nat.eq_zero_of_le_zero hLe

def CutPlan.subjob (i : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (J.graph.vertices \ plan.prefix (i+1)) (plan.finalCharges i)
      (J.leftDelete∪J.rightDelete) side plan.capacity) : SweepJob side where
  graph := shortenedInstance J.graph (plan.prefix i) (plan.prefix (i+1))
    (plan.finalCharges i) (J.leftDelete∪J.rightDelete) plan.capacity r g
  leftDelete := J.leftDelete
  rightDelete := J.rightDelete
  charged := plan.recursiveCharges i
  leftWithin := Finset.subset_union_left.trans (shortened_keeps_deletions _ _ _ _ _ _ _ _
    (Finset.union_subset J.leftWithin J.rightWithin))
  rightWithin := Finset.subset_union_right.trans (shortened_keeps_deletions _ _ _ _ _ _ _ _
    (Finset.union_subset J.leftWithin J.rightWithin))
  chargeValid x hx := by
    have h := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1)
    have hxU := (Finset.mem_sdiff.mp h.2).1
    exact ⟨(J.chargeValid x h.1).1,Finset.mem_union_left _ hxU,(J.chargeValid x h.1).2.2⟩
  accuracy := plan.nextAccuracy
  accuracyNonneg := plan.nextAccuracy_nonneg
  accuracyZero := plan.nextAccuracy_zero_charges i

theorem CutPlan.subjob_charge_lt (i : ℕ) (r : PrefRecord V)
    (g : BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (J.graph.vertices \ plan.prefix (i+1)) (plan.finalCharges i)
      (J.leftDelete∪J.rightDelete) side plan.capacity) :
    (plan.subjob i r g).charged.card<J.charged.card := plan.recursiveCharges_shrinks i

theorem CutPlan.subjob_allowances (record : ℕ → PrefRecord V)
    (guess : ∀ i : ℕ, BlockGuess (E := ShoreEdge V) Prod.fst Prod.snd
      (J.graph.vertices \ plan.prefix (i+1)) (plan.finalCharges i)
      (J.leftDelete∪J.rightDelete) side plan.capacity) :
    (∑ i∈Finset.range plan.blockCount, (plan.subjob i (record i) (guess i)).allowance)≤J.allowance := by
  change (∑ i∈Finset.range plan.blockCount, ((plan.recursiveCharges i).card:ℚ)/plan.nextAccuracy)≤_
  obtain h := sweep_error_budget (Finset.range plan.blockCount) J.charged.card plan.chargedAtCuts.card
    J.accuracy plan.nonempty plan.positive (Finset.card_le_card plan.cutCharge_subset)
    (fun i => (plan.recursiveCharges i).card) plan.total_recursive_charge
  dsimp only at h
  by_cases hS : plan.chargedAtCuts.card=J.charged.card
  · have hz : plan.nextAccuracy=0 := by simp [CutPlan.nextAccuracy,hS]
    simp [hz,SweepJob.allowance,J.accuracyNonneg]
  · exact (by simpa [hS,CutPlan.nextAccuracy,SweepJob.allowance] using h.2).le

end PmrLogGap.Boundary
