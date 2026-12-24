import PmrLogGap.SweepBestResponse
import PmrLogGap.SweepCutCapacity

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
  (l r : E → V) (left : V → Bool) (K : Finset E) (W : Finset V)
  (dA dB : V → Prop) [DecidablePred dA] [DecidablePred dB]

abbrev FirstAssignment := Perfect (availableAdj l r left K dA)
abbrev SecondAssignment := Perfect (availableAdj l r left K dB)

def exceptionVertex (M : FirstAssignment l r left K dA) (x : AvailableLeft left dB) : V :=
  if h : dA x.val then x.val else (M.val ⟨x.val,x.property.1,h⟩).val

def exceptions (M : FirstAssignment l r left K dA) : Finset (AvailableLeft left dB) :=
  Finset.univ.filter (fun x => dA x.val ∨ dB (exceptionVertex l r left K dA dB M x))

theorem exceptionVertex_injective (M : FirstAssignment l r left K dA) :
    Function.Injective (exceptionVertex l r left K dA dB M) := by
  let f := exceptionVertex l r left K dA dB M
  change Function.Injective f
  intro x y he
  by_cases hx : dA x.val <;> by_cases hy : dA y.val
  · exact Subtype.ext (by simpa [f,exceptionVertex,hx,hy] using he)
  · have hY := (M.val ⟨y.val,y.property.1,hy⟩).property.1
    have he' : x.val=(M.val ⟨y.val,y.property.1,hy⟩).val := by simpa [f,exceptionVertex,hx,hy] using he
    rw [← he',x.property.1] at hY
    contradiction
  · have hX := (M.val ⟨x.val,x.property.1,hx⟩).property.1
    have he' : (M.val ⟨x.val,x.property.1,hx⟩).val=y.val := by simpa [f,exceptionVertex,hx,hy] using he
    rw [he',y.property.1] at hX
    contradiction
  · have he' : (M.val ⟨x.val,x.property.1,hx⟩).val=(M.val ⟨y.val,y.property.1,hy⟩).val :=
      by simpa [f,exceptionVertex,hx,hy] using he
    exact Subtype.ext (congrArg Subtype.val (M.val.injective (Subtype.ext he')))
theorem exception_card_bound (M : FirstAssignment l r left K dA) :
    (exceptions l r left K dA dB M).card≤
      ((Finset.univ : Finset V).filter (fun v => dA v ∨ dB v)).card := by
  let f := exceptionVertex l r left K dA dB M
  rw [← Finset.card_image_of_injective _ (exceptionVertex_injective l r left K dA dB M)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hx).2 with ha|hb
  · exact Or.inl (by simpa [f,exceptionVertex,ha] using ha)
  · exact Or.inr hb

def firstCover (M : FirstAssignment l r left K dA) : Finset E :=
  perfectLabels l r left K K dA M

def seedResponseCost (M : FirstAssignment l r left K dA)
    (x : AvailableLeft left dB) (y : AvailableRight left dB) : ℕ :=
  responseCost l r left K W (firstCover l r left K dA M) dB x y

def seedRightLevel (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (y : AvailableRight left dB) : ℤ :=
  let c := fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)
  boundedWalkMax (residualArc N) (residualWeight c N) (Fintype.card (AvailableRight left dB)) y

def seedLeftLevel (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (x : AvailableLeft left dB) : ℤ :=
  seedRightLevel l r left K W dA dB M N (N.val x)+seedResponseCost l r left K W dA dB M x (N.val x)

theorem seed_levels_feasible (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB)
    (hOpt : ∀ P : SecondAssignment l r left K dB,
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) N≤
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) P) :
    ∀ x y, availableAdj l r left K dB x y →
      seedLeftLevel l r left K W dA dB M N x-seedRightLevel l r left K W dA dB M N y≤
        (seedResponseCost l r left K W dA dB M x y:ℤ) := by
  let c := fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)
  let arc := residualArc N
  let w := residualWeight c N
  let n := Fintype.card (AvailableRight left dB)
  have hStable : ∀ y, boundedWalkMax arc w (n+1) y=boundedWalkMax arc w n y :=
    (boundedWalkMax_stable_iff arc w).mpr (optimum_no_positive_cycle c N hOpt)
  intro x y h
  have ha : arc (N.val x) y := by simpa [arc,residualArc] using h
  have hStep := boundedWalkMax_step arc w n ha
  rw [hStable] at hStep
  change boundedWalkMax arc w n (N.val x)+
    (c (N.val.symm (N.val x)) (N.val x)-c (N.val.symm (N.val x)) y)≤_ at hStep
  rw [Equiv.symm_apply_apply] at hStep
  change boundedWalkMax arc w n (N.val x)+c x (N.val x)-boundedWalkMax arc w n y≤c x y
  omega

def commonPartner (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (x : AvailableLeft left dB) : AvailableRight left dB :=
  if ha : dA x.val then N.val x else
    if hb : dB (exceptionVertex l r left K dA dB M x) then N.val x else
      ⟨exceptionVertex l r left K dA dB M x,by
        simpa [exceptionVertex,ha] using (M.val ⟨x.val,x.property.1,ha⟩).property.1,hb⟩

theorem commonPartner_zero_injective (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB) :
    let B := exceptions l r left K dA dB M
    let f := commonPartner l r left K dA dB M N
    (∀ x y, x∉B → y∉B → f x=f y → x=y) ∧
    (∀ x∉B, availableAdj l r left K dB x (f x) ∧ seedResponseCost l r left K W dA dB M x (f x)=0) := by
  let B := exceptions l r left K dA dB M
  let f := commonPartner l r left K dA dB M N
  have hn (x : AvailableLeft left dB) (hx : x∉B) :
      ¬ dA x.val ∧ ¬ dB (exceptionVertex l r left K dA dB M x) := by
    simpa [B,exceptions] using hx
  have hf (x : AvailableLeft left dB) (hx : x∉B) :
      (f x).val=(M.val ⟨x.val,x.property.1,(hn x hx).1⟩).val := by
    simp [f,commonPartner,(hn x hx).1,(hn x hx).2,exceptionVertex]
  refine ⟨?_,?_⟩
  · intro x y hx hy he
    have h := congrArg Subtype.val he
    rw [hf x hx,hf y hy] at h
    exact Subtype.ext (congrArg Subtype.val (M.val.injective (Subtype.ext h)))
  · intro x hx
    let b : AvailableLeft left dA := ⟨x.val,x.property.1,(hn x hx).1⟩
    let e := chosenLabel l r K K b.val (M.val b).val (M.property b)
    have hE := Finset.mem_filter.mp (chosenLabel_mem l r K K _ _ (M.property b))
    have hAvailable : e∈availableLabels l r K x.val (f x).val :=
      Finset.mem_filter.mpr ⟨hE.1,hE.2.1,hE.2.2.trans (hf x hx).symm⟩
    have hM : e∈firstCover l r left K dA M :=
      (perfectLabels_mem l r left K K dA M e).mpr ⟨b,rfl⟩
    have hFree : e∈responseFree l K W (firstCover l r left K dA M) :=
      Finset.mem_filter.mpr ⟨hE.1,Or.inr hM⟩
    exact ⟨⟨e,hAvailable⟩,if_pos ⟨e,Finset.mem_inter.mpr ⟨hAvailable,hFree⟩⟩⟩

theorem seed_imbalance_bounds (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB)
    (hOpt : ∀ P : SecondAssignment l r left K dB,
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) N≤
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) P)
    (u : ℕ) (hu : (exceptions l r left K dA dB M).card≤u) (t : ℤ) :
    let L := seedLeftLevel l r left K W dA dB M N
    let R := seedRightLevel l r left K W dA dB M N
    let c := fun x => seedResponseCost l r left K W dA dB M x (N.val x)
    (above L t).card=(above R t).card+(drops L c t).card ∧
      (drops L c t).card≤u ∧
      (drops L c t).card≤((Finset.univ : Finset (AvailableLeft left dB)).filter
        (fun x => x.val∈W ∧ L x=t)).card := by
  dsimp only
  let L := seedLeftLevel l r left K W dA dB M N
  let R := seedRightLevel l r left K W dA dB M N
  let c := fun x => seedResponseCost l r left K W dA dB M x (N.val x)
  let B := exceptions l r left K dA dB M
  let f := commonPartner l r left K dA dB M N
  have hC (x) : c x≤1 := responseCost_binary l r left K W _ dB x (N.val x)
  obtain ⟨hi,hZero⟩ := commonPartner_zero_injective l r left K W dA dB M N
  have hGood (x : AvailableLeft left dB) (hx : x∉B) : L x≤R (f x) := by
    have hp := seed_levels_feasible l r left K W dA dB M N hOpt x (f x) (hZero x hx).1
    have h0 := (hZero x hx).2
    omega
  refine ⟨level_imbalance N.val L R c hC (fun _ => rfl) t,
    level_imbalance_bound N.val L R c hC (fun _ => rfl) B u
      hu f hi hGood t,?_⟩
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hLevel,hOne⟩ := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hLevel⟩
  by_contra hn
  obtain ⟨e,he⟩ := N.property x
  have hk := (Finset.mem_filter.mp he)
  have hFree : e∈responseFree l K W (firstCover l r left K dA M) :=
    Finset.mem_filter.mpr ⟨hk.1,Or.inl (hk.2.1.symm ▸ hn)⟩
  have hNonempty : (availableLabels l r K x.val (N.val x).val ∩
    responseFree l K W (firstCover l r left K dA M)).Nonempty :=
      ⟨e,Finset.mem_inter.mpr ⟨he,hFree⟩⟩
  change (if _ then 0 else 1)=1 at hOne
  rw [if_pos hNonempty] at hOne
  omega

end PmrLogGap.Boundary
