import PmrLogGap.SweepCutTransport

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
  (l r : E → V) (left : V → Bool) (K : Finset E) (W : Finset V)
  (dA dB : V → Prop) [DecidablePred dA] [DecidablePred dB]

def numericalSeedLevel (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (v : V) : ℤ :=
  if hv : dB v then 0
  else if hl : left v=true then seedLeftLevel l r left K W dA dB M N ⟨v,hl,hv⟩
  else seedRightLevel l r left K W dA dB M N
    ⟨v,(by cases h : left v <;> simp_all),hv⟩

theorem numericalSeedLevel_left (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (x : AvailableLeft left dB) :
    numericalSeedLevel l r left K W dA dB M N x.val=seedLeftLevel l r left K W dA dB M N x := by
  simp [numericalSeedLevel,x.property.1,x.property.2]

theorem numericalSeedLevel_right (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (x : AvailableRight left dB) :
    numericalSeedLevel l r left K W dA dB M N x.val=seedRightLevel l r left K W dA dB M N x := by
  simp [numericalSeedLevel,x.property.1,x.property.2]

def seedPrefix (M : FirstAssignment l r left K dA) (N : SecondAssignment l r left K dB)
    (t : ℤ) : Finset V :=
  Finset.univ.filter (fun x => dB x ∨ t≤numericalSeedLevel l r left K W dA dB M N x)

private theorem above_card_image {b : Bool} (f : {x : V // left x=b ∧ ¬ dB x} → ℤ)
    (g : V → ℤ) (hg : ∀ x : {x : V // left x=b ∧ ¬ dB x}, g x.val=f x) (t : ℤ) :
    (above f t).image Subtype.val=coveredOn left (Finset.univ.filter
      (fun x => dB x ∨ t≤g x)) dB b := by
  classical
  ext v
  simp only [above,coveredOn,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Or.inr (hg x ▸ hx),x.property⟩
  · rintro ⟨h,hb,hd⟩
    refine ⟨⟨v,hb,hd⟩,?_,rfl⟩
    rw [← hg]
    exact h.resolve_left hd

theorem seed_covered_imbalance (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB) (t : ℤ) :
    (coveredOn left (seedPrefix l r left K W dA dB M N t) dB false).card≤
      (coveredOn left (seedPrefix l r left K W dA dB M N t) dB true).card := by
  rw [seedPrefix,
    ← above_card_image left dB _ _ (numericalSeedLevel_right l r left K W dA dB M N) t,
    ← above_card_image left dB _ _ (numericalSeedLevel_left l r left K W dA dB M N) t,
    Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ Subtype.val_injective]
  rw [level_imbalance N.val _ _ (fun x => seedResponseCost l r left K W dA dB M x (N.val x))
    (fun x => responseCost_binary l r left K W _ dB x (N.val x)) (fun _ => rfl) t]
  exact Nat.le_add_right _ _

theorem seed_outgoing_restriction (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB)
    (hOpt : ∀ P : SecondAssignment l r left K dB,
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) N≤
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) P)
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (t : ℤ) {e : E} (he : e∈K)
    (hOut : l e∈seedPrefix l r left K W dA dB M N t ∧
      r e∉seedPrefix l r left K W dA dB M N t) :
    dB (l e) ∨ (l e∈W ∧ numericalSeedLevel l r left K W dA dB M N (l e)=t) := by
  by_cases hl : dB (l e)
  · exact Or.inl hl
  · right
    have hr : ¬ dB (r e) := fun h => hOut.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
    let x : AvailableLeft left dB := ⟨l e,hL e he,hl⟩
    let y : AvailableRight left dB := ⟨r e,hR e he,hr⟩
    have hx := ((Finset.mem_filter.mp hOut.1).2).resolve_left hl
    have hy : numericalSeedLevel l r left K W dA dB M N (r e)<t := by
      by_contra! h
      exact hOut.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
    change t≤numericalSeedLevel l r left K W dA dB M N x.val at hx
    change numericalSeedLevel l r left K W dA dB M N y.val<t at hy
    rw [numericalSeedLevel_left] at hx
    rw [numericalSeedLevel_right] at hy
    have hAvail : availableAdj l r left K dB x y := ⟨e,Finset.mem_filter.mpr ⟨he,rfl,rfl⟩⟩
    have hFeas := seed_levels_feasible l r left K W dA dB M N hOpt x y hAvail
    have hBin : seedResponseCost l r left K W dA dB M x y≤1 :=
      responseCost_binary l r left K W _ dB x y
    have hOne : seedResponseCost l r left K W dA dB M x y=1 := by omega
    have ht : seedLeftLevel l r left K W dA dB M N x=t := by omega
    refine ⟨?_,by simpa only [numericalSeedLevel_left] using ht⟩
    by_contra hn
    have hF : e∈responseFree l K W (firstCover l r left K dA M) :=
      Finset.mem_filter.mpr ⟨he,Or.inl hn⟩
    have hNonempty : (availableLabels l r K x.val y.val ∩
      responseFree l K W (firstCover l r left K dA M)).Nonempty :=
        ⟨e,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he,rfl,rfl⟩,hF⟩⟩
    change (if _ then 0 else 1)=1 at hOne
    rw [if_pos hNonempty] at hOne
    omega

theorem seed_cut_capacity_all (M : FirstAssignment l r left K dA)
    (N : SecondAssignment l r left K dB)
    (hOpt : ∀ P : SecondAssignment l r left K dB,
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) N≤
      assignmentCost (fun x y => (seedResponseCost l r left K W dA dB M x y:ℤ)) P)
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (u scale : ℕ) (hu : ((Finset.univ : Finset V).filter (fun v => dA v ∨ dB v)).card≤u)
    (t : ℤ) (ht : levelSize W (numericalSeedLevel l r left K W dA dB M N) t≤u*scale)
    (X Y : Finset E) (hX : CoversExactly l r dA X) (hY : CoversExactly l r dB Y)
    (hXS : X⊆K) (hYS : Y⊆K) :
    let P := seedPrefix l r left K W dA dB M N t
    (crossingEdges l r P X).card≤2*u*scale+3*u ∧
      (crossingEdges l r P Y).card≤2*u*scale+3*u := by
  let P := seedPrefix l r left K W dA dB M N t
  let bad := (Finset.univ : Finset V).filter dB
  let charge := W.filter (fun x => numericalSeedLevel l r left K W dA dB M N x=t)
  have hBad : bad.card≤u :=
    (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inr (Finset.mem_filter.mp hx).2⟩)).trans hu
  have hOutside (Z : Finset E) (hZ : Z⊆K) (e : E) (he : e∈outgoingCross l r P Z) :
      l e∈bad ∨ l e∈charge := by
    have he' := Finset.mem_filter.mp he
    rcases seed_outgoing_restriction l r left K W dA dB M N hOpt hL hR t (hZ he'.1) he'.2 with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Or.inr (Finset.mem_filter.mpr h)
  have hCover := seed_covered_imbalance l r left K W dA dB M N t
  exact ⟨cover_cut_capacity l r left K P X dA u scale bad charge hL hR hX hXS hBad ht
    (hOutside X hXS) (covered_cut_compare left P dA dB u hu hCover),
    cover_cut_capacity l r left K P Y dB u scale bad charge hL hR hY hYS hBad ht
      (hOutside Y hYS) (hCover.trans (Nat.le_add_right _ _))⟩

end PmrLogGap.Boundary
