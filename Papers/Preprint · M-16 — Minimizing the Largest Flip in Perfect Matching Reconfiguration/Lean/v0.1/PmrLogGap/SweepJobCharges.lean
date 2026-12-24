import PmrLogGap.SweepRecordEngine

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {V : Type*} [Fintype V] [LinearOrder V] [LinearOrder (ShoreEdge V)] [LinearOrder (PrefRecord V)]
  {side : V → Bool}

structure SweepJob (side : V → Bool) where
  graph : SweepInstance side
  leftDelete : Finset V
  rightDelete : Finset V
  charged : Finset V
  leftWithin : leftDelete⊆graph.vertices
  rightWithin : rightDelete⊆graph.vertices
  chargeValid : ∀ x∈charged, side x=true ∧ x∈graph.vertices ∧ x∉rightDelete
  accuracy : ℚ
  accuracyNonneg : 0≤accuracy
  accuracyZero : accuracy=0 → charged=∅

def SweepJob.allowance (J : SweepJob side) : ℚ := (J.charged.card:ℚ)/J.accuracy

def SweepJob.u (J : SweepJob side) : ℕ := max 1 (J.leftDelete∪J.rightDelete).card

abbrev SweepJob.First (J : SweepJob side) :=
  FirstAssignment Prod.fst Prod.snd side J.graph.edges (J.graph.absent J.leftDelete)

abbrev SweepJob.Second (J : SweepJob side) :=
  SecondAssignment Prod.fst Prod.snd side J.graph.edges (J.graph.absent J.rightDelete)

def SweepJob.cost (J : SweepJob side) (M : J.First)
    (x : AvailableLeft side (J.graph.absent J.rightDelete))
    (y : AvailableRight side (J.graph.absent J.rightDelete)) : ℕ :=
  seedResponseCost Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M x y

def SweepJob.level (J : SweepJob side) (M : J.First) (N : J.Second) : V → ℤ :=
  numericalSeedLevel Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M N

def SweepJob.imbalance (J : SweepJob side) (M : J.First) (N : J.Second) (t : ℤ) : ℕ :=
  (drops (seedLeftLevel Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M N)
    (fun x => J.cost M x (N.val x)) t).card

theorem SweepJob.exception_bound (J : SweepJob side) (M : J.First) :
    (exceptions Prod.fst Prod.snd side J.graph.edges
      (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M).card≤J.u := by
  let a := J.graph.absent J.leftDelete
  let b := J.graph.absent J.rightDelete
  let f := exceptionVertex Prod.fst Prod.snd side J.graph.edges a b M
  have hi := exceptionVertex_injective Prod.fst Prod.snd side J.graph.edges a b M
  apply le_trans _ (le_max_right 1 (J.leftDelete∪J.rightDelete).card)
  rw [← Finset.card_image_of_injective _ hi]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hyH : y.val∈J.graph.vertices := by
    by_contra hn
    exact y.property.2 (Or.inl hn)
  have hy' := (Finset.mem_filter.mp hy).2
  by_cases ha : a y.val
  · have hDel : y.val∈J.leftDelete := ha.resolve_left (not_not_intro hyH)
    exact Finset.mem_union_left _ (by simpa [f,exceptionVertex,ha] using hDel)
  · have hB : b (f y) := hy'.resolve_left ha
    let z := M.val ⟨y.val,y.property.1,ha⟩
    have hz : z.val∈J.graph.vertices := by
      by_contra hn
      exact z.property.2 (Or.inl hn)
    have hEq : f y=z.val := by simp [f,exceptionVertex,ha,z]
    exact Finset.mem_union_right _ (hEq.symm ▸ (show b z.val from hEq ▸ hB).resolve_left (not_not_intro hz))

private theorem drop_implies_charged (J : SweepJob side) (M : J.First) (N : J.Second)
    (x : AvailableLeft side (J.graph.absent J.rightDelete)) (h : J.cost M x (N.val x)=1) :
    x.val∈J.charged := by
  by_contra hn
  obtain ⟨e,he⟩ := N.property x
  have hF : e∈responseFree Prod.fst J.graph.edges J.charged
      (firstCover Prod.fst Prod.snd side J.graph.edges (J.graph.absent J.leftDelete) M) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
      Or.inl ((Finset.mem_filter.mp he).2.1.symm ▸ hn)⟩
  unfold SweepJob.cost seedResponseCost responseCost at h
  rw [if_pos ⟨e,Finset.mem_inter.mpr ⟨he,hF⟩⟩] at h
  omega

theorem SweepJob.imbalance_bound (J : SweepJob side) (M : J.First) (N : J.Second)
    (hOpt : ∀ N' : J.Second,
      assignmentCost (fun b w => (J.cost M b w:ℤ)) N ≤ assignmentCost (fun b w => (J.cost M b w:ℤ)) N')
    (t : ℤ) :
    J.imbalance M N t≤J.u ∧ J.imbalance M N t≤levelSize J.charged (J.level M N) t := by
  let L := seedLeftLevel Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M N
  obtain ⟨_,hu,hCh⟩ := seed_imbalance_bounds Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M N hOpt J.u (J.exception_bound M) t
  refine ⟨hu,hCh.trans ?_⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  have hx' := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨hx'.1,(numericalSeedLevel_left _ _ _ _ _ _ _ _ _ x).trans hx'.2⟩

theorem SweepJob.imbalance_total (J : SweepJob side) (M : J.First) (N : J.Second) :
    (∑ i∈J.charged.image (J.level M N), J.imbalance M N i)=
      ∑ x, J.cost M x (N.val x) := by
  let L := seedLeftLevel Prod.fst Prod.snd side J.graph.edges J.charged
    (J.graph.absent J.leftDelete) (J.graph.absent J.rightDelete) M N
  exact sum_drops L (fun x => J.cost M x (N.val x))
    (fun x => responseCost_binary _ _ _ _ _ _ _ x (N.val x)) _ (fun x hx =>
      Finset.mem_image.mpr ⟨x.val,drop_implies_charged J M N x hx,numericalSeedLevel_left _ _ _ _ _ _ _ _ _ x⟩)

def SweepJob.cutLimit (J : SweepJob side) : ℕ := ⌈2*J.accuracy⌉₊

theorem SweepJob.cutLimit_pos (J : SweepJob side) (hz : 0<J.accuracy) : 0<J.cutLimit := by
  have h := Nat.le_ceil (2*J.accuracy)
  change 2*J.accuracy≤(J.cutLimit:ℚ) at h
  by_contra hn
  have h0 : J.cutLimit=0 := by omega
  rw [h0,Nat.cast_zero] at h
  linarith

def SweepJob.scale (J : SweepJob side) (M : J.First) (N : J.Second) (hz : 0<J.accuracy) : ℕ :=
  chooseScale J.charged (J.level M N) J.u J.cutLimit (J.cutLimit_pos hz)

theorem SweepJob.scale_density (J : SweepJob side) (M : J.First) (N : J.Second)
    (hz : 0<J.accuracy)
    (hOpt : ∀ N' : J.Second,
      assignmentCost (fun b w => (J.cost M b w:ℤ)) N ≤ assignmentCost (fun b w => (J.cost M b w:ℤ)) N')
    (hMore : J.allowance<∑ x, (J.cost M x (N.val x):ℚ)) :
    cutDensity J.charged (J.level M N) J.u (J.scale M N hz)>
      (J.charged.card:ℚ)/(4*J.accuracy*harmonic J.cutLimit) := by
  apply maximizing_charge_bound J.charged (J.level M N) (J.imbalance M N) J.u J.cutLimit J.accuracy
    (by simp [SweepJob.u]) (J.cutLimit_pos hz) hz (Nat.le_ceil _) (fun i _ => J.imbalance_bound M N hOpt i)
  rw [← Nat.cast_sum,imbalance_total,Nat.cast_sum]
  exact hMore

end PmrLogGap.Boundary
