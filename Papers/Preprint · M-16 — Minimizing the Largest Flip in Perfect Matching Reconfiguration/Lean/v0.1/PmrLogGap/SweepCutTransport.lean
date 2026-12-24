import PmrLogGap.SweepCutSelection

namespace PmrLogGap.Boundary

open RelativeRoute

variable {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
  (l r : E → V) (left : V → Bool)

def outgoingCross (P : Finset V) (M : Finset E) : Finset E :=
  M.filter (fun e => l e∈P ∧ r e∉P)

def incomingCross (P : Finset V) (M : Finset E) : Finset E :=
  M.filter (fun e => l e∉P ∧ r e∈P)

def coveredOn (P : Finset V) (d : V → Prop) [DecidablePred d] (shore : Bool) : Finset V :=
  P.filter (fun x => left x=shore ∧ ¬ d x)

theorem crossing_partition (P : Finset V) (M : Finset E) :
    (crossingEdges l r P M).card=(outgoingCross l r P M).card+(incomingCross l r P M).card := by
  classical
  have h : crossingEdges l r P M=outgoingCross l r P M∪incomingCross l r P M := by
    ext e
    simp [crossingEdges,CrossesPrefix,outgoingCross,incomingCross]
    tauto
  have hd : Disjoint (outgoingCross l r P M) (incomingCross l r P M) := by
    refine Finset.disjoint_left.mpr (fun e he he' => ?_)
    exact (Finset.mem_filter.mp he').2.1 (Finset.mem_filter.mp he).2.1
  rw [h,Finset.card_union_of_disjoint hd]

theorem cover_cut_balance (K : Finset E) (P : Finset V) (M : Finset E) (d : V → Prop)
    [DecidablePred d] (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (hM : CoversExactly l r d M) (hSub : M⊆K) :
    (outgoingCross l r P M).card+(coveredOn left P d false).card=
      (incomingCross l r P M).card+(coveredOn left P d true).card := by
  classical
  obtain ⟨p,hP⟩ := assignment_of_edge_cover l r left K d hL hR M hSub hM
  let e (x : AvailableLeft left d) := (hP x).choose
  have he (x : AvailableLeft left d) : e x∈M ∧ l (e x)=x.val ∧ r (e x)=(p.val x).val :=
    (hP x).choose_spec
  have hi : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    rw [← (he x).2.1,← (he y).2.1,h]
  have hS (a : E) (ha : a∈M) : ∃ x, e x=a := by
    have hn : ¬ d (l a) := by
      intro h
      have h0 : (incident l r M (l a)).card=0 := by simpa [h] using hM (l a)
      have hm : a∈incident l r M (l a) := Finset.mem_filter.mpr ⟨ha,Or.inl rfl⟩
      rw [Finset.card_eq_zero.mp h0] at hm
      exact Finset.notMem_empty _ hm
    let x : AvailableLeft left d := ⟨l a,hL a (hSub ha),hn⟩
    obtain ⟨b,_,hU⟩ := unique_incident l r d M hM x.val hn
    exact ⟨x,(hU _ ⟨(he x).1,Or.inl (he x).2.1⟩).trans (hU a ⟨ha,Or.inl rfl⟩).symm⟩
  let B₀ : Finset (AvailableLeft left d) := Finset.univ.filter (fun x => x.val∈P)
  let W₀ : Finset (AvailableRight left d) := Finset.univ.filter (fun x => x.val∈P)
  let out := B₀.filter (fun x => p.val x∉W₀)
  let into := Finset.univ.filter (fun x => x∉B₀ ∧ p.val x∈W₀)
  have hOut : out.image e=outgoingCross l r P M := by
    ext a
    constructor
    · rintro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(he x).1,by
        simpa [B₀,W₀,(he x).2.1,(he x).2.2] using hx'⟩
    · intro ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := hS a ha'.1
      exact Finset.mem_image.mpr ⟨x,by
        simpa [out,B₀,W₀,(he x).2.1,(he x).2.2] using ha'.2,rfl⟩
  have hInto : into.image e=incomingCross l r P M := by
    ext a
    constructor
    · rintro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨(he x).1,by
        simpa [into,B₀,W₀,(he x).2.1,(he x).2.2] using hx⟩
    · intro ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := hS a ha'.1
      exact Finset.mem_image.mpr ⟨x,by
        simpa [into,B₀,W₀,(he x).2.1,(he x).2.2] using ha'.2,rfl⟩
  have hCovered (s : Bool) :
      ((Finset.univ : Finset {x : V // left x=s ∧ ¬ d x}).filter (fun x => x.val∈P)).image
        Subtype.val=coveredOn left P d s := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,coveredOn]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨h,p⟩
      exact ⟨⟨x,p⟩,h,rfl⟩
  have hb := crossing_card_balance p.val B₀ W₀
  change out.card+W₀.card=into.card+B₀.card at hb
  rw [← hOut,← hInto,Finset.card_image_of_injective _ hi,Finset.card_image_of_injective _ hi,
    ← hCovered true,← hCovered false,Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]
  exact hb

theorem covered_cut_compare (P : Finset V) (dA dB : V → Prop)
    [DecidablePred dA] [DecidablePred dB] (u : ℕ)
    (hBad : ((Finset.univ : Finset V).filter (fun x => dA x ∨ dB x)).card≤u)
    (hB : (coveredOn left P dB false).card≤(coveredOn left P dB true).card) :
    (coveredOn left P dA false).card≤(coveredOn left P dA true).card+u := by
  let L := P.filter (fun x => left x=true)
  let R := P.filter (fun x => left x=false)
  let AL := L.filter dA
  let AR := R.filter dA
  let BL := L.filter dB
  let BR := R.filter dB
  have hSet (v : Bool) (d : V → Prop) [DecidablePred d] :
      coveredOn left P d v=P.filter (fun x => left x=v) \ (P.filter (fun x => left x=v)).filter d := by
    ext x
    simp [coveredOn]
    tauto
  have hd : Disjoint (AL∪BL) (AR∪BR) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxl : left x=true := by
      rcases Finset.mem_union.mp hx with h|h <;>
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have hxr : left x=false := by
      rcases Finset.mem_union.mp hy with h|h <;>
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    simp_all
  have hSub : (AL∪BL)∪(AR∪BR)⊆(Finset.univ : Finset V).filter (fun x => dA x ∨ dB x) := by
    intro x hx
    simp only [AL,AR,BL,BR,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    tauto
  have hUnion := (Finset.card_le_card hSub).trans hBad
  rw [Finset.card_union_of_disjoint hd] at hUnion
  have hc : (R \ BR).card≤(L \ BL).card := by simpa only [hSet,L,R,BL,BR] using hB
  simpa only [hSet,L,R,AL,AR] using
    covered_imbalance_comparison L R AL BL AR BR u hUnion hc

/-- Applying the level restriction to every edge of a feasible
original cover gives the exact boundary capacity, even when
the chosen cover differs on both sides from the seed. -/
theorem cover_cut_capacity (K : Finset E) (P : Finset V) (M : Finset E)
    (d : V → Prop) [DecidablePred d] (u t : ℕ) (bad charge : Finset V)
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (hM : CoversExactly l r d M) (hSub : M⊆K)
    (hBad : bad.card≤u) (hCharge : charge.card≤u*t)
    (hCross : ∀ e∈outgoingCross l r P M, l e∈bad ∨ l e∈charge)
    (hImb : (coveredOn left P d false).card≤(coveredOn left P d true).card+u) :
    (crossingEdges l r P M).card≤2*u*t+3*u := by
  have hi : Set.InjOn l (↑(outgoingCross l r P M) : Set E) := by
    intro a ha b hb he
    have ha' : a∈M := (Finset.mem_filter.mp ha).1
    have hb' : b∈M := (Finset.mem_filter.mp hb).1
    have hAlive : ¬ d (l a) := by
      intro h
      have h0 : (incident l r M (l a)).card=0 := by simpa [h] using hM (l a)
      have hm : a∈incident l r M (l a) := Finset.mem_filter.mpr ⟨ha',Or.inl rfl⟩
      rw [Finset.card_eq_zero.mp h0] at hm
      exact Finset.notMem_empty _ hm
    obtain ⟨c,_,hUniq⟩ := unique_incident l r d M hM (l a) hAlive
    exact (hUniq a ⟨ha',Or.inl rfl⟩).trans (hUniq b ⟨hb',Or.inl he.symm⟩).symm
  have hSet : (outgoingCross l r P M).image l⊆bad∪charge := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union.mpr (hCross e he)
  have hOut := (Finset.card_le_card hSet).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn hi] at hOut
  have hBalance := cover_cut_balance l r left K P M d hL hR hM hSub
  rw [crossing_partition]
  omega

end PmrLogGap.Boundary
