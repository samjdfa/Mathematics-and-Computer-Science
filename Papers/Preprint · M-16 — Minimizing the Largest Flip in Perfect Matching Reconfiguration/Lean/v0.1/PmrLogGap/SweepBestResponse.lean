import PmrLogGap.LabelledAssignment

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
  (l r : E → V) (left : V → Bool)

def responseFree (K : Finset E) (W : Finset V) (M : Finset E) : Finset E :=
  K.filter (fun e => l e∉W ∨ e∈M)

def responseCost (K : Finset E) (W : Finset V) (M : Finset E)
    (d : V → Prop) (x : AvailableLeft left d) (y : AvailableRight left d) : ℕ :=
  if (availableLabels l r K x.val y.val ∩ responseFree l K W M).Nonempty then 0 else 1

theorem responseCost_binary (K : Finset E) (W : Finset V) (M : Finset E)
    (d : V → Prop) (x : AvailableLeft left d) (y : AvailableRight left d) :
    responseCost l r left K W M d x y≤1 := by
  unfold responseCost
  split <;> omega

/-- At each charged vertex the disagreement is the indicator
of its selected labelled edge being absent from the first matching. -/
theorem response_disagreement_as_sum (K : Finset E) (W : Finset V) (M N : Finset E)
    (d : V → Prop) [DecidablePred d] (hN : CoversExactly l r d N)
    (hK : N⊆K) (hWL : ∀ x∈W, left x=true ∧ ¬ d x)
    (e : AvailableLeft left d → E) (he : ∀ x, e x∈N ∧ l (e x)=x.val) :
    (disagreement l W M N).card=
      ∑ x : AvailableLeft left d, if e x∈responseFree l K W M then 0 else 1 := by
  classical
  let S := (Finset.univ : Finset (AvailableLeft left d)).filter
    (fun x => e x∉responseFree l K W M)
  have hFree (x : AvailableLeft left d) : e x∉responseFree l K W M ↔ x.val∈W ∧ e x∉M := by
    simp [responseFree,hK (he x).1,(he x).2]
  have hSet : disagreement l W M N=S.image Subtype.val := by
    ext v
    simp only [disagreement,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,S,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hv,a,ha,hl⟩
      let x : AvailableLeft left d := ⟨v,hWL v hv⟩
      obtain ⟨b,hb,hUn⟩ := unique_incident l r d N hN v x.property.2
      have hx : e x=a :=
        (hUn _ ⟨(he x).1,Or.inl (he x).2⟩).trans (hUn _ ⟨ha.1,Or.inl hl⟩).symm
      exact ⟨x,(hFree x).mpr ⟨hv,hx.symm ▸ ha.2⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hn⟩ := (hFree x).mp hx
      exact ⟨hx,e x,⟨(he x).1,hn⟩,(he x).2⟩
  rw [hSet,Finset.card_image_of_injective _ Subtype.val_injective]
  unfold S
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all

theorem selected_response_cost (K : Finset E) (W : Finset V) (M : Finset E)
    (d : V → Prop) [DecidablePred d]
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (hWL : ∀ x∈W, left x=true ∧ ¬ d x)
    (p : Perfect (availableAdj l r left K d)) :
    ((disagreement l W M (perfectLabels l r left K (responseFree l K W M) d p)).card:ℤ)=
      assignmentCost (fun x y => (responseCost l r left K W M d x y:ℤ)) p := by
  classical
  let free := responseFree l K W M
  let N := perfectLabels l r left K free d p
  let e (x : AvailableLeft left d) := chosenLabel l r K free x.val (p.val x).val (p.property x)
  obtain ⟨hN,hK⟩ := perfectLabels_covers l r left K free d hL hR p
  have he (x : AvailableLeft left d) : e x∈N ∧ l (e x)=x.val :=
    ⟨(perfectLabels_mem l r left K free d p _).mpr ⟨x,rfl⟩,
      (Finset.mem_filter.mp (chosenLabel_mem l r K free _ _ (p.property x))).2.1⟩
  change ((disagreement l W M N).card:ℤ)=_
  rw [response_disagreement_as_sum l r left K W M N d hN hK hWL e]
  unfold assignmentCost
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx := chosenLabel_free_iff l r K free x.val (p.val x).val (p.property x)
  simp [e,responseCost,← hx,free]

theorem comparison_response_cost (K : Finset E) (W : Finset V) (M N : Finset E)
    (d : V → Prop) [DecidablePred d]
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (hWL : ∀ x∈W, left x=true ∧ ¬ d x) (hN : CoversExactly l r d N) (hK : N⊆K) :
    ∃ p : Perfect (availableAdj l r left K d),
      assignmentCost (fun x y => (responseCost l r left K W M d x y:ℤ)) p≤
        ((disagreement l W M N).card:ℤ) := by
  classical
  obtain ⟨p,hP⟩ := assignment_of_edge_cover l r left K d hL hR N hK hN
  let e (x : AvailableLeft left d) := (hP x).choose
  have he (x : AvailableLeft left d) : e x∈N ∧ l (e x)=x.val ∧ r (e x)=(p.val x).val :=
    (hP x).choose_spec
  refine ⟨p,?_⟩
  rw [response_disagreement_as_sum l r left K W M N d hN hK hWL e (fun x => ⟨(he x).1,(he x).2.1⟩)]
  unfold assignmentCost
  push_cast
  apply Finset.sum_le_sum
  intro x _
  by_cases hF : e x∈responseFree l K W M
  · have hc : (availableLabels l r K x.val (p.val x).val ∩ responseFree l K W M).Nonempty :=
      ⟨e x,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hK (he x).1,(he x).2⟩,hF⟩⟩
    simp [responseCost,hc,hF]
  · simpa [hF] using (show (responseCost l r left K W M d x (p.val x):ℤ)≤(1:ℤ) by
      exact_mod_cast responseCost_binary l r left K W M d x (p.val x))

inductive ResponseResult (K : Finset E) (W : Finset V) (M : Finset E) (d : V → Prop)
    [DecidablePred d] where
  | found (N : Finset E) : N⊆K → CoversExactly l r d N →
      (∀ N', N'⊆K → CoversExactly l r d N' →
        (disagreement l W M N).card≤(disagreement l W M N').card) →
      ResponseResult K W M d
  | impossible : (∀ N, N⊆K → ¬ CoversExactly l r d N) → ResponseResult K W M d

def solveResponse (K : Finset E) (W : Finset V) (M : Finset E) (d : V → Prop)
    [DecidablePred d] (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (hWL : ∀ x∈W, left x=true ∧ ¬ d x) : ResponseResult l r K W M d := by
  rcases solveBinaryAssignment (adj := availableAdj l r left K d)
      (responseCost l r left K W M d) (responseCost_binary l r left K W M d) with ⟨p,hOpt⟩|hNo
  · let N := perfectLabels l r left K (responseFree l K W M) d p
    obtain ⟨hC,hK⟩ := perfectLabels_covers l r left K _ d hL hR p
    refine .found N hK hC (fun N' hK' hC' => ?_)
    obtain ⟨p',hP'⟩ := comparison_response_cost l r left K W M N' d hL hR hWL hC' hK'
    have hP := selected_response_cost l r left K W M d hL hR hWL p
    change ((disagreement l W M N).card:ℤ)=_ at hP
    rw [← hP] at hOpt
    exact_mod_cast (hOpt p').trans hP'
  · refine .impossible (fun N hK hN => ?_)
    obtain ⟨p,_⟩ := assignment_of_edge_cover l r left K d hL hR N hK hN
    exact hNo ⟨p⟩

theorem response_stopping_bound (W : Finset V) (M N X Y : Finset E) (z : ℚ)
    (hz : 0<z) (hStop : ((disagreement l W M N).card:ℚ)*z≤(W.card:ℚ)) :
    ((disagreement l W M N).card:ℚ)≤(disagreement l W X Y).card+(W.card:ℚ)/z := by
  have h := (le_div_iff₀ hz).mpr hStop
  exact h.trans (le_add_of_nonneg_left (by positivity))

end PmrLogGap.Boundary
