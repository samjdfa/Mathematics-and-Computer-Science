import Saf.OrderedFPolynomial

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q]

def fAssignments (r : ℕ) :
    (FDecoratedVertex r → Q) ≃ ((FVertex → Q) × ((FSite × Fin (2*r)) → Q × Q)) where
  toFun f := (fun x => f (.inl x),fun (a,i) =>
    (f (.inr (a,i,false)),f (.inr (a,i,true))))
  invFun f
    | .inl x => f.1 x
    | .inr (a,i,false) => (f.2 (a,i)).1
    | .inr (a,i,true) => (f.2 (a,i)).2
  left_inv f := by funext x; rcases x with (x|⟨a,i,(_|_)⟩) <;> rfl
  right_inv _ := rfl

noncomputable def fSpinComparison (a b : Q) : ℝ := if a≤b then 1 else 0

noncomputable def fArmIndicator (x : Q) (dir : Bool) (p : Q × Q) : ℝ :=
  if dir then fSpinComparison x p.1*fSpinComparison p.1 p.2
    else fSpinComparison p.2 p.1*fSpinComparison p.1 x

theorem fArm_indicator_sum (x : Q) (dir : Bool) :
    (∑ p : Q × Q, fArmIndicator x dir p)=if dir then outgoing x else incoming x := by
  classical
  rw [Fintype.sum_prod_type]
  cases dir
  · have h (y : Q) :
        (∑ a : Q, fSpinComparison a y*fSpinComparison y x)=
          if y≤x then lowerSize y else 0 := by
      by_cases hy : y≤x
      · simp only [fSpinComparison,if_pos hy,mul_one]
        rw [← Finset.sum_filter]
        simp [lowerSize,below]
      · simp [fSpinComparison,hy]
    simp only [fArmIndicator,if_false,Bool.false_eq_true,h,incoming,below,Finset.sum_filter]
  · have h (y : Q) :
        (∑ a : Q, fSpinComparison x y*fSpinComparison y a)=
          if x≤y then upperSize y else 0 := by
      by_cases hy : x≤y
      · simp only [fSpinComparison,if_pos hy,one_mul]
        rw [← Finset.sum_filter]
        simp [upperSize,above]
      · simp [fSpinComparison,hy]
    simp only [fArmIndicator,if_true,h,outgoing,above,Finset.sum_filter]

noncomputable def fDecorationFactor (r : ℕ) (x : FVertex → Q) : ℝ :=
  (incoming (x source))^(2*r)*(incoming (x extraSource))^(2*r)*
    (outgoing (x first))^(2*r)*(outgoing (x third))^(2*r)

private theorem fDecorationFactor_eq_product (r : ℕ) (x : FVertex → Q) :
    (∏ i : FSite × Fin (2*r),
      if i.1.1 then outgoing (x (fSiteRoot i.1)) else incoming (x (fSiteRoot i.1))) =
      fDecorationFactor r x := by
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Fintype.prod_prod_type,Fintype.prod_bool,Fintype.prod_bool,Fintype.prod_bool]
  simp [fDecorationFactor,fSiteRoot]

theorem fDecorationFactor_integrate (r : ℕ) (x : FVertex → Q) :
    (∑ m : (FSite × Fin (2*r)) → Q × Q, ∏ i, fArmIndicator (x (fSiteRoot i.1)) i.1.1 (m i)) =
      fDecorationFactor r x := by
  classical
  rw [← fDecorationFactor_eq_product]
  have h :
      (∑ m : (FSite × Fin (2*r)) → Q × Q, ∏ i, fArmIndicator (x (fSiteRoot i.1)) i.1.1 (m i)) =
        ∏ i : FSite × Fin (2*r), ∑ a : Q × Q, fArmIndicator (x (fSiteRoot i.1)) i.1.1 a := by
    symm
    first
    | exact Fintype.prod_sum (fun i a => fArmIndicator (x (fSiteRoot i.1)) i.1.1 a)
    | exact Finset.prod_univ_sum (fun i a => fArmIndicator (x (fSiteRoot i.1)) i.1.1 a)
  simp_rw [h,fArm_indicator_sum]

private theorem fSelection_indicator (A : RightAction G Q) (r : ℕ) (S : Finset FArc)
    (f : FDecoratedVertex r → Q) :
    let D := fDecorated G r
    let p := fAssignments r f
    (if fSelection r S⊆successOn A D f then (1:ℝ) else 0) =
      (∏ a∈fChosen S, fArcIndicator p.1 a)*
        ∏ i : FSite × Fin (2*r), fArmIndicator (p.1 (fSiteRoot i.1)) i.1.1 (p.2 i) := by
  classical
  let D := fDecorated G r
  let p := fAssignments r f
  let w (e : FDecoratedEdge r) := fSpinComparison (f (D.tail e)) (f (D.head e))
  have hSuccess (e : FDecoratedEdge r) :
      e∈successOn A D f ↔ f (D.tail e)≤f (D.head e) := by
    simp [successOn,D,fDecorated,A.act_one]
  have hProd :
      (if fSelection r S⊆successOn A D f then (1:ℝ) else 0)=∏ e∈fSelection r S, w e := by
    by_cases h : fSelection r S⊆successOn A D f
    · rw [if_pos h,Finset.prod_congr rfl (fun e he =>
        show w e=1 by simp [w,fSpinComparison,(hSuccess e).mp (h he)])]
      simp
    · obtain ⟨e,he,hFail⟩ : ∃ e∈fSelection r S, e∉successOn A D f := by
        simpa [Finset.subset_iff] using h
      rw [if_neg h,Finset.prod_eq_zero he (show w e=0 by simp [w,fSpinComparison,
        fun h' => hFail ((hSuccess e).mpr h')])]
  dsimp only
  rw [hProd]
  have hSep : Disjoint ((fChosen S).map (⟨Sum.inl,Sum.inl_injective⟩ : FArc ↪ FDecoratedEdge r))
      ((Finset.univ : Finset (FArmLabel r)).map ⟨Sum.inr,Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr (by
      intro a h h'
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨y,_,hy⟩ := Finset.mem_map.mp h'
      exact Sum.noConfusion hy)
  rw [fSelection,fInCore,Finset.prod_union hSep,Finset.prod_map,Finset.prod_map]
  have hCore : (∏ e∈fChosen S, w (.inl e))=∏ e∈fChosen S, fArcIndicator p.1 e := by
    apply Finset.prod_congr rfl
    intro e _
    cases e <;> simp [w,D,p,fAssignments,fDecorated,fCore,fArcIndicator,fSpinComparison]
  rw [hCore]
  congr 1
  let e : (FSite × Fin (2*r)) × Bool ≃ FArmLabel r :=
    ⟨fun x => (x.1.1,x.1.2,x.2),fun x => ((x.1,x.2.1),x.2.2),fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.prod_equiv e _ _ (fun _ => rfl),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  rintro ⟨⟨b,c⟩,i⟩ _
  rw [Fintype.prod_bool]
  cases b <;> simp [w,p,e,fAssignments,D,fDecorated,fArmIndicator,mul_comm]

theorem fSelection_successful_count (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] (S : Finset FArc) :
    ((successfulSubsets (successOn A (fDecorated G r)) (fSelection r S)).card:ℝ) =
      ∑ x : FVertex → Q, fDecorationFactor r x*(∏ a∈fChosen S, fArcIndicator x a) := by
  classical
  have h :
      ((successfulSubsets (successOn A (fDecorated G r)) (fSelection r S)).card:ℝ) =
        ∑ f : FDecoratedVertex r → Q,
          if fSelection r S⊆successOn A (fDecorated G r) f then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [successfulSubsets]
  rw [h,Fintype.sum_equiv (fAssignments (Q := Q) r) _ _ (fSelection_indicator A r S),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum,fDecorationFactor_integrate]
  ring

theorem fDecorationFactor_normalized (r : ℕ) (x : FVertex → Q)
    (hf : incomingMax (Q := Q)≠0) (hg : outgoingMax (Q := Q)≠0) :
    fDecorationFactor r x=(incomingMax (Q := Q)*outgoingMax (Q := Q))^(4*r)*
      fCoreWeight (fInWeights r) (fOutWeights r) x := by
  unfold fDecorationFactor fCoreWeight fInWeights fOutWeights
  rw [mul_pow,show 4*r=2*r+2*r by omega,pow_add,pow_add]
  simp only [div_pow]
  field_simp

/-- Integrating all forced attachments identifies the exact
eight-spin polynomial used for the negative sample. -/
theorem fDecorated_normalized_formula (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] (z : ℝ)
    (hf : incomingMax (Q := Q)≠0) (hg : outgoingMax (Q := Q)≠0) :
    z*minusOneReal A (fDecorated G r) z=
      (incomingMax (Q := Q)*outgoingMax (Q := Q))^(4*r)*
        fCoreTotal (fInWeights r) (fOutWeights r) (z/Fintype.card Q) := by
  classical
  rw [fDecorated_eval_subsets]
  simp_rw [fSelection_successful_count A r,fDecorationFactor_normalized r _ hf hg,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold fCoreTotal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  unfold fCoreSummand
  ring

theorem fDecorated_negative_sample (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] (ε : ℝ) (hε : ε≤1/16)
    (hStrict : ∃ a b : Q, a<b) (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    ∃ z : ℝ, (z=ε/2 ∨ z=ε) ∧ minusOneReal A (fDecorated G r) z<0 := by
  obtain ⟨z,hz,hNeg⟩ := fCore_uniform_negative r ε hε hStrict hSmall
  obtain ⟨a,ha⟩ := maxValue_attained (incoming (Q := Q))
  obtain ⟨b,hb⟩ := maxValue_attained (outgoing (Q := Q))
  have hf : 0<incomingMax (Q := Q) := ((lowerSize_pos a).trans_le (incoming_ge_size a)).trans_eq ha
  have hg : 0<outgoingMax (Q := Q) := ((upperSize_pos b).trans_le (outgoing_ge_size b)).trans_eq hb
  have hz₀ : 0<z := by
    have hp : 0<ε := (by positivity : 0≤8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r).trans_lt hSmall
    rcases hz with rfl|rfl <;> positivity
  have hEval := fDecorated_normalized_formula A r z hf.ne' hg.ne'
  have hProduct : z*minusOneReal A (fDecorated G r) z<0 :=
    hEval ▸ mul_neg_of_pos_of_neg (by positivity) hNeg
  exact ⟨z,hz,neg_of_mul_neg_right hProduct hz₀.le⟩

end Saf.OrderedWitness
