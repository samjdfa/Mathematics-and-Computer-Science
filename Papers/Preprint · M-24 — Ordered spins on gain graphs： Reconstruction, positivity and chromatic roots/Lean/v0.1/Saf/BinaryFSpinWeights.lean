import Saf.BinaryFPolynomial

open scoped BigOperators

namespace Saf.OrderedWitness

open FVertex

variable {G Q : Type*} [Group G] [Fintype Q] [PartialOrder Q] [Nonempty Q] [DecidableLE Q]

noncomputable def attachedBinaryRaw (b : Bool) (h : ℕ) (x : Q) : ℝ :=
  if b then ∑ y∈above x, binaryOut Q h y else ∑ y∈below x, binaryIn Q h y

theorem attachedBinaryRaw_pos (b : Bool) (h : ℕ) (x : Q) :
    0<attachedBinaryRaw b h x := by
  classical
  cases b
  · exact (binaryIn_pos h x).trans_le
      (Finset.single_le_sum (fun y _ => (binaryIn_pos h y).le) (by simp [below]))
  · exact (binaryIn_pos (Q := Qᵒᵈ) h x).trans_le
      (Finset.single_le_sum (fun y _ => (binaryIn_pos (Q := Qᵒᵈ) h y).le) (by simp [above]))

theorem binaryConditional_zero_indicators (b : Bool) (h : ℕ) (x : Q) :
    binaryConditional (!b) 0 h x=if b then binaryOut Q h x else binaryIn Q h x := by
  induction h generalizing x with
  | zero => cases b <;> simp [binaryConditional_zero,binaryIn,binaryOut]
  | succ h ih =>
    rw [binaryConditional_succ]
    simp_rw [ih]
    cases b
    · have he := swing_signedChildSum (Q := Q) 0 (binaryIn Q h) x true
      simpa [binaryIn,signedChildSum] using congrArg (fun t : ℝ => t^2) he
    · have he := swing_signedChildSum (Q := Q) 0 (binaryIn Qᵒᵈ h) x false
      simpa [binaryOut,binaryIn,signedChildSum] using congrArg (fun t : ℝ => t^2) he

private theorem attachedBinary_sum (h : ℕ) (b : Bool) (x : Q) :
    (∑ f : BinaryVertex h → Q,
      binaryBranchKernel 0 (!b) x (f (binaryRoot h))*
        ∏ e : BinaryEdge h, binaryKernel 0 (f ((binaryGraph Unit h (!b)).tail e))
          (f ((binaryGraph Unit h (!b)).head e))) = attachedBinaryRaw b h x := by
  classical
  rw [Fintype.sum_equiv (binaryAssignmentEquiv (Q := Q) h) _ _ (fun f => by
    have he : (binaryAssignmentEquiv h f).1=f (binaryRoot h) := by cases h <;> rfl
    rw [he,Equiv.symm_apply_apply]),Fintype.sum_prod_type]
  have hEval (y : Q) :
      (∑ a : BinaryFree h → Q, binaryBranchKernel 0 (!b) x y*
        ∏ e : BinaryEdge h, binaryKernel 0
          ((binaryAssignmentEquiv h).symm (y,a) ((binaryGraph Unit h (!b)).tail e))
          ((binaryAssignmentEquiv h).symm (y,a) ((binaryGraph Unit h (!b)).head e))) =
        binaryBranchKernel 0 (!b) x y*binaryConditional (!b) 0 h y := by
    rw [← Finset.mul_sum]
    rfl
  simp_rw [hEval,binaryConditional_zero_indicators]
  cases b
  · simpa [attachedBinaryRaw,signedChildSum] using swing_signedChildSum 0 (binaryIn Q h) x true
  · simpa [attachedBinaryRaw,signedChildSum,binaryOut] using swing_signedChildSum 0 (binaryIn Qᵒᵈ h) x false

noncomputable def binaryFWeight (h : ℕ) (x : FVertex → Q) : ℝ :=
  attachedBinaryRaw false h (x source)*attachedBinaryRaw false h (x extraSource)*
    attachedBinaryRaw true h (x first)*attachedBinaryRaw true h (x third)

private def binaryFAssignments (h : ℕ) :
    (BinaryFVertex h → Q) ≃ ((FVertex → Q) × (FSite → BinaryVertex h → Q)) where
  toFun f := (f ∘ Sum.inl,fun b x => f (.inr (b,x)))
  invFun f := Sum.elim f.1 (fun a => f.2 a.1 a.2)
  left_inv f := by funext x; cases x <;> rfl
  right_inv _ := rfl

private theorem binaryFIndicator (A : RightAction G Q) (h : ℕ) (S : Finset FArc)
    (f : BinaryFVertex h → Q) :
    let D := binaryFGraph G h
    let p := binaryFAssignments h f
    (if binaryFSelection h S⊆successOn A D f then (1:ℝ) else 0)=
      (∏ e∈fChosen S,fArcIndicator p.1 e)*
      ∏ b : FSite, binaryBranchKernel 0 (!b.1) (p.1 (fSiteRoot b)) (p.2 b (binaryRoot h))*
        ∏ e : BinaryEdge h, binaryKernel 0 (p.2 b ((binaryGraph Unit h (!b.1)).tail e))
          (p.2 b ((binaryGraph Unit h (!b.1)).head e)) := by
  classical
  let D := binaryFGraph G h
  let p := binaryFAssignments h f
  let w (e : BinaryFEdge h) := binaryKernel 0 (f (D.tail e)) (f (D.head e))
  have hS (e : BinaryFEdge h) : e∈successOn A D f ↔ f (D.tail e)≤f (D.head e) :=
    by simp [successOn,D,binaryFGraph,A.act_one]
  have hProd : (if binaryFSelection h S⊆successOn A D f then (1:ℝ) else 0)=
      ∏ e∈binaryFSelection h S,w e := by
    by_cases h : binaryFSelection h S⊆successOn A D f
    · rw [if_pos h,Finset.prod_congr rfl (fun e he =>
        show w e=1 by simp [w,binaryKernel,fSpinComparison,(hS e).mp (h he)])]
      simp
    · obtain ⟨e,he,hn⟩ : ∃ e∈binaryFSelection h S,e∉successOn A D f := by
        simpa [Finset.subset_iff] using h
      rw [if_neg h,Finset.prod_eq_zero he (show w e=0 by simp [w,binaryKernel,fSpinComparison,
        fun hh => hn ((hS e).mpr hh)])]
  have hDis : Disjoint ((fChosen S).map (⟨Sum.inl,Sum.inl_injective⟩ : FArc ↪ BinaryFEdge h))
      ((Finset.univ : Finset (BinaryFArm h)).map ⟨Sum.inr,Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr (by
      intro e he hf
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨b,_,he⟩ := Finset.mem_map.mp hf
      exact Sum.noConfusion he)
  dsimp only
  rw [hProd,binaryFSelection,binaryFInCore,Finset.prod_union hDis,Finset.prod_map,Finset.prod_map]
  have hCore : (∏ e∈fChosen S,w (.inl e))=∏ e∈fChosen S,fArcIndicator p.1 e := by
    apply Finset.prod_congr rfl
    intro e _
    cases e <;> simp [p,w,D,binaryFGraph,binaryFAssignments,binaryKernel,fArcIndicator,fCore,fSpinComparison]
  rw [hCore]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  rintro ⟨b,c⟩ _
  rw [Fintype.prod_sum_type,Fintype.prod_unique]
  cases b <;> rfl

theorem binaryF_successful_count (A : RightAction G Q) (h : ℕ)
    [LinearOrder (BinaryFEdge h)] (S : Finset FArc) :
    ((successfulSubsets (successOn A (binaryFGraph G h)) (binaryFSelection h S)).card:ℝ) =
      ∑ x : FVertex → Q,binaryFWeight h x*(∏ e∈fChosen S,fArcIndicator x e) := by
  classical
  rw [show ((successfulSubsets (successOn A (binaryFGraph G h)) (binaryFSelection h S)).card:ℝ) =
    ∑ f : BinaryFVertex h → Q, if binaryFSelection h S⊆successOn A (binaryFGraph G h) f then (1:ℝ) else 0
    by rw [← Finset.sum_filter]; simp [successfulSubsets]]
  rw [Fintype.sum_equiv (binaryFAssignments (Q := Q) h) _ _ (binaryFIndicator A h S),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  let wt (b : FSite) (f : BinaryVertex h → Q) :=
    binaryBranchKernel 0 (!b.1) (x (fSiteRoot b)) (f (binaryRoot h))*
      ∏ e : BinaryEdge h,binaryKernel 0 (f ((binaryGraph Unit h (!b.1)).tail e))
        (f ((binaryGraph Unit h (!b.1)).head e))
  have hExp : (∑ f : FSite → BinaryVertex h → Q, ∏ i, wt i (f i))=
      ∏ i : FSite, ∑ f : BinaryVertex h → Q, wt i f := by
    symm
    first
    | exact Fintype.prod_sum (fun i f => wt i f)
    | exact Finset.prod_univ_sum (fun i f => wt i f)
  rw [hExp]
  have hw (i : FSite) : (∑ f, wt i f)=attachedBinaryRaw i.1 h (x (fSiteRoot i)) :=
    attachedBinary_sum h i.1 _
  simp_rw [hw]
  rw [Fintype.prod_prod_type,Fintype.prod_bool,Fintype.prod_bool,Fintype.prod_bool]
  unfold binaryFWeight
  simp [fSiteRoot]
  ring

noncomputable def binaryFAttachment (b : Bool) (h : ℕ) (x : Q) : ℝ :=
  attachedBinaryRaw b h x/supAbs (attachedBinaryRaw b h)

theorem binaryFAttachment_unit (b : Bool) (h : ℕ) : UnitProfile (binaryFAttachment (Q := Q) b h) := by
  obtain ⟨x,hx⟩ := maxValue_attained (fun x : Q => |attachedBinaryRaw b h x|)
  change |attachedBinaryRaw b h x|=supAbs (attachedBinaryRaw b h) at hx
  rw [abs_of_pos (attachedBinaryRaw_pos b h x)] at hx
  have hM := (attachedBinaryRaw_pos b h x).trans_eq hx
  exact ⟨fun x => ⟨div_nonneg (attachedBinaryRaw_pos b h x).le hM.le,(div_le_one hM).mpr
    ((le_abs_self _).trans (value_le_max _ x))⟩,x,by simp [binaryFAttachment,hx,hM.ne']⟩

theorem binaryFAttachment_squared (b : Bool) (h : ℕ) (x : Q) :
    binaryFAttachment b h x^2=if b then normalizedBinaryOut (h+1) x else normalizedBinaryIn (h+1) x := by
  have hMax := maxValue_square_nonneg (attachedBinaryRaw (Q := Q) b h) (fun x => (attachedBinaryRaw_pos b h x).le)
  cases b <;> simpa [normalizedBinaryIn,normalizedBinaryOut,binaryFAttachment,div_pow,binaryIn,binaryOut,
    attachedBinaryRaw,← hMax,below,above]

theorem binaryF_formula (A : RightAction G Q) (h : ℕ) [LinearOrder FArc] [LinearOrder (BinaryFEdge h)] (z : ℝ) :
    z*minusOneReal A (binaryFGraph G h) z=
      (supAbs (attachedBinaryRaw (Q := Q) false h)*supAbs (attachedBinaryRaw (Q := Q) true h))^2*
      fCoreTotal (binaryFAttachment false h) (binaryFAttachment true h) (z/Fintype.card Q) := by
  classical
  let a := supAbs (attachedBinaryRaw (Q := Q) false h)
  let b := supAbs (attachedBinaryRaw (Q := Q) true h)
  have ha : a≠0 := ((attachedBinaryRaw_pos false h (Classical.choice inferInstance : Q)).trans_le
    ((le_abs_self _).trans (value_le_max _ _))).ne'
  have hb : b≠0 := ((attachedBinaryRaw_pos true h (Classical.choice inferInstance : Q)).trans_le
    ((le_abs_self _).trans (value_le_max _ _))).ne'
  have hW (x : FVertex → Q) :
      binaryFWeight h x=(a*b)^2*fCoreWeight (binaryFAttachment false h) (binaryFAttachment true h) x := by
    unfold binaryFWeight fCoreWeight binaryFAttachment
    change _=(a*b)^2*((attachedBinaryRaw false h (x source)/a)*
      (attachedBinaryRaw false h (x extraSource)/a)*(attachedBinaryRaw true h (x first)/b)*
      (attachedBinaryRaw true h (x third)/b))
    field_simp
    ring
  rw [binaryF_eval_subsets,Finset.mul_sum]
  simp_rw [mul_assoc z,fUnsignedFactor_with_z,binaryF_successful_count A h,hW,Finset.mul_sum]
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

end Saf.OrderedWitness
