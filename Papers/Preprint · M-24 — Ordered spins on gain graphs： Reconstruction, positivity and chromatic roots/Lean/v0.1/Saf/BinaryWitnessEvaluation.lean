import Saf.BinaryWitnessGraph

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

variable {G Q : Type*} [Group G] [Fintype Q] [PartialOrder Q] [Nonempty Q] [DecidableLE Q]

def BinaryFree : ℕ → Type
  | 0 => Empty
  | h+1 => Bool × BinaryVertex h

instance (h : ℕ) : Fintype (BinaryFree h) := by cases h <;> exact inferInstance

def binaryAssignmentEquiv (h : ℕ) : (BinaryVertex h → Q) ≃ Q × (BinaryFree h → Q) := by
  cases h with
  | zero =>
    exact ⟨fun f => (f (),Empty.elim),fun p _ => p.1,
      fun f => by funext u; cases u; rfl,
      fun p => Prod.ext rfl (by funext e; exact e.elim)⟩
  | succ h =>
    exact ⟨fun f => (f (.inl ()),f ∘ Sum.inr),fun p => Sum.elim (fun _ => p.1) p.2,
      fun f => by funext v; rcases v with (⟨⟩|v) <;> rfl,fun _ => rfl⟩

noncomputable def binaryKernel (z : ℝ) (a b : Q) : ℝ :=
  fSpinComparison a b-z/(Fintype.card Q:ℝ)

noncomputable def binaryBranchKernel (z : ℝ) (inward : Bool) (root child : Q) : ℝ :=
  if inward then binaryKernel z child root else binaryKernel z root child

noncomputable def binaryConditional (inward : Bool) (z : ℝ) (h : ℕ) (x : Q) : ℝ :=
  ∑ a : BinaryFree h → Q,
    ∏ e : BinaryEdge h,
      let f := (binaryAssignmentEquiv h).symm (x,a)
      binaryKernel z (f ((binaryGraph Unit h inward).tail e)) (f ((binaryGraph Unit h inward).head e))

private def binaryFreeSplit (h : ℕ) : (BinaryFree (h+1) → Q) ≃ (Bool → BinaryVertex h → Q) where
  toFun f b v := f (b,v)
  invFun f i := f i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem branch_product (h : ℕ) (inward : Bool) (z : ℝ) (x : Q)
    (fs : Bool → BinaryVertex h → Q) :
    (∏ e : BinaryEdge (h+1),
      let f := (binaryAssignmentEquiv (h+1)).symm (x,(binaryFreeSplit h).symm fs)
      binaryKernel z (f ((binaryGraph Unit (h+1) inward).tail e))
        (f ((binaryGraph Unit (h+1) inward).head e))) =
      ∏ b : Bool, binaryBranchKernel z inward x (fs b (binaryRoot h)) *
        ∏ e : BinaryEdge h, binaryKernel z (fs b ((binaryGraph Unit h inward).tail e))
          (fs b ((binaryGraph Unit h inward).head e)) := by
  classical
  change (∏ e : Bool × (Unit ⊕ BinaryEdge h), _) = _
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  rw [Fintype.prod_sum_type,Fintype.prod_unique]
  cases inward <;> rfl

theorem binaryConditional_zero (inward : Bool) (z : ℝ) (x : Q) :
    binaryConditional inward z 0 x=1 := by
  unfold binaryConditional
  change (∑ _ : Empty → Q, ∏ _ : Empty, (1:ℝ))=1
  simp

/-- Conditioning the actual labelled binary tree at its root
squares the weighted sum from one independently assigned child. -/
theorem binaryConditional_succ (h : ℕ) (inward : Bool) (z : ℝ) (x : Q) :
    binaryConditional inward z (h+1) x=
      (∑ y : Q, binaryBranchKernel z inward x y*binaryConditional inward z h y)^2 := by
  classical
  unfold binaryConditional at 1
  rw [Fintype.sum_equiv (binaryFreeSplit (Q := Q) h) _ _
    (fun f => by simpa using branch_product h inward z x (binaryFreeSplit h f))]
  let w (f : BinaryVertex h → Q) :=
    binaryBranchKernel z inward x (f (binaryRoot h))*
      ∏ e : BinaryEdge h, binaryKernel z (f ((binaryGraph Unit h inward).tail e))
        (f ((binaryGraph Unit h inward).head e))
  change (∑ f : Bool → BinaryVertex h → Q, ∏ b : Bool, w (f b))=_
  have hSep : (∑ f : Bool → BinaryVertex h → Q, ∏ b : Bool, w (f b))=
      ∏ _b : Bool, ∑ f : BinaryVertex h → Q, w f := by
    symm
    first
    | exact Fintype.prod_sum (fun _ f => w f)
    | exact Finset.prod_univ_sum (fun _ f => w f)
  rw [hSep,Finset.prod_const,Finset.card_univ,Fintype.card_bool]
  congr 1
  rw [Fintype.sum_equiv (binaryAssignmentEquiv (Q := Q) h) _ _ (fun f => by
    have hRoot : (binaryAssignmentEquiv h f).1=f (binaryRoot h) := by cases h <;> rfl
    rw [hRoot,Equiv.symm_apply_apply]),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  rfl

theorem swing_signedChildSum (z : ℝ) (f : Q → ℝ) (x : Q) (b : Bool) :
    (∑ y, binaryBranchKernel z b x y*f y)=
      if b then signedChildSum z f x else signedChildSum (Q := Qᵒᵈ) z f x := by
  classical
  cases b
  · unfold binaryBranchKernel signedChildSum
    simp only [Bool.false_eq_true,if_false,binaryKernel,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    congr 1
    rw [below,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun y _ => by by_cases h : x≤y <;> simp [fSpinComparison,h])
  · unfold binaryBranchKernel signedChildSum
    simp only [if_true,binaryKernel,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    congr 1
    rw [below,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun y _ => by by_cases h : y≤x <;> simp [fSpinComparison,h])

theorem binaryConditional_pos_scale (z : ℝ) (hz : 0≤z) (hz' : z≤1/2) (h : ℕ) (b : Bool) :
    ∃ c>0, ∀ x : Q, binaryConditional b z h x =
      c*(if b then signedBinaryProfile z h x else signedBinaryOut z h x) := by
  classical
  induction h with
  | zero => exact ⟨1,zero_lt_one,fun x => by cases b <;>
      simp [binaryConditional_zero,signedBinaryProfile,signedBinaryOut]⟩
  | succ h ih =>
    obtain ⟨c,hc,hf⟩ := ih
    let f : Q → ℝ := if b then signedBinaryProfile z h else signedBinaryOut z h
    let T (x : Q) := if b then signedChildSum z f x else signedChildSum (Q := Qᵒᵈ) z f x
    let M := supAbs T
    have hf' (x : Q) : binaryConditional b z h x=c*f x := by
      cases b <;> simpa [f] using hf x
    have hM : 0<M := by
      have h₀ : 0<1-z := by linarith
      cases b
      · exact h₀.trans_le (signedChildSum_max_lower (Q := Qᵒᵈ) z hz _ (signedBinaryProfile_unit z hz hz' h))
      · exact h₀.trans_le (signedChildSum_max_lower z hz _ (signedBinaryProfile_unit z hz hz' h))
    refine ⟨(c*M)^2,by positivity,fun x => ?_⟩
    rw [binaryConditional_succ]
    have hRaw : (∑ y : Q, binaryBranchKernel z b x y*binaryConditional b z h y)=c*T x := by
      simp_rw [hf',show ∀ y, binaryBranchKernel z b x y*(c*f y)=c*(binaryBranchKernel z b x y*f y) by intro y; ring,
        ← Finset.mul_sum,swing_signedChildSum]
    rw [hRaw]
    have hProfile : (if b then signedBinaryProfile z (h+1) x else signedBinaryOut z (h+1) x)=
        (|T x|/M)^2 := by cases b <;> rfl
    rw [hProfile,div_pow,sq_abs,mul_pow,mul_pow]
    field_simp

private theorem joinedBinary_assignment_product (A : RightAction G Q) (h : ℕ) (z : ℝ)
    (f : JoinedBinaryVertex h → Q) :
    (∏ e : JoinedBinaryEdge h,
      binaryKernel z (A.act (f ((joinedBinary G h).tail e)) ((joinedBinary G h).gain e))
        (f ((joinedBinary G h).head e))) =
      binaryKernel z (f (false,binaryRoot h)) (f (true,binaryRoot h))*
        (∏ e : BinaryEdge h,
          binaryKernel z (f (false,(binaryGraph Unit h true).tail e))
            (f (false,(binaryGraph Unit h true).head e)))*
        (∏ e : BinaryEdge h,
          binaryKernel z (f (true,(binaryGraph Unit h false).tail e))
            (f (true,(binaryGraph Unit h false).head e))) := by
  rw [Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [joinedBinary,binaryGraph,A.act_one]
  ring

theorem joinedBinary_C_evaluation (A : RightAction G Q) (h : ℕ) (z : ℝ)
    [LinearOrder (JoinedBinaryEdge h)] :
    (Fintype.card Q:ℝ)*oneLevelReal A (joinedBinary G h) z=
      ∑ x : Q, ∑ y : Q,
        binaryKernel z x y*binaryConditional true z h x*binaryConditional false z h y := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hEdge (a b : Q) : edgeFactor z a b=s*binaryKernel z a b := by
    unfold edgeFactor binaryKernel fSpinComparison
    change s*(if a≤b then 1 else 0)-z=s*((if a≤b then 1 else 0)-z/s)
    field_simp
  have hN := (joinedBinary_order h).2
  rw [oneLevel_tree_product A _ (joinedBinary_forest G h _) hN]
  simp_rw [hEdge,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.mul_sum]
  rw [← hN,pow_succ]
  have hPow : s^Fintype.card (JoinedBinaryEdge h)≠0 := pow_ne_zero _ hs.ne'
  field_simp
  have hW : (∑ f : JoinedBinaryVertex h → Q, ∏ e : JoinedBinaryEdge h,
      binaryKernel z (A.act (f ((joinedBinary G h).tail e)) ((joinedBinary G h).gain e))
        (f ((joinedBinary G h).head e))) =
      ∑ x : Q, ∑ y : Q, binaryKernel z x y*binaryConditional true z h x*binaryConditional false z h y := by
    let equiv : (JoinedBinaryVertex h → Q) ≃ ((Q × Q) × ((BinaryFree h → Q) × (BinaryFree h → Q))) :=
      ⟨fun f => (((binaryAssignmentEquiv h (fun v => f (false,v))).1,
        (binaryAssignmentEquiv h (fun v => f (true,v))).1),
        ((binaryAssignmentEquiv h (fun v => f (false,v))).2,
          (binaryAssignmentEquiv h (fun v => f (true,v))).2)),
        (fun p (b,v) => if b then (binaryAssignmentEquiv h).symm (p.1.2,p.2.2) v
          else (binaryAssignmentEquiv h).symm (p.1.1,p.2.1) v),
        by intro f; funext x; obtain ⟨(_|_),v⟩ := x <;> simp,
        by intro p; simp⟩
    rw [Fintype.sum_equiv equiv _ _ (fun f => by
      simpa [equiv] using joinedBinary_assignment_product A h z f),Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_prod_type]
    unfold binaryConditional
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [hW]
  ring

end Saf.OrderedWitness
