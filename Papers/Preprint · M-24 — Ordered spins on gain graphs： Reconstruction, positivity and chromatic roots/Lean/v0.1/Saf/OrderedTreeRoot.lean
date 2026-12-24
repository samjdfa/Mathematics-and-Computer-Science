import Saf.OrderedTreeProduct

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q G : Type*} [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q] [Group G]

def decoratedAssignments (r : ℕ) :
    (DecoratedVertex r → Q) ≃ ((Q × Q) × ((Bool × Fin (2*r)) → Q × Q)) where
  toFun f := ((f (.inl false),f (.inl true)),
    fun a => (f (.inr (a.1,a.2,false)),f (.inr (a.1,a.2,true))))
  invFun f
    | .inl false => f.1.1
    | .inl true => f.1.2
    | .inr (b,i,false) => (f.2 (b,i)).1
    | .inr (b,i,true) => (f.2 (b,i)).2
  left_inv f := by funext x; rcases x with ((_|_)|⟨b,i,(_|_)⟩) <;> rfl
  right_inv _ := rfl

noncomputable def armWeight (z : ℝ) (x y : Q) (b : Bool) (p : Q × Q) : ℝ :=
  if b then edgeFactor z y p.1*edgeFactor z p.1 p.2
  else edgeFactor z p.2 p.1*edgeFactor z p.1 x

private theorem armWeight_sum (z : ℝ) (x y : Q) (b : Bool) :
    (∑ p : Q × Q, armWeight z x y b p)=
      (Fintype.card Q:ℝ)^2*(if b then outgoingShift z y else incomingShift z x) := by
  classical
  have hs : (Fintype.card Q:ℝ)^2≠0 := by
    have h : (0:ℝ)<Fintype.card Q := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
    positivity
  rw [Fintype.sum_prod_type]
  cases b
  · have h := (div_eq_iff hs).mp (two_edges_incoming z x)
    simp only [armWeight,if_false,Bool.false_eq_true]
    rw [mul_comm]
    exact h
  · have h := (div_eq_iff hs).mp (two_edges_outgoing z y)
    simp only [armWeight,if_true]
    rw [mul_comm]
    exact h

private theorem decorated_assignment_product (A : RightAction G Q) (r : ℕ) (z : ℝ)
    (f : DecoratedVertex r → Q) :
    let p := decoratedAssignments r f
    (∏ e : DecoratedEdge r, edgeFactor z
      (A.act (f ((decoratedTree G r).tail e)) ((decoratedTree G r).gain e))
      (f ((decoratedTree G r).head e))) =
      edgeFactor z p.1.1 p.1.2*(∏ i : Bool × Fin (2*r), armWeight z p.1.1 p.1.2 i.1 (p.2 i)) := by
  classical
  let D := decoratedTree G r
  let p := decoratedAssignments r f
  rw [Fintype.prod_sum_type]
  change (∏ e : Unit, edgeFactor z (A.act (f (.inl false)) 1) (f (.inl true)))*
    (∏ e : Bool × Fin (2*r) × Bool, edgeFactor z (A.act (f (D.tail (.inr e))) 1)
      (f (D.head (.inr e))))=_
  simp only [A.act_one,Fintype.prod_unique]
  congr 1
  let q : (Bool × Fin (2*r)) × Bool ≃ Bool × Fin (2*r) × Bool :=
    ⟨fun x => (x.1.1,x.1.2,x.2),fun x => ((x.1,x.2.1),x.2.2),fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.prod_equiv q _ _ (fun _ => rfl),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  rintro ⟨b,i⟩ _
  rw [Fintype.prod_bool]
  cases b <;> simp [armWeight,p,decoratedAssignments,D,decoratedTree,mul_comm]

/-- The normalized C polynomial of the labelled witness is the
central signed sum divided by the two remaining spin counts. -/
theorem decoratedTree_oneLevel_formula (A : RightAction G Q) (r : ℕ) (z : ℝ)
    [LinearOrder (DecoratedEdge r)] :
    oneLevelReal A (decoratedTree G r) z=
      decoratedTreeWeight (Q := Q) r z/(Fintype.card Q:ℝ)^2 := by
  classical
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  let D := decoratedTree G r
  have hOrder := decorated_order r
  have hN : Fintype.card (DecoratedVertex r)=Fintype.card (DecoratedEdge r)+1 := by omega
  rw [oneLevel_tree_product A D (decorated_subsets_forest G r _) hN]
  rw [Fintype.sum_equiv (decoratedAssignments (Q := Q) r) _ _ (decorated_assignment_product A r z)]
  rw [Fintype.sum_prod_type]
  have hProd (x y : Q) :
      (∑ f : (Bool × Fin (2*r)) → Q × Q, ∏ i, armWeight z x y i.1 (f i)) =
        s^(8*r)*((incomingShift z x)^(2*r)*(outgoingShift z y)^(2*r)) := by
    have hSep : (∑ f : (Bool × Fin (2*r)) → Q × Q, ∏ i, armWeight z x y i.1 (f i)) =
        ∏ i : Bool × Fin (2*r), ∑ a : Q × Q, armWeight z x y i.1 a := by
      symm
      first
      | exact Fintype.prod_sum (fun i a => armWeight z x y i.1 a)
      | exact Finset.prod_univ_sum (fun i a => armWeight z x y i.1 a)
    rw [hSep,Fintype.prod_prod_type,Fintype.prod_bool]
    simp only [armWeight_sum,if_false,Bool.false_eq_true,if_true,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    change ((s^2*incomingShift z x)^(2*r))*((s^2*outgoingShift z y)^(2*r))=_
    rw [mul_pow,mul_pow]
    have hE : 2*(2*r)+2*(2*r)=8*r := by omega
    rw [← pow_mul,← pow_mul,show s^(8*r)=s^(2*(2*r))*s^(2*(2*r)) by rw [← pow_add,hE]]
    ring
  have hInner (p : Q × Q) :
      (∑ f : (Bool × Fin (2*r)) → Q × Q, edgeFactor z p.1 p.2*
        ∏ i, armWeight z p.1 p.2 i.1 (f i)) =
        s^(8*r)*(edgeFactor z p.1 p.2*(incomingShift z p.1)^(2*r)*(outgoingShift z p.2)^(2*r)) := by
    rw [← Finset.mul_sum,hProd]
    ring
  simp_rw [hInner]
  rw [← Finset.mul_sum,Fintype.sum_prod_type,hOrder.1]
  change s^(8*r)*decoratedTreeWeight (Q := Q) r z/s^(8*r+2)=decoratedTreeWeight (Q := Q) r z/s^2
  rw [pow_add]
  field_simp

/-- The exact one-level tree witness in the uniform-root
proposition. Every arc has identity gain, and the graph is
connected, bipartite, and has no alternate path for any arc. -/
theorem ordered_C_tree_root (A : RightAction G Q) (r : ℕ) [LinearOrder (DecoratedEdge r)]
    (hr : 1≤r) (ε : ℝ) (hε : ε≤1/16) (hStrict : ∃ x y : Q, x<y)
    (hSmall : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    ∃ z∈Set.Ioo 0 ε, oneLevelReal A (decoratedTree G r) z=0 := by
  obtain ⟨z,hz,hRoot⟩ := decoratedTree_positive_root r hr ε hε hStrict hSmall
  exact ⟨z,hz,by rw [decoratedTree_oneLevel_formula,hRoot,zero_div]⟩

end Saf.OrderedWitness
