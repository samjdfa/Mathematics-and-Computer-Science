import Saf.DualityPathSubstitution
import Saf.ActualComponents

open scoped BigOperators

namespace Saf

variable {L R E G Q : Type*} [Group G]

def BipartiteTest.digraph (T : BipartiteTest L R E G) : GainDigraph (L ⊕ R) E G :=
  ⟨Sum.inl ∘ T.left,Sum.inr ∘ T.right,T.gain⟩

abbrev BipartiteTest.LeftComponent (T : BipartiteTest L R E G) (c : Components T.digraph Set.univ) :=
  {x : L // Quotient.mk (componentSetoid T.digraph Set.univ) (.inl x)=c}

abbrev BipartiteTest.RightComponent (T : BipartiteTest L R E G) (c : Components T.digraph Set.univ) :=
  {x : R // Quotient.mk (componentSetoid T.digraph Set.univ) (.inr x)=c}

def BipartiteTest.component (T : BipartiteTest L R E G) (c : Components T.digraph Set.univ) :
    BipartiteTest (T.LeftComponent c) (T.RightComponent c) (Scalar.ComponentArc T.digraph c) G :=
  ⟨fun e => ⟨T.left e.val,e.property⟩,
    fun e => ⟨T.right e.val,(Scalar.same_component T.digraph e.val).symm.trans e.property⟩,
    fun e => T.gain e.val⟩

def BipartiteTest.componentVertexEquiv (T : BipartiteTest L R E G) (c : Components T.digraph Set.univ) :
    (T.LeftComponent c ⊕ T.RightComponent c) ≃ Scalar.ComponentVertex T.digraph c where
  toFun x := x.elim (fun x => ⟨.inl x.val,x.property⟩) (fun y => ⟨.inr y.val,y.property⟩)
  invFun
    | ⟨.inl x,hx⟩ => .inl ⟨x,hx⟩
    | ⟨.inr y,hy⟩ => .inr ⟨y,hy⟩
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨(x|y),h⟩ <;> rfl

def BipartiteTest.componentIso (T : BipartiteTest L R E G) (c : Components T.digraph Set.univ) :
    Scalar.SwitchingIso (Scalar.componentDigraph T.digraph c) (T.component c).digraph :=
  ⟨(T.componentVertexEquiv c).symm,Equiv.refl _,fun _ => 1,fun _ => rfl,fun _ => rfl,fun _ => by simp⟩

theorem BipartiteTest.simple_component (T : BipartiteTest L R E G) (hs : SimpleBipartite T)
    (c : Components T.digraph Set.univ) : SimpleBipartite (T.component c) := by
  intro a b h
  apply Subtype.ext
  exact hs (congrArg (fun z : T.LeftComponent c × T.RightComponent c => (z.1.val,z.2.val)) h)

def sideAssignments :
    (((L → Q) × (R → Q))) ≃ ((L ⊕ R) → Q) where
  toFun f := Sum.elim f.1 f.2
  invFun f := (f ∘ Sum.inl,f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv f := by funext x; cases x <;> rfl

variable [Fintype L] [Fintype R] [Fintype E] [Fintype Q]

theorem bipartiteValue_component_product [PartialOrder Q] [DecidableLE Q]
    (T : BipartiteTest L R E G) (K : G → Q → Q → ℝ) :
    letI : ∀ c, Fintype (T.LeftComponent c) := fun _ => Fintype.ofFinite _
    letI : ∀ c, Fintype (T.RightComponent c) := fun _ => Fintype.ofFinite _
    letI : ∀ c, Fintype (Scalar.ComponentArc T.digraph c) := fun _ => Fintype.ofFinite _
    bipartiteValue T K=∏ c : Components T.digraph Set.univ, bipartiteValue (T.component c) K := by
  classical
  letI : ∀ c, Fintype (T.LeftComponent c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (T.RightComponent c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (Scalar.ComponentArc T.digraph c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (Scalar.ComponentVertex T.digraph c) := fun _ => Fintype.ofFinite _
  have hSum := Fintype.sum_equiv (sideAssignments (L := L) (R := R) (Q := Q))
    (fun f => ∏ e : E, K (T.gain e) (f.1 (T.left e)) (f.2 (T.right e)))
    (fun f => ∏ e : E, K (T.digraph.gain e) (f (T.digraph.tail e)) (f (T.digraph.head e)))
    (fun _ => rfl)
  refine hSum.trans ((Scalar.component_product T.digraph (fun e => K (T.gain e))).trans ?_)
  apply Finset.prod_congr rfl
  intro c _
  let e := (sideAssignments (L := T.LeftComponent c) (R := T.RightComponent c) (Q := Q)).trans
    (Equiv.arrowCongr (T.componentVertexEquiv c) (Equiv.refl Q))
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

noncomputable def intervalSpecialization [PartialOrder Q] [DecidableLE Q] {V : Type*} [Fintype V]
    (D : GainDigraph V E G) (A : RightAction G Q) (u : ℝ) : ℝ := by
  classical
  exact ∑ f : V → Q, u^(∑ e : E, intervalSize (A.act (f (D.tail e)) (D.gain e)) (f (D.head e)))

theorem bipartiteValue_specialization [PartialOrder Q] [DecidableLE Q]
    (T : BipartiteTest L R E G) (A : RightAction G Q) (u : ℝ) :
    bipartiteValue T (forwardArcWeight A u)=intervalSpecialization T.digraph A u ∧
    bipartiteValue T (reverseArcWeight A u)=intervalSpecialization T.digraph.reverse A u := by
  classical
  constructor <;> unfold bipartiteValue intervalSpecialization <;>
    apply Fintype.sum_equiv (sideAssignments (L := L) (R := R) (Q := Q)) <;>
    intro f <;>
    simp [forwardArcWeight,reverseArcWeight,BipartiteTest.digraph,GainDigraph.reverse,sideAssignments,
      ← Finset.prod_pow_eq_pow_sum]

theorem bounded_reversal_test_count [PartialOrder Q] (S : Finset G) :
    Nat.card (Tests S Q)=Nat.card {p : Q × Q // p.1≤p.2}+Fintype.card Q*S.card := by
  rw [Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α := S),Nat.card_eq_fintype_card (α := Q)]
  simp [mul_comm]

/-- Connected simple tests with the stated size and generator
bounds already force an equivariant order duality. -/
theorem reversal_from_connected_scalar_tests [PartialOrder Q] [DecidableLE Q]
    (A : RightAction G Q) (S : Finset G)
    (hgen : Subgroup.closure (↑S : Set G)=⊤) (u : ℝ) (hu : 0≤u) (hu₁ : u≠1)
    (h : ∀ {L R E : Type*} [Fintype L] [Fintype R] [Fintype E] (T : BipartiteTest L R E G),
      SimpleBipartite T → Connected T.digraph →
      Fintype.card (L ⊕ R)≤2*Fintype.card Q*(1+Nat.card (Tests S Q)) →
      (∀ e, T.gain e∈insert 1 S) →
      intervalSpecialization T.digraph A u=intervalSpecialization T.digraph.reverse A u) :
    Nonempty (Duality A) := by
  classical
  apply reversal_of_bounded_simple_tests A S hgen u hu hu₁
  intro L R E _ _ _ T hSimple hOrder hGain
  letI : ∀ c, Fintype (T.LeftComponent c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (T.RightComponent c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (Scalar.ComponentArc T.digraph c) := fun _ => Fintype.ofFinite _
  letI : ∀ c, Fintype (Scalar.ComponentVertex T.digraph c) := fun _ => Fintype.ofFinite _
  rw [bipartiteValue_component_product,bipartiteValue_component_product]
  apply Finset.prod_congr rfl
  intro c _
  have hCard : Fintype.card (T.LeftComponent c ⊕ T.RightComponent c)≤Fintype.card (L⊕R) := calc
    _ = Fintype.card (Scalar.ComponentVertex T.digraph c) := Fintype.card_congr (T.componentVertexEquiv c)
    _ ≤ _ := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hConn := (T.componentIso c).connected (Scalar.component_connected T.digraph c)
  obtain ⟨hf,hr⟩ := bipartiteValue_specialization (T.component c) A u
  rw [hf,hr]
  exact h (T.component c) (T.simple_component hSimple c) hConn (hCard.trans hOrder)
    (fun e => hGain e.val)

end Saf

namespace Saf

variable {V E Q G : Type*} [Group G] [PartialOrder Q] [Fintype Q] [DecidableLE Q]

/-- The scalar is the weak one-level, one-copy, one-position
refined value with success-count weight one. Failed arcs have
empty intervals, so summing over all arcs gives the same exponent. -/
theorem intervalSpecialization_eq_refined [Fintype V] [Fintype E]
    (D : GainDigraph V E G) (A : RightAction G Q) (u : ℝ) :
    intervalSpecialization D A u=refined A D false 1 1 1 1 u := by
  classical
  let e : Q ≃ Label Q 1 1 1 :=
    ⟨fun s => (0,0,s,0),Label.spin,fun _ => rfl,by
      rintro ⟨i,j,s,k⟩
      obtain rfl : i=0 := Subsingleton.elim _ _
      obtain rfl : j=0 := Subsingleton.elim _ _
      obtain rfl : k=0 := Subsingleton.elim _ _
      rfl⟩
  unfold intervalSpecialization refined
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : V => e))
  intro f
  let f' : V → Label Q 1 1 1 := fun x => e (f x)
  have hLevel : ∀ j : E, (f' (D.tail j)).level≤(f' (D.head j)).level := fun _ => le_rfl
  rw [if_pos hLevel,one_pow,one_mul]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  have hFail : ¬ A.act (f (D.tail j)) (D.gain j)≤f (D.head j) := by
    intro hj
    apply h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,rfl,rfl,?_⟩
    exact (lt_or_eq_of_le hj).elim Or.inl (fun h => Or.inr ⟨h,le_rfl⟩)
  have hEmpty : IsEmpty {x : Q // A.act (f (D.tail j)) (D.gain j)≤x ∧ x≤f (D.head j)} :=
    ⟨fun x => hFail (x.property.1.trans x.property.2)⟩
  letI := hEmpty
  exact Fintype.card_eq_zero

theorem Duality.intervalSpecialization_reverse [Fintype V] [Fintype E]
    {A : RightAction G Q} (τ : Duality A) (D : GainDigraph V E G) (u : ℝ) :
    intervalSpecialization D A u=intervalSpecialization D.reverse A u := by
  rw [intervalSpecialization_eq_refined,intervalSpecialization_eq_refined]
  exact refined_reverse A τ D false 1 1 1 (1:ℝ) u

/-- Both assertions of the reversal theorem, with the specified
finite simple connected scalar test on generator gains. -/
theorem reversal_equivalences [Fintype G]
    (A : RightAction G Q) (S : Finset G) (hgen : Subgroup.closure (↑S : Set G)=⊤)
    (u : ℝ) (hu : 0≤u) (hu₁ : u≠1) :
    (Nonempty (Duality A) ↔
      ∀ {V E : Type} [Fintype V] [Fintype E] (D : GainDigraph V E G)
        (strict : Bool) (l k m : ℕ) (t w : ℝ),
        refined A D strict l k m t w=refined A D.reverse strict l k m t w) ∧
    (Nonempty (Duality A) ↔
      ∀ {L R E : Type} [Fintype L] [Fintype R] [Fintype E] (T : BipartiteTest L R E G),
        SimpleBipartite T → Connected T.digraph →
        Fintype.card (L ⊕ R)≤2*Fintype.card Q*(1+Nat.card (Tests S Q)) →
        (∀ e, T.gain e∈insert 1 S) →
        intervalSpecialization T.digraph A u=intervalSpecialization T.digraph.reverse A u) := by
  have hScalar := reversal_from_connected_scalar_tests A S hgen u hu hu₁
  constructor
  · constructor
    · rintro ⟨τ⟩ V E _ _ D strict l k m t w
      exact refined_reverse A τ D strict l k m t w
    · intro h
      apply hScalar
      intro L R E _ _ _ T _ _ _ _
      rw [intervalSpecialization_eq_refined,intervalSpecialization_eq_refined]
      exact h T.digraph false 1 1 1 1 u
  · exact ⟨fun ⟨τ⟩ _ _ _ _ _ _ T _ _ _ _ => τ.intervalSpecialization_reverse T.digraph u,hScalar⟩

end Saf
