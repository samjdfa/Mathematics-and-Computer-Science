import Saf.NegativeLevel

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Group G] [LinearOrder E] [PartialOrder Q]

private theorem forest_erase (D : GainDigraph V E G) {J : Finset E}
    (h : SpanningForest D J) (e : E) :
    SpanningForest D (J.erase e) := by
  intro a ha he
  have ha' := (Finset.mem_erase.mp ha).2
  apply h a ha'
  apply component_mono D _ he
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨hx₁,(Finset.mem_erase.mp hx₂).2⟩

/-- A forest has a group-valued potential, even for noncommutative
gains. When a bridge is inserted, left multiplication changes the
normalization on one old component without changing its edge gains. -/
theorem forest_potential (D : GainDigraph V E G) (J : Finset E)
    (h : SpanningForest D J) :
    ∃ p : V → G, ∀ e ∈ J, p (D.tail e) * D.gain e = p (D.head e) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert e J he ih =>
    have hJ : SpanningForest D J := by
      simpa [he] using forest_erase D h e
    have hn : ¬ (componentSetoid D (↑J)).r (D.tail e) (D.head e) := by
      simpa [he] using h e (Finset.mem_insert_self e J)
    obtain ⟨p,hp⟩ := ih hJ
    let headComponent (x : V) := (componentSetoid D (↑J)).r (D.head e) x
    let c := p (D.tail e)*D.gain e*(p (D.head e))⁻¹
    let u (x : V) := if headComponent x then c*p x else p x
    have hhead : headComponent (D.head e) := (componentSetoid D (↑J)).iseqv.refl _
    have htail : ¬ headComponent (D.tail e) :=
      fun hw => hn ((componentSetoid D (↑J)).iseqv.symm hw)
    refine ⟨u,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [u,hhead,htail,c,mul_assoc]
    · have hcomp : (componentSetoid D (↑J)).r (D.tail a) (D.head a) :=
        Relation.EqvGen.rel _ _ ⟨a,ha,rfl,rfl⟩
      have hiff : headComponent (D.tail a) ↔ headComponent (D.head a) :=
        ⟨fun ht => (componentSetoid D (↑J)).iseqv.trans ht hcomp,
          fun ht => (componentSetoid D (↑J)).iseqv.trans ht
            ((componentSetoid D (↑J)).iseqv.symm hcomp)⟩
      by_cases ht : headComponent (D.tail a)
      · simp only [u,if_pos ht,if_pos (hiff.mp ht),mul_assoc,hp a ha]
      · simp only [u,if_neg ht,if_neg (ht ∘ hiff.mpr),hp a ha]

def EqualTransport (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (b : V → Q) : Prop :=
  ∀ e ∈ J, A.act (b (D.tail e)) (D.gain e) = b (D.head e)

/-- Equality constraints on a forest are independent choices of
one spin per component, with no hypothesis on the gain group action. -/
noncomputable def forestSpinEquivAt (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (p : V → G) (hp : ∀ e∈J, p (D.tail e)*D.gain e=p (D.head e)) :
    {b : V → Q // EqualTransport A D J b} ≃ (Components D (↑J) → Q) := by
  classical
  have hnorm (b : {b : V → Q // EqualTransport A D J b}) :
      Ties D (↑J) (fun v => A.act (b.val v) (p v)⁻¹) := by
    intro e he
    rw [← b.property e he,A.act_mul,← hp e he,mul_inv_rev,mul_inv_cancel_left]
  let q : V → Components D (↑J) := Quotient.mk _
  refine
    { toFun := fun b => Quotient.lift (fun v => A.act (b.val v) (p v)⁻¹)
        (fun _ _ h => (hnorm b).component_constant h)
      invFun := fun f => ⟨fun v => A.act (f (q v)) (p v),?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e he
    have ht : q (D.tail e) = q (D.head e) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
    rw [A.act_mul,hp e he,ht]
  · intro b
    apply Subtype.ext
    funext v
    change A.act (A.act (b.val v) (p v)⁻¹) (p v) = b.val v
    rw [A.act_mul,inv_mul_cancel,A.act_one]
  · intro f
    funext c
    refine Quotient.inductionOn c (fun v => ?_)
    change A.act (A.act (f (q v)) (p v)) (p v)⁻¹ = f (q v)
    rw [A.act_mul,mul_inv_cancel,A.act_one]

noncomputable def forestSpinEquiv (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (hJ : SpanningForest D J) :
    {b : V → Q // EqualTransport A D J b} ≃ (Components D (↑J) → Q) :=
  forestSpinEquivAt A D J (forest_potential D J hJ).choose (forest_potential D J hJ).choose_spec

theorem forest_success_count [Fintype V] [Fintype E] [Fintype Q]
    (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (hJ : SpanningForest D J) :
    (Fintype.card Q)^componentsCard D J ≤ (successfulSubsets (successOn A D) J).card := by
  classical
  let e := forestSpinEquiv A D J hJ
  let f (a : {b : V → Q // EqualTransport A D J b}) :
      successfulSubsets (successOn A D) J :=
    ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z hz => by
      simp only [successOn,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (a.property z hz).le⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective (f ∘ e.symm) (hf.comp e.symm.injective)
  simpa [componentsCard] using hc

theorem dijoin_of_same_components (D : GainDigraph V E G) (J K : Set E)
    (h : componentSetoid D J = componentSetoid D K) :
    Dijoin D J ↔ Dijoin D K := by
  have same (U : Set V) (hu : DirectedCut D U) :
      (∃ e ∈ J, D.tail e ∈ U ∧ D.head e ∉ U) ↔
        (∃ e ∈ K, D.tail e ∈ U ∧ D.head e ∉ U) := by
    apply not_iff_not.mp
    rw [cut_missed_iff_components D J U hu,cut_missed_iff_components D K U hu,h]
  exact ⟨fun h U hu => (same U hu).mp (h U hu),fun h U hu => (same U hu).mpr (h U hu)⟩

/-- Removing a redundant edge preserves the property of meeting all
directed cuts. Every minimum dijoin is therefore a forest. -/
theorem minimum_dijoin_forest (D : GainDigraph V E G) (J : Finset E) (hJ : Dijoin D (↑J))
    (hmin : ∀ K : Finset E, Dijoin D (↑K) → J.card ≤ K.card) :
    SpanningForest D J := by
  intro e he h
  have hc := redundant_insert_components D (J.erase e) e h
  rw [Finset.insert_erase he] at hc
  have hK := (dijoin_of_same_components D _ _ hc).mp hJ
  exact (Finset.card_erase_lt_of_mem he).not_ge (hmin _ hK)

end Saf
