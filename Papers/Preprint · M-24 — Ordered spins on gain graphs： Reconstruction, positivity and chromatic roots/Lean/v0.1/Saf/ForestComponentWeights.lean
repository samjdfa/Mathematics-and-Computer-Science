import Saf.PositiveConstant

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
  [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def cycleTest (D : GainDigraph V E G) (p : V → G) (e : E) : G :=
  p (D.tail e)*D.gain e*(p (D.head e))⁻¹

noncomputable def componentPass (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (p : V → G) (c : Components D (↑J)) : Finset Q := by
  classical
  exact Finset.univ.filter (fun x => ∀ e∈externalActivity D J,
    componentVertex D J (D.tail e)=c → A.act x (cycleTest D p e)≠x)

noncomputable def componentWeight (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (p : V → G) (c : Components D (↑J)) : ℝ :=
  ((componentPass A D J p c).card:ℝ)/Fintype.card Q

theorem componentWeight_bounds (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (p : V → G) (c : Components D (↑J)) :
    0≤componentWeight A D J p c ∧ componentWeight A D J p c≤1 := by
  have hs : 0<(Fintype.card Q:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  exact ⟨by unfold componentWeight; positivity,(div_le_one hs).mpr
    (by exact_mod_cast Finset.card_le_univ _ )⟩

theorem active_transport_cycle (A : RightAction G Q) (D : GainDigraph V E G) (J : Finset E)
    (p : V → G) (hp : ∀ e∈J, p (D.tail e)*D.gain e=p (D.head e))
    (f : Components D (↑J) → Q) (e : E) (he : activeEdge D J e) :
    let a := (forestSpinEquivAt A D J p hp).symm f
    A.act (a.val (D.tail e)) (D.gain e)=a.val (D.head e) ↔
      A.act (f (componentVertex D J (D.tail e))) (cycleTest D p e)=
        f (componentVertex D J (D.tail e)) := by
  have hComp : componentVertex D J (D.tail e)=componentVertex D J (D.head e) :=
    Quotient.sound (component_mono D (fun x hx => (Finset.mem_filter.mp hx).1) he)
  let x := f (componentVertex D J (D.tail e))
  change A.act (A.act x (p (D.tail e))) (D.gain e)=
    A.act (f (componentVertex D J (D.head e))) (p (D.head e)) ↔ A.act x (cycleTest D p e)=x
  rw [← hComp,cycleTest,← A.act_mul]
  constructor
  · intro h
    rw [← A.act_mul,h,A.act_mul,mul_inv_cancel,A.act_one]
  · intro h
    apply (A.translate ((p (D.head e))⁻¹)).injective
    change A.act (A.act x (p (D.tail e)*D.gain e)) (p (D.head e))⁻¹ =
      A.act (A.act x (p (D.head e))) (p (D.head e))⁻¹
    rw [A.act_mul,A.act_mul,mul_inv_cancel,A.act_one,h]

/-- The active failure probability factors over the actual
components, with any choice of forest potential. -/
theorem forestWeight_product (A : RightAction G Q) (D : GainDigraph V E G) (J : Finset E)
    (hAnti : ∀ x y : Q, x≤y → x=y)
    (p : V → G) (hp : ∀ e∈J, p (D.tail e)*D.gain e=p (D.head e)) :
    forestWeight A D J=∏ c, componentWeight A D J p c := by
  classical
  let F := forestAssignments D (successOn A D) J
  let e := forestSpinEquivAt A D J p hp
  have hPass (x : Components D (↑J) → Q) :
      (e.symm x).val∈F ↔ ∀ c, x c∈componentPass A D J p c := by
    rw [membership_forestAssignments D J _ hAnti]
    simp only [(e.symm x).property,true_and,componentPass,Finset.mem_filter,Finset.mem_univ]
    constructor
    · intro h c d hd hc hFix
      apply h d hd
      apply (active_transport_cycle A D J p hp x d ((externalActivity_mem D J d).mp hd)).mpr
      rwa [hc]
    · intro h d hd he
      exact h _ d hd rfl ((active_transport_cycle A D J p hp x d
        ((externalActivity_mem D J d).mp hd)).mp he)
  let a : F ≃ (∀ c : Components D (↑J), (componentPass A D J p c : Type _)) where
    toFun f := by
      let g : {g : V → Q // EqualTransport A D J g} :=
        ⟨f.val,((membership_forestAssignments D J _ hAnti).mp f.property).1⟩
      exact fun c => ⟨e g c,(hPass _).mp (by simpa [g] using f.property) c⟩
    invFun f := ⟨(e.symm (fun c => (f c).val)).val,(hPass _).mpr (fun c => (f c).property)⟩
    left_inv f := Subtype.ext (congrArg Subtype.val (e.symm_apply_apply _))
    right_inv f := funext (fun c => Subtype.ext (congrFun (e.apply_symm_apply _) c))
  have hCount := Fintype.card_congr a
  rw [Fintype.card_coe,Fintype.card_pi] at hCount
  simp only [Fintype.card_coe] at hCount
  unfold forestWeight componentWeight
  rw [hCount,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  rfl

def actionKernel (A : RightAction G Q) : Subgroup G where
  carrier := {g | ∀ x, A.act x g=x}
  one_mem' := A.act_one
  mul_mem' := fun hg hh x => by rw [← A.act_mul,hg,hh]
  inv_mem' := fun {g} hg x => (A.translate g).injective (by
    change A.act (A.act x g⁻¹) g=A.act x g
    rw [A.act_mul,inv_mul_cancel,A.act_one,hg])

theorem minimal_stabilizer_kernel (A : RightAction G Q) (x : Q)
    (h : ∀ y, pointStabilizer A x≤pointStabilizer A y) :
    pointStabilizer A x=actionKernel A :=
  le_antisymm (fun _ hg y => h y hg) (fun _ hg => hg x)

theorem kernel_conjugation_iff (A : RightAction G Q) (g t : G) :
    g*t*g⁻¹∈actionKernel A ↔ t∈actionKernel A := by
  change (∀ x, A.act x (g*t*g⁻¹)=x) ↔ ∀ x, A.act x t=x
  constructor
  · intro h x
    have he := h (A.act x g⁻¹)
    rw [A.act_mul,inv_mul_cancel_left] at he
    apply (A.translate g⁻¹).injective
    change A.act (A.act x t) g⁻¹=A.act x g⁻¹
    rw [A.act_mul,he]
  · intro h x
    rw [← A.act_mul,← A.act_mul,h, A.act_mul,mul_inv_cancel,A.act_one]

noncomputable def kernelSpins (A : RightAction G Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun x => pointStabilizer A x=actionKernel A)

theorem kernelSpins_subset_pass_of_positive (A : RightAction G Q)
    (D : GainDigraph V E G) (J : Finset E) (p : V → G) (c : Components D (↑J))
    (h : (componentPass A D J p c).Nonempty) :
    kernelSpins A⊆componentPass A D J p c := by
  classical
  obtain ⟨x,hx⟩ := h
  intro y hy
  have hY := (Finset.mem_filter.mp hy).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun e he hc hEq => ?_⟩
  have hg : cycleTest D p e∈pointStabilizer A y := hEq
  rw [hY] at hg
  exact (Finset.mem_filter.mp hx).2 e he hc (hg x)

end Saf
