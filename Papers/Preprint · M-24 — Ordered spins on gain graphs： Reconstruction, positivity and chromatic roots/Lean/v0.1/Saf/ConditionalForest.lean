import Saf.StabilizerNegativeTests

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    [Group G] [Fintype Q] [PartialOrder Q] [Nonempty Q]

def fixedFiberEquiv {I : Type*} [DecidableEq I] (i : I) (a : Q) :
    {f : I → Q // f i=a} ≃ ({j : I // j≠i} → Q) where
  toFun f j := f.val j.val
  invFun f := ⟨fun j => if h : j=i then a else f ⟨j,h⟩,by simp⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    by_cases h : j=i
    · subst j
      simp [f.property]
    · simp [h]
  right_inv f := by funext j; simp [j.property]

theorem card_erase_point {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Fintype.card {j : I // j≠i}=Fintype.card I-1 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ : Finset I).filter (fun j => j≠i)=Finset.univ.erase i := by ext x; simp
  rw [h,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]

noncomputable def conditionalForestSpinEquiv (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (hJ : SpanningForest D J) (root : V) (spin : Q) :
    {a : V → Q // EqualTransport A D J a ∧ a root=spin} ≃
      ({c : Components D (↑J) // c≠Quotient.mk _ root} → Q) := by
  classical
  let p := (forest_potential D J hJ).choose
  let E := forestSpinEquiv A D J hJ
  let c : Components D (↑J) := Quotient.mk _ root
  let σ := A.translate (p root)
  let f (a : {a : V → Q // EqualTransport A D J a ∧ a root=spin}) :
      {b : Components D (↑J) → Q // b c=σ.symm spin} :=
    ⟨E ⟨a.val,a.property.1⟩,by
      change A.act (a.val root) (p root)⁻¹=A.act spin (p root)⁻¹
      rw [a.property.2]⟩
  let g (b : {b : Components D (↑J) → Q // b c=σ.symm spin}) :
      {a : V → Q // EqualTransport A D J a ∧ a root=spin} :=
    ⟨(E.symm b.val).val,(E.symm b.val).property,by
      change σ (b.val c)=spin
      rw [b.property,Equiv.apply_symm_apply]⟩
  let e : {a : V → Q // EqualTransport A D J a ∧ a root=spin} ≃
      {b : Components D (↑J) → Q // b c=σ.symm spin} :=
    ⟨f,g,fun a => Subtype.ext (congrArg Subtype.val (E.symm_apply_apply ⟨a.val,a.property.1⟩)),
      fun b => Subtype.ext (E.apply_symm_apply b.val)⟩
  exact e.trans (fixedFiberEquiv c (σ.symm spin))

noncomputable def conditionalSuccessful (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (root : V) (spin : Q) : Finset (V → Q) := by
  classical
  exact (successfulSubsets (successOn A D) J).filter (fun a => a root=spin)

theorem conditional_forest_count (A : RightAction G Q) (D : GainDigraph V E G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (J : Finset E) (hJ : SpanningForest D J)
    (root : V) (spin : Q) :
    (conditionalSuccessful A D J root spin).card=(Fintype.card Q)^(componentsCard D J-1) := by
  classical
  let T := conditionalSuccessful A D J root spin
  have hTest (a : V → Q) : a∈T ↔ EqualTransport A D J a ∧ a root=spin := by
    simp only [T,conditionalSuccessful,Finset.mem_filter,successfulSubsets,Finset.mem_univ,true_and]
    apply and_congr_left
    intro _
    constructor
    · intro h e he
      have hi := h he
      exact hAnti _ _ (by simpa [successOn] using hi)
    · intro h e he
      simpa [successOn] using (h e he).le
  let e : T ≃ {a : V → Q // EqualTransport A D J a ∧ a root=spin} :=
    ⟨fun a => ⟨a.val,(hTest a.val).mp a.property⟩,fun a => ⟨a.val,(hTest a.val).mpr a.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let f := e.trans (conditionalForestSpinEquiv A D J hJ root spin)
  have h := Fintype.card_congr f
  rw [Fintype.card_coe,Fintype.card_fun,card_erase_point] at h
  exact h

/-- Every terminal in the same component of an identity-gain
selection has the prescribed root spin. -/
theorem fixed_terminal_in_component (A : RightAction G Q) (D : GainDigraph V E G)
    (J : Finset E) (a : V → Q) (hG : ∀ e∈J, D.gain e=1)
    (h : EqualTransport A D J a) {x y : V} (he : (componentSetoid D (↑J)).r x y) :
    a x=a y := by
  have ht : Ties D (↑J) a := by
    intro e he
    simpa [hG e he,A.act_one] using h e he
  exact ht.component_constant he

end Saf
