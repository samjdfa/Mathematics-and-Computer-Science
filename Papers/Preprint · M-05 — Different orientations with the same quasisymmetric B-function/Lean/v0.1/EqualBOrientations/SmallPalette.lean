import EqualBOrientations.RoleSeries
import EqualBOrientations.GadgetPartition

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

private def repeatPull (p : Fin 6) : Fin 4 → Fin 4 :=
  Equiv.swap (firstRoot p) (secondRoot p) ∘ swapBits

private theorem roots_pair_cover :
    ∀ a b : Fin 4, a ≠ b → ∃ p : Fin 6,
      (a = firstRoot p ∧ b = secondRoot p) ∨ (a = secondRoot p ∧ b = firstRoot p) := by decide

private theorem repeated_roots {Q : Type*} [Fintype Q] (h : Fintype.card Q ≤ 3)
    (a : Fin 4 → Q) : ∃ p : Fin 6, a (firstRoot p) = a (secondRoot p) := by
  have hn : ¬ Function.Injective a := by
    intro hi
    have hc := Fintype.card_le_of_injective a hi
    simp at hc
    omega
  obtain ⟨i, j, he, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
    by_contra! g
    exact hn g
  obtain ⟨p, hp | hp⟩ := roots_pair_cover i j hne
  · exact ⟨p, hp.1 ▸ hp.2 ▸ he⟩
  · exact ⟨p, hp.2 ▸ hp.1 ▸ he.symm⟩

private def repeatedPair {Q : Type*} [Fintype Q] (h : Fintype.card Q ≤ 3) (a : Fin 4 → Q) : Fin 6 :=
  Classical.choose (repeated_roots h a)

private theorem repeat_source_bijective :
    ∀ p : Fin 6, Function.Bijective (frameSourceMap (repeatPull p)) := by decide

private theorem repeat_sink_bijective :
    ∀ p : Fin 6, Function.Bijective (frameSinkMap (repeatPull p)) := by decide

private theorem repeat_arc :
    ∀ p : Fin 6, ∀ a b,
      frameArc (frameSourceMap (repeatPull p) a) (frameSinkMap (repeatPull p) b) =
        frameArc a b := by decide

private def repeatRecolor {Q : Type*} [Fintype Q] (h : Fintype.card Q ≤ 3)
    (f : FrameColoring Q) : FrameColoring Q :=
  let r := repeatPull (repeatedPair h (rootColors f))
  (f.1 ∘ frameSourceMap r, f.2 ∘ frameSinkMap r)

private theorem swapBits_self : ∀ i, swapBits (swapBits i) = i := by decide

private theorem repeat_root_tuple {Q : Type*} [Fintype Q] (h : Fintype.card Q ≤ 3)
    (f : FrameColoring Q) :
    rootColors (repeatRecolor h f) = rootColors f ∘ swapBits := by
  let a := rootColors f
  let p := repeatedPair h a
  have hp : a (firstRoot p) = a (secondRoot p) := Classical.choose_spec (repeated_roots h a)
  funext i
  change a (Equiv.swap (firstRoot p) (secondRoot p) (swapBits i)) = a (swapBits i)
  by_cases hx : swapBits i = firstRoot p
  · rw [hx, Equiv.swap_apply_left, hp]
  by_cases hy : swapBits i = secondRoot p
  · rw [hy, Equiv.swap_apply_right, hp]
  · rw [Equiv.swap_apply_of_ne_of_ne hx hy]

private theorem repeatRecolor_injective {Q : Type*} [Fintype Q] (h : Fintype.card Q ≤ 3) :
    Function.Injective (repeatRecolor h) := by
  intro f g he
  have hr (x : FrameColoring Q) : rootColors (repeatRecolor h x) ∘ swapBits = rootColors x := by
    rw [repeat_root_tuple]
    funext i
    simp [Function.comp_def, swapBits_self]
  have hcolors := congrArg (fun f => rootColors f ∘ swapBits) he
  rw [hr, hr] at hcolors
  let p := repeatedPair h (rootColors f)
  have hpair : repeatedPair h (rootColors g) = p := by rw [← hcolors]
  have h₁ : f.1 ∘ frameSourceMap (repeatPull p) = g.1 ∘ frameSourceMap (repeatPull p) := by
    have hh := congrArg Prod.fst he
    simpa [repeatRecolor, hpair, p] using hh
  have h₂ : f.2 ∘ frameSinkMap (repeatPull p) = g.2 ∘ frameSinkMap (repeatPull p) := by
    have hh := congrArg Prod.snd he
    simpa [repeatRecolor, hpair, p] using hh
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · obtain ⟨k, rfl⟩ := (repeat_source_bijective p).2 i
    exact congrFun h₁ k
  · obtain ⟨k, rfl⟩ := (repeat_sink_bijective p).2 j
    exact congrFun h₂ k

private theorem repeat_weight {Q A : Type*} [Fintype Q] [CommSemiring A]
    (h : Fintype.card Q ≤ 3) (M : Q → Q → A) (U C L : Q → A) (f : FrameColoring Q) :
    frameWeight M U C L (repeatRecolor h f) = frameWeight M U C L f := by
  let p := repeatedPair h (rootColors f)
  let es := Equiv.ofBijective (frameSourceMap (repeatPull p)) (repeat_source_bijective p)
  let et := Equiv.ofBijective (frameSinkMap (repeatPull p)) (repeat_sink_bijective p)
  have hu : (∏ i, sourceWeight U C i ((repeatRecolor h f).1 i)) =
      ∏ i, sourceWeight U C i (f.1 i) := by
    apply Fintype.prod_equiv es
    rintro (i | i) <;> rfl
  have hl : (∏ i, L ((repeatRecolor h f).2 i)) = ∏ i, L (f.2 i) := by
    apply Fintype.prod_equiv et
    intro i
    rfl
  have ha :
      (∏ i, ∏ j, if frameArc i j then M ((repeatRecolor h f).1 i) ((repeatRecolor h f).2 j) else 1) =
        ∏ i, ∏ j, if frameArc i j then M (f.1 i) (f.2 j) else 1 := by
    apply Fintype.prod_equiv es
    intro i
    apply Fintype.prod_equiv et
    intro j
    change (if frameArc i j then M (f.1 (es i)) (f.2 (et j)) else 1) =
      (if frameArc (es i) (et j) then M (f.1 (es i)) (f.2 (et j)) else 1)
    rw [show frameArc (es i) (et j) = frameArc i j from repeat_arc p i j]
  unfold frameWeight
  rw [hu, hl, ha]

/-- At most three colors force a repeated root color. Undoing the
fixed transposition recovers the full original tuple, so the
chosen repeated pair gives a bijection for an arbitrary matrix. -/
theorem conditioned_small_palette {Q A : Type*} [Fintype Q] [CommSemiring A]
    (h : Fintype.card Q ≤ 3) (M : Q → Q → A) (U C L : Q → A) (s t : Q) :
    conditionedSum M U C L s t = conditionedSum M U C L t s := by
  let e := Equiv.ofBijective (repeatRecolor h) (Finite.bijective_of_injective (repeatRecolor_injective h))
  unfold conditionedSum
  apply Fintype.sum_equiv e
  intro f
  change conditionedWeight M U C L s t f = conditionedWeight M U C L t s (repeatRecolor h f)
  unfold conditionedWeight
  rw [repeat_weight, repeat_root_tuple, terminalWeight_swapBits]
  ac_rfl

theorem gadget_small_palette {Q A : Type*} [Fintype Q] [CommSemiring A]
    (h : Fintype.card Q ≤ 3) (M : Q → Q → A) (U C L : Q → A) :
    colorPartition (gadgetArc true) M (classWeight U C L) =
      colorPartition (gadgetArc false) M (classWeight U C L) := by
  rw [gadget_partition_eq, gadget_partition_eq]
  unfold withTerminalArc
  simp only [if_true, Bool.false_eq_true, if_false]
  exact oneArc_partition_eq _ _ (fun s t _ => conditioned_small_palette h M U C L s t)

end
end EqualBOrientations
