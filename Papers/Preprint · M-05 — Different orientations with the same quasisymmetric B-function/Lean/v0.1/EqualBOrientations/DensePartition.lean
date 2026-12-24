import EqualBOrientations.GadgetPartition

namespace EqualBOrientations

open scoped BigOperators Classical

noncomputable section

abbrev OffBlock {r s : ℕ} (i : Fin r) := {v : DenseVertex r s // partIndex v ≠ i.val}

def insertBlock {r s : ℕ} (i : Fin r) : GadgetVertex ⊕ OffBlock (s := s) i → DenseVertex r s
  | .inl x => .inl (i, x)
  | .inr y => y.val

noncomputable def splitBlock {r s : ℕ} (i : Fin r) :
    GadgetVertex ⊕ OffBlock (s := s) i ≃ DenseVertex r s :=
  Equiv.ofBijective (insertBlock i) ⟨by
    intro a b he
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj he))
    · have h := congrArg partIndex he
      exact (b.property h.symm).elim
    · have h := congrArg partIndex he
      exact (a.property h).elim
    · exact congrArg Sum.inr (Subtype.ext he), by
    rintro (⟨j, v⟩ | j)
    · by_cases h : j = i
      · subst j
        exact ⟨.inl v, rfl⟩
      · exact ⟨.inr ⟨.inl (j, v), fun he => h (Fin.ext he)⟩, rfl⟩
    · exact ⟨.inr ⟨.inr j, by
        have hi := i.isLt
        change r + j.val ≠ i.val
        omega⟩, rfl⟩⟩

def classRepresentative (c : Fin 3) : GadgetVertex :=
  if c = 0 then rootVertex 0 else if c = 1 then auxiliaryVertex 0 else terminal false

theorem representative_class (c : Fin 3) : gadgetClass (classRepresentative c) = c := by
  revert c
  decide

theorem denseArc_update_outside {r s : ℕ} (d : Fin r → Bool) (i : Fin r) (b : Bool)
    (x y : DenseVertex r s)
    (outside : partIndex x ≠ i.val ∨ partIndex y ≠ i.val) :
    denseArc (Function.update d i b) x y = denseArc d x y := by
  rcases x with ⟨j, v⟩ | j <;> rcases y with ⟨k, w⟩ | k
  · by_cases h : j = k
    · subst k
      have hji : j ≠ i := by rintro rfl; simp [partIndex] at outside
      simp [denseArc, Function.update_of_ne hji]
    · simp [denseArc, h]
  · rfl
  · rfl
  · rfl

section

variable {Q A : Type*} [Fintype Q] [CommSemiring A]

/-- Relabeling a graph preserves its finite partition sum. -/
theorem partition_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (a : V → V → Bool) (b : W → W → Bool)
    (h : ∀ x y, a x y = b (e x) (e y)) (M : Q → Q → A) (x : Q → A) :
    colorPartition a M (fun _ => x) = colorPartition b M (fun _ => x) := by
  let colors : (V → Q) ≃ (W → Q) :=
    { toFun := fun f => f ∘ e.symm
      invFun := fun f => f ∘ e
      left_inv := by intro f; funext v; simp
      right_inv := by intro f; funext w; simp }
  unfold colorPartition
  apply Fintype.sum_equiv colors
  intro f
  have hv : (∏ i : V, x (f i)) = ∏ j : W, x (colors f j) := by
    apply Fintype.prod_equiv e
    intro i
    simp [colors]
  have ha :
      (∏ i : V, ∏ j : V, if a i j then M (f i) (f j) else 1) =
        ∏ i : W, ∏ j : W, if b i j then M (colors f i) (colors f j) else 1 := by
    apply Fintype.prod_equiv e
    intro i
    apply Fintype.prod_equiv e
    intro j
    simp [h, colors]
  rw [hv, ha]

private theorem class_weight_substitute (w : Fin 3 → Q → A) (x : GadgetVertex) :
    w (gadgetClass x) = classWeight (w 0) (w 1) (w 2) x := by
  rcases x with ((u | c) | l) | b <;> rfl

/-- A single terminal reversal in any block leaves the full finite
partition sum unchanged, after the explicit boundary factors are
absorbed into the three class weights. -/
theorem dense_partition_one_flip {r s : ℕ} (d : Fin r → Bool) (i : Fin r)
    (M : Q → Q → A) (x : Q → A)
    (localEq : ∀ u c l, withTerminalArc M u c l true = withTerminalArc M u c l false) :
    colorPartition (denseArc (s := s) (Function.update d i true)) M (fun _ => x) =
      colorPartition (denseArc (s := s) (Function.update d i false)) M (fun _ => x) := by
  let W := OffBlock (s := s) i
  let outside (u v : W) := denseArc d u.val v.val
  let toOutside (c : Fin 3) (v : W) :=
    denseArc d (.inl (i, classRepresentative c)) v.val
  let fromOutside (u : W) (c : Fin 3) :=
    denseArc d u.val (.inl (i, classRepresentative c))
  have arcs (b : Bool) (u v : GadgetVertex ⊕ W) :
      cutArc (gadgetArc b) outside gadgetClass toOutside fromOutside u v =
        denseArc (Function.update d i b) (splitBlock i u) (splitBlock i v) := by
    rcases u with u | u <;> rcases v with v | v
    · simp [splitBlock, insertBlock, cutArc, denseArc]
    · change toOutside (gadgetClass u) v = denseArc (Function.update d i b) (.inl (i, u)) v.val
      rw [denseArc_update_outside _ _ _ _ _ (Or.inr v.property)]
      exact (dense_boundary_class d i (representative_class (gadgetClass u)) v.val v.property).1
    · change fromOutside u (gadgetClass v) = denseArc (Function.update d i b) u.val (.inl (i, v))
      rw [denseArc_update_outside _ _ _ _ _ (Or.inl u.property)]
      exact (dense_boundary_class d i (representative_class (gadgetClass v)) u.val u.property).2
    · change outside u v = denseArc (Function.update d i b) u.val v.val
      rw [denseArc_update_outside _ _ _ _ _ (Or.inl u.property)]
  have expand (b : Bool) :
      colorPartition (denseArc (s := s) (Function.update d i b)) M (fun _ => x) =
        ∑ g : W → Q, outerWeight outside M x g *
          withTerminalArc M (insideWeight M x g toOutside fromOutside 0)
            (insideWeight M x g toOutside fromOutside 1)
            (insideWeight M x g toOutside fromOutside 2) b := by
    rw [← partition_equiv (splitBlock i) _ _ (arcs b), partition_cut_slice]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    simp_rw [class_weight_substitute]
    exact gadget_partition_eq b M _ _ _
  rw [expand, expand]
  exact Finset.sum_congr rfl fun g _ => congrArg (outerWeight outside M x g * ·) (localEq _ _ _)

/-- Arbitrary independent terminal orientations in the exact dense
graph have equal full color sums for each of the three arc tests. -/
theorem dense_partition_eq {r s : ℕ} (d e : Fin r → Bool)
    (M : Q → Q → A) (x : Q → A)
    (localEq : ∀ u c l, withTerminalArc M u c l true = withTerminalArc M u c l false) :
    colorPartition (denseArc (s := s) d) M (fun _ => x) =
      colorPartition (denseArc (s := s) e) M (fun _ => x) :=
  independent_reversals (fun d => colorPartition (denseArc (s := s) d) M (fun _ => x))
    (fun i d => dense_partition_one_flip d i M x localEq) d e

end
end
end EqualBOrientations
