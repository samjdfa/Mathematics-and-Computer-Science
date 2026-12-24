import EqualBOrientations.DenseConnectivity

namespace EqualBOrientations

open Finset
open scoped BigOperators

section AbstractSlice

variable {V W C Q A : Type*} [Fintype V] [Fintype W] [Fintype Q] [CommSemiring A]

def colorPartition {U : Type*} [Fintype U] (arc : U → U → Bool)
    (M : Q → Q → A) (weight : U → Q → A) : A :=
  ∑ f : U → Q, (∏ i, weight i (f i)) *
    ∏ i, ∏ j, if arc i j then M (f i) (f j) else 1

def cutArc (inside : V → V → Bool) (outside : W → W → Bool)
    (classOf : V → C) (toOutside : C → W → Bool) (fromOutside : W → C → Bool) :
    V ⊕ W → V ⊕ W → Bool
  | .inl i, .inl j => inside i j
  | .inr i, .inr j => outside i j
  | .inl i, .inr j => toOutside (classOf i) j
  | .inr i, .inl j => fromOutside i (classOf j)

def outerWeight (arc : W → W → Bool) (M : Q → Q → A) (x : Q → A) (g : W → Q) : A :=
  (∏ i, x (g i)) * ∏ i, ∏ j, if arc i j then M (g i) (g j) else 1

def insideWeight (M : Q → Q → A) (x : Q → A) (g : W → Q)
    (toOutside : C → W → Bool) (fromOutside : W → C → Bool) (c : C) (d : Q) : A :=
  x d * (∏ j, if fromOutside j c then M (g j) d else 1) *
    (∏ j, if toOutside c j then M d (g j) else 1)

private def splitColoring : (V ⊕ W → Q) ≃ (W → Q) × (V → Q) where
  toFun f := (f ∘ Sum.inr, f ∘ Sum.inl)
  invFun f := Sum.elim f.2 f.1
  left_inv f := by funext x; cases x <;> rfl
  right_inv f := by rcases f with ⟨g, f⟩; rfl

/-- Conditioning on all exterior colors gives exactly one modified
color weight for each class. Both orientations of boundary arcs are
accounted for, and no other part of the partition sum changes. -/
theorem partition_cut_slice (inside : V → V → Bool) (outside : W → W → Bool)
    (classOf : V → C) (toOutside : C → W → Bool) (fromOutside : W → C → Bool)
    (M : Q → Q → A) (x : Q → A) :
    colorPartition (cutArc inside outside classOf toOutside fromOutside) M (fun _ => x) =
      ∑ g : W → Q, outerWeight outside M x g *
        colorPartition inside M
          (fun i => insideWeight M x g toOutside fromOutside (classOf i)) := by
  unfold colorPartition
  simp only [mul_sum, ← Fintype.sum_prod_type]
  apply Fintype.sum_equiv (splitColoring (V := V) (W := W))
  intro h
  let f : V → Q := h ∘ Sum.inl
  let g : W → Q := h ∘ Sum.inr
  simp only [splitColoring, outerWeight, insideWeight, Fintype.prod_sum_type, cutArc,
    prod_mul_distrib, Function.comp_apply]
  have he : (∏ u : W, ∏ i : V,
    if fromOutside u (classOf i) then M (g u) (f i) else 1) =
      ∏ i : V, ∏ u : W, if fromOutside u (classOf i) then M (g u) (f i) else 1 :=
    prod_comm
  dsimp only [f, g] at he
  rw [he]
  ac_rfl

end AbstractSlice

/-- The three classes of the specific 21-vertex block. -/
def gadgetClass : GadgetVertex → Fin 3
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr _)) => 1
  | _ => 2

private theorem same_class_bits {x y : GadgetVertex} (h : gadgetClass x = gadgetClass y) :
    isRoot x = isRoot y ∧ isAuxiliary x = isAuxiliary y := by
  have hfinite : ∀ a b : GadgetVertex, gadgetClass a = gadgetClass b →
      isRoot a = isRoot b ∧ isAuxiliary a = isAuxiliary b := by decide
  exact hfinite x y h

/-- Every exterior vertex has identical incoming and outgoing arc
incidence at all vertices in a fixed class of one dense block. -/
theorem dense_boundary_class {r s : ℕ} (direction : Fin r → Bool) (i : Fin r)
    {a b : GadgetVertex} (ha : gadgetClass a = gadgetClass b)
    (w : DenseVertex r s) (outside : partIndex w ≠ i.val) :
    denseArc direction (.inl (i, a)) w = denseArc direction (.inl (i, b)) w ∧
      denseArc direction w (.inl (i, a)) = denseArc direction w (.inl (i, b)) := by
  obtain ⟨hr, hc⟩ := same_class_bits ha
  rcases w with ⟨j, v⟩ | j
  · have hij : i ≠ j := by
      rintro rfl
      exact outside rfl
    simp [denseArc, omitted, partIndex, hij, Ne.symm hij, hr, hc]
  · simp [denseArc, omitted, partIndex, hc]

end EqualBOrientations
