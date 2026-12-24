import PmrLogGap.AffineConnected

namespace PmrLogGap.BipartiteReach

variable {B W B' W' : Type*}

def Adj (e : B → W → Prop) : B ⊕ W → B ⊕ W → Prop
  | .inl b,.inr w => e b w
  | .inr w,.inl b => e b w
  | _,_ => False

abbrev Reaches (e : B → W → Prop) := Relation.ReflTransGen (Adj e)
abbrev Connected (e : B → W → Prop) := ∀ x y, Reaches e x y

theorem reverse {e : B → W → Prop} {x y : B ⊕ W} (h : Reaches e x y) : Reaches e y x := by
  have hSym : Symmetric (Adj e) := fun {x y} h => by cases x <;> cases y <;> exact h
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hSym h)).trans ih

theorem connected_of_root {e : B → W → Prop} {a : B ⊕ W}
    (h : ∀ x, Reaches e a x) : Connected e :=
  fun x y => (reverse (h x)).trans (h y)

theorem map {e : B → W → Prop} {e' : B' → W' → Prop}
    (f : B → B') (g : W → W') (he : ∀ b w, e b w → e' (f b) (g w))
    {x y : B ⊕ W} (h : Reaches e x y) :
    Reaches e' (Sum.map f g x) (Sum.map f g y) := by
  have hStep (x y : B ⊕ W) (h : Adj e x y) : Adj e' (Sum.map f g x) (Sum.map f g y) := by
    cases x <;> cases y
    · exact h.elim
    · exact he _ _ h
    · exact he _ _ h
    · exact h.elim
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hStep _ _ h)

/-- Connectivity is preserved when attaching the private return path
between the designated black and white terminals. -/
theorem ear_connected {e : Option B → Option W → Prop} (h : Connected e) (r : ℕ) :
    Connected (PrivateEar.Edge e r) := by
  let root : PrivateEar.Shore B r ⊕ PrivateEar.Shore W r := .inl (.inl none)
  apply connected_of_root (a := root)
  have hInside (k : ℕ) (i : Fin r) (hi : i.val=k) :
      Reaches (PrivateEar.Edge e r) root (.inr (.inr i)) := by
    induction k generalizing i with
    | zero => exact Relation.ReflTransGen.single hi
    | succ k ih =>
      let j : Fin r := ⟨k,by have := i.isLt; omega⟩
      have hj : j.val+1<r := by have := i.isLt; omega
      have hs : PrivateEar.successor (W := W) j = Sum.inr i := by
        rw [PrivateEar.successor,dif_pos hj]
        exact congrArg Sum.inr (Fin.ext (by omega))
      exact ((ih j rfl).tail (show PrivateEar.Edge e r (.inr j) (.inr j) from
        Or.inl rfl)).tail (show PrivateEar.Edge e r (.inr j) (.inr i) from Or.inr hs.symm)
  intro x
  rcases x with (b|i)|(w|i)
  · exact map Sum.inl Sum.inl (fun b _ h => by cases b <;> exact h) (h (.inl none) (.inl b))
  · exact (hInside i.val i rfl).tail (show PrivateEar.Edge e r (.inr i) (.inr i) from Or.inl rfl)
  · exact map Sum.inl Sum.inl (fun b _ h => by cases b <;> exact h) (h (.inl none) (.inr w))
  · exact hInside i.val i rfl

/-- The pendant path is connected to the old graph at its actual
attachment label, including when it has no new vertices. -/
theorem pendant_connected {e : B → W → Prop} (h : Connected e) (a : B) (r : ℕ) :
    Connected (Pendant.Adj e a r) := by
  let root : (B ⊕ Fin r) ⊕ (W ⊕ Fin r) := .inl (.inl a)
  apply connected_of_root (a := root)
  have hInside (k : ℕ) (i : Fin r) (hi : i.val=k) :
      Reaches (Pendant.Adj e a r) root (.inr (.inr i)) := by
    induction k generalizing i with
    | zero => exact Relation.ReflTransGen.single ⟨rfl,hi⟩
    | succ k ih =>
      let j : Fin r := ⟨k,by have := i.isLt; omega⟩
      exact ((ih j rfl).tail (show Pendant.Adj e a r (.inr j) (.inr j) from
        Or.inl rfl)).tail (show Pendant.Adj e a r (.inr j) (.inr i) from Or.inr hi)
  intro x
  rcases x with (b|i)|(w|i)
  · exact map Sum.inl Sum.inl (fun _ _ h => h) (h (.inl a) (.inl b))
  · exact (hInside i.val i rfl).tail (show Pendant.Adj e a r (.inr i) (.inr i) from Or.inl rfl)
  · exact map Sum.inl Sum.inl (fun _ _ h => h) (h (.inl a) (.inr w))
  · exact hInside i.val i rfl

end PmrLogGap.BipartiteReach

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem boundary_connected (F : Incidence occ lit) (hq : 0<q) (h : 0<v+q) :
    BipartiteReach.Connected (boundaryAdj (g := g) F h) := by
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  let f : Vertex (g := g) → _ := fun x => x.elim (Sum.inr ∘ e.symm) (Sum.inl ∘ e.symm)
  have hStep {x y : Vertex (g := g)} (he : Undirected F x y) :
      BipartiteReach.Adj (boundaryAdj F h) (f x) (f y) := by
    cases x <;> cases y
    · exact he.elim
    · simpa [f,boundaryAdj,e,BipartiteReach.Adj] using he
    · simpa [f,boundaryAdj,e,BipartiteReach.Adj] using he
    · exact he.elim
  have hMap {x y : Vertex (g := g)}
      (he : Relation.ReflTransGen (Undirected F) x y) :
      BipartiteReach.Reaches (boundaryAdj F h) (f x) (f y) := by
    induction he with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (hStep he)
  have hSurj : Function.Surjective f := by
    rintro (b|w)
    · exact ⟨.inr (e b),by simp [f]⟩
    · exact ⟨.inl (e w),by simp [f]⟩
  intro x y
  obtain ⟨x,rfl⟩ := hSurj x
  obtain ⟨y,rfl⟩ := hSurj y
  exact hMap (affine_core_connected F hq x y)

/-- The actual graph used for the exact cap formula is connected
for every ear and padding length. -/
theorem affine_output_connected (F : Incidence occ lit) (hq : 0<q) (h : 0<v+q)
    (ear pad : ℕ) (attachment : C (g := g)) :
    BipartiteReach.Connected (affineOutputAdj F h ear pad attachment) :=
  BipartiteReach.pendant_connected
    (BipartiteReach.ear_connected (boundary_connected F hq h) ear) _ pad

end PmrLogGap.Affine.Core
