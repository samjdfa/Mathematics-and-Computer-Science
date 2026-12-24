import PmrLogGap.FiniteRoutes

namespace PmrLogGap.Signatures

variable {X S : Type*}

def Cap {X : Type*} (flip : X → X → ℕ → Prop) (t : ℕ) :=
  Relation.ReflTransGen (fun x y => ∃ h ≤ t, flip x y h)

def SigEdge (sig : X → S) (distance : X → X → ℕ) (t : ℕ) (p q : S) : Prop :=
  ∃ x y, sig x = p ∧ sig y = q ∧ distance x y ≤ t

private theorem cap_mono {f : X → X → ℕ → Prop} {c t : ℕ} {x y : X}
    (h : c ≤ t) (p : Cap f c x y) : Cap f t x y := by
  induction p with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨k,hk,hf⟩ := he
    exact ih.tail ⟨k,hk.trans h,hf⟩

/-- The signature graph is an exact quotient for caps above the
within-signature connectivity bound. Projection also holds below
that bound. -/
theorem signature_quotient (dist : X → X → ℕ) (flip : X → X → ℕ → Prop)
    (sig : X → S) (h t : ℕ)
    (eachFlip : ∀ x y k, flip x y k → dist x y ≤ k)
    (direct : ∀ x y, Cap flip (dist x y) x y)
    (within : ∀ x y, sig x = sig y → Cap flip h x y) :
    (∀ x y, Cap flip t x y → Relation.ReflTransGen (SigEdge sig dist t) (sig x) (sig y)) ∧
    (h ≤ t → ∀ x y, Relation.ReflTransGen (SigEdge sig dist t) (sig x) (sig y) → Cap flip t x y) := by
  constructor
  · intro x y route
    induction route with
    | refl => exact .refl
    | @tail a b _ he ih =>
      obtain ⟨k,hk,hf⟩ := he
      exact ih.tail ⟨a,b,rfl,rfl,(eachFlip a b k hf).trans hk⟩
  · intro ht x y path
    have aux (q : S) (path : Relation.ReflTransGen (SigEdge sig dist t) (sig x) q) :
        ∀ y, sig y = q → Cap flip t x y := by
      induction path with
      | refl => exact fun y hy => cap_mono ht (within x y hy.symm)
      | @tail p q _ he ih =>
        intro y hy
        obtain ⟨a,b,ha,hb,hd⟩ := he
        exact (ih a ha).trans ((cap_mono hd (direct a b)).trans (cap_mono ht (within b y (hb.trans hy.symm))))
    exact aux (sig y) path y rfl

section Approximation

variable (sig : X → S) (dist : X → X → ℕ) (flip : X → X → ℕ → Prop)

def EstimatedRoute (weight : S → S → ℕ) (t : ℕ) (p q : S) : Prop :=
  Relation.ReflTransGen (fun p q => weight p q ≤ t) p q

/-- Edgewise upper estimates give an additive error in the bottleneck,
independent of the number of signature transitions on the route. -/
theorem estimated_route_bounds (h error t : ℕ) (w : S → S → ℕ)
    (eachFlip : ∀ x y k, flip x y k → dist x y ≤ k)
    (direct : ∀ x y, Cap flip (dist x y) x y)
    (within : ∀ x y, sig x = sig y → Cap flip h x y)
    (witness : ∀ p q, ∃ x y, sig x = p ∧ sig y = q ∧ dist x y ≤ w p q)
    (estimate : ∀ x y, w (sig x) (sig y) ≤ dist x y+error) :
    (∀ x y, EstimatedRoute w t (sig x) (sig y) → Cap flip (max t h) x y) ∧
      (∀ x y, Cap flip t x y → EstimatedRoute w (t+error) (sig x) (sig y)) := by
  constructor
  · intro x y hxy
    have hh : Relation.ReflTransGen (SigEdge sig dist (max t h)) (sig x) (sig y) := by
      induction hxy with
      | refl => exact .refl
      | @tail a b _ he ih =>
        obtain ⟨u,v,hu,hv,hw⟩ := witness a b
        exact ih.tail ⟨u,v,hu,hv,hw.trans (he.trans (le_max_left _ _))⟩
    exact (signature_quotient dist flip sig h (max t h) eachFlip direct within).2 (le_max_right _ _) x y hh
  · intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail a b _ he ih =>
      obtain ⟨k,hk,hf⟩ := he
      exact ih.tail ((estimate a b).trans (Nat.add_le_add_right ((eachFlip a b k hf).trans hk) _))

end Approximation

end PmrLogGap.Signatures
