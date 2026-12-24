import Saf.MarkerPoset

open scoped BigOperators

namespace Saf.Scalar

variable {I : Type*} [Fintype I]

private noncomputable def triangleStep {R : Type*} [Ring R]
    (span : I → ℕ) (base code : I → R) (multiplicity : I → I → R) (i : I)
    (previous : ∀ j, span j < span i → R) : R :=
  code i-base i-∑ j : {j // span j < span i}, multiplicity i j.val * previous j.val j.property

noncomputable def triangleSolve {R : Type*} [Ring R]
    (span : I → ℕ) (base code : I → R) (multiplicity : I → I → R) : I → R :=
  (measure span).wf.fix (triangleStep span base code multiplicity)

/-- The coefficients of the current marker type occur with
coefficient one. All other terms are of smaller row span. -/
theorem triangleSolve_equation {R : Type*} [Ring R]
    (span : I → ℕ) (base code : I → R) (multiplicity : I → I → R) (i : I) :
    base i + (∑ j : {j // span j < span i},
      multiplicity i j.val * triangleSolve span base code multiplicity j.val) +
        triangleSolve span base code multiplicity i = code i := by
  have h := WellFounded.fix_eq (measure span).wf (triangleStep span base code multiplicity) i
  change triangleSolve span base code multiplicity i = _ at h
  rw [h]
  unfold triangleStep
  abel

/-- Solve the prescribed interval congruences simultaneously with
the requirement that every marker count be a multiple of p. -/
theorem marker_multiplicities (M p : ℕ) [NeZero M] (hp : 0 < p) (hcop : p.Coprime M)
    (span base : I → ℕ) (multiplicity : I → I → ℕ) (target : I → ℕ) :
    ∃ v : I → ℕ, (∀ i, p ∣ v i) ∧ (∀ i, v i < p*M) ∧
      ∀ i, ((base i + (∑ j : {j // span j < span i}, multiplicity i j.val * v j.val) + v i : ℕ) :
        ZMod M) = (target i : ZMod M) := by
  classical
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime p hcop
  let z : I → ZMod M := triangleSolve span (fun i => base i) (fun i => target i)
    (fun i j => multiplicity i j)
  let v (i : I) := p*(↑(u⁻¹) * z i : ZMod M).val
  have hV (i : I) : (v i : ZMod M) = z i := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← show (↑u : ZMod M) = p from rfl]
    rw [← mul_assoc,Units.mul_inv,one_mul]
  refine ⟨v,fun i => ⟨_,rfl⟩,fun i => Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp,?_⟩
  intro i
  push_cast
  simp_rw [hV]
  exact triangleSolve_equation span (fun i => (base i : ZMod M)) (fun i => (target i : ZMod M))
    (fun i j => (multiplicity i j : ZMod M)) i

section Rows

variable {G : Type*} [Group G]

structure RowPoint (L : ℕ) (G : Type*) where
  row : Fin L
  sheet : G

instance [Fintype G] (L : ℕ) : Fintype (RowPoint L G) :=
  Fintype.ofEquiv (Fin L × G) ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.row,x.sheet),fun _ => rfl,fun _ => rfl⟩

instance (L : ℕ) : PartialOrder (RowPoint L G) where
  le x y := x=y ∨ x.row<y.row
  le_refl x := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (h₁.trans h₂)
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    · rcases h₂ with rfl | h₂
      · rfl
      · exact (h₁.not_ge h₂.le).elim

theorem rowPoint_lt {L : ℕ} (x y : RowPoint L G) :
    x < y ↔ x.row < y.row := by
  constructor
  · intro h
    rcases h.le with he | hl
    · exact (h.ne he).elim
    · exact hl
  · intro h
    exact lt_of_le_of_ne (Or.inr h) (fun he => h.ne (congrArg RowPoint.row he))

def rowAction (L : ℕ) : RightAction G (RowPoint L G) where
  act x h := ⟨x.row,x.sheet*h⟩
  act_one x := by cases x; simp
  act_mul x g h := by cases x; simp [mul_assoc]
  act_le_iff x y h := by
    change (⟨x.row,x.sheet*h⟩ : RowPoint L G) = ⟨y.row,y.sheet*h⟩ ∨ x.row<y.row ↔
      x=y ∨ x.row<y.row
    cases x
    cases y
    simp

theorem row_action_free (L : ℕ) : Free (rowAction L : RightAction G (RowPoint L G)) := by
  intro x g h
  have hx := congrArg RowPoint.sheet h
  change x.sheet*g = x.sheet at hx
  exact mul_left_cancel (hx.trans (mul_one _).symm)

abbrev RowType (L : ℕ) (G : Type*) := {p : Fin L × Fin L × G // p.1 < p.2.1}

def pairType {L : ℕ} (p : Anchors (RowPoint L G)) : RowType L G :=
  ⟨(p.val.1.row,p.val.2.row,p.val.1.sheet*p.val.2.sheet⁻¹),(rowPoint_lt _ _).mp p.property⟩

def pairFromType {L : ℕ} (t : RowType L G) (g : G) : Anchors (RowPoint L G) :=
  ⟨(⟨t.val.1,t.val.2.2*g⟩,⟨t.val.2.1,g⟩),(rowPoint_lt _ _).mpr t.property⟩

def pairTypeEquiv (L : ℕ) : Anchors (RowPoint L G) ≃ RowType L G × G where
  toFun p := (pairType p,p.val.2.sheet)
  invFun t := pairFromType t.1 t.2
  left_inv p := by
    obtain ⟨⟨⟨i,g⟩,⟨k,h⟩⟩,hp⟩ := p
    apply Subtype.ext
    simp [pairFromType,pairType,mul_assoc]
  right_inv p := by
    obtain ⟨⟨⟨i,k,g⟩,hp⟩,h⟩ := p
    simp [pairFromType,pairType,mul_assoc]

theorem pairType_invariant {L : ℕ} (p : Anchors (RowPoint L G)) (g : G) :
    pairType (actedAnchors (rowAction L) p g) = pairType p := by
  apply Subtype.ext
  simp [pairType,actedAnchors,rowAction,mul_assoc]

def rowSpan {L : ℕ} (p : Anchors (RowPoint L G)) : ℕ :=
  p.val.2.row.val-p.val.1.row.val

/-- In a base interval, any contained anchor pair other than the
distinguished endpoints has strictly smaller row span. -/
theorem smaller_contained_anchors {L : ℕ} (p q : Anchors (RowPoint L G))
    (h₁ : p.val.1 ≤ q.val.1) (h₂ : q.val.2 ≤ p.val.2) (hne : p ≠ q) :
    rowSpan q < rowSpan p := by
  have hp : p.val.1.row.val < p.val.2.row.val := (rowPoint_lt _ _).mp p.property
  have hq : q.val.1.row.val < q.val.2.row.val := (rowPoint_lt _ _).mp q.property
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hne (Subtype.ext (Prod.ext h₁ h₂.symm))).elim
  · have h := congrArg RowPoint.row h₁
    have h' := congrArg Fin.val h
    change q.val.2.row.val < p.val.2.row.val at h₂
    unfold rowSpan
    omega
  · have h := congrArg RowPoint.row h₂
    have h' := congrArg Fin.val h
    change p.val.1.row.val < q.val.1.row.val at h₁
    unfold rowSpan
    omega
  · change p.val.1.row.val < q.val.1.row.val at h₁
    change q.val.2.row.val < p.val.2.row.val at h₂
    unfold rowSpan
    omega

end Rows
end Saf.Scalar
