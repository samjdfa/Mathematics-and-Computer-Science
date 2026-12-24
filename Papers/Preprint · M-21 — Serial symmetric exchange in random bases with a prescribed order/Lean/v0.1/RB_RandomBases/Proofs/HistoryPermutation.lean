import RB_RandomBases.Proofs.RowPairLaw

/-! A simultaneous middle-row basis change preserves the revealed-row history. -/
namespace BasisExchange.RB

section History

variable {K T M B W : Type} [Field K]
  [AddCommGroup T] [Module K T] [AddCommGroup M] [Module K M]
  [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]

abbrev Coeff (T M B : Type) := T × (M × B)

def blockChange (L : M ≃ₗ[K] M) : Coeff T M B ≃ₗ[K] Coeff T M B :=
  (LinearEquiv.refl K T).prodCongr (L.prodCongr (LinearEquiv.refl K B))

variable (pt : T → T → K) (pm : M → M → K) (pb : B → B → K) (pairing : W → W → K)

def blockPair (u v : Coeff T M B) : K :=
  pt u.1 v.1 + pm u.2.1 v.2.1 + pb u.2.2 v.2.2

structure Frames where
  left : Coeff T M B ≃ₗ[K] W
  right : Coeff T M B ≃ₗ[K] W
  dual : ∀ u v, pairing (left u) (right v) = blockPair pt pm pb u v

structure MiddleChange where
  left : M ≃ₗ[K] M
  right : M ≃ₗ[K] M
  dual : ∀ u v, pm (left u) (right v) = pm u v

variable {pt pm pb pairing}

def MiddleChange.inverse (L : MiddleChange pm) : MiddleChange pm where
  left := L.left.symm
  right := L.right.symm
  dual u v := by
    have h := L.dual (L.left.symm u) (L.right.symm v)
    rw [L.left.apply_symm_apply,L.right.apply_symm_apply] at h
    exact h.symm

def Frames.changeMiddle (F : Frames pt pm pb pairing) (L : MiddleChange pm) :
    Frames pt pm pb pairing where
  left := (blockChange (T := T) (B := B) L.left).trans F.left
  right := (blockChange (T := T) (B := B) L.right).trans F.right
  dual u v := by
    change pairing (F.left (blockChange L.left u)) (F.right (blockChange L.right v)) = _
    rw [F.dual]
    change pt u.1 v.1 + pm (L.left u.2.1) (L.right v.2.1) + pb u.2.2 v.2.2 = _
    rw [L.dual]
    rfl

def SameHistory (F₀ F : Frames pt pm pb pairing) : Prop :=
  (∀ t, F.left (t,0,0) = F₀.left (t,0,0)) ∧
  (∀ b, F.left (0,0,b) = F₀.left (0,0,b)) ∧
  (∀ t, F.right (t,0,0) = F₀.right (t,0,0)) ∧
  (∀ b, F.right (0,0,b) = F₀.right (0,0,b))

theorem changeMiddle_history {F₀ F : Frames pt pm pb pairing}
    (L : MiddleChange pm) (h : SameHistory F₀ F) : SameHistory F₀ (F.changeMiddle L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    change F.left (t,L.left 0,0) = _
    rw [map_zero]
    exact h.1 t
  · intro b
    change F.left (0,L.left 0,b) = _
    rw [map_zero]
    exact h.2.1 b
  · intro t
    change F.right (t,L.right 0,0) = _
    rw [map_zero]
    exact h.2.2.1 t
  · intro b
    change F.right (0,L.right 0,b) = _
    rw [map_zero]
    exact h.2.2.2 b

theorem changeMiddle_cancel (F : Frames pt pm pb pairing) (L : MiddleChange pm) :
    (F.changeMiddle L).changeMiddle L.inverse = F := by
  have hl : ((F.changeMiddle L).changeMiddle L.inverse).left = F.left := by
    ext u
    change F.left (u.1,L.left (L.left.symm u.2.1),u.2.2) = F.left u
    rw [L.left.apply_symm_apply]
    rfl
  have hr : ((F.changeMiddle L).changeMiddle L.inverse).right = F.right := by
    ext u
    change F.right (u.1,L.right (L.right.symm u.2.1),u.2.2) = F.right u
    rw [L.right.apply_symm_apply]
    rfl
  generalize (F.changeMiddle L).changeMiddle L.inverse = G at *
  cases F
  cases G
  cases hl
  cases hr
  rfl

private theorem MiddleChange.inverse_inverse (L : MiddleChange pm) :
    L.inverse.inverse = L := by
  cases L
  rfl

/-- The actual revealing constraints are preserved on both bases,
so a middle change permutes the completions of every fixed history. -/
def historyPermutation (F₀ : Frames pt pm pb pairing) (L : MiddleChange pm) :
    Equiv.Perm {F : Frames pt pm pb pairing // SameHistory F₀ F} where
  toFun F := ⟨F.val.changeMiddle L,changeMiddle_history L F.property⟩
  invFun F := ⟨F.val.changeMiddle L.inverse,changeMiddle_history L.inverse F.property⟩
  left_inv F := Subtype.ext (changeMiddle_cancel F.val L)
  right_inv F := Subtype.ext (by
    have h := changeMiddle_cancel F.val L.inverse
    rwa [MiddleChange.inverse_inverse] at h)

end History
end BasisExchange.RB
