import Saf.DualitySharedPaths

open scoped BigOperators

namespace Saf

variable {L R E G : Type*}

abbrev OddInternal (k : E → ℕ) := Σ e : E, Fin (k e)
abbrev OddEdges (k : E → ℕ) := Σ e : E, Fin (k e+1) ⊕ Fin (k e)

def oddLeft (T : BipartiteTest L R E G) (k : E → ℕ) (e : E) (i : Fin (k e+1)) :
    L ⊕ OddInternal k :=
  if hi : i.val=0 then .inl (T.left e) else
    .inr ⟨e,⟨i.val-1,by have := i.isLt; omega⟩⟩

def oddRight (T : BipartiteTest L R E G) (k : E → ℕ) (e : E) (i : Fin (k e+1)) :
    R ⊕ OddInternal k :=
  if hi : i.val<k e then .inr ⟨e,⟨i.val,hi⟩⟩ else .inl (T.right e)

/-- Replace every original arc by a separate odd path with the
same gain. Every constituent arc is directed left to right. -/
def oddSubdivision (T : BipartiteTest L R E G) (k : E → ℕ) :
    BipartiteTest (L ⊕ OddInternal k) (R ⊕ OddInternal k) (OddEdges k) G where
  left e := e.2.elim (oddLeft T k e.1) (fun i => .inr ⟨e.1,i⟩)
  right e := e.2.elim (oddRight T k e.1) (fun i => .inr ⟨e.1,i⟩)
  gain e := T.gain e.1

def SimpleBipartite (T : BipartiteTest L R E G) : Prop :=
  Function.Injective (fun e => (T.left e,T.right e))

private theorem oddLeft_index (T : BipartiteTest L R E G) {k : E → ℕ} {e : E}
    {i j : Fin (k e+1)} (h : oddLeft T k e i=oddLeft T k e j) : i=j := by
  unfold oddLeft at h
  split at h <;> split at h
  · exact Fin.ext (by omega)
  · contradiction
  · contradiction
  · have he := Sum.inr.inj h
    have hv := Sigma.mk.inj_iff.mp he
    have hl := congrArg Fin.val (eq_of_heq hv.2)
    exact Fin.ext (by dsimp at hl; omega)

private theorem oddRight_index (T : BipartiteTest L R E G) {k : E → ℕ} {e : E}
    {i j : Fin (k e+1)} (h : oddRight T k e i=oddRight T k e j) : i=j := by
  unfold oddRight at h
  split at h <;> split at h
  · exact Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))
  · contradiction
  · contradiction
  · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

/-- Every edge of a positive-length replacement has a private
endpoint. Different replacements cannot produce parallel edges. -/
theorem oddSubdivision_simple (T : BipartiteTest L R E G) (k : E → ℕ) (hk : ∀ e, 0<k e) :
    SimpleBipartite (oddSubdivision T k) := by
  rintro ⟨e,i|i⟩ ⟨f,j|j⟩ he
  · have hL : oddLeft T k e i=oddLeft T k f j := congrArg Prod.fst he
    have hR : oddRight T k e i=oddRight T k f j := congrArg Prod.snd he
    have hef : e=f := by
      by_cases h : i.val=0
      · have hI : i.val<k e := h ▸ hk e
        rw [oddRight,dif_pos hI] at hR
        unfold oddRight at hR
        split at hR
        · exact congrArg Sigma.fst (Sum.inr.inj hR)
        · contradiction
      · rw [oddLeft,dif_neg h] at hL
        unfold oddLeft at hL
        split at hL
        · contradiction
        · exact congrArg Sigma.fst (Sum.inr.inj hL)
    subst f
    have hij := oddLeft_index T hL
    subst j
    rfl
  · have hL : oddLeft T k e i=Sum.inr ⟨f,j⟩ := congrArg Prod.fst he
    have hR : oddRight T k e i=Sum.inr ⟨f,j⟩ := congrArg Prod.snd he
    unfold oddLeft at hL
    unfold oddRight at hR
    split at hL
    · contradiction
    · split at hR
      · have h := (Sum.inr.inj hL).trans (Sum.inr.inj hR).symm
        have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        change i.val-1=i.val at hv
        omega
      · contradiction
  · have hL : oddLeft T k f j=Sum.inr ⟨e,i⟩ := (congrArg Prod.fst he).symm
    have hR : oddRight T k f j=Sum.inr ⟨e,i⟩ := (congrArg Prod.snd he).symm
    unfold oddLeft at hL
    unfold oddRight at hR
    split at hL
    · contradiction
    · split at hR
      · have h := (Sum.inr.inj hL).trans (Sum.inr.inj hR).symm
        have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        change j.val-1=j.val at hv
        omega
      · contradiction
  · have h : (⟨e,i⟩ : OddInternal k)=⟨f,j⟩ := Sum.inr.inj (congrArg Prod.fst he)
    cases h
    rfl

theorem oddSubdivision_order [Fintype L] [Fintype R] [Fintype E] (T : BipartiteTest L R E G)
    (k : E → ℕ) (s m : ℕ) (hL : Fintype.card L≤s) (hR : Fintype.card R≤s)
    (hE : Fintype.card E≤m) (hk : ∀ e, k e≤s) :
    Fintype.card ((L ⊕ OddInternal k) ⊕ (R ⊕ OddInternal k))≤2*s*(1+m) := by
  have hK : (∑ e, k e)≤s*m := calc
    _ ≤ ∑ _e : E, s := Finset.sum_le_sum (fun e _ => hk e)
    _ = _ := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left s hE
  simp only [OddInternal,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  nlinarith

/-- Each replacement uses exactly the original gain of its path,
including every edge traversed opposite its bipartite direction. -/
theorem oddSubdivision_gains (T : BipartiteTest L R E G) (k : E → ℕ)
    (allowed : Set G) (h : ∀ e, T.gain e∈allowed) :
    ∀ e, (oddSubdivision T k).gain e∈allowed := fun e => h e.1

end Saf
