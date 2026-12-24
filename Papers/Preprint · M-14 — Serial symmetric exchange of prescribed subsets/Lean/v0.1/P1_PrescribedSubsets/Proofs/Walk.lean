import P1_PrescribedSubsets.Proofs.Separation
/-! Unrestricted symmetric exchanges. Every step trades current labels,
and may undo or replace a partner from an earlier step. -/
namespace BasisExchange.P1.Serial
open Set Matroid
variable {E : Type} {M : Matroid E} {A B U V X Y P Q : Set E} {a b : E} {n : ℕ}
set_option maxHeartbeats 1500000

inductive Walk (M : Matroid E) (A B : Set E) : ℕ → Set E → Set E → Prop
  | start : M.IsBase A → M.IsBase B → Walk M A B 0 A B
  | step {n U V a b U' V'} : Walk M A B n U V →
      a ∈ U \ V → b ∈ V \ U → U' = insert b (U \ {a}) → V' = insert a (V \ {b}) →
      M.IsBase U' → M.IsBase V' → Walk M A B (n+1) U' V'

theorem fresh_left (_hp : a ∉ P) (hq : a ∉ Q) :
    insert b (((A \ P) ∪ Q) \ {a}) = (A \ insert a P) ∪ insert b Q := by
  ext i; simp only [mem_insert_iff,mem_diff,mem_union,mem_singleton_iff]
  by_cases e : i = a
  · subst i; simp [hq]
  · simp [e,or_left_comm]

theorem fresh_walk (ha : M.IsBase A) (hb : M.IsBase B)
    (h : Path M A B n P Q) : Walk M A B n ((A \ P) ∪ Q) ((B \ Q) ∪ P) := by
  induction h with
  | start => simpa using Walk.start ha hb
  | @step n P Q a b h ha' hfa hb' hfb hg ih =>
    have hh := path_subsets h
    have han : a ∉ Q := fun he => ha'.2 (hh.2 he).1
    have hbn : b ∉ P := fun he => hb'.2 (hh.1 he).1
    exact Walk.step (a := a) (b := b) ih
      ⟨Or.inl ⟨ha'.1,hfa⟩,fun h => h.elim (fun h => ha'.2 h.1) hfa⟩
      ⟨Or.inl ⟨hb'.1,hfb⟩,fun h => h.elim (fun h => hb'.2 h.1) hfb⟩
      (fresh_left hfa han).symm (fresh_left hfb hbn).symm hg.1 hg.2

/-- Each step removes at most one more original A-label. If equality holds,
the *actual terminal pair* is the endpoint of a fresh path. -/
theorem walk_bound (hf : A.Finite) (w : Walk M A B n U V) :
    (A \ U).ncard ≤ n ∧ ((A \ U).ncard = n →
      ∃ Q, Path M A B n (A \ U) Q ∧ U = (A \ (A \ U)) ∪ Q ∧ V = (B \ Q) ∪ (A \ U)) := by
  induction w with
  | start => simp; exact ⟨∅,Path.start,by simp⟩
  | @step n U V a b U' V' w ha hb he hf' hu hv ih =>
    have hsub : A \ U' ⊆ insert a (A \ U) := by
      intro i hi
      by_cases e : i = a
      · exact Or.inl e
      · exact Or.inr ⟨hi.1,fun h => hi.2 (by rw [he]; exact Or.inr ⟨h,e⟩)⟩
    have hna : a ∉ A \ U := fun h => h.2 ha.1
    have hfi : (A \ U).Finite := hf.diff
    have hh := ncard_le_ncard hsub (hfi.insert _)
    have hc := ncard_insert_of_not_mem hna hfi
    refine ⟨by omega,?_⟩
    intro ht
    have eq := eq_of_subset_of_ncard_le hsub (by omega) (hfi.insert _)
    have hmem : a ∈ A \ U' := eq.symm ▸ mem_insert _ _
    have hnb : b ∉ A := by
      intro h
      have hh : b ∈ A \ U' := eq.symm ▸ (mem_insert_of_mem _ (show b ∈ A \ U from ⟨h,hb.2⟩))
      exact hh.2 (by rw [he]; simp)
    obtain ⟨Q,hpath,hU,hV⟩ := ih.2 (by omega)
    have hsb := path_subsets hpath
    have hqa : a ∉ Q := fun h => (hsb.2 h).2 hmem.1
    have hqb : b ∉ Q := fun h => hb.2 (by rw [hU]; exact Or.inr h)
    have hpa : a ∉ B := fun h => ha.2 (by rw [hV]; exact Or.inl ⟨h,hqa⟩)
    have hpb : b ∉ A \ U := fun h => hnb h.1
    have hbm : b ∈ B := ((show b ∈ (B \ Q) ∪ (A \ U) from hV ▸ hb.1).resolve_right hpb).1
    have e1 : U' = (A \ insert a (A \ U)) ∪ insert b Q := by
      exact he.trans ((congrArg (fun S => insert b (S \ {a})) hU).trans (fresh_left hna hqa))
    have e2 : V' = (B \ insert b Q) ∪ insert a (A \ U) := by
      exact hf'.trans ((congrArg (fun S => insert a (S \ {b})) hV).trans (fresh_left hqb hpb))
    rw [eq]
    exact ⟨insert b Q,Path.step hpath ⟨hmem.1,hpa⟩ hna ⟨hbm,hnb⟩ hqb
      ⟨e1 ▸ hu,e2 ▸ hv⟩,e1,e2⟩

theorem short_walk (hf : A.Finite) (hx : X ⊆ A \ B) (hy : Y ⊆ B \ A)
    (h : Walk M A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X)) (hle : n ≤ X.ncard) :
    SerialExchange M A B X := by
  have he : A \ ((A \ X) ∪ Y) = X := by clear * - hx hy; tauto_set
  have hh := walk_bound hf h
  rw [he] at hh
  have en := le_antisymm hle hh.1
  obtain ⟨Q,hp,_⟩ := hh.2 en.symm
  exact ⟨Q,en ▸ hp⟩
end BasisExchange.P1.Serial
