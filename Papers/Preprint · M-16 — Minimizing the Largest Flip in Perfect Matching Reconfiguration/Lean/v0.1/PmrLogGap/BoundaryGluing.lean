import PmrLogGap.BoundaryStates

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E]

def Touches (l r : E → V) (x : V) (e : E) := l e = x ∨ r e = x

noncomputable def incident (l r : E → V) (S : Finset E) (x : V) : Finset E := by
  classical
  exact S.filter (Touches l r x)

noncomputable def assemble (crossing : Finset E) (inside : ℕ → Finset E) (m : ℕ) : Finset E :=
  crossing ∪ (Finset.range m).biUnion inside

/-- At either endpoint of a crossing edge, the union of a block's
adjacent states contains the edge. The equality is applied only to
edges touching the block, so long edges are propagated without
being counted at intervening blocks. -/
theorem chosen_at_endpoint (l r : E → V) (block : V → ℕ)
    (P : CrossingTrace (fun e => min (block (l e)) (block (r e)))
      (fun e => max (block (l e)) (block (r e))))
    (x : V) (e : E) (hx : Touches l r x e) :
    e ∈ P.chosen ↔ e ∈ P.atCut (block x) ∪ P.prior (block x) := by
  let a := min (block (l e)) (block (r e))
  let b := max (block (l e)) (block (r e))
  have hx' : block x = a ∨ block x = b := by
    rcases le_total (block (l e)) (block (r e)) with h | h
    · rw [show a = block (l e) from min_eq_left h,show b = block (r e) from max_eq_right h]
      exact hx.elim (fun h => Or.inl (congrArg block h).symm)
        (fun h => Or.inr (congrArg block h).symm)
    · rw [show a = block (r e) from min_eq_right h,show b = block (l e) from max_eq_left h]
      exact hx.elim (fun h => Or.inr (congrArg block h).symm)
        (fun h => Or.inl (congrArg block h).symm)
  constructor
  · intro h
    have hFirst : e ∈ P.atCut a := (Finset.mem_filter.mp h).2
    have hab : a < b := (P.valid a e hFirst).2
    rcases hx' with hk | hk
    · exact Finset.mem_union_left _ (hk.symm ▸ hFirst)
    · have hPos : 0 < block x := by omega
      have hPrev : e ∈ P.atCut (block x-1) :=
        P.crosses_from_chosen.mpr ⟨by omega,by omega,h⟩
      apply Finset.mem_union_right
      generalize he : block x = k at hPos hPrev ⊢
      cases k with
      | zero => omega
      | succ k => simpa [CrossingTrace.prior] using hPrev
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (P.crosses_from_chosen.mp h).2.2
    · generalize hk : block x = k at h
      cases k with
      | zero => simpa [CrossingTrace.prior] using h
      | succ k =>
        exact (P.crosses_from_chosen.mp (show e ∈ P.atCut k from h)).2.2

/-- Backtracking the cut states and their local matchings
reconstructs exactly the boundary and local edges incident to a vertex.
This is the matching invariant for the dynamic program. -/
theorem assembled_incident (l r : E → V) (block : V → ℕ) (m : ℕ)
    (P : CrossingTrace (fun e => min (block (l e)) (block (r e)))
      (fun e => max (block (l e)) (block (r e))))
    (inside : ℕ → Finset E)
    (hInside : ∀ k e, e ∈ inside k → block (l e) = k ∧ block (r e) = k)
    (x : V) (hx : block x < m) :
    incident l r (assemble P.chosen inside m) x =
      incident l r (P.atCut (block x) ∪ P.prior (block x) ∪ inside (block x)) x := by
  classical
  ext e
  simp only [incident,Finset.mem_filter,assemble,Finset.mem_union]
  constructor
  · rintro ⟨h,hx'⟩
    refine ⟨?_,hx'⟩
    rcases h with h | h
    · exact Or.inl (Finset.mem_union.mp ((chosen_at_endpoint l r block P x e hx').mp h))
    · obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨h₁,h₂⟩ := hInside k e he
      have heq : block x = k := hx'.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂)
      exact Or.inr (heq.symm ▸ he)
  · rintro ⟨h,hx'⟩
    refine ⟨?_,hx'⟩
    rcases h with h | h
    · exact Or.inl ((chosen_at_endpoint l r block P x e hx').mpr (Finset.mem_union.mpr h))
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨block x,Finset.mem_range.mpr hx,h⟩)

def CoversExactly (l r : E → V) (deleted : V → Prop) [DecidablePred deleted]
    (S : Finset E) : Prop :=
  ∀ x, (incident l r S x).card = if deleted x then 0 else 1

/-- Every backtracked sequence of feasible local transitions gives
a perfect matching with its prescribed deletions. This is applied
once per coordinate of the sweep state. -/
theorem assembled_matching (l r : E → V) (block : V → ℕ) (m : ℕ)
    (P : CrossingTrace (fun e => min (block (l e)) (block (r e)))
      (fun e => max (block (l e)) (block (r e))))
    (inside : ℕ → Finset E) (deleted : V → Prop) [DecidablePred deleted]
    (hblock : ∀ x, block x < m)
    (hInside : ∀ k e, e ∈ inside k → block (l e) = k ∧ block (r e) = k)
    (hLocal : ∀ x, (incident l r (P.atCut (block x) ∪ P.prior (block x) ∪ inside (block x)) x).card =
      if deleted x then 0 else 1) :
    CoversExactly l r deleted (assemble P.chosen inside m) := by
  intro x
  rw [assembled_incident l r block m P inside hInside x (hblock x)]
  exact hLocal x

/-- Every chosen inter-block edge has distinct endpoint blocks,
and each internal edge can appear in exactly one block. Thus the
difference of two assembled matchings decomposes without overlap. -/
theorem assembled_difference (l r : E → V) (block : V → ℕ) (m : ℕ)
    (P Q : CrossingTrace (fun e => min (block (l e)) (block (r e)))
      (fun e => max (block (l e)) (block (r e))))
    (M N : ℕ → Finset E)
    (hM : ∀ k e, e ∈ M k → block (l e) = k ∧ block (r e) = k)
    (hN : ∀ k e, e ∈ N k → block (l e) = k ∧ block (r e) = k) :
    assemble Q.chosen N m \ assemble P.chosen M m =
      (Q.chosen \ P.chosen) ∪ (Finset.range m).biUnion (fun k => N k \ M k) := by
  classical
  have hCross (T : CrossingTrace (fun e => min (block (l e)) (block (r e)))
      (fun e => max (block (l e)) (block (r e)))) (e : E) (h : e ∈ T.chosen) :
      block (l e) ≠ block (r e) := by
    have hv := (T.valid _ _ (Finset.mem_filter.mp h).2).2
    intro he
    simp [he] at hv
  ext e
  simp only [assemble,Finset.mem_sdiff,Finset.mem_union,Finset.mem_biUnion]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with h | ⟨k,hk,h⟩
    · exact Or.inl ⟨h,fun he => hn (Or.inl he)⟩
    · exact Or.inr ⟨k,hk,h,fun he => hn (Or.inr ⟨k,hk,he⟩)⟩
  · rintro (⟨hQ,hP⟩ | ⟨k,hk,hN',hM'⟩)
    · refine ⟨Or.inl hQ,?_⟩
      rintro (he | ⟨j,_,he⟩)
      · exact hP he
      · exact hCross Q e hQ ((hM j e he).1.trans (hM j e he).2.symm)
    · refine ⟨Or.inr ⟨k,hk,hN'⟩,?_⟩
      have hp := hN k e hN'
      rintro (h | ⟨i,_,h⟩)
      · exact hCross P e h (hp.1.trans hp.2.symm)
      · have hEq := (hM i e h).1.symm.trans hp.1
        exact hM' (hEq ▸ h)

end PmrLogGap.Boundary
