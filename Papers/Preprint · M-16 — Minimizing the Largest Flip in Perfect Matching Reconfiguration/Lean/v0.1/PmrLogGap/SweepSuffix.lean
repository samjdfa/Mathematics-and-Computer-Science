import PmrLogGap.SweepCharge

namespace PmrLogGap.Boundary

/-- Selected edges of a marked suffix path. Each internal vertex
is matched by exactly one of its two incident edges. The endpoint
conditions are supplied by the exterior state. -/
def PathCover {n : ℕ} (m : Fin (n+1) → Bool) : Prop :=
  ∀ i : Fin n, m i.succ = !(m i.castSucc)

def pathPhase (a : Bool) (i : ℕ) : Bool := if i%2 = 0 then a else !a

private theorem pathPhase_succ (a : Bool) (i : ℕ) :
    pathPhase a (i+1) = !(pathPhase a i) := by
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases hi with hi | hi
  · have h' : (i+1)%2 ≠ 0 := by omega
    simp [pathPhase,hi,h']
  · have h' : (i+1)%2 = 0 := by omega
    simp [pathPhase,hi,h']

theorem path_cover_unique {n : ℕ} (m : Fin (n+1) → Bool) (h : PathCover m)
    (i : Fin (n+1)) : m i = pathPhase (m 0) i.val := by
  induction i using Fin.induction with
  | zero => simp [pathPhase]
  | succ i ih =>
    rw [h i,ih]
    exact (pathPhase_succ (m 0) i.val).symm

/-- A path with n+1 edges is feasible for exactly the two alternating
patterns. Its two marked endpoints are covered together when the
edge count is odd and on opposite sides when it is even. -/
theorem path_endpoints {n : ℕ} (a b : Bool) :
    (∃ m : Fin (n+1) → Bool, PathCover m ∧ m 0 = a ∧ m (Fin.last n) = b) ↔
      b = pathPhase a n := by
  constructor
  · rintro ⟨m,hm,h₁,h₂⟩
    have h := path_cover_unique m hm (Fin.last n)
    simpa [h₁,h₂] using h
  · intro h
    exact ⟨fun i => pathPhase a i.val,fun i => pathPhase_succ a i.val,by simp [pathPhase],
      h.symm⟩

/-- Replacing an odd marked path by one edge and an even marked path
by two edges preserves exactly the feasible endpoint choices. -/
theorem shortened_path_endpoints (n : ℕ) (a b : Bool) :
    (∃ m : Fin (n+1) → Bool, PathCover m ∧ m 0 = a ∧ m (Fin.last n) = b) ↔
    ∃ m : Fin (n%2+1) → Bool, PathCover m ∧ m 0 = a ∧ m (Fin.last (n%2)) = b := by
  rw [path_endpoints,path_endpoints]
  simp [pathPhase,Nat.mod_mod]

/-- The shortening is exact separately for both matchings, even
when an endpoint is deleted in one of them. -/
theorem lift_shortened_pair (n : ℕ) (m₀ m₁ : Fin (n%2+1) → Bool)
    (h₀ : PathCover m₀) (h₁ : PathCover m₁) :
    ∃ p₀ p₁ : Fin (n+1) → Bool,
      PathCover p₀ ∧ PathCover p₁ ∧
      p₀ 0 = m₀ 0 ∧ p₀ (Fin.last n) = m₀ (Fin.last (n%2)) ∧
      p₁ 0 = m₁ 0 ∧ p₁ (Fin.last n) = m₁ (Fin.last (n%2)) := by
  obtain ⟨p₀,hp₀,hf₀,hl₀⟩ := (shortened_path_endpoints n _ _).mpr ⟨m₀,h₀,rfl,rfl⟩
  obtain ⟨p₁,hp₁,hf₁,hl₁⟩ := (shortened_path_endpoints n _ _).mpr ⟨m₁,h₁,rfl,rfl⟩
  exact ⟨p₀,p₁,hp₀,hp₁,hf₀,hl₀,hf₁,hl₁⟩

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

def disagreement (l : E → V) (W : Finset V) (M N : Finset E) : Finset V :=
  W.filter (fun x => ∃ e ∈ N \ M, l e = x)

/-- Restricting edges at charged vertices to the two original
partners preserves every old agreement, even if the earlier
matching is allowed to change within that union. -/
theorem disagreement_union_restriction (l r : E → V) (W : Finset V) (M N M' N' : Finset E)
    (dL dR : V → Prop) [DecidablePred dL] [DecidablePred dR]
    (hM : CoversExactly l r dL M) (hN : CoversExactly l r dR N)
    (hM' : CoversExactly l r dL M') (hN' : CoversExactly l r dR N')
    (hLeft : ∀ e ∈ M', l e ∈ W → e ∈ M ∪ N)
    (hRight : ∀ e ∈ N', l e ∈ W → e ∈ M ∪ N)
    (hShore : ∀ x ∈ W, ∀ e, r e ≠ x)
    (hCharge : ∀ x ∈ W, ¬ dR x) :
    disagreement l W M' N' ⊆ disagreement l W M N := by
  classical
  intro x hx
  obtain ⟨hW,e,he,hx'⟩ := Finset.mem_filter.mp hx
  have hCommon {S : Finset E} {e : E} (ht : e ∈ S) (hl : l e=x) :
      e ∈ incident l r S x := Finset.mem_filter.mpr ⟨ht,Or.inl hl⟩
  have hIncident {S : Finset E} {e : E} (ht : e ∈ incident l r S x) :
      e ∈ S ∧ l e = x := by
    obtain ⟨hs,hl | hr⟩ := Finset.mem_filter.mp ht
    · exact ⟨hs,hl⟩
    · exact (hShore x hW e hr).elim
  have hNc : (incident l r N x).card = 1 := by rw [hN,if_neg (hCharge x hW)]
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (incident l r N x).card by omega)
  have hf' := hIncident hf
  by_cases hfM : f ∈ M
  · have hMf := hCommon hfM hf'.2
    have hLdel : ¬ dL x := by
      intro h
      have hw := hM x
      rw [if_pos h] at hw
      have hh := Finset.card_pos.mpr ⟨f,hMf⟩
      omega
    have hMc : (incident l r M x).card = 1 := by rw [hM,if_neg hLdel]
    have unique (g : E) (hg : g ∈ M ∪ N) (hl : l g=x) : g = f := by
      rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.card_le_one.mp hMc.le g (hCommon hg hl) f hMf
      · exact Finset.card_le_one.mp hNc.le g (hCommon hg hl) f hf
    have heq : e = f := unique e (hRight e (Finset.mem_sdiff.mp he).1 (hx'.symm ▸ hW)) hx'
    have hM'c : (incident l r M' x).card = 1 := by rw [hM',if_neg hLdel]
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < (incident l r M' x).card by omega)
    have hg' := hIncident hg
    have hgf := unique g (hLeft g hg'.1 (hg'.2.symm ▸ hW)) hg'.2
    exact ((Finset.mem_sdiff.mp he).2 (heq.symm ▸ hgf ▸ hg'.1)).elim
  · exact Finset.mem_filter.mpr ⟨hW,f,Finset.mem_sdiff.mpr ⟨hf'.1,hfM⟩,hf'.2⟩

end PmrLogGap.Boundary
