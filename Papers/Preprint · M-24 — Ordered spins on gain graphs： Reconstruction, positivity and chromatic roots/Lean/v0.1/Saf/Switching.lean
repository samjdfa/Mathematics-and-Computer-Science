import Saf.HomCounts

namespace Saf

variable {V W E F G : Type*} [Group G]

/-- An isomorphism of the labelled orders which respects the free
right action on their group coordinates. -/
structure LiftIso (D : GainDigraph V E G) (D' : GainDigraph W F G) where
  equiv : V × G ≃ W × G
  action : ∀ p g, equiv (p.1,p.2*g) = ((equiv p).1,(equiv p).2*g)
  order : ∀ x y, LiftLess D Set.univ x y ↔ LiftLess D' Set.univ (equiv x) (equiv y)

variable {D : GainDigraph V E G} {D' : GainDigraph W F G}

def LiftIso.symm (f : LiftIso D D') : LiftIso D' D where
  equiv := f.equiv.symm
  action p g := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply, f.action, f.equiv.apply_symm_apply]
  order x y := by
    simpa only [Equiv.apply_symm_apply] using (f.order (f.equiv.symm x) (f.equiv.symm y)).symm

private theorem LiftIso.at_transport (f : LiftIso D D') (v : V) (h : G) :
    f.equiv (v,h) = ((f.equiv (v,1)).1,(f.equiv (v,1)).2*h) := by
  simpa only [Prod.fst, Prod.snd, one_mul] using f.action (v,1) h

private theorem LiftIso.first_indep (f : LiftIso D D') (v : V) (h : G) :
    (f.equiv (v,h)).1 = (f.equiv (v,1)).1 :=
  congrArg Prod.fst (f.at_transport v h)

def LiftIso.vertices (f : LiftIso D D') : V ≃ W where
  toFun v := (f.equiv (v,1)).1
  invFun w := (f.equiv.symm (w,1)).1
  left_inv v := by
    let p := f.equiv (v,1)
    have h := f.symm.first_indep p.1 p.2
    change (f.equiv.symm (p.1,p.2)).1 = (f.equiv.symm (p.1,1)).1 at h
    rw [Prod.eta] at h
    have hv : (f.equiv.symm p).1 = v := by simp [p]
    exact h.symm.trans hv
  right_inv w := by
    let p := f.equiv.symm (w,1)
    have h := f.first_indep p.1 p.2
    rw [Prod.eta] at h
    have hw : (f.equiv p).1 = w := by simp [p]
    exact h.symm.trans hw

def LiftIso.switch (f : LiftIso D D') (v : V) : G := ((f.equiv (v,1)).2)⁻¹

theorem cover_is_arc {D : GainDigraph V E G} {A : Set E} {x y : V × G}
    (h : LiftLess D A x y)
    (hx : ¬ ∃ z, LiftLess D A x z ∧ LiftLess D A z y) :
    LiftArc D A x y := by
  obtain ⟨n,hn,p⟩ := h
  by_cases h1 : n = 1
  · have p1 : WalkLength (LiftArc D A) x y 1 := h1 ▸ p
    cases p1 with
    | cons he htail =>
      cases htail with
      | nil => exact he
  · obtain ⟨z,m,hm,hfirst,hrest⟩ := p.split_positive (by omega)
    exact (hx ⟨z, ⟨1, by decide, hfirst⟩, ⟨m,hm,hrest⟩⟩).elim

theorem LiftIso.image_arc (f : LiftIso D D') (hred : Reduced D Set.univ) (e : E) :
    ∃ e' : F, D'.tail e' = f.vertices (D.tail e) ∧ D'.head e' = f.vertices (D.head e) ∧
      D'.gain e' = (f.switch (D.tail e))⁻¹ * D.gain e * f.switch (D.head e) := by
  let x := (D.tail e,D.gain e)
  let y := (D.head e,(1 : G))
  have hcover := (lift_cover_iff_no_shortcut D Set.univ e trivial 1).mpr (hred e trivial)
  have hc : LiftLess D Set.univ x y ∧ ¬ ∃ z, LiftLess D Set.univ x z ∧
      LiftLess D Set.univ z y := by simpa only [x, y, mul_one] using hcover
  have hc' : ¬ ∃ z, LiftLess D' Set.univ (f.equiv x) z ∧
      LiftLess D' Set.univ z (f.equiv y) := by
    rintro ⟨z,hz,hz'⟩
    apply hc.2
    refine ⟨f.equiv.symm z, (f.order _ _).mpr ?_, (f.order _ _).mpr ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hz
    · simpa only [Equiv.apply_symm_apply] using hz'
  obtain ⟨e',_,ht,hh,hg⟩ := cover_is_arc ((f.order x y).mp hc.1) hc'
  have hx := f.at_transport (D.tail e) (D.gain e)
  change f.equiv x = _ at hx
  rw [hx] at ht hg
  have hg' : (f.equiv (D.tail e,1)).2 * D.gain e =
      D'.gain e' * (f.equiv (D.head e,1)).2 := hg
  refine ⟨e',ht,hh,?_⟩
  simp only [LiftIso.switch, inv_inv]
  rw [hg', mul_assoc, mul_inv_cancel, mul_one]

/-- The labelled free equivariant lift of a reduced simple gain
digraph determines it up to switching and directed isomorphism. -/
theorem switching_recovery (f : LiftIso D D')
    (hred : Reduced D Set.univ) (hred' : Reduced D' Set.univ)
    (hsimple : ∀ e d, D.tail e = D.tail d → D.head e = D.head d → e = d)
    (hsimple' : ∀ e d, D'.tail e = D'.tail d → D'.head e = D'.head d → e = d) :
    ∃ (σ : V ≃ W) (ρ : E ≃ F) (η : V → G),
      ∀ e, D'.tail (ρ e) = σ (D.tail e) ∧ D'.head (ρ e) = σ (D.head e) ∧
        D'.gain (ρ e) = (η (D.tail e))⁻¹ * D.gain e * η (D.head e) := by
  classical
  choose ρ hρ using f.image_arc hred
  choose ψ hψ using f.symm.image_arc hred'
  have hσ : f.symm.vertices = f.vertices.symm := by
    apply Equiv.ext
    intro v
    rfl
  have hleft (e : E) : ψ (ρ e) = e := by
    apply hsimple
    · rw [(hψ (ρ e)).1, (hρ e).1, hσ, Equiv.symm_apply_apply]
    · rw [(hψ (ρ e)).2.1, (hρ e).2.1, hσ, Equiv.symm_apply_apply]
  have hright (e : F) : ρ (ψ e) = e := by
    apply hsimple'
    · rw [(hρ (ψ e)).1, (hψ e).1, hσ, Equiv.apply_symm_apply]
    · rw [(hρ (ψ e)).2.1, (hψ e).2.1, hσ, Equiv.apply_symm_apply]
  exact ⟨f.vertices,⟨ρ,ψ,hleft,hright⟩,f.switch,hρ⟩

end Saf
