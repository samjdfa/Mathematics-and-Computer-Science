import Saf.GaugePermutations

open scoped BigOperators

namespace Saf.Scalar

open GaugePermutations

variable {V E G : Type*} [Group G] [Fintype V] [Fintype E] {L : ℕ}
  {D : GainDigraph V E G}

def SimpleArcs (D : GainDigraph V E G) :=
  ∀ e d, D.tail e = D.tail d → D.head e = D.head d → e = d

/-- A sheet symmetry preserves the lifted arc relation precisely
when its vertex permutation and multipliers preserve the switched
arc data via a bijection of the original arcs. -/
theorem gauge_arc_characterization (hSimple : SimpleArcs D) (f : Gauge V G) :
    f ∈ relationStabilizer (LiftArc D Set.univ) ↔
      ∃ ψ : Equiv.Perm E, ∀ e,
        D.tail (ψ e) = vertices f (D.tail e) ∧ D.head (ψ e) = vertices f (D.head e) ∧
        D.gain (ψ e) = multiplier f (D.tail e)*D.gain e*(multiplier f (D.head e))⁻¹ := by
  classical
  constructor
  · intro hf
    have h (e : E) := (hf (D.tail e,D.gain e) (D.head e,1)).mpr
      ⟨e,Set.mem_univ _,rfl,rfl,by simp⟩
    simp only [image,mul_one] at h
    choose ψ hψ using h
    have he (e : E) : D.tail (ψ e) = vertices f (D.tail e) ∧
        D.head (ψ e) = vertices f (D.head e) ∧
        D.gain (ψ e) = multiplier f (D.tail e)*D.gain e*(multiplier f (D.head e))⁻¹ := by
      obtain ⟨_,h₁,h₂,h₃⟩ := hψ e
      exact ⟨h₁,h₂,by rw [h₃,mul_assoc,mul_inv_cancel,mul_one]⟩
    have hψI : Function.Injective ψ := by
      intro e d heq
      apply hSimple e d
      · exact (vertices f).injective ((he e).1.symm.trans (heq ▸ (he d).1))
      · exact (vertices f).injective ((he e).2.1.symm.trans (heq ▸ (he d).2.1))
    exact ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψI),he⟩
  · rintro ⟨ψ,hψ⟩ ⟨x,g⟩ ⟨y,h⟩
    simp only [image]
    constructor
    · rintro ⟨a,ha,ht,hh,hg⟩
      let e := ψ.symm a
      have he : ψ e = a := ψ.apply_symm_apply a
      have ht' := (vertices f).injective ((hψ e).1.symm.trans (congrArg D.tail he |>.trans ht))
      have hh' := (vertices f).injective ((hψ e).2.1.symm.trans (congrArg D.head he |>.trans hh))
      refine ⟨e,Set.mem_univ _,ht',hh',?_⟩
      have hg' : D.gain a = multiplier f x*D.gain e*(multiplier f y)⁻¹ := by
        simpa only [he,ht',hh'] using (hψ e).2.2
      change multiplier f x*g = D.gain a*(multiplier f y*h) at hg
      rw [hg'] at hg
      apply mul_left_cancel (a := multiplier f x)
      simpa [mul_assoc] using hg
    · rintro ⟨e,he,rfl,rfl,rfl⟩
      refine ⟨ψ e,Set.mem_univ _,(hψ e).1,(hψ e).2.1,?_⟩
      simpa [mul_assoc] using congrArg (fun a => a*(multiplier f (D.head e)*h)) ((hψ e).2.2.symm)

namespace RowEncoding

noncomputable instance [Fintype G] : Fintype (RowEncoding D L) := by
  classical
  let f (r : RowEncoding D L) := (r.row,r.sheet)
  have h : Function.Injective f := by
    rintro ⟨r,g,hr⟩ ⟨r',g',hr'⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  letI := Finite.of_injective f h
  exact Fintype.ofFinite _

private def relativeVertices (f g : RowEncoding D L)
    (hf : Function.Injective f.row) (hg : Function.Injective g.row)
    (h : Set.range g.row = Set.range f.row) : Equiv.Perm V :=
  (Equiv.ofInjective g.row hg).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective f.row hf).symm)

private theorem relative_row (f g : RowEncoding D L)
    (hf : Function.Injective f.row) (hg : Function.Injective g.row)
    (h : Set.range g.row = Set.range f.row) (x : V) :
    f.row (relativeVertices f g hf hg h x) = g.row x := by
  exact congrArg Subtype.val ((Equiv.ofInjective f.row hf).apply_symm_apply
    (Equiv.setCongr h (Equiv.ofInjective g.row hg x)))

private theorem set_rows_same (f g : RowEncoding D L) (hD : NoIsolates D)
    (h : g.monomial = f.monomial) : Set.range g.row = Set.range f.row := by
  have hf : (Finset.univ.image g.row) = (Finset.univ.image f.row) := by
    rwa [← usedRows_eq g hD,← usedRows_eq f hD,h]
  simpa using congrArg (fun S : Finset (Fin L) => (↑S : Set (Fin L))) hf

private theorem monomial_congr_arcs (f g : RowEncoding D L) (ψ : Equiv.Perm E)
    (h : ∀ e, g.arcType e = f.arcType (ψ e)) : g.monomial = f.monomial := by
  classical
  unfold monomial
  exact Fintype.sum_equiv ψ _ _ (fun e => by rw [h e])

/-- The entire coefficient fibre of a full-row monomial, including
the strict row condition, is a coset of the gain-relation stabilizer. -/
noncomputable def fullRowFiberEquiv (f : RowEncoding D L) (hf : Function.Injective f.row)
    (hD : NoIsolates D) (hSimple : SimpleArcs D) :
    relationStabilizer (LiftArc D Set.univ) ≃
      {g : RowEncoding D L // g.monomial = f.monomial} := by
  classical
  have encode (u : relationStabilizer (LiftArc D Set.univ)) :
      ∃ g : RowEncoding D L, g.row = f.row ∘ vertices u.val ∧
        g.sheet = (fun x => f.sheet (vertices u.val x)*multiplier u.val x) ∧
        g.monomial = f.monomial := by
    obtain ⟨ψ,hψ⟩ := (gauge_arc_characterization hSimple u.val).mp u.property
    let σ := vertices u.val
    let h := multiplier u.val
    let g : RowEncoding D L :=
      ⟨f.row ∘ σ,fun x => f.sheet (σ x)*h x,fun e => by
        have H := f.forward (ψ e)
        simpa only [(hψ e).1,(hψ e).2.1] using H⟩
    refine ⟨g,rfl,rfl,monomial_congr_arcs f g ψ (fun e => ?_)⟩
    apply Subtype.ext
    simp [arcType,g,σ,h,(hψ e).1,(hψ e).2.1,(hψ e).2.2,mul_assoc]
  let code (u : relationStabilizer (LiftArc D Set.univ)) :
      {g : RowEncoding D L // g.monomial = f.monomial} :=
    ⟨Classical.choose (encode u),(Classical.choose_spec (encode u)).2.2⟩
  have hCode (u : relationStabilizer (LiftArc D Set.univ)) :
      (code u).val.row = f.row ∘ vertices u.val ∧
      (code u).val.sheet = fun x => f.sheet (vertices u.val x)*multiplier u.val x :=
    ⟨(Classical.choose_spec (encode u)).1,(Classical.choose_spec (encode u)).2.1⟩
  apply Equiv.ofBijective code
  constructor
  · intro u w he
    have hr : vertices u.val = vertices w.val := by
      apply Equiv.ext
      intro x
      apply hf
      have h := congrArg (fun g : {g : RowEncoding D L // g.monomial = f.monomial} => g.val.row x) he
      simpa only [(hCode u).1,(hCode w).1,Function.comp_apply] using h
    have hg : multiplier u.val = multiplier w.val := by
      funext x
      have h := congrArg (fun g : {g : RowEncoding D L // g.monomial = f.monomial} => g.val.sheet x) he
      rw [(hCode u).2,(hCode w).2,hr] at h
      exact mul_left_cancel h
    exact Subtype.ext (dataEquiv.injective (Prod.ext hr hg))
  · rintro ⟨g,hg⟩
    have hinj : Function.Injective g.row := (g.maximal_rows_iff hD).mp (by
      rw [hg]
      exact (f.maximal_rows_iff hD).mpr hf)
    let σ := relativeVertices f g hf hinj (set_rows_same f g hD hg)
    let h (x : V) := (f.sheet (σ x))⁻¹*g.sheet x
    have hr (x : V) : f.row (σ x) = g.row x := relative_row f g hf hinj _ x
    let u := fromData σ h
    have hv : vertices u = σ := by apply Equiv.ext; intro x; rfl
    have hh : multiplier u = h := by funext x; simp [u,fromData,multiplier]
    have hu : u ∈ relationStabilizer (LiftArc D Set.univ) := by
      apply (gauge_arc_characterization hSimple u).mpr
      rw [hv,hh]
      let ψ := edgesOfMonomial g f hg
      refine ⟨ψ.val,fun e => ?_⟩
      have hArc := congrArg Subtype.val (ψ.property e)
      have ht : D.tail (ψ.val e) = σ (D.tail e) :=
        hf ((congrArg Prod.fst hArc).trans (hr _).symm)
      have hhead : D.head (ψ.val e) = σ (D.head e) :=
        hf ((congrArg (fun a => a.2.1) hArc).trans (hr _).symm)
      have hGain := congrArg (fun a => a.2.2) hArc
      change f.sheet (D.tail (ψ.val e))*D.gain (ψ.val e)*(f.sheet (D.head (ψ.val e)))⁻¹ =
        g.sheet (D.tail e)*D.gain e*(g.sheet (D.head e))⁻¹ at hGain
      rw [ht,hhead] at hGain
      refine ⟨ht,hhead,?_⟩
      have h' := congrArg (fun a => (f.sheet (σ (D.tail e)))⁻¹*a*f.sheet (σ (D.head e))) hGain
      simpa [h,mul_assoc] using h'
    let u' : relationStabilizer (LiftArc D Set.univ) := ⟨u,hu⟩
    refine ⟨u',Subtype.ext ?_⟩
    have hrow : (code u').val.row = g.row := by
      rw [(hCode u').1,hv]
      exact funext hr
    have hsheet : (code u').val.sheet = g.sheet := by
      rw [(hCode u').2,hv,hh]
      funext x
      simp [h,mul_assoc]
    cases code u' with
    | mk a ha =>
      cases a
      cases g
      cases hrow
      cases hsheet
      rfl

/-- Reduction modulo p leaves a nonzero coefficient for every
monomial coming from an injective topological row assignment. -/
theorem fullRowCoefficient_ne_zero [Fintype G] (f : RowEncoding D L)
    (hf : Function.Injective f.row) (hD : NoIsolates D) (hSimple : SimpleArcs D)
    (p : ℕ) (hp : p.Prime) (hq : Fintype.card G < p) (hv : Fintype.card V < p) :
    (Nat.card {g : RowEncoding D L // g.monomial = f.monomial} : ZMod p) ≠ 0 := by
  rw [← Nat.card_congr (fullRowFiberEquiv f hf hD hSimple)]
  exact stabilizer_cast_ne_zero (LiftArc D Set.univ) p hp hq hv

end RowEncoding
end Saf.Scalar
