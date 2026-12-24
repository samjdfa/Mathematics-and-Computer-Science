import Saf.ScalarPolynomial

open scoped BigOperators

namespace Saf.Scalar

variable {V E V' E' G : Type*} [Group G] [Fintype V] [Fintype E]
  [Fintype V'] [Fintype E'] {L : ℕ}

structure RowEncoding (D : GainDigraph V E G) (L : ℕ) where
  row : V → Fin L
  sheet : V → G
  forward : ∀ e, row (D.tail e) < row (D.head e)

namespace RowEncoding

variable {D : GainDigraph V E G} {D' : GainDigraph V' E' G}

def arcType (f : RowEncoding D L) (e : E) : RowType L G :=
  ⟨(f.row (D.tail e),f.row (D.head e),f.sheet (D.tail e)*D.gain e*(f.sheet (D.head e))⁻¹),
    f.forward e⟩

noncomputable def monomial (f : RowEncoding D L) : RowType L G →₀ ℕ := by
  classical
  exact ∑ e : E, Finsupp.single (f.arcType e) 1

theorem monomial_apply (f : RowEncoding D L) (a : RowType L G) :
    f.monomial a = ((Finset.univ : Finset E).filter (fun e => f.arcType e = a)).card := by
  classical
  unfold monomial
  simp only [Finsupp.finset_sum_apply,Finsupp.single_apply,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun e _ => by simp [eq_comm])

theorem arc_in_support (f : RowEncoding D L) (a : RowType L G) :
    a ∈ f.monomial.support ↔ ∃ e, f.arcType e = a := by
  classical
  rw [Finsupp.mem_support_iff,monomial_apply,← Finset.card_pos]
  simp only [Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def usedRows (m : RowType L G →₀ ℕ) : Finset (Fin L) := by
  classical
  exact m.support.image (fun a => a.val.1) ∪ m.support.image (fun a => a.val.2.1)

def NoIsolates (D : GainDigraph V E G) : Prop :=
  ∀ x, ∃ e, D.tail e = x ∨ D.head e = x

/-- The rows occurring in a monomial are exactly the image of the
vertex rows, for a component with no isolates. -/
theorem usedRows_eq (f : RowEncoding D L) (hD : NoIsolates D) :
    usedRows f.monomial = Finset.univ.image f.row := by
  classical
  ext i
  simp only [usedRows,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
    · obtain ⟨e,rfl⟩ := (f.arc_in_support a).mp ha
      exact ⟨D.tail e,rfl⟩
    · obtain ⟨e,rfl⟩ := (f.arc_in_support a).mp ha
      exact ⟨D.head e,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨e,he | he⟩ := hD x
    · exact Or.inl ⟨f.arcType e,(f.arc_in_support _).mpr ⟨e,rfl⟩,congrArg f.row he⟩
    · exact Or.inr ⟨f.arcType e,(f.arc_in_support _).mpr ⟨e,rfl⟩,congrArg f.row he⟩

theorem maximal_rows_iff (f : RowEncoding D L) (hD : NoIsolates D) :
    (usedRows f.monomial).card = Fintype.card V ↔ Function.Injective f.row := by
  classical
  rw [usedRows_eq f hD]
  constructor
  · intro h
    have hi : Set.InjOn f.row (↑(Finset.univ : Finset V) : Set V) :=
      Finset.card_image_iff.mp (by simpa using h)
    exact fun _ _ he => hi (by simp) (by simp) he
  · intro h
    rw [Finset.card_image_of_injective _ h,Finset.card_univ]

/-- Equality of formal monomials gives an edge bijection by matching
the exact finite fibres of each row-and-gain type. -/
noncomputable def edgesOfMonomial (f : RowEncoding D L) (g : RowEncoding D' L)
    (h : f.monomial = g.monomial) :
    {φ : E ≃ E' // ∀ e, g.arcType (φ e) = f.arcType e} := by
  classical
  let fiber (a : RowType L G) := {e : E // f.arcType e = a}
  let fiber' (a : RowType L G) := {e : E' // g.arcType e = a}
  have hc (a : RowType L G) : Fintype.card (fiber a) = Fintype.card (fiber' a) := by
    have hh := congrArg (fun m : RowType L G →₀ ℕ => m a) h
    rw [f.monomial_apply,g.monomial_apply] at hh
    change Fintype.card {e : E // f.arcType e = a} = Fintype.card {e : E' // g.arcType e = a}
    simpa only [Fintype.card_subtype] using hh
  let ψ (a : RowType L G) : fiber a ≃ fiber' a := Fintype.equivOfCardEq (hc a)
  let fΣ : E ≃ (Σ a, fiber a) :=
    ⟨fun e => ⟨f.arcType e,⟨e,rfl⟩⟩,fun u => u.2.val,fun _ => rfl,by
      rintro ⟨a,⟨e,rfl⟩⟩
      rfl⟩
  let gΣ : E' ≃ (Σ a, fiber' a) :=
    ⟨fun e => ⟨g.arcType e,⟨e,rfl⟩⟩,fun u => u.2.val,fun _ => rfl,by
      rintro ⟨a,⟨e,rfl⟩⟩
      rfl⟩
  let Ψ : (Σ a, fiber a) ≃ (Σ a, fiber' a) :=
    ⟨fun u => ⟨u.1,ψ u.1 u.2⟩,fun u => ⟨u.1,(ψ u.1).symm u.2⟩,
      fun u => by cases u; simp,fun u => by cases u; simp⟩
  exact ⟨(fΣ.trans Ψ).trans gΣ.symm,fun e => (ψ (f.arcType e) ⟨e,rfl⟩).property⟩

/-- A full-row monomial identifies the gain digraph up to a vertex
bijection, edge bijection and vertex switching. -/
theorem maximal_monomial_switching (f : RowEncoding D L) (g : RowEncoding D' L)
    (hD : NoIsolates D) (hD' : NoIsolates D') (hf : Function.Injective f.row)
    (hg : Function.Injective g.row) (h : f.monomial = g.monomial) :
    ∃ (φ : V ≃ V') (ψ : E ≃ E') (η : V → G),
      ∀ e, D'.tail (ψ e) = φ (D.tail e) ∧ D'.head (ψ e) = φ (D.head e) ∧
        D'.gain (ψ e) = (η (D.tail e))⁻¹ * D.gain e * η (D.head e) := by
  classical
  have hr : Set.range f.row = Set.range g.row := by
    have hs : Finset.univ.image f.row = Finset.univ.image g.row := by
      rw [← usedRows_eq f hD,← usedRows_eq g hD',h]
    exact (by simpa using congrArg (fun s : Finset (Fin L) => (↑s : Set (Fin L))) hs)
  let φ : V ≃ V' := (Equiv.ofInjective f.row hf).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective g.row hg).symm)
  have hφ (x : V) : g.row (φ x) = f.row x := by
    have he := (Equiv.ofInjective g.row hg).apply_symm_apply
      (Equiv.setCongr hr (Equiv.ofInjective f.row hf x))
    exact congrArg Subtype.val he
  let ψ := edgesOfMonomial f g h
  let η (x : V) := (f.sheet x)⁻¹ * g.sheet (φ x)
  refine ⟨φ,ψ.val,η,fun e => ?_⟩
  have hArc := congrArg Subtype.val (ψ.property e)
  have hTail : D'.tail (ψ.val e) = φ (D.tail e) :=
    hg ((congrArg Prod.fst hArc).trans (hφ _).symm)
  have hHead : D'.head (ψ.val e) = φ (D.head e) :=
    hg ((congrArg (fun a => a.2.1) hArc).trans (hφ _).symm)
  have hGain := congrArg (fun a => a.2.2) hArc
  change g.sheet (D'.tail (ψ.val e))*D'.gain (ψ.val e)*(g.sheet (D'.head (ψ.val e)))⁻¹ =
    f.sheet (D.tail e)*D.gain e*(f.sheet (D.head e))⁻¹ at hGain
  refine ⟨hTail,hHead,?_⟩
  rw [hTail,hHead] at hGain
  have hh := congrArg (fun a =>
    (g.sheet (φ (D.tail e)))⁻¹*a*g.sheet (φ (D.head e))) hGain
  simpa [η,mul_assoc] using hh

end RowEncoding
end Saf.Scalar
