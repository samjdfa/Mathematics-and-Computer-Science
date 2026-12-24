import P1_PrescribedSubsets.Proofs.TradeWalk

/-! Coordinate transport and the five-exchange consequence of the
canonical template in Appendix A. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule Matroid Represented Coordinates Serial

noncomputable section
open scoped Classical

variable {E V : Type} [Fintype E] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {v : E → V} {A B X : Set E} {f g : E → V →ₗ[F] F}

def readSupport (v : E → V) (f g : E → V →ₗ[F] F)
    (a : Fin 4 → E) (A B : Set E) : Set Type4 :=
  {p | ∃ b ∈ B \ A, readType v f g a b = p ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

private def reindexEntries (a : Fin 4 ≃ X) : (X × X → F) →ₗ[F] Entries :=
  LinearMap.pi fun ij => LinearMap.proj (a ij.1, a ij.2)

theorem identity_readSupport (hb : (VM F v).IsBase B) (hf : Coord F v A f)
    (hg : Coord F v B g) (hx : X ⊆ A \ B) (a : Fin 4 ≃ X) :
    identity ∈ span F (entry '' readSupport v f g (fun i => (a i).val) A B) := by
  let L := reindexEntries a
  have hI : L (delta X) = identity := by
    funext ij
    change (if a ij.1 = a ij.2 then (1 : F) else 0) = _
    simp [identity, a.injective.eq_iff]
  have hmem : L (delta X) ∈ (span F (outer '' support v f g A B X)).map L :=
    ⟨delta X, support_spans hb hf hg hx, rfl⟩
  rw [Submodule.map_span] at hmem
  rw [← hI]
  apply span_mono ?_ hmem
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨b, hb', rfl⟩ := hp.1
  refine ⟨readType v f g (fun i => (a i).val) b, ⟨b, hb', rfl, ?_, ?_⟩, rfl⟩
  · intro hz
    apply hp.2.1.2
    funext j
    obtain ⟨i,rfl⟩ := a.surjective j
    exact congrFun hz i
  · intro hz
    apply hp.2.2.2
    funext j
    obtain ⟨i,rfl⟩ := a.surjective j
    exact congrFun hz i

private def swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private def swapCoords (u : Coord4) : Coord4 := u ∘ swap01

private def swapType (p : Type4) : Type4 := (swapCoords p.1, swapCoords p.2)

private theorem swap_u34 : swapCoords u34 = u34 := by
  funext i; fin_cases i <;> rfl
private theorem swap_u124 : swapCoords u124 = u124 := by
  funext i; fin_cases i <;> rfl
private theorem swap_u123 : swapCoords u123 = u123 := by
  funext i; fin_cases i <;> rfl
private theorem swap_v12 : swapCoords v12 = v12 := by
  funext i; fin_cases i <;> rfl
private theorem swap_v134 : swapCoords v134 = v234 := by
  funext i; fin_cases i <;> rfl
private theorem swap_v234 : swapCoords v234 = v134 := by
  funext i; fin_cases i <;> rfl
private theorem swap_e0 : swapCoords (e 0) = e 1 := by
  funext i; fin_cases i <;> rfl
private theorem swap_e1 : swapCoords (e 1) = e 0 := by
  funext i; fin_cases i <;> rfl
private theorem swap_e2 : swapCoords (e 2) = e 2 := by
  funext i; fin_cases i <;> rfl
private theorem swap_e3 : swapCoords (e 3) = e 3 := by
  funext i; fin_cases i <;> rfl

private theorem swap_mem_template {p : Type4} (hp : p ∈ template) :
    swapType p ∈ template := by
  simp only [template, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;>
    simp [swapType, template, p₁, p₂, f₁, f₂, g₃, swap_u34, swap_u124, swap_u123,
      swap_v12, swap_v134, swap_v234, swap_e0, swap_e1, swap_e2, swap_e3]

private theorem swapped_readSupport (a : Fin 4 ≃ X)
    (ht : ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template) :
    ∀ p ∈ readSupport v f g (fun i => ((swap01.trans a) i).val) A B, p ∈ template := by
  rintro p ⟨b,hb,rfl,hu,hv⟩
  let q := readType v f g (fun i => (a i).val) b
  change swapType q ∈ template
  apply swap_mem_template
  apply ht
  refine ⟨b,hb,rfl,?_,?_⟩
  · intro h
    apply hu
    funext i
    exact congrFun h (swap01 i)
  · intro h
    apply hv
    funext i
    exact congrFun h (swap01 i)

private theorem walk_with_first_choice
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B) (a : Fin 4 ≃ X)
    (ht : ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template)
    (hchoice : f₁ ∈ readSupport v f g (fun i => (a i).val) A B) :
    ∃ Y ⊆ B \ A, Walk (VM F v) A B 5 ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  obtain ⟨h₁,h₂,_,h₃,d,hd,hu,hv⟩ := forced_types ht (identity_readSupport hb hf hg hx a)
  obtain ⟨b₁,hb₁,ht₁,_,_⟩ := h₁
  obtain ⟨b₂,hb₂,ht₂,_,_⟩ := h₂
  obtain ⟨b₃,hb₃,ht₃,_,_⟩ := h₃
  obtain ⟨c,hc,htc,_,_⟩ := hchoice
  obtain ⟨d',hd',rfl,_,_⟩ := hd
  have hRange : range (fun i => (a i).val) = X := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (a i).property
    · intro h
      obtain ⟨i,hi⟩ := a.surjective ⟨x,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  rw [← hRange]
  exact walk_from_types ha hb hf hg (fun i => (a i).val)
    (Subtype.val_injective.comp a.injective) (hRange.symm ▸ hx)
    hd' hb₁ hb₂ hc hb₃ hu hv ht₁ ht₂ htc ht₃

/-- Once the support is contained in one of the paper's templates,
the five exchanges exist. An enumeration taking that template to P₀
is enough; the first-two-coordinate normalization is internal. -/
theorem five_of_template
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B) (a : Fin 4 ≃ X)
    (ht : ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template) :
    ∃ Y ⊆ B \ A, Walk (VM F v) A B 5 ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  have hchoices := (forced_types ht (identity_readSupport hb hf hg hx a)).2.2.1
  rcases hchoices with h₁ | h₂
  · exact walk_with_first_choice ha hb hf hg hx a ht h₁
  · apply walk_with_first_choice ha hb hf hg hx (swap01.trans a) (swapped_readSupport a ht)
    obtain ⟨c,hc,htc,_,_⟩ := h₂
    have he : readType v f g (fun i => ((swap01.trans a) i).val) c = f₁ := by
      change swapType (readType v f g (fun i => (a i).val) c) = f₁
      rw [htc]
      simp only [swapType, f₁, f₂, swap_u34, swap_e1, Prod.mk.injEq, and_self]
    have hleft : f₁.1 ≠ 0 := by
      intro h
      have he := congrFun h 2
      simp [f₁, u34] at he
    have hright : f₁.2 ≠ 0 := by
      intro h
      have he := congrFun h 0
      simp [f₁, e] at he
    exact ⟨c,hc,he,hleft,hright⟩

end
end BasisExchange.P1.BinaryTypes.FiveTrades
