import P1_PrescribedSubsets.Proofs.ChainTransport

/-! A single canonical finite assertion suffices for arbitrary
four-element marked coordinate sets. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule

noncomputable section
open scoped Classical

variable {E E' : Type} [Fintype E] [Fintype E'] {X : Set E}
  (r : E → E') (hr : Function.Injective r)

private def transportEntries :
    (X × X → F) ≃ₗ[F] (↥(r '' X) × ↥(r '' X) → F) := by
  let a := imageSubset r hr X
  let e := a.prodCongr a
  refine
    { toFun := fun w ij => w (e.symm ij)
      invFun := fun w ij => w (e ij)
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro w; funext ij; exact congrArg w (e.symm_apply_apply ij)
  · intro w; funext ij; exact congrArg w (e.apply_symm_apply ij)

theorem candidate_of_image {H : Set (Pair X)}
    (h : candidate (pairTransport r hr '' H)) : candidate H := by
  let e := imageSubset r hr X
  let a := pairTransport (X := X) r hr
  let L := transportEntries (X := X) r hr
  have hdelta : L (delta X) = delta (r '' X) := by
    funext ij
    change (if e.symm ij.1 = e.symm ij.2 then (1 : F) else 0) = _
    simp [delta,e.symm.injective.eq_iff]
  have hOuter : outer '' (a '' H) = L '' (outer '' H) := by
    ext w
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hp' := h.1 (mem_image_of_mem a hp)
    refine ⟨⟨mem_univ _,?_⟩,⟨mem_univ _,?_⟩⟩
    · intro hzero
      apply hp'.1.2
      change p.1 ∘ e.symm = 0
      rw [show p.1 = 0 from hzero]
      rfl
    · intro hzero
      apply hp'.2.2
      change p.2 ∘ e.symm = 0
      rw [show p.2 = 0 from hzero]
      rfl
  · have hs := h.2.1
    rw [hOuter,← Submodule.map_span,← hdelta] at hs
    obtain ⟨z,hz,he⟩ := hs
    exact L.injective he ▸ hz
  · intro D hD hchain
    exact h.2.2 (a '' D) (image_mono hD) (chain_transport r hr hchain)

namespace FiveTrades

/-- All executable classification work can take place over this
fixed marked coordinate set. -/
def canonicalCoordinates : Fin 4 ≃ (↑(univ : Set (Fin 4))) where
  toFun i := ⟨i,mem_univ i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

def canonicalCertificate (k : ℕ) : Bool :=
  canonicalCoverCheck canonicalCoordinates k

private theorem templateSet_transport
    (b : Fin 4 ≃ X) :
    pairTransport r hr '' (↑(templateSet b) : Set (Pair X)) =
      (↑(templateSet (b.trans (imageSubset r hr X))) : Set (Pair (r '' X))) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)
  · intro hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),rfl⟩

/-- The successful assertion on the fixed coordinate universe gives
the template cover for candidates on any four marked coordinates. -/
theorem candidate_template_of_canonical {k : ℕ} (hcert : canonicalCertificate k = true)
    {Y : Set E} (a : Fin 4 ≃ Y) {H : Set (Pair Y)} (hH : candidate H) :
    ∃ b : Fin 4 ≃ Y, H ⊆ (↑(templateSet b) : Set (Pair Y)) := by
  let X₀ : Set (Fin 4) := univ
  let r : Fin 4 → E := fun i => (a i).val
  have hr : Function.Injective r := Subtype.val_injective.comp a.injective
  have hImage : r '' X₀ = Y := by
    ext y
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (a i).property
    · intro hy
      obtain ⟨i,hi⟩ := a.surjective ⟨y,hy⟩
      exact ⟨i,mem_univ i,congrArg Subtype.val hi⟩
  suffices main : ∀ H' : Set (Pair (r '' X₀)), candidate H' →
      ∃ b : Fin 4 ≃ (r '' X₀), H' ⊆ (↑(templateSet b) : Set (Pair (r '' X₀))) by
    rw [hImage] at main
    exact main H hH
  intro H' h'
  let e := pairTransport (X := X₀) r hr
  let C := e ⁻¹' H'
  have he : e '' C = H' := e.surjective.image_preimage H'
  have hc := candidate_of_image r hr (he.symm ▸ h')
  obtain ⟨b,hb⟩ := support_inside_some_template hcert hc
  refine ⟨b.trans (imageSubset r hr X₀),?_⟩
  rw [← templateSet_transport r hr b, ← he]
  exact image_mono hb

end FiveTrades
end
end BasisExchange.P1.BinaryTypes
