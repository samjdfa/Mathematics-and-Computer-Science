import P1_PrescribedSubsets.Proofs.ClassificationReduction

/-! Relabel a coefficient chain along an injection of the marked coordinates. -/
namespace BasisExchange.P1.BinaryTypes

open Set
open scoped Classical

noncomputable section

variable {E E' : Type} [Fintype E] [Fintype E']
  {X : Set E} (r : E → E') (hr : Function.Injective r)

def imageSubset (S : Set E) : S ≃ ↥(r '' S) :=
  Equiv.ofBijective (fun x => ⟨r x.val,⟨x.val,x.property,rfl⟩⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (hr (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩)

def pairTransport : Pair X ≃ Pair (r '' X) := by
  let e := imageSubset r hr X
  refine {
    toFun := fun p => (p.1 ∘ e.symm,p.2 ∘ e.symm)
    invFun := fun p => (p.1 ∘ e,p.2 ∘ e)
    left_inv := ?_
    right_inv := ?_ }
  · intro p
    exact Prod.ext (funext fun j => congrArg p.1 (e.symm_apply_apply j))
      (funext fun j => congrArg p.2 (e.symm_apply_apply j))
  · intro p
    exact Prod.ext (funext fun j => congrArg p.1 (e.apply_symm_apply j))
      (funext fun j => congrArg p.2 (e.apply_symm_apply j))

theorem legal_transport {P : Set E} {D : Set (Pair X)} (h : Legal P D) :
    Legal (r '' P) (pairTransport r hr '' D) := by
  obtain ⟨hP,hcard,hu,hv⟩ := h
  let a := pairTransport (X := X) r hr
  let e := imageSubset r hr P
  let b := imageSubset r hr X
  let imP : r '' P ⊆ r '' X := image_mono hP
  let L : (P → F) →ₗ[F] (↥(r '' P) → F) := LinearMap.pi fun j => LinearMap.proj (e.symm j)
  have hi : Function.Injective L := by
    intro u v hh
    funext j
    have he := congrFun hh (e j)
    change u (e.symm (e j)) = v (e.symm (e j)) at he
    rwa [e.symm_apply_apply] at he
  have hcomp (j : ↥(r '' P)) :
      b.symm ⟨j.val, imP j.property⟩ = ⟨(e.symm j).val,hP (e.symm j).property⟩ := by
    apply b.injective
    rw [b.apply_symm_apply]
    exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply j)).symm
  refine ⟨imP, by rw [ncard_image_of_injective _ hr,ncard_image_of_injective _ a.injective,hcard],
    ?_,?_⟩
  · have ht : LinearIndepOn F (fun p : Pair X =>
        L (fun j : P => p.1 ⟨j.val,hP j.property⟩)) D :=
      (show LinearIndependent F _ from hu).map' L (LinearMap.ker_eq_bot.mpr hi)
    apply pull ht
    intro p _
    funext j
    change p.1 (b.symm ⟨j.val,imP j.property⟩) =
      p.1 ⟨(e.symm j).val,hP (e.symm j).property⟩
    rw [hcomp]
  · have ht : LinearIndepOn F (fun p : Pair X =>
        L (fun j : P => p.2 ⟨j.val,hP j.property⟩)) D :=
      (show LinearIndependent F _ from hv).map' L (LinearMap.ker_eq_bot.mpr hi)
    apply pull ht
    intro p _
    funext j
    change p.2 (b.symm ⟨j.val,imP j.property⟩) =
      p.2 ⟨(e.symm j).val,hP (e.symm j).property⟩
    rw [hcomp]

theorem chain_transport {n : ℕ} {P : Set E} {D : Set (Pair X)}
    (h : Chain X n P D) :
    Chain (r '' X) n (r '' P) (pairTransport r hr '' D) := by
  induction h with
  | start => simpa only [image_empty] using Chain.start (X := r '' X)
  | @step n P D x t h hx hp ht hl ih =>
    have hh := legal_transport r hr hl
    rw [image_insert_eq,image_insert_eq] at hh ⊢
    refine Chain.step ih ⟨x,hx,rfl⟩ ?_ ?_ hh
    · rintro ⟨y,hy,he⟩
      exact hp (hr he ▸ hy)
    · rintro ⟨q,hq,he⟩
      exact ht ((pairTransport r hr).injective he ▸ hq)

end
end BasisExchange.P1.BinaryTypes
