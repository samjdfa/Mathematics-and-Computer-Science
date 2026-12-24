import OrientationPapers.SymmetricMonomialLinks

namespace Papers.ShellingCohomology

open scoped BigOperators

variable {n : ℕ} {K : Type} [Field K] [CharZero K]
variable (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n))

local notation "Supported" => supportedFaces X Y A
local notation "Link" => relativeFaces (linkOf X A) (linkOf Y A)

theorem supported_coface_transport (i : ℕ) (v : exteriorWordSpace (K := K) Supported (A.card+i)) :
    supported_exterior_equiv X Y A (i+1) (cofaceMap Supported (A.card+i) v)=
      ((-1 : K)^A.card) • cofaceMap Link i (supported_exterior_equiv X Y A i v) := by
  classical
  apply Subtype.ext
  apply exterior_coordinates_injective
    (supported_exterior_equiv X Y A (i+1) (cofaceMap Supported (A.card+i) v)).property
    (((-1 : K)^A.card) • cofaceMap Link i (supported_exterior_equiv X Y A i v)).property
  intro F
  have inside : Link (faceWord F.val).toFinset := by rwa [faceWord_set]
  have dis : Disjoint (faceWord F.val).toFinset A := inside.1.1
  have combined : Supported (faceWord A++faceWord F.val).toFinset := by
    rw [List.toFinset_append,faceWord_set,supportedFaces_link X Y A _ dis]
    exact inside
  change restrictTo Supported (fun w => coboundary w v.val) (faceWord A++faceWord F.val)=
    (-1 : K)^A.card * restrictTo Link (fun w => coboundary w ((supported_extract X Y A i) v).val)
      (faceWord F.val)
  rw [restrictTo,if_pos combined,restrictTo,if_pos inside,supported_coboundary X Y A i v _ dis]

noncomputable def chainToLink (i : ℕ) :
    FaceChains (K := K) Supported (A.card+i) ≃ₗ[K] FaceChains (K := K) Link i where
  toFun := fun v => v.comp (supported_exterior_equiv X Y A i).symm.toLinearMap
  invFun := fun v => v.comp (supported_exterior_equiv X Y A i).toLinearMap
  left_inv := by intro v; ext f; simp
  right_inv := by intro v; ext f; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem chainFromLink_boundary (i : ℕ) (v : FaceChains (K := K) Link (i+1)) :
    faceBoundary Supported (A.card+i) ((chainToLink X Y A (i+1)).symm v)=
      ((-1 : K)^A.card) • (chainToLink X Y A i).symm (faceBoundary Link i v) := by
  ext f
  change v (supported_exterior_equiv X Y A (i+1) (cofaceMap Supported (A.card+i) f))=
    ((-1 : K)^A.card)* v (cofaceMap Link i (supported_exterior_equiv X Y A i f))
  rw [supported_coface_transport,map_smul,smul_eq_mul]

private theorem faceChain_eq_zero_of_empty_rank {Z : Finset (Fin n) → Prop} (j : ℕ)
    (empty : ∀ F, F.card=j → ¬Z F) (v : FaceChains (K := K) Z j) : v=0 := by
  ext f
  have z : f=0 := by
    apply Subtype.ext
    funext w
    by_cases nd : w.Nodup
    · by_cases len : w.length=j
      · exact f.property.2 w (.inr (empty _ ((List.toFinset_card_of_nodup nd).trans len)))
      · exact f.property.2 w (.inl len)
    · exact f.property.1.repetition nd
  rw [z,map_zero]
  rfl

theorem supported_faceBoundary_squared (xDown : DownClosed X) (yDown : DownClosed Y)
    (i : ℕ) (v : FaceChains (K := K) Supported (i+2)) :
    faceBoundary Supported i (faceBoundary Supported (i+1) v)=0 := by
  classical
  ext f
  suffices z : cofaceMap Supported (i+1) (cofaceMap Supported i f)=0 by
    change v (cofaceMap Supported (i+1) (cofaceMap Supported i f))=0
    rw [z,map_zero]
  apply Subtype.ext
  funext w
  by_cases valid : Supported w.toFinset
  · change restrictTo Supported (fun z => coboundary z (restrictTo Supported fun t => coboundary t f.val)) w=0
    rw [restrictTo,if_pos valid]
    have inside (u : List (Fin n)) (sub : u.Sublist w) (_ : u.length+1=w.length) :
        restrictTo Supported (fun t => coboundary t f.val) u=coboundary u f.val := by
      by_cases good : Supported u.toFinset
      · simp [restrictTo,good]
      · have allowedX : X u.toFinset := xDown (fun e he => List.mem_toFinset.mpr
          (sub.subset (List.mem_toFinset.mp he))) valid.1.1
        have vanished (z : List (Fin n)) (zSub : z.Sublist u) (_ : z.length+1=u.length) : f.val z=0 := by
          apply f.property.2 z
          right
          intro zi
          apply good
          have inc : z.toFinset⊆u.toFinset := fun e he =>
            List.mem_toFinset.mpr (zSub.subset (List.mem_toFinset.mp he))
          exact ⟨⟨allowedX,fun yu => zi.1.2 (yDown inc yu)⟩,zi.2.trans inc⟩
        rw [restrictTo,if_neg good,coboundary_ext f.val (fun _ => 0) u vanished]
        induction u with
        | nil => rfl
        | cons a u ih => simp [coboundary,ih]
    rw [coboundary_ext _ _ _ inside,coboundary_square]
  · change restrictTo Supported _ w=0
    simp [restrictTo,valid]

/-- The chain summand of one supported symmetric monomial is exact
below absolute degree d. The shift by |A| includes the case in which
the empty face of the link is the first nonzero summand. -/
theorem supported_faceChains_exact {d : ℕ}
    (xDown : DownClosed X) (yDown : DownClosed Y) (subset : ∀ F, Y F → X F)
    (abs : LinksExactBelow (K := K) X d)
    (boundary : LinksExactBelow (K := K) Y (d-1))
    (j : ℕ) (low : j<d) (v : FaceChains (K := K) Supported j)
    (cycle : match j with | 0 => True | i+1 => faceBoundary Supported i v=0) :
    ∃ w : FaceChains (K := K) Supported (j+1), faceBoundary Supported j w=v := by
  classical
  by_cases inX : X A
  · by_cases small : j<A.card
    · have zero : v=0 := faceChain_eq_zero_of_empty_rank j (fun F h good => by
        have le := Finset.card_le_card good.2
        omega) v
      exact ⟨0,by rw [zero]; rfl⟩
    · let i := j-A.card
      have jEq : A.card+i=j := Nat.add_sub_of_le (by omega)
      revert cycle
      revert v
      rw [← jEq] at low ⊢
      intro v cycle
      let L := chainToLink (K := K) X Y A i
      let c := L v
      have ccycle : match i with | 0 => True | k+1 => faceBoundary Link k c=0 := by
        cases i with
        | zero => trivial
        | succ k =>
          have e : (chainToLink (K := K) X Y A (k+1)).symm c=v :=
            LinearEquiv.symm_apply_apply (chainToLink X Y A (k+1)) v
          have q := chainFromLink_boundary X Y A k c
          rw [e] at q
          have cv : faceBoundary Supported (A.card+k) v=0 := by simpa [Nat.add_succ] using cycle
          rw [cv] at q
          have sign : (-1 : K)^A.card≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          have force := (smul_eq_zero.mp q.symm).resolve_left sign
          have zero := (chainToLink (K := K) X Y A k).symm.injective
            (force.trans (map_zero _).symm)
          exact zero
      obtain ⟨w,hw⟩ := relative_link_chains_exact A xDown yDown subset abs boundary inX i
        (by omega) c ccycle
      let σ : K := (-1)^A.card
      let u := (chainToLink (K := K) X Y A (i+1)).symm ((σ⁻¹) • w)
      refine ⟨u,?_⟩
      rw [show u=(chainToLink (K := K) X Y A (i+1)).symm ((σ⁻¹) • w) from rfl,
        chainFromLink_boundary,mapped_boundary]
      simp [hw,σ,smul_smul,c,L]
  · have zero : v=0 := faceChain_eq_zero_of_empty_rank j (fun F _ good =>
      inX (xDown good.2 good.1.1)) v
    exact ⟨0,by rw [zero]; rfl⟩
where
  mapped_boundary (Z : Finset (Fin n) → Prop) (i : ℕ) (a : K) (v : FaceChains (K := K) Z (i+1)) :
      faceBoundary Z i (a • v)=a • faceBoundary Z i v := rfl

/-- A support-boundary predicate need not itself be a face family.
Only its intersection with the actual faces enters the link hypothesis. -/
def boundaryWithin (X Y : Finset (Fin n) → Prop) : Finset (Fin n) → Prop :=
  fun F => X F ∧ Y F

theorem supported_faceChains_exact_within {d : ℕ}
    (xDown : DownClosed X) (yDown : DownClosed Y)
    (abs : LinksExactBelow (K := K) X d)
    (boundary : LinksExactBelow (K := K) (boundaryWithin X Y) (d-1))
    (j : ℕ) (low : j<d) (v : FaceChains (K := K) Supported j)
    (cycle : match j with | 0 => True | i+1 => faceBoundary Supported i v=0) :
    ∃ w : FaceChains (K := K) Supported (j+1), faceBoundary Supported j w=v := by
  have same : Supported=supportedFaces X (boundaryWithin X Y) A := by
    funext F
    apply propext
    unfold supportedFaces relativeFaces boundaryWithin
    tauto
  have down : DownClosed (boundaryWithin X Y) :=
    fun inc h => ⟨xDown inc h.1,yDown inc h.2⟩
  simp only [same] at v cycle ⊢
  exact supported_faceChains_exact X (boundaryWithin X Y) A xDown down (fun _ h => h.1)
    abs boundary j low v cycle

end Papers.ShellingCohomology
