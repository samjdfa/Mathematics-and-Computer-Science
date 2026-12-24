import OrientationPapers.ExteriorWordCoordinates
import OrientationPapers.BoundaryLinkGluing
import OrientationPapers.SplitKoszulResolution

namespace Papers.ShellingCohomology

variable {K V W : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A functional that kills the kernel of a linear map factors
through it. The extension from the image uses a complementary
subspace of the target. -/
theorem dual_factor_through (A : V →ₗ[K] W) (f : Module.Dual K V)
    (zero : ∀ v, A v=0 → f v=0) :
    ∃ g : Module.Dual K W, g.comp A=f := by
  classical
  let I := LinearMap.range A
  let pre (w : I) : V := Classical.choose w.property
  have preEq (w : I) : A (pre w)=w.val := Classical.choose_spec w.property
  have consistent (x y : V) (h : A x=A y) : f x=f y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply zero
    rw [map_sub,h,sub_self]
  let onImage : Module.Dual K I :=
    { toFun := fun w => f (pre w)
      map_add' := fun x y => by
        rw [← map_add]
        apply consistent
        simp [preEq]
      map_smul' := fun a x => by
        rw [← map_smul]
        apply consistent
        simp [preEq] }
  obtain ⟨J,hJ⟩ := Submodule.exists_isCompl I
  let addParts : I × J →ₗ[K] W :=
    { toFun := fun w => w.1.val+w.2.val
      map_add' := by
        intro a b
        change (a.1.val+b.1.val)+(a.2.val+b.2.val)=(a.1.val+a.2.val)+(b.1.val+b.2.val)
        abel
      map_smul' := by intro a w; simp [smul_add] }
  have inject : Function.Injective addParts := by
    intro x y same
    have p : x.1.val-y.1.val=y.2.val-x.2.val := by
      change x.1.val+x.2.val=y.1.val+y.2.val at same
      calc
        _ = (x.1.val+x.2.val)-(y.1.val+x.2.val) := by abel
        _ = (y.1.val+y.2.val)-(y.1.val+x.2.val) := by rw [same]
        _ = _ := by abel
    have inI := I.sub_mem x.1.property y.1.property
    have inJ := J.sub_mem y.2.property x.2.property
    rw [← p] at inJ
    have bottom : x.1.val-y.1.val∈I⊓J := ⟨inI,inJ⟩
    rw [hJ.disjoint.eq_bot,Submodule.mem_bot] at bottom
    have first := sub_eq_zero.mp bottom
    have second : x.2.val=y.2.val := by
      change x.1.val+x.2.val=y.1.val+y.2.val at same
      rwa [first,add_left_cancel_iff] at same
    exact Prod.ext (Subtype.ext first) (Subtype.ext second)
  have onto : Function.Surjective addParts := by
    intro w
    have inside : w∈I⊔J := by rw [hJ.codisjoint.eq_top]; trivial
    obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp inside
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),eq⟩
  let parts := LinearEquiv.ofBijective addParts ⟨inject,onto⟩
  let g : Module.Dual K W :=
    onImage.comp ((LinearMap.fst K I J).comp parts.symm.toLinearMap)
  refine ⟨g,?_⟩
  ext v
  let iv : I := ⟨A v,⟨v,rfl⟩⟩
  have pv : parts (iv,0)=A v := by change A v+0=A v; simp
  have back : parts.symm (A v)=(iv,0) := by rw [← pv,parts.symm_apply_apply]
  change onImage (parts.symm (A v)).1=f v
  rw [back]
  exact consistent (pre iv) v (preEq iv)

section Chain

variable {n : ℕ} [CharZero K]

private theorem coboundary_cochain (X : Finset (Fin n) → Prop) (i : ℕ)
    {f : List (Fin n) → K} (h : Cochain X i f) :
    Cochain X (i+1) (restrictTo X fun L => coboundary L f) := by
  classical
  refine ⟨restrictTo_alt h.1.coboundary,?_⟩
  intro L outside
  rcases outside with wrong | absent
  · have eq : coboundary L f=0 := by
      rw [coboundary_ext f (fun _ => 0) L (fun w _ len => h.2 w (.inl (by omega)))]
      induction L with
      | nil => rfl
      | cons a L ih => simp [coboundary,ih]
    simp [restrictTo,eq]
  · simp [restrictTo,absent]

/-- On a face complex the coboundary is the finite-dimensional
adjoint of ordinary oriented deletion. -/
noncomputable def cofaceMap (X : Finset (Fin n) → Prop) (i : ℕ) :
    exteriorWordSpace (K := K) X i →ₗ[K] exteriorWordSpace (K := K) X (i+1) where
  toFun := fun f => ⟨restrictTo X (fun w => coboundary w f.val),coboundary_cochain X i f.property⟩
  map_add' := by
    classical
    intro f g
    apply Subtype.ext
    funext w
    by_cases h : X w.toFinset
    · simpa [restrictTo,h] using coboundary_add f.val g.val w
    · simp [restrictTo,h]
  map_smul' := by
    classical
    intro c f
    apply Subtype.ext
    funext w
    have scale (L : List (Fin n)) (u : List (Fin n) → K) :
        coboundary L (fun v => c*u v)=c*coboundary L u := by
      induction L generalizing u with
      | nil => simp [coboundary]
      | cons b L ih => simp [coboundary,ih,mul_sub]
    by_cases h : X w.toFinset
    · simpa [restrictTo,h] using scale w f.val
    · simp [restrictTo,h]

abbrev FaceChains (X : Finset (Fin n) → Prop) (i : ℕ) :=
  Module.Dual K (exteriorWordSpace (K := K) X i)

noncomputable def faceBoundary (X : Finset (Fin n) → Prop) (i : ℕ)
    (v : FaceChains (K := K) X (i+1)) : FaceChains (K := K) X i :=
  v.comp (cofaceMap X i)

def wordChainEvaluation (X : Finset (Fin n) → Prop) (i : ℕ)
    (words : SplitKoszulResolution.Words K (Fin n)) : FaceChains (K := K) X i where
  toFun := fun f => SplitKoszulResolution.evaluate words f.val
  map_add' := by
    intro f g
    induction words with
    | nil => simp [SplitKoszulResolution.evaluate]
    | cons a W ih =>
      simp only [SplitKoszulResolution.evaluate,List.map_cons,List.sum_cons] at ih ⊢
      change a.1*(f.val a.2+g.val a.2)+_ = _
      rw [mul_add]
      linear_combination ih
  map_smul' := by
    intro c f
    induction words with
    | nil => simp [SplitKoszulResolution.evaluate]
    | cons a W ih =>
      simp only [SplitKoszulResolution.evaluate,List.map_cons,List.sum_cons] at ih ⊢
      change a.1*(c*f.val a.2)+_ = c*(a.1*f.val a.2+_)
      rw [mul_add]
      linear_combination ih

theorem faceBoundary_deletes (X : Finset (Fin n) → Prop) (down : DownClosed X) (i : ℕ)
    (words : SplitKoszulResolution.Words K (Fin n)) (inside : ∀ t∈words, X t.2.toFinset) :
    faceBoundary X i (wordChainEvaluation X (i+1) words)=
      wordChainEvaluation X i (SplitKoszulResolution.delete words) := by
  classical
  ext f
  change SplitKoszulResolution.evaluate words (restrictTo X fun w => coboundary w f.val)=
    SplitKoszulResolution.evaluate (SplitKoszulResolution.delete words) f.val
  rw [SplitKoszulResolution.evaluate_delete]
  unfold SplitKoszulResolution.evaluate
  apply congrArg List.sum
  exact List.map_congr_left (fun t ht => by simp [restrictTo,inside t ht])

theorem faceBoundary_squared (X : Finset (Fin n) → Prop) (down : DownClosed X) (i : ℕ)
    (v : FaceChains (K := K) X (i+2)) :
    faceBoundary X i (faceBoundary X (i+1) v)=0 := by
  ext f
  have zero : (cofaceMap X (i+1)) ((cofaceMap X i) f)=0 := by
    apply Subtype.ext
    funext w
    classical
    by_cases h : X w.toFinset
    · change restrictTo X
        (fun t => coboundary t (restrictTo X fun s => coboundary s f.val)) w=0
      rw [restrictTo,if_pos h,restrictTo_exact down _ w h,coboundary_square]
    · simp [cofaceMap,restrictTo,h]
  change v ((cofaceMap X (i+1)) ((cofaceMap X i) f))=0
  rw [zero,map_zero]

/-- Exact augmented cochains give exact augmented oriented chains.
At degree zero the cycle hypothesis is automatic. -/
theorem faceChains_exact_below (X : Finset (Fin n) → Prop) (d : ℕ)
    (exactness : ExactBelow (K := K) X d) (i : ℕ) (low : i<d)
    (v : FaceChains (K := K) X i)
    (cycle : match i with | 0 => True | j+1 => faceBoundary X j v=0) :
    ∃ w : FaceChains (K := K) X (i+1), faceBoundary X i w=v := by
  classical
  apply dual_factor_through (cofaceMap X i) v
  intro f closed
  have inKernel : ClosedOn X i f.val := by
    intro L nd len inside
    have h := congrFun (congrArg Subtype.val closed) L
    simpa [cofaceMap,restrictTo,inside] using h
  obtain ⟨g,alt,support,primitive⟩ := exactness i low f.val f.property inKernel
  cases i with
  | zero =>
    have f0 : f=0 := by
      apply Subtype.ext
      funext L
      change f.val L=0
      by_cases len : L.length=0
      · have nil : L=[] := List.length_eq_zero_iff.mp len
        subst L
        by_cases inside : X (List.toFinset ([] : List (Fin n)))
        · exact (primitive [] List.nodup_nil rfl inside).symm
        · exact f.property.2 [] (.inr inside)
      · exact f.property.2 _ (.inl len)
    rw [f0,map_zero]
  | succ j =>
    have h : Cochain X j g := ⟨alt,fun L no =>
      support L (no.imp (fun h => by omega) id)⟩
    let G : exteriorWordSpace (K := K) X j := ⟨g,h⟩
    have eq : (cofaceMap X j) G=f := by
      apply Subtype.ext
      apply exterior_coordinates_injective ((cofaceMap X j) G).property f.property
      intro F
      have inside : X (faceWord F.val).toFinset := by simpa [faceWord_set] using F.property.2
      simpa [cofaceMap,restrictTo,inside,G] using
        primitive _ (faceWord_nodup F.val) ((faceWord_length F.val).trans F.property.1) inside
    change v.comp (cofaceMap X j)=0 at cycle
    rw [← eq]
    exact congrArg (fun g : FaceChains (K := K) X j => g G) cycle

end Chain
end Papers.ShellingCohomology
