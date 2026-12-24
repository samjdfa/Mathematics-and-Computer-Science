import OrientationPapers.FaceChainDuality

namespace Papers.ShellingCohomology

variable {n : ℕ} {K : Type} [Field K] [CharZero K]

def relativeFaces (X Y : Finset (Fin n) → Prop) : Finset (Fin n) → Prop :=
  fun S => X S ∧ ¬Y S

private theorem cochain_zeroOn_subfaces {Y : Finset (Fin n) → Prop}
    (down : DownClosed Y) (f : List (Fin n) → K) (zero : ∀ L, Y L.toFinset → f L=0)
    (L : List (Fin n)) (inside : Y L.toFinset) : coboundary L f=0 := by
  have vanish (T : List (Fin n)) (ht : T.Sublist L) (_ : T.length+1=L.length) : f T=0 := by
    apply zero
    exact down (fun j hj => List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hj))) inside
  rw [coboundary_ext f (fun _ => 0) L vanish]
  induction L with
  | nil => rfl
  | cons a L ih => simp [coboundary,ih]

/-- Relative cochain exactness has the same shift as the relative
long exact sequence. A primitive on the large complex is corrected
by an extension of its restriction to the boundary. -/
theorem relative_cochain_exact {X Y : Finset (Fin n) → Prop} {d : ℕ}
    (downX : DownClosed X) (downY : DownClosed Y) (subset : ∀ S, Y S → X S)
    (xExact : ExactBelow (K := K) X d) (yExact : ExactBelow (K := K) Y (d-1)) :
    ExactBelow (K := K) (relativeFaces X Y) d := by
  classical
  intro i low f inRel closedRel
  have fY (L : List (Fin n)) (hy : Y L.toFinset) : f L=0 :=
    inRel.2 L (.inr (fun h => h.2 hy))
  have fX : Cochain X i f :=
    ⟨inRel.1,fun L h => inRel.2 L (h.imp id (fun no hs => no hs.1))⟩
  have clX : ClosedOn X i f := by
    intro L nd len hx
    by_cases hy : Y L.toFinset
    · exact cochain_zeroOn_subfaces downY f fY L hy
    · exact closedRel L nd len ⟨hx,hy⟩
  obtain ⟨g,ga,gs,ge⟩ := xExact i low f fX clX
  cases i with
  | zero =>
    have zero (L : List (Fin n)) : g L=0 := gs _ (.inl (by omega))
    exact ⟨g,ga,fun _ _ => zero _,fun L nd len h => ge L nd len h.1⟩
  | succ i =>
    let h := restrictTo Y g
    have hY : Cochain Y i h := by
      refine ⟨restrictTo_alt ga,?_⟩
      intro L bad
      rcases bad with len | outside
      · simp [h,restrictTo,gs L (.inl (by omega))]
      · simp [h,restrictTo,outside]
    have hClosed : ClosedOn Y i h := by
      intro L nd len b
      rw [h,restrictTo_exact downY g L b,ge L nd len (subset _ b),fY L b]
    obtain ⟨j,ja,js,je⟩ := yExact i (by omega) h hY hClosed
    let primitive := restrictTo X (fun L => g L-coboundary L j)
    have alt : Alternates primitive := restrictTo_alt (by
      intro p a b s
      have first := ga p a b s
      have second := ja.coboundary p a b s
      linear_combination first-second)
    have degree (L : List (Fin n)) (bad : L.length+1≠i+1) : primitive L=0 := by
      have z : coboundary L j=0 := by
        have sub (H : List (Fin n)) (_ : H.Sublist L) (size : H.length+1=L.length) : j H=0 :=
          js H (.inl (by omega))
        rw [coboundary_ext j (fun _ => 0) L sub]
        induction L with
        | nil => rfl
        | cons e L ih => simp [coboundary,ih]
      simp [primitive,restrictTo,gs L (.inl bad),z]
    have vanishes (L : List (Fin n)) (hy : Y L.toFinset) : primitive L=0 := by
      by_cases len : L.length=i
      · by_cases nd : L.Nodup
        · rw [primitive,restrictTo,if_pos (subset _ hy),je L nd len hy]
          simp [h,restrictTo,hy]
        · exact alt.repetition nd
      · exact degree L (by omega)
    refine ⟨primitive,alt,?_ ,?_⟩
    · intro L no
      rcases no with len | outside
      · exact degree L len
      · by_cases hx : X L.toFinset
        · have hy : Y L.toFinset := by by_contra h; exact outside ⟨hx,h⟩
          exact vanishes L hy
        · simp [primitive,restrictTo,hx]
    · intro L nd len inside
      rw [primitive,restrictTo_exact downX _ L inside.1,coboundary_sub,coboundary_square,sub_zero]
      exact ge L nd len inside.1

theorem relative_faceBoundary_squared (X Y : Finset (Fin n) → Prop)
    (downX : DownClosed X) (downY : DownClosed Y) (i : ℕ)
    (v : FaceChains (K := K) (relativeFaces X Y) (i+2)) :
    faceBoundary (relativeFaces X Y) i (faceBoundary (relativeFaces X Y) (i+1) v)=0 := by
  classical
  let Z := relativeFaces X Y
  ext f
  suffices z : (cofaceMap Z (i+1)) ((cofaceMap Z i) f)=0 by
    change v ((cofaceMap Z (i+1)) ((cofaceMap Z i) f))=0
    rw [z,map_zero]
  apply Subtype.ext
  funext L
  by_cases inside : Z L.toFinset
  · change restrictTo Z (fun s => coboundary s (restrictTo Z fun t => coboundary t f.val)) L=0
    rw [restrictTo,if_pos inside]
    have ext (S : List (Fin n)) (sub : S.Sublist L) (_ : S.length+1=L.length) :
        restrictTo Z (fun t => coboundary t f.val) S=coboundary S f.val := by
      have sX : X S.toFinset := downX
        (fun j hj => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hj))) inside.1
      by_cases sy : Y S.toFinset
      · have zero := cochain_zeroOn_subfaces downY f.val
          (fun T ht => f.property.2 T (.inr (fun hw => hw.2 ht))) S sy
        simp [restrictTo,Z,relativeFaces,sy,zero]
      · have h : Z S.toFinset := ⟨sX,sy⟩
        simp [restrictTo,h]
    rw [coboundary_ext _ _ L ext,coboundary_square]
  · change restrictTo Z _ L=0
    simp [restrictTo,inside]

theorem relative_faceChains_exact {X Y : Finset (Fin n) → Prop} {d i : ℕ}
    (downX : DownClosed X) (downY : DownClosed Y) (subset : ∀ S, Y S → X S)
    (abs : ExactBelow (K := K) X d) (boundary : ExactBelow (K := K) Y (d-1))
    (low : i<d) (v : FaceChains (K := K) (relativeFaces X Y) i)
    (cycle : match i with | 0 => True | j+1 => faceBoundary (relativeFaces X Y) j v=0) :
    ∃ w : FaceChains (K := K) (relativeFaces X Y) (i+1),
      faceBoundary (relativeFaces X Y) i w=v :=
  faceChains_exact_below _ d (relative_cochain_exact downX downY subset abs boundary) i low v cycle

/-- If the support monomial is present, its relative face chain
has the link's exactness with precisely the support-size shift.
The void case retains even the empty link face. -/
theorem relative_link_chains_exact {X Y : Finset (Fin n) → Prop} {d : ℕ} (S : Finset (Fin n))
    (xDown : DownClosed X) (yDown : DownClosed Y) (subset : ∀ F, Y F → X F)
    (abs : LinksExactBelow (K := K) X d)
    (boundary : LinksExactBelow (K := K) Y (d-1))
    (inX : X S) (i : ℕ) (low : i+S.card<d)
    (v : FaceChains (K := K) (relativeFaces (linkOf X S) (linkOf Y S)) i)
    (cycle : match i with | 0 => True | j+1 => faceBoundary (relativeFaces (linkOf X S) (linkOf Y S)) j v=0) :
    ∃ w : FaceChains (K := K) (relativeFaces (linkOf X S) (linkOf Y S)) (i+1),
      faceBoundary (relativeFaces (linkOf X S) (linkOf Y S)) i w=v := by
  classical
  have exactY : ExactBelow (K := K) (linkOf Y S) (d-S.card-1) := by
    by_cases h : Y S
    · rw [show d-S.card-1=d-1-S.card by omega]
      exact boundary S h
    · intro j _ f hf _
      refine ⟨fun _ => 0,by intro; simp,fun _ _ => rfl,?_⟩
      intro L nd len loc
      have inc : S⊆L.toFinset∪S := fun j hj => Finset.mem_union_right _ hj
      exact (h (yDown inc loc.2)).elim
  exact relative_faceChains_exact (link_downClosed xDown S) (link_downClosed yDown S)
    (fun _ h => ⟨h.1,subset _ h.2⟩) (abs S inX) exactY (by omega) v cycle

end Papers.ShellingCohomology
