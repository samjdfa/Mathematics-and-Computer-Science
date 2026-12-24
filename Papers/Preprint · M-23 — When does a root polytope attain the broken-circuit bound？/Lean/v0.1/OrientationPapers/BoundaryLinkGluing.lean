import OrientationPapers.ShellingCohomology

namespace Papers.ShellingCohomology

variable {E K : Type} [DecidableEq E] [Field K] [CharZero K]

def DownClosed (X : Finset E → Prop) : Prop :=
  ∀ ⦃F G⦄, F⊆G → X G → X F

noncomputable def restrictTo (X : Finset E → Prop) (f : List E → K) (w : List E) : K :=
  if X w.toFinset then f w else 0

theorem restrictTo_alt {X : Finset E → Prop} {f : List E → K}
    (alt : Alternates f) : Alternates (restrictTo X f) := by
  classical
  intro p a b s
  have eq : (p++a::b::s).toFinset=(p++b::a::s).toFinset := by ext j; simp; tauto
  by_cases h : X (p++b::a::s).toFinset
  · simpa [restrictTo,eq,h] using alt p a b s
  · simp [restrictTo,eq,h]

theorem restrictTo_exact {X : Finset E → Prop} (down : DownClosed X)
    (f : List E → K) (w : List E) (inX : X w.toFinset) :
    coboundary w (restrictTo X f)=coboundary w f := by
  classical
  apply coboundary_ext
  intro t ht _
  have sub : t.toFinset⊆w.toFinset :=
    fun j hj => List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hj))
  simp [restrictTo,down sub inX]

private theorem degree_coboundary (f : List E → K) (w : List E) {k : ℕ}
    (vanish : ∀ t, t.length+2≠k → f t=0) (len : w.length+1≠k) :
    coboundary w f=0 := by
  rw [coboundary_ext f (fun _ => 0) w (fun t _ hl => vanish t (by omega))]
  induction w with
  | nil => rfl
  | cons a w ih => simp [coboundary,ih]

/-- The augmented cochain Mayer–Vietoris argument with signs and
zero extensions explicit. The two local primitives differ by a
cocycle on the attaching complex; subtract its lifted primitive
from the first piece before gluing. -/
theorem exactBelow_union {X Y : Finset E → Prop} {d : ℕ}
    (xDown : DownClosed X) (yDown : DownClosed Y)
    (xExact : ExactBelow (K := K) X d) (yExact : ExactBelow (K := K) Y d)
    (common : ExactBelow (K := K) (fun S => X S ∧ Y S) (d-1)) :
    ExactBelow (K := K) (fun S => X S ∨ Y S) d := by
  classical
  intro k low f ⟨alt,supp⟩ closed
  let W : Finset E → Prop := fun S => X S ∨ Y S
  let Z : Finset E → Prop := fun S => X S ∧ Y S
  have zDown : DownClosed Z := fun sub h => ⟨xDown sub h.1,yDown sub h.2⟩
  have piece (T : Finset E → Prop) (down : DownClosed T) (into : ∀ F, T F → W F)
      (exactT : ExactBelow (K := K) T d) :
      ∃ g : List E → K, Alternates g ∧
        (∀ w, (w.length+1≠k ∨ ¬T w.toFinset) → g w=0) ∧
        ∀ w, w.Nodup → w.length=k → T w.toFinset → coboundary w g=f w := by
    have input : Cochain T k (restrictTo T f) := ⟨restrictTo_alt alt,?_⟩
    · intro w h
      rcases h with wrong | outside
      · simp [restrictTo,supp w (.inl wrong)]
      · simp [restrictTo,outside]
    have cl : ClosedOn T k (restrictTo T f) := by
      intro w nd len hw
      rw [restrictTo_exact down f w hw]
      exact closed w nd len (into _ hw)
    obtain ⟨g,ga,gs,ge⟩ := exactT k low (restrictTo T f) input cl
    exact ⟨g,ga,gs,fun w nd len hw => by simpa [restrictTo,hw] using ge w nd len hw⟩
  obtain ⟨g,ga,gs,gEq⟩ := piece X xDown (fun _ h => .inl h) xExact
  obtain ⟨h,ha,hs,hEq⟩ := piece Y yDown (fun _ h => .inr h) yExact
  cases k with
  | zero =>
    refine ⟨fun _ => 0,by intro; simp,fun _ _ => rfl,?_⟩
    intro w nd len hw
    have e : w=[] := List.length_eq_zero_iff.mp len
    subst w
    rcases hw with wx | wy
    · exact gEq [] nd len wx
    · exact hEq [] nd len wy
  | succ k =>
    let difference := restrictTo Z (fun w => g w-h w)
    have diffAlt : Alternates difference := restrictTo_alt (by
      intro p a b s
      have a₁ := ga p a b s
      have a₂ := ha p a b s
      linear_combination a₁-a₂)
    have diffSupp : Cochain Z k difference := by
      refine ⟨diffAlt,?_⟩
      intro w bad
      rcases bad with length | outside
      · have no : w.length+1≠k+1 := by omega
        simp [difference,restrictTo,gs w (.inl no),hs w (.inl no)]
      · simp [difference,restrictTo,outside]
    have diffClosed : ClosedOn Z k difference := by
      intro w nd len zw
      rw [difference,restrictTo_exact zDown _ w zw,coboundary_sub,
        gEq w nd len zw.1,hEq w nd len zw.2,sub_self]
    have small : k<d-1 := by omega
    obtain ⟨j,ja,js,jEq⟩ := common k small difference diffSupp diffClosed
    let corrected := restrictTo X (fun w => g w-coboundary w j)
    have corrAlt : Alternates corrected := restrictTo_alt (by
      intro p a b s
      have a₁ := ga p a b s
      have a₂ := ja.coboundary p a b s
      linear_combination a₁-a₂)
    have corrSupp (w : List E) (bad : w.length+1≠k+1 ∨ ¬X w.toFinset) : corrected w=0 := by
      rcases bad with len | outside
      · have zero : coboundary w j=0 := degree_coboundary j w
          (fun t bad => js t (.inl (by omega))) (by omega)
        simp [corrected,restrictTo,gs w (.inl len),zero]
      · simp [corrected,restrictTo,outside]
    have corrX (w : List E) (nd : w.Nodup) (len : w.length=k+1) (wx : X w.toFinset) :
        coboundary w corrected=f w := by
      rw [corrected,restrictTo_exact xDown _ w wx,coboundary_sub,coboundary_square,
        sub_zero,gEq w nd len wx]
    have agrees (w : List E) (inside : Z w.toFinset) : corrected w=h w := by
      by_cases len : w.length=k
      · by_cases nd : w.Nodup
        · have eq := jEq w nd len inside
          simp [difference,restrictTo,inside] at eq
          simp [corrected,restrictTo,inside.1,eq]
        · rw [corrAlt.repetition nd,ha.repetition nd]
      · have no : w.length+1≠k+1 := by omega
        rw [corrSupp w (.inl no),hs w (.inl no)]
    let joined (w : List E) := if X w.toFinset then corrected w else h w
    refine ⟨joined,?_ ,?_ ,?_⟩
    · intro p a b s
      have eq : (p++a::b::s).toFinset=(p++b::a::s).toFinset := by ext j; simp; tauto
      by_cases inside : X (p++b::a::s).toFinset
      · simpa [joined,eq,inside] using corrAlt p a b s
      · simpa [joined,eq,inside] using ha p a b s
    · intro w bad
      by_cases inside : X w.toFinset
      · rw [joined,if_pos inside]
        exact corrSupp w (bad.imp id (fun no yes => no (.inl yes)))
      · rw [joined,if_neg inside]
        exact hs w (bad.imp id (fun no yes => no (.inr yes)))
    · intro w nd len hw
      have inherited (t : List E) (ht : t.Sublist w) : t.toFinset⊆w.toFinset :=
        fun j hj => List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hj))
      rcases hw with wx | wy
      · rw [coboundary_ext joined corrected w (fun t ht _ => by simp [joined,xDown (inherited t ht) wx])]
        exact corrX w nd len wx
      · rw [coboundary_ext joined h w ?_]
        · exact hEq w nd len wy
        · intro t ht _
          by_cases tx : X t.toFinset
          · simpa [joined,tx] using agrees t ⟨tx,yDown (inherited t ht) wy⟩
          · simp [joined,tx]

def linkOf (X : Finset E → Prop) (S F : Finset E) : Prop :=
  Disjoint F S ∧ X (F∪S)

def LinksExactBelow (X : Finset E → Prop) (d : ℕ) : Prop :=
  ∀ S, X S → ExactBelow (K := K) (linkOf X S) (d-S.card)

theorem link_downClosed {X : Finset E → Prop} (down : DownClosed X) (S : Finset E) :
    DownClosed (linkOf X S) := by
  intro F G sub h
  exact ⟨Finset.disjoint_left.mpr (fun a ha hs => (Finset.disjoint_left.mp h.1) (sub ha) hs),
    down (Finset.union_subset_union sub (fun _ h => h)) h.2⟩

/-- Cohen–Macaulay link vanishing is preserved by a codimension-one
attachment. Links of faces present in only one piece have exactly
the face sets they had before the attachment. -/
theorem links_exact_union {X Y : Finset E → Prop} {d : ℕ}
    (xDown : DownClosed X) (yDown : DownClosed Y)
    (xExact : LinksExactBelow (K := K) X d) (yExact : LinksExactBelow (K := K) Y d)
    (common : LinksExactBelow (K := K) (fun S => X S ∧ Y S) (d-1)) :
    LinksExactBelow (K := K) (fun S => X S ∨ Y S) d := by
  classical
  intro S faces
  have union : linkOf (fun F => X F ∨ Y F) S = fun F => linkOf X S F ∨ linkOf Y S F := by
    funext F
    apply propext
    unfold linkOf
    tauto
  rw [union]
  by_cases hx : X S
  · by_cases hy : Y S
    · apply exactBelow_union (link_downClosed xDown S) (link_downClosed yDown S)
        (xExact S hx) (yExact S hy)
      have inter : (fun F => linkOf X S F ∧ linkOf Y S F) =
          linkOf (fun F => X F ∧ Y F) S := by
        funext F
        apply propext
        unfold linkOf
        tauto
      rw [inter,show d-S.card-1=d-1-S.card by omega]
      exact common S ⟨hx,hy⟩
    · have eq : (fun F => linkOf X S F ∨ linkOf Y S F)=linkOf X S := by
        funext F
        apply propext
        exact ⟨fun h => h.elim id (fun q => False.elim
          (hy (yDown (by intro j hj; exact Finset.mem_union_right _ hj) q.2))),Or.inl⟩
      rw [eq]
      exact xExact S hx
  · have hy := faces.resolve_left hx
    have eq : (fun F => linkOf X S F ∨ linkOf Y S F)=linkOf Y S := by
      funext F
      apply propext
      exact ⟨fun h => h.elim (fun q => False.elim
        (hx (xDown (by intro j hj; exact Finset.mem_union_right _ hj) q.2))) id,Or.inr⟩
    rw [eq]
    exact yExact S hy

end Papers.ShellingCohomology
