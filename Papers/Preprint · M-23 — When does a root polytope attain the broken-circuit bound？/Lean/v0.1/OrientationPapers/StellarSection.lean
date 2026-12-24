import OrientationPapers.StellarSubdivision
import OrientationPapers.TopCountRadon

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

/-- The old faces avoiding the whole active face remain. A new
face containing `p` lies in a stellar subdivision of an old
face containing the active support, and omits an active vertex. -/
def StellarFace {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (p : E) (w : E → Int) (F : List E) : Prop :=
  F.Nodup ∧ ∃ S, T.face S ∧ (∀ j∈F, j≠p → j∈S) ∧
    (p∈F → ∀ j, 0<w j → j∈S) ∧ ∃ j, 0<w j ∧ j∉F

private def clearInserted (p : E) (d : Int) (w v : E → Int) (j : E) : Int :=
  d*(if j=p then 0 else v j)+v p*w j

private theorem clearInserted_eval (L : List E) (C : E → Nat → Int)
    (p : E) (missing : p∉L) (d : Int) (w v : E → Int)
    (represented : ∀ k, evaluation L C w k=d*C p k) (k : Nat) :
    evaluation L C (clearInserted p d w v) k=d*evaluation (p::L) C v k := by
  let y (j : E) := if j=p then 0 else v j
  have same : evaluation L C y k=evaluation L C v k := by
    unfold evaluation
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have ne : j≠p := fun e => missing (e ▸ hj)
    simp [y,ne]
  have h := evaluation_combine L C y w d (-(v p)) k
  simp only [Int.neg_mul,Int.sub_neg_eq_add] at h
  change evaluation L C (clearInserted p d w v) k=_ at h
  rw [h,same,represented]
  change d*evaluation L C v k+v p*(d*C p k)=d*(v p*C p k+evaluation L C v k)
  rw [Int.mul_add,Int.mul_left_comm (v p) d]
  omega

private theorem clearInserted_nonneg (p : E) (d : Int) (w v : E → Int)
    (d0 : 0<d) (wn : ∀ j, 0≤w j) (vn : ∀ j, 0≤v j) :
    ∀ j, 0≤clearInserted p d w v j := by
  intro j
  unfold clearInserted
  refine Int.add_nonneg (Int.mul_nonneg d0.le ?_) (Int.mul_nonneg (vn p) (wn j))
  split
  · exact le_rfl
  · exact vn j

private theorem clearInserted_supported {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (p : E) (d : Int) (w v : E → Int)
    (wn : ∀ j, 0≤w j) (F S : List E) (vs : Supported F v)
    (hf : ∀ j∈F, j≠p → j∈S) (hw : p∈F → ∀ j, 0<w j → j∈S) :
    Supported S (clearInserted p d w v) := by
  intro j hj
  have zero₀ : (if j=p then 0 else v j)=0 := by
    split
    · rfl
    · next ne => exact vs j (fun h => hj (hf j h ne))
  have zero₁ : v p*w j=0 := by
    by_cases hp : p∈F
    · have zw : w j=0 := by
        have h : ¬0<w j := fun pos => hj (hw hp j pos)
        have := wn j
        omega
      rw [zw,Int.mul_zero]
    · rw [vs p hp,Int.zero_mul]
  simp [clearInserted,zero₀,zero₁]

private theorem clearInserted_injective_on_face (p : E) (d : Int) (d0 : 0<d)
    (w v u : E → Int) (same : clearInserted p d w v=clearInserted p d w u) (vp : v p=u p) : v=u := by
  funext j
  by_cases h : j=p
  · simpa [h] using vp
  · have eq := congrFun same j
    simp only [clearInserted,h,if_false,vp] at eq
    have diff : d*(v j-u j)=0 := by rw [Int.mul_sub]; omega
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp diff).resolve_left (Int.ne_of_gt d0))

/-- One interior or boundary stellar insertion is a genuine
section triangulation. Its intersection property follows by
clearing the new vertex through the one common active support. -/
noncomputable def stellarSection {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (A : List E) (faceA : T.face A) (w : E → Int) (d : Int) (d0 : 0<d)
    (ws : Supported A w) (wn : ∀ j, 0≤w j) (positive : ∃ j, 0<w j)
    (represented : ∀ k, evaluation labels C w k=d*C p k) : SectionTriangulation (p::labels) C where
  face := StellarFace T p w
  distinct := fun _ hf => hf.1
  inside := by
    rintro F ⟨_,S,faceS,hF,_,_⟩ j hj
    by_cases e : j=p
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (T.inside S faceS j (hF j hj e))
  downward := by
    rintro F G ⟨_,S,faceS,hG,active,j,jp,jMissing⟩ fnd sub
    exact ⟨fnd,S,faceS,fun i hi ne => hG i (sub i hi) ne,
      fun pF => active (sub p pF),j,jp,fun h => jMissing (sub j h)⟩
  independent := by
    rintro F ⟨_,S,faceS,hF,active,j,jp,jMissing⟩ v vs vn
    let lift := clearInserted p d w v
    have support := clearInserted_supported T p d w v wn F S vs hF active
    have null (k : Nat) : evaluation labels C lift k=0 := by
      rw [clearInserted_eval labels C p fresh d w v represented,vn,Int.mul_zero]
    have gone := T.independent S faceS lift support null
    have jOld : j≠p := by
      intro eq
      have w0 : w p=0 := ws p (fun h => fresh (T.inside A faceA p h))
      rw [eq,w0] at jp
      exact (lt_irrefl _) jp
    have product := gone j
    simp only [lift,clearInserted,jOld,if_false,vs j jMissing,Int.mul_zero,Int.zero_add] at product
    have v0 := (Int.mul_eq_zero.mp product).resolve_right (Int.ne_of_gt jp)
    have liftZero : clearInserted p d w (fun _ => 0)=lift := by
      funext i
      simp [clearInserted,gone i]
    exact fun i => (congrFun (clearInserted_injective_on_face p d d0 w _ v liftZero v0.symm) i).symm
  intersection := by
    rintro F G ⟨_,S,sFace,hF,sActive,j,jp,jMissing⟩ ⟨_,R,rFace,hG,rActive,k,kp,kMissing⟩
      v u vs us vn un eq
    let lv := clearInserted p d w v
    let lu := clearInserted p d w u
    have lS := clearInserted_supported T p d w v wn F S vs hF sActive
    have rS := clearInserted_supported T p d w u wn G R us hG rActive
    have both (i : Nat) : evaluation labels C lv i=evaluation labels C lu i := by
      rw [clearInserted_eval labels C p fresh d w v represented,
        clearInserted_eval labels C p fresh d w u represented,eq]
    have equal := T.intersection S R sFace rFace lv lu lS rS
      (clearInserted_nonneg p d w v d0 wn vn) (clearInserted_nonneg p d w u d0 wn un) both
    have w0 : w p=0 := ws p (fun h => fresh (T.inside A faceA p h))
    have jOld : j≠p := fun h => (Int.ne_of_gt jp) (h.symm ▸ w0)
    have kOld : k≠p := fun h => (Int.ne_of_gt kp) (h.symm ▸ w0)
    have vp : v p≤u p := by
      have h := congrFun equal k
      simp only [lv,lu,clearInserted,kOld,if_false,us k kMissing,Int.mul_zero,Int.zero_add] at h
      by_contra! late
      have one := Int.mul_neg_of_neg_of_pos (show u p-v p<0 by omega) kp
      rw [Int.sub_mul] at one
      have non := Int.mul_nonneg d0.le (vn k)
      omega
    have up : u p≤v p := by
      have h := congrFun equal j
      simp only [lv,lu,clearInserted,jOld,if_false,vs j jMissing,Int.mul_zero,Int.zero_add] at h
      by_contra! late
      have one := Int.mul_neg_of_neg_of_pos (show v p-u p<0 by omega) jp
      rw [Int.sub_mul] at one
      have non := Int.mul_nonneg d0.le (un j)
      omega
    exact clearInserted_injective_on_face p d d0 w v u equal (le_antisymm vp up)
  covers := by
    intro q h
    obtain ⟨e,v,ep,vs,vn,eq⟩ := h
    let lift := clearInserted p d w v
    have ls : Supported labels lift := by
      intro j hj
      have wj := ws j (fun h => hj (T.inside A faceA j h))
      by_cases e : j=p
      · simp [lift,clearInserted,e,wj]
      · have vj := vs j (fun h => (List.mem_cons.mp h).elim e hj)
        simp [lift,clearInserted,e,wj,vj]
    have mass : PositiveCone labels C labels q := by
      refine ⟨d*e,lift,Int.mul_pos d0 ep,ls,clearInserted_nonneg p d w v d0 wn vn,?_⟩
      intro k
      rw [clearInserted_eval labels C p fresh d w v represented,eq,Int.mul_assoc]
    obtain ⟨S,sFace,hS⟩ := T.covers q mass
    have notS : p∉S := fun h => fresh (T.inside S sFace p h)
    by_cases active : ∀ j, 0<w j → j∈S
    · have wS : Supported S w := by
        intro j hj
        have no : ¬ 0<w j := fun p => hj (active j p)
        have := wn j
        omega
      have main (k : Nat) : evaluation (p::labels) C w k=d*C p k := by
        change w p*C p k+evaluation labels C w k=_
        rw [ws p (fun h => fresh (T.inside A faceA p h)),Int.zero_mul,Int.zero_add,represented]
      have newPts : PositiveCone (p::labels) C S q := by
        obtain ⟨e,u,ep,us,un,ue⟩ := hS
        refine ⟨e,u,ep,us,un,?_⟩
        intro k
        change u p*C p k+evaluation labels C u k=_
        rw [us p notS,Int.zero_mul,Int.zero_add,ue]
      obtain ⟨i,hi,wi,inside⟩ :=
        (stellar_subdivision_cover (p::labels) C (List.nodup_cons.mpr ⟨fresh,nd⟩) S p
          List.mem_cons_self notS w wS wn positive d d0 main q).mp newPts
      let G := p::S.filter fun j => decide (j≠i)
      have gND : G.Nodup := List.nodup_cons.mpr ⟨fun h => notS (List.mem_filter.mp h).1,
        (T.distinct S sFace).filter _⟩
      refine ⟨G,⟨gND,S,sFace,?_ ,fun _ => active,i,wi,?_⟩,inside⟩
      · intro j hj ne
        exact (List.mem_filter.mp ((List.mem_cons.mp hj).resolve_left ne)).1
      · intro h
        have ne : i≠p := fun e => notS (e ▸ hi)
        have ban := (List.mem_filter.mp ((List.mem_cons.mp h).resolve_left ne)).2
        simp at ban
    · push_neg at active
      obtain ⟨j,jp,jMissing⟩ := active
      obtain ⟨e,u,ep,us,un,ue⟩ := hS
      exact ⟨S,⟨T.distinct S sFace,S,sFace,fun _ h _ => h,fun h => False.elim (notS h),j,jp,jMissing⟩,
        e,u,ep,us,un,fun k => by
          change u p*C p k+evaluation labels C u k=_
          rw [us p notS,Int.zero_mul,Int.zero_add,ue]⟩

end Papers.RadonSupport
