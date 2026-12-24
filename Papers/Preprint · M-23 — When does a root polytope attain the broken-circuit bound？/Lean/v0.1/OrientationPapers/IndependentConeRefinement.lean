import OrientationPapers.BasisConeRefinement

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit

variable {E : Type} [DecidableEq E]

private theorem cone_zero (C : E → Nat → Int) (B : List E) : InGeneratedCone C (fun _ => 0) B := by
  refine ⟨1,fun _ => 0,by decide,fun _ _ => rfl,fun _ => le_rfl,?_⟩
  intro k
  induction B <;> simp_all [evaluation]

theorem cone_column (C : E → Nat → Int) (B : List E) (nd : B.Nodup) (i : E) (hi : i∈B) :
    InGeneratedCone C (C i) B := by
  refine ⟨1,delta i 1,by decide,?_ ,?_ ,evaluation_single B nd C i hi 1⟩
  · intro j hj
    have ne : j≠i := fun h => hj (h.symm ▸ hi)
    simp [delta,ne]
  · intro j
    unfold delta
    split <;> omega

private theorem cone_scale (C : E → Nat → Int) (B : List E) (q : Nat → Int) (t : Int)
    (t0 : 0≤t) (h : InGeneratedCone C q B) : InGeneratedCone C (fun k => t*q k) B := by
  obtain ⟨d,v,p,vs,vn,eq⟩ := h
  refine ⟨d,fun j => t*v j,p,fun j hj => by simp [vs j hj],fun j => Int.mul_nonneg t0 (vn j),?_⟩
  intro k
  rw [scale_evaluation,eq]
  ac_rfl

private theorem cone_inv_scale (C : E → Nat → Int) (B : List E) (q : Nat → Int) (t : Int)
    (t0 : 0<t) (h : InGeneratedCone C (fun k => t*q k) B) : InGeneratedCone C q B := by
  obtain ⟨d,v,p,vs,vn,eq⟩ := h
  exact ⟨d*t,v,Int.mul_pos p t0,vs,vn,fun k => by rw [eq,Int.mul_assoc]⟩

private theorem cone_add (C : E → Nat → Int) (B : List E) (q r : Nat → Int)
    (hq : InGeneratedCone C q B) (hr : InGeneratedCone C r B) : InGeneratedCone C (fun k => q k+r k) B := by
  simpa [chartApproach] using approach_inside_cone C B q r hq hr 1

private theorem cone_evaluation (C : E → Nat → Int) (B U : List E)
    (v : E → Int) (vn : ∀ i, 0≤v i) (inside : ∀ j∈U, InGeneratedCone C (C j) B) :
    InGeneratedCone C (evaluation U C v) B := by
  induction U with
  | nil => exact cone_zero C B
  | cons i U ih =>
    exact cone_add C B _ _ (cone_scale C B _ _ (vn i) (inside i List.mem_cons_self))
      (ih (fun j hj => inside j (List.mem_cons_of_mem _ hj)))

/-- A subcone of an independent simplicial basis is a face:
if the sum of two points of the basis cone lies in that subcone,
then each summand lies there. -/
theorem simplicial_subcone_face (C : E → Nat → Int) (B S : List E)
    (nd : B.Nodup) (sn : S.Nodup) (ind : Independent B C B) (sub : ∀ i∈S, i∈B)
    (x y : Nat → Int) (xB : InGeneratedCone C x B) (yB : InGeneratedCone C y B)
    (sumS : InGeneratedCone C (fun k => x k+y k) S) :
    InGeneratedCone C x S ∧ InGeneratedCone C y S := by
  obtain ⟨a,v,ap,vs,vn,ve⟩ := xB
  obtain ⟨b,w,bp,ws,wn,we⟩ := yB
  obtain ⟨d,u,dp,us,un,ue⟩ := sumS
  have uB : Supported B u := fun j hj => us j (fun h => hj (sub j h))
  let xw (j : E) := b*v j-(-a)*w j
  let relation (j : E) := d*xw j-(a*b)*u j
  have relSupport : Supported B relation := by
    intro j hj
    simp [relation,xw,vs j hj,ws j hj,uB j hj]
  have each (k : Nat) : evaluation B C xw k=(a*b)*(x k+y k) := by
    rw [evaluation_combine,ve,we,Int.neg_mul,Int.sub_neg_eq_add,Int.mul_add]
    congr 1 <;> ac_rfl
  have null (k : Nat) : evaluation B C relation k=0 := by
    rw [evaluation_combine,each,← evaluation_extend_supported S B C u sn nd us sub,ue]
    have eq : d*(a*b*(x k+y k))=a*b*(d*(x k+y k)) := by ac_rfl
    rw [eq,Int.sub_self]
  have outside (j : E) (hj : j∉S) : v j=0 ∧ w j=0 := by
    have h := ind relation relSupport null j
    have zero : b*v j+a*w j=0 := by
      have t : d*(b*v j+a*w j)=0 := by simpa [relation,xw,us j hj,Int.neg_mul,Int.sub_neg_eq_add] using h
      exact (Int.mul_eq_zero.mp t).resolve_left (Int.ne_of_gt dp)
    have q₀ := Int.mul_nonneg bp.le (vn j)
    have q₁ := Int.mul_nonneg ap.le (wn j)
    exact ⟨(Int.mul_eq_zero.mp (by omega : b*v j=0)).resolve_left (Int.ne_of_gt bp),
      (Int.mul_eq_zero.mp (by omega : a*w j=0)).resolve_left (Int.ne_of_gt ap)⟩
  have vS : Supported S v := fun j hj => (outside j hj).1
  have wS : Supported S w := fun j hj => (outside j hj).2
  exact ⟨⟨a,v,ap,vS,vn,fun k => (evaluation_extend_supported S B C v sn nd vS sub k).trans (ve k)⟩,
    ⟨b,w,bp,wS,wn,fun k => (evaluation_extend_supported S B C w sn nd wS sub k).trans (we k)⟩⟩

/-- Intersect a constituent fan cone with the face of a basis cone
spanned by an independent subset. The intersection is a genuine
subface of the constituent cone. -/
theorem refine_supported_subcone {labels : List E} (C : E → Nat → Int)
    (T : SectionTriangulation labels C) (F B S : List E) (fFace : T.face F)
    (bn : B.Nodup) (sn : S.Nodup) (ind : Independent B C B) (sub : ∀ j∈S, j∈B)
    (within : ∀ q, InGeneratedCone C q F → InGeneratedCone C q B)
    (q : Nat → Int) (fromF : InGeneratedCone C q F) (fromS : InGeneratedCone C q S) :
    ∃ J, T.face J ∧ InGeneratedCone C q J ∧ ∀ q', InGeneratedCone C q' J → InGeneratedCone C q' S := by
  classical
  let J := F.filter fun j => decide (InGeneratedCone C (C j) S)
  have fDistinct := T.distinct F fFace
  have jDistinct : J.Nodup := fDistinct.filter _
  have jSub (i : E) (hi : i∈J) : i∈F := (List.mem_filter.mp hi).1
  have jCol (i : E) (hi : i∈J) : InGeneratedCone C (C i) S := of_decide_eq_true (List.mem_filter.mp hi).2
  have fCol (i : E) (hi : i∈F) : InGeneratedCone C (C i) B := within _ (cone_column C F fDistinct i hi)
  obtain ⟨d,v,dp,vs,vn,eq⟩ := fromF
  have supportJ : Supported J v := by
    intro a no
    by_cases fa : a∈F
    · by_contra nonzero
      have pos : 0<v a := lt_of_le_of_ne (vn a) (Ne.symm nonzero)
      have aCone := cone_scale C B (C a) (v a) pos.le (fCol a fa)
      let w (j : E) := v j-delta a (v a) j
      have wn (j : E) : 0≤w j := by
        by_cases h : j=a <;> simp [w,delta,h,vn]
      have otherCone := cone_evaluation C B F w wn fCol
      have combined : (fun k => v a*C a k+evaluation F C w k)=(fun k => d*q k) := by
        funext k
        have eq' := evaluation_combine F C v (delta a (v a)) 1 1 k
        simp only [Int.one_mul] at eq'
        change evaluation F C w k=_ at eq'
        rw [eq',eq,evaluation_single F fDistinct C a fa]
        omega
      have sumS : InGeneratedCone C (fun k => v a*C a k+evaluation F C w k) S := by
        rw [combined]
        exact cone_scale C S q d dp.le fromS
      have aS := (simplicial_subcone_face C B S bn sn ind sub _ _ aCone otherCone sumS).1
      exact no (List.mem_filter.mpr ⟨fa,decide_eq_true (cone_inv_scale C S (C a) (v a) pos aS)⟩)
    · exact vs a fa
  refine ⟨J,T.downward J F fFace jDistinct jSub,⟨d,v,dp,supportJ,vn,?_⟩,?_⟩
  · intro k
    exact (evaluation_extend_supported J F C v jDistinct fDistinct supportJ jSub k).trans (eq k)
  · rintro q' ⟨p,x,pp,xs,xn,h⟩
    apply cone_inv_scale C S q' p pp
    rw [← funext h]
    exact cone_evaluation C S J x xn jCol

end Papers.ConeIndicators
