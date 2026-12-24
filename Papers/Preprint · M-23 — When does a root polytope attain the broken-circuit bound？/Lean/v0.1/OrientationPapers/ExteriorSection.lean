import OrientationPapers.StellarSection
import OrientationPapers.SupportingWalls

namespace Papers.RadonSupport

open Papers.ExtremalRoot

variable {E : Type} [DecidableEq E]

def ExteriorFace {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (p : E) (walls : RationalCone Nat) (F : List E) : Prop :=
  F.Nodup ∧ ∃ S, T.face S ∧ (∀ j∈F, j≠p → j∈S) ∧
    (p∈F → ∃ f, VisibleFace walls (C p) f ∧ ∀ j∈S, f.apply (C j)=0)

private def stripApex (p : E) (v : E → Int) (j : E) : Int := if j=p then 0 else v j

private theorem strip_support (p : E) (v : E → Int) (F S : List E)
    (vs : Supported F v) (inside : ∀ j∈F, j≠p → j∈S) : Supported S (stripApex p v) := by
  intro j out
  by_cases eq : j=p
  · simp [stripApex,eq]
  · have no : j∉F := fun h => out (inside j h eq)
    simp [stripApex,eq,vs j no]

private theorem strip_point (labels : List E) (C : E → Nat → Int) (p : E) (fresh : p∉labels)
    (v : E → Int) (k : Nat) :
    evaluation (p::labels) C v k=v p*C p k+evaluation labels C (stripApex p v) k := by
  congr 1
  unfold evaluation
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have ne : j≠p := fun h => fresh (h ▸ hj)
  simp [stripApex,ne]

private theorem functional_evaluation (f : IntegralFunctional Nat) (C : E → Nat → Int)
    (L : List E) (v : E → Int) :
    f.apply (evaluation L C v)=(L.map fun j => v j*f.apply (C j)).sum := by
  induction L with
  | nil => exact f.zero
  | cons j L ih =>
    change f.apply (fun k => v j*C j k+evaluation L C v k)=v j*f.apply (C j)+_
    rw [f.add,f.scale,ih]

private theorem eval_terms_zero (L : List E) (v : E → Int) (zero : ∀ j∈L, v j=0) :
    (L.map v).sum=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [zero a List.mem_cons_self,ih (fun j hj => zero j (List.mem_cons_of_mem _ hj))]

private theorem wall_nonnegative (L : List E) (v : E → Int) (nonnegative : ∀ j∈L, 0≤v j) :
    0≤(L.map v).sum := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih => exact Int.add_nonneg (nonnegative j List.mem_cons_self)
      (ih (fun i hi => nonnegative i (List.mem_cons_of_mem _ hi)))

private theorem wall_zero_term (L : List E) (v : E → Int) (nonnegative : ∀ j∈L, 0≤v j)
    (zero : (L.map v).sum=0) (j : E) (hj : j∈L) : v j=0 := by
  induction L with
  | nil => simp at hj
  | cons a L ih =>
    have lower := wall_nonnegative L v (fun i hi => nonnegative i (List.mem_cons_of_mem _ hi))
    have head := nonnegative a List.mem_cons_self
    change v a+(L.map v).sum=0 at zero
    rcases List.mem_cons.mp hj with rfl | tail
    · omega
    · exact ih (fun i hi => nonnegative i (List.mem_cons_of_mem _ hi)) (by omega) tail

private theorem old_column_cone (labels : List E) (C : E → Nat → Int)
    (nd : labels.Nodup) (j : E) (hj : j∈labels) : PositiveCone labels C labels (C j) := by
  refine ⟨1,delta j 1,by decide,?_ ,?_ ,evaluation_single labels nd C j hj 1⟩
  · intro i hi
    have ne : i≠j := fun e => hi (e.symm ▸ hj)
    simp [delta,ne]
  · intro i
    unfold delta
    split <;> omega

/-- Joining an exterior point to the old triangulation on its
visible facets gives a compatible triangulation. The facet
inequality determines which apex coefficient can be larger;
applying that inequality on both sides forces equality. -/
noncomputable def exteriorSectionIn {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (walls : RationalCone Nat) (D : (Nat → Int) → Prop)
    (oldDomain : ∀ q, PositiveCone labels C labels q → D q)
    (newDomain : ∀ q, PositiveCone (p::labels) C (p::labels) q → D q)
    (closed : ∀ a b : Int, ∀ u v, D u → D v → D (fun i => a*u i+b*v i))
    (describes : ∀ q, D q → (ConeInside walls q ↔ PositiveCone labels C labels q)) :
    SectionTriangulation (p::labels) C := by
  classical
  have wallOld (f : IntegralFunctional Nat) (fMem : f∈walls) (j : E) (hj : j∈labels) :
      0≤f.apply (C j) := by
      have h := old_column_cone labels C nd j hj
      exact ((describes _ (oldDomain _ h)).mpr h) f fMem
  have vanishes (f : IntegralFunctional Nat) (v : E → Int) (S : List E)
      (vs : Supported S v) (flat : ∀ j∈S, f.apply (C j)=0) :
      f.apply (evaluation labels C v)=0 := by
    rw [functional_evaluation]
    apply eval_terms_zero
    intro j hj
    by_cases h : j∈S
    · rw [flat j h,Int.mul_zero]
    · rw [vs j h,Int.zero_mul]
  have nonneg (f : IntegralFunctional Nat) (fMem : f∈walls) (v : E → Int) (vn : ∀ j, 0≤v j) :
      0≤f.apply (evaluation labels C v) := by
    rw [functional_evaluation]
    exact wall_nonnegative labels _ (fun j hj => Int.mul_nonneg (vn j) (wallOld f fMem j hj))
  refine ⟨ExteriorFace T p walls,fun _ h => h.1,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rintro F ⟨_,S,hS,hF,_⟩ j hj
    by_cases e : j=p
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (T.inside S hS j (hF j hj e))
  · rintro F ⟨_,S,hS,hF,wall⟩ v vs vn
    let strip := stripApex p v
    have vv := strip_support p v F S vs hF
    have p0 : v p=0 := by
      by_cases inF : p∈F
      · obtain ⟨f,visible,flat⟩ := wall inF
        have eq : evaluation (p::labels) C v=(fun _ => 0) := funext vn
        have stripEq : evaluation (p::labels) C v=(fun k => v p*C p k+evaluation labels C strip k) :=
          funext (strip_point labels C p fresh v)
        have h := congrArg f.apply (stripEq.symm.trans eq)
        rw [f.add,f.scale,vanishes f strip S vv flat,f.zero,Int.add_zero] at h
        exact (Int.mul_eq_zero.mp h).resolve_right (Int.ne_of_lt visible.2)
      · exact vs p inF
    have zero (k : Nat) : evaluation labels C strip k=0 := by
      have h := strip_point labels C p fresh v k
      rwa [vn,p0,Int.zero_mul,Int.zero_add,eq_comm] at h
    have all := T.independent S hS strip vv zero
    intro j
    by_cases e : j=p
    · simpa [e] using p0
    · simpa [strip,stripApex,e] using all j
  · rintro F G ⟨_,S,sF,subF,wallF⟩ ⟨_,R,sG,subG,wallG⟩ fnd sub
    exact ⟨fnd,R,sG,fun j hj ne => subG j (sub j hj) ne,fun hp => wallG (sub p hp)⟩
  · rintro F G ⟨_,S,sF,subF,wallF⟩ ⟨_,R,sG,subG,wallG⟩ v u vs us vn un eq
    let l := stripApex p v
    let r := stripApex p u
    have ls := strip_support p v F S vs subF
    have rs := strip_support p u G R us subG
    have ln (j : E) : 0≤l j := by unfold l stripApex; split; exact le_rfl; exact vn j
    have rn (j : E) : 0≤r j := by unfold r stripApex; split; exact le_rfl; exact un j
    have compare (f : IntegralFunctional Nat) :
        v p*f.apply (C p)+f.apply (evaluation labels C l) =
          u p*f.apply (C p)+f.apply (evaluation labels C r) := by
      have e (k : Nat) := (strip_point labels C p fresh v k).symm.trans
        ((eq k).trans (strip_point labels C p fresh u k))
      simpa only [f.add,f.scale] using congrArg f.apply (funext e)
    have left : v p≤u p := by
      by_cases h : p∈F
      · obtain ⟨f,vis,flat⟩ := wallF h
        have comp := compare f
        rw [vanishes f l S ls flat,Int.add_zero] at comp
        have rhs := nonneg f vis.1 r rn
        by_contra! less
        have prod := Int.mul_lt_mul_of_neg_right less vis.2
        omega
      · rw [vs p h]; exact un p
    have right : u p≤v p := by
      by_cases h : p∈G
      · obtain ⟨f,vis,flat⟩ := wallG h
        have comp := compare f
        rw [vanishes f r R rs flat,Int.add_zero] at comp
        have lhs := nonneg f vis.1 l ln
        by_contra! less
        have prod := Int.mul_lt_mul_of_neg_right less vis.2
        omega
      · rw [us p h]; exact vn p
    have apex := le_antisymm left right
    have contour (k : Nat) : evaluation labels C l k=evaluation labels C r k := by
      have e := eq k
      rw [strip_point labels C p fresh v,strip_point labels C p fresh u,apex] at e
      omega
    have tails := T.intersection S R sF sG l r ls rs ln rn contour
    funext j
    by_cases h : j=p
    · simpa [h] using apex
    · simpa [l,r,stripApex,h] using congrFun tails j
  · intro q hq
    have qD := newDomain q hq
    have pD := newDomain (C p) (old_column_cone (p::labels) C
      (List.nodup_cons.mpr ⟨fresh,nd⟩) p List.mem_cons_self)
    obtain ⟨d,v,dp,vs,vn,ve⟩ := hq
    let u := stripApex p v
    have old : PositiveCone labels C labels (evaluation labels C u) := by
      refine ⟨1,u,by decide,?_ ,?_ ,by simp⟩
      · intro j out
        by_cases h : j=p
        · simp [u,stripApex,h]
        · simp [u,stripApex,h,vs j (fun hj => (List.mem_cons.mp hj).elim h out)]
      · intro j
        unfold u stripApex
        split
        · exact le_rfl
        · exact vn j
    have adjoin (k : Nat) : d*q k=v p*C p k+1*evaluation labels C u k := by
      rw [← ve k,strip_point labels C p fresh v k,Int.one_mul]
    have uD := oldDomain _ old
    rcases cone_adjoin_visible_in walls (C p) q D pD closed
        ⟨v p,1,d,vn p,by decide,dp,_,uD,(describes _ uD).mpr old,adjoin⟩ with h | h
    · obtain ⟨S,sFace,e,x,ep,xs,xn,xe⟩ := T.covers q ((describes _ qD).mp h)
      have pOut : p∉S := fun hp => fresh (T.inside S sFace p hp)
      refine ⟨S,⟨T.distinct S sFace,S,sFace,fun _ h _ => h,fun hp => False.elim (pOut hp)⟩,
        e,x,ep,xs,xn,?_⟩
      intro k
      change x p*C p k+evaluation labels C x k=e*q k
      rw [xs p pOut,Int.zero_mul,Int.zero_add,xe]
    · obtain ⟨f,vis,a,b,d,a0,b0,d0,y,yD,inside,flat,right⟩ := h
      obtain ⟨S,hS,e,w,e0,ws,wn,we⟩ := T.covers y ((describes _ yD).mp inside)
      let G := S.filter fun j => decide (f.apply (C j)=0)
      have gND : G.Nodup := (T.distinct S hS).filter _
      have gSub (j : E) (hj : j∈G) : j∈S := (List.mem_filter.mp hj).1
      have onWall (j : E) (hj : j∈G) : f.apply (C j)=0 := of_decide_eq_true (List.mem_filter.mp hj).2
      have gFace := T.downward G S hS gND gSub
      have eval0 : (labels.map fun j => w j*f.apply (C j)).sum=0 := by
        have he := congrArg f.apply (funext we)
        rw [functional_evaluation,f.scale,flat,Int.mul_zero] at he
        exact he
      have wG : Supported G w := by
        intro j hj
        by_cases inS : j∈S
        · have jl := T.inside S hS j inS
          have product := wall_zero_term labels (fun i => w i*f.apply (C i))
            (fun i hi => Int.mul_nonneg (wn i) (wallOld f vis.1 i hi)) eval0 j jl
          exact (Int.mul_eq_zero.mp product).resolve_right (fun hf => hj (List.mem_filter.mpr ⟨inS,decide_eq_true hf⟩))
        · exact ws j inS
      have pG : p∉G := fun h => fresh (T.inside G gFace p h)
      let z (j : E) := if j=p then e*a else b*w j
      have shared (k : Nat) : evaluation labels C z k=b*evaluation labels C w k := by
        rw [← scale_evaluation]
        unfold evaluation
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have ne : j≠p := fun e => fresh (e ▸ hj)
        simp [z,ne]
      refine ⟨p::G,⟨List.nodup_cons.mpr ⟨pG,gND⟩,G,gFace,?_ ,fun _ => ⟨f,vis,onWall⟩⟩,
        e*d,z,Int.mul_pos e0 d0,?_ ,?_ ,?_⟩
      · intro j jG ne
        exact (List.mem_cons.mp jG).resolve_left ne
      · intro j hj
        have ne : j≠p := fun e => hj (List.mem_cons.mpr (.inl e))
        have outG : j∉G := fun g => hj (List.mem_cons_of_mem _ g)
        simp [z,ne,wG j outG]
      · intro j
        unfold z
        split
        · exact Int.mul_nonneg e0.le a0
        · exact Int.mul_nonneg b0 (wn j)
      · intro k
        change z p*C p k+evaluation labels C z k=e*d*q k
        rw [shared,we,Int.mul_assoc,right,Int.mul_add]
        simp only [z,if_pos rfl]
        congr 1 <;> ac_rfl

noncomputable def exteriorSection {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (walls : RationalCone Nat)
    (describes : ∀ q, ConeInside walls q ↔ PositiveCone labels C labels q) :
    SectionTriangulation (p::labels) C :=
  exteriorSectionIn T nd p fresh walls (fun _ => True) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun q _ => describes q)

theorem positiveCone_finiteCoordinates {L : List E} {C : E → Nat → Int}
    (d : ℕ) (col : ∀ e∈L, Papers.RationalLift.FiniteCoordinates d (C e)) {q : Nat → Int}
    (hq : PositiveCone L C L q) : Papers.RationalLift.FiniteCoordinates d q := by
  obtain ⟨a,v,a0,_,_,eq⟩ := hq
  intro k hk
  have z := Papers.RationalLift.evaluation_finiteCoordinates L C d col v k hk
  rw [eq k] at z
  exact (Int.mul_eq_zero.mp z).resolve_left (Int.ne_of_gt a0)

noncomputable def finiteExteriorSection {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (d : ℕ) (col : ∀ e∈p::labels, Papers.RationalLift.FiniteCoordinates d (C e)) :
    SectionTriangulation (p::labels) C :=
  exteriorSectionIn T nd p fresh (Papers.RationalLift.columnWalls labels C d)
    (Papers.RationalLift.FiniteCoordinates d)
    (fun _ => positiveCone_finiteCoordinates d (fun e he => col e (List.mem_cons_of_mem _ he)))
    (fun _ => positiveCone_finiteCoordinates d col)
    (by intro a b u v uD vD i hi; simp [uD i hi,vD i hi])
    (Papers.RationalLift.columnWalls_iff labels C d nd
      (fun e he => col e (List.mem_cons_of_mem _ he)))

theorem finiteExteriorSection_preserves {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (d : ℕ) (col : ∀ e∈p::labels, Papers.RationalLift.FiniteCoordinates d (C e))
    (S : List E) (hS : T.face S) : (finiteExteriorSection T nd p fresh d col).face S := by
  exact ⟨T.distinct S hS,S,hS,fun _ h _ => h,fun hp => False.elim (fresh (T.inside S hS p hp))⟩

theorem finiteExteriorSection_apex {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (d : ℕ) (col : ∀ e∈p::labels, Papers.RationalLift.FiniteCoordinates d (C e))
    (outside : ¬ PositiveCone labels C labels (C p)) : (finiteExteriorSection T nd p fresh d col).face [p] := by
  have zero : PositiveCone labels C labels (fun _ => 0) := by
    refine ⟨1,fun _ => 0,by decide,fun _ _ => rfl,fun _ => le_rfl,?_⟩
    intro k
    induction labels <;> simp_all [evaluation]
  obtain ⟨S,sFace,_⟩ := T.covers _ zero
  have empty := T.downward [] S sFace (by simp) (by simp)
  have no : ¬ ConeInside (Papers.RationalLift.columnWalls labels C d) (C p) := fun h => outside
    ((Papers.RationalLift.columnWalls_iff labels C d nd
      (fun e he => col e (List.mem_cons_of_mem _ he)) (C p) (col p List.mem_cons_self)).mp h)
  have wall : ∃ f, VisibleFace (Papers.RationalLift.columnWalls labels C d) (C p) f := by
    by_contra! contra
    exact no (fun f hf => contra f hf)
  obtain ⟨f,hf⟩ := wall
  refine ⟨by simp,[],empty,?_ ,fun _ => ⟨f,hf,by simp⟩⟩
  intro j hj ne
  exact (ne (List.mem_singleton.mp hj)).elim

/-- Old faces are retained under exterior insertion. -/
theorem exteriorSection_preserves {labels : List E} {C : E → Nat → Int}
    (T : SectionTriangulation labels C) (nd : labels.Nodup) (p : E) (fresh : p∉labels)
    (walls : RationalCone Nat)
    (describes : ∀ q, ConeInside walls q ↔ PositiveCone labels C labels q)
    (S : List E) (hS : T.face S) : (exteriorSection T nd p fresh walls describes).face S := by
  exact ⟨T.distinct S hS,S,hS,fun _ h _ => h,fun hp => False.elim (fresh (T.inside S hS p hp))⟩

end Papers.RadonSupport
