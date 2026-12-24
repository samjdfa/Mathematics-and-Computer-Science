import OrientationPapers.ExteriorSection

namespace Papers.RadonSupport

open Papers.ConeIndicators
open Papers.RationalLift

variable {E : Type} [DecidableEq E] {C : E → Nat → Int}

private theorem restrict_cone {L F : List E} (lND : L.Nodup) (fND : F.Nodup)
    (sub : ∀ i∈F, i∈L) (q : Nat → Int) :
    PositiveCone L C F q ↔ PositiveCone F C F q := by
  have eval (a : E → Int) (hs : Supported F a) (k : Nat) :=
    evaluation_extend_supported F L C a fND lND hs sub k
  constructor
  · rintro ⟨d,a,dp,hs,hn,h⟩
    exact ⟨d,a,dp,hs,hn,fun k => (eval a hs k).trans (h k)⟩
  · rintro ⟨d,a,dp,hs,hn,h⟩
    exact ⟨d,a,dp,hs,hn,fun k => (eval a hs k).symm.trans (h k)⟩

/-- Cover a specified cone by faces contained in that cone. -/
def CoversSubcone {L : List E} (T : SectionTriangulation L C) (B : List E) : Prop :=
  ∀ q, PositiveCone B C B q →
    ∃ F, T.face F ∧ PositiveCone F C F q ∧ ∀ y, PositiveCone F C F y → PositiveCone B C B y

theorem CoversSubcone.trans {L M : List E} {T : SectionTriangulation L C}
    {U : SectionTriangulation M C} {B : List E} (h : CoversSubcone T B)
    (next : ∀ F, T.face F → CoversSubcone U F) : CoversSubcone U B := by
  intro q qB
  obtain ⟨F,hF,qF,local⟩ := h q qB
  obtain ⟨G,hG,qG,sub⟩ := next F hF q qF
  exact ⟨G,hG,qG,fun y hy => local y (sub y hy)⟩

noncomputable def simplexSection (B : List E) (bn : B.Nodup) (ind : Independent B C B) :
    SectionTriangulation B C where
  face := fun F => F.Nodup ∧ ∀ i∈F, i∈B
  distinct := fun _ h => h.1
  inside := fun _ h => h.2
  independent := fun _ h w ws zero => ind w (fun j hj => ws j (fun jF => hj (h.2 j jF))) zero
  downward := fun _ _ h sn sub => ⟨sn,fun j hj => h.2 j (sub j hj)⟩
  intersection := by
    intro F G hF hG a b asup bsup _ _ eq
    let v (i : E) := a i-b i
    have vs : Supported B v := by
      intro j hj
      simp [v,asup j (fun jf => hj (hF.2 j jf)),bsup j (fun jg => hj (hG.2 j jg))]
    have zero (k : Nat) : evaluation B C v k=0 := by
      have h := evaluation_combine B C a b 1 1 k
      simpa [v,eq k] using h
    funext i
    exact Int.sub_eq_zero.mp (ind v vs zero i)
  covers := fun q h => ⟨B,⟨bn,fun _ h => h⟩,h⟩

private theorem stellar_covers_old {L : List E} (T : SectionTriangulation L C) (nd : L.Nodup)
    (p : E) (fresh : p∉L) (A : List E) (faceA : T.face A) (w : E → Int) (a : Int) (ap : 0<a)
    (ws : Supported A w) (wn : ∀ j, 0≤w j) (positive : ∃ j, 0<w j)
    (eq : ∀ k, evaluation L C w k=a*C p k) (F : List E) (fFace : T.face F) :
    CoversSubcone (stellarSection T nd p fresh A faceA w a ap ws wn positive eq) F := by
  classical
  intro q qF
  let M := p::L
  have mn : M.Nodup := List.nodup_cons.mpr ⟨fresh,nd⟩
  have fn := T.distinct F fFace
  have fsub (j : E) (hj : j∈F) : j∈M := List.mem_cons_of_mem _ (T.inside F fFace j hj)
  have pF : p∉F := fun h => fresh (T.inside F fFace p h)
  have wp : w p=0 := ws p (fun h => fresh (T.inside A faceA p h))
  have liftEq (k : Nat) : evaluation M C w k=a*C p k := by
    change w p*C p k+evaluation L C w k=_
    rw [wp,Int.zero_mul,Int.zero_add,eq]
  by_cases active : ∀ j, 0<w j → j∈F
  · have wF : Supported F w := fun j out => le_antisymm
      (le_of_not_gt (fun pos => out (active j pos))) (wn j)
    have lift (x : Nat → Int) := stellar_subdivision_cover M C mn F p List.mem_cons_self
      pF w wF wn positive a ap liftEq x
    obtain ⟨i,hi,hpos,qG⟩ := (lift q).mp ((restrict_cone mn fn fsub q).mpr qF)
    let G := p::F.filter fun j => decide (j≠i)
    have gn : G.Nodup := List.nodup_cons.mpr ⟨fun h => pF (List.mem_filter.mp h).1,fn.filter _⟩
    have gsub (j : E) (hj : j∈G) : j∈M := by
      rcases List.mem_cons.mp hj with rfl | h
      · exact List.mem_cons_self
      · exact fsub j (List.mem_filter.mp h).1
    have faceG : (stellarSection T nd p fresh A faceA w a ap ws wn positive eq).face G := by
      refine ⟨gn,F,fFace,?_ ,fun _ => active,i,hpos,?_⟩
      · intro j hj ne
        exact (List.mem_filter.mp ((List.mem_cons.mp hj).resolve_left ne)).1
      · intro h
        have ip : i≠p := fun e => pF (e ▸ hi)
        have fail := (List.mem_filter.mp ((List.mem_cons.mp h).resolve_left ip)).2
        simpa using fail
    refine ⟨G,faceG,(restrict_cone mn gn gsub q).mp qG,?_⟩
    intro y yG
    exact (restrict_cone mn fn fsub y).mp
      ((lift y).mpr ⟨i,hi,hpos,(restrict_cone mn gn gsub y).mpr yG⟩)
  · push_neg at active
    obtain ⟨i,hi,no⟩ := active
    refine ⟨F,?_ ,qF,fun _ h => h⟩
    exact ⟨fn,F,fFace,fun _ hj _ => hj,fun h => (pF h).elim,i,hi,no⟩

private theorem stellar_usesAll {L : List E} (T : SectionTriangulation L C) (nd : L.Nodup)
    (p : E) (fresh : p∉L) (A : List E) (faceA : T.face A) (w : E → Int) (a : Int) (ap : 0<a)
    (ws : Supported A w) (wn : ∀ j, 0≤w j) (positive : ∃ j, 0<w j)
    (eq : ∀ k, evaluation L C w k=a*C p k)
    (norm : ∀ j∈p::L, C j 0=1) (distinct : ∀ i∈p::L, ∀ j∈p::L, C i=C j → i=j)
    (all : UsesAll T) : UsesAll (stellarSection T nd p fresh A faceA w a ap ws wn positive eq) := by
  have wp : w p=0 := ws p (fun h => fresh (T.inside A faceA p h))
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · obtain ⟨i,hi⟩ := positive
    have ip : i≠p := fun h => (Int.ne_of_gt hi) (h.symm ▸ wp)
    exact ⟨by simp,A,faceA,
      fun j hj ne => (ne (List.mem_singleton.mp hj)).elim,
      fun _ j h => by by_contra no; exact (Int.ne_of_gt h) (ws j no),
      i,hi,fun h => ip (List.mem_singleton.mp h)⟩
  · have other : ∃ i, 0<w i ∧ i≠j := by
      by_contra! h
      have wEq : w=delta j (w j) := by
        funext i
        by_cases ij : i=j
        · simp [ij,delta]
        · have z : w i=0 := le_antisymm (le_of_not_gt (fun p => ij (h i p))) (wn i)
          simp [z,delta,ij]
      have scaled (k : Nat) : w j*C j k=a*C p k := by
        simpa only [wEq,evaluation_single L nd C j hj] using eq k
      have jN := norm j (List.mem_cons_of_mem _ hj)
      have pN := norm p List.mem_cons_self
      have wa : w j=a := by simpa [jN,pN] using scaled 0
      have same : C j=C p := by
        funext k
        have e := scaled k
        rw [wa] at e
        have h : a*(C j k-C p k)=0 := by rw [Int.mul_sub,e,Int.sub_self]
        exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h).resolve_left (Int.ne_of_gt ap))
      exact fresh ((distinct j (List.mem_cons_of_mem _ hj) p List.mem_cons_self same) ▸ hj)
    obtain ⟨i,hi,ne⟩ := other
    have pj : p≠j := fun h => fresh (h.symm ▸ hj)
    refine ⟨by simp,[j],all j hj,fun _ h _ => h,?_ ,i,hi,?_⟩
    · intro h
      exact (pj (List.mem_singleton.mp h)).elim
    · intro h
      exact ne (List.mem_singleton.mp h)

/-- Insert one point while retaining every former simplex as a
union of new simplices, including when insertion is on a proper face. -/
theorem section_insert {L : List E} (T : SectionTriangulation L C) (nd : L.Nodup)
    (p : E) (fresh : p∉L) (d : Nat)
    (col : ∀ i∈p::L, FiniteCoordinates d (C i))
    (norm : ∀ i∈p::L, C i 0=1) (distinct : ∀ i∈p::L, ∀ j∈p::L, C i=C j → i=j)
    (all : UsesAll T) :
    ∃ U : SectionTriangulation (p::L) C, UsesAll U ∧ ∀ F, T.face F → CoversSubcone U F := by
  classical
  by_cases inside : PositiveCone L C L (C p)
  · obtain ⟨A,hA,a,w,ap,ws,wn,eq⟩ := T.covers (C p) inside
    have pos : ∃ j, 0<w j := by
      by_contra! h
      have zero (j : E) : w j=0 := le_antisymm (h j) (wn j)
      have hit := eq 0
      simp [evaluation,zero,norm p List.mem_cons_self] at hit
      exact (Int.ne_of_gt ap) hit.symm
    exact ⟨stellarSection T nd p fresh A hA w a ap ws wn pos eq,
      stellar_usesAll T nd p fresh A hA w a ap ws wn pos eq norm distinct all,
      stellar_covers_old T nd p fresh A hA w a ap ws wn pos eq⟩
  · let U := finiteExteriorSection T nd p fresh d col
    have keep := finiteExteriorSection_preserves T nd p fresh d col
    refine ⟨U,?_ ,fun F hF q qF => ⟨F,keep F hF,qF,fun _ h => h⟩⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact finiteExteriorSection_apex T nd p fresh d col inside
    · exact keep [j] (all j hj)

private theorem extend_section (R L B : List E) (T : SectionTriangulation L C)
    (nd : (R++L).Nodup) (d : Nat) (col : ∀ j∈R++L, FiniteCoordinates d (C j))
    (norm : ∀ j∈R++L, C j 0=1)
    (distinct : ∀ i∈R++L, ∀ j∈R++L, C i=C j → i=j)
    (all : UsesAll T) (base : CoversSubcone T B) :
    ∃ U : SectionTriangulation (R++L) C, UsesAll U ∧ CoversSubcone U B := by
  induction R with
  | nil => exact ⟨T,all,base⟩
  | cons p R ih =>
    obtain ⟨fresh,tailND⟩ := List.nodup_cons.mp nd
    have sub (j : E) (h : j∈R++L) : j∈(p::R)++L := List.mem_cons_of_mem _ h
    obtain ⟨S,sFull,old⟩ := ih tailND (fun j hj => col j (sub j hj))
      (fun j hj => norm j (sub j hj)) (fun i hi j hj => distinct i (sub i hi) j (sub j hj))
    obtain ⟨U,uFull,step⟩ := section_insert S tailND p fresh d col norm distinct sFull
    exact ⟨U,uFull,old.trans step⟩

/-- Replace a nodup listing by another listing of the same ground.
The face family and all of its local cones are independent of the listing. -/
noncomputable def relabelSection {L M : List E} (T : SectionTriangulation L C)
    (ln : L.Nodup) (mn : M.Nodup) (same : ∀ j, j∈L ↔ j∈M) : SectionTriangulation M C where
  face := T.face
  distinct := T.distinct
  inside := fun F hf j hj => (same j).mp (T.inside F hf j hj)
  downward := T.downward
  independent := by
    intro F hf w ws zero
    have wl : Supported L w := fun j h => ws j (fun hj => h (T.inside F hf j hj))
    exact T.independent F hf w ws (fun k =>
      (evaluation_extend_supported L M C w ln mn wl (fun j hj => (same j).mp hj) k).trans (zero k))
  intersection := by
    intro F G hf hg v w vs ws vn wn eq
    have vl : Supported L v := fun j h => vs j (fun hj => h (T.inside F hf j hj))
    have wl : Supported L w := fun j h => ws j (fun hj => h (T.inside G hg j hj))
    have eval (u : E → Int) (us : Supported L u) (k : ℕ) :=
      evaluation_extend_supported L M C u ln mn us (fun j hj => (same j).mp hj) k
    exact T.intersection F G hf hg v w vs ws vn wn
      (fun k => (eval v vl k).trans ((eq k).trans (eval w wl k).symm))
  covers := by
    intro q qM
    obtain ⟨d,v,dp,vs,vn,eq⟩ := qM
    have vl : Supported L v := fun j h => vs j (fun hm => h ((same j).mpr hm))
    have sub (j : E) (h : j∈L) := (same j).mp h
    obtain ⟨F,hF,a,w,ap,ws,wn,he⟩ := T.covers q
      ⟨d,v,dp,vl,vn,fun k => (evaluation_extend_supported L M C v ln mn vl sub k).trans (eq k)⟩
    have wl : Supported L w := fun j h => ws j (fun hj => h (T.inside F hF j hj))
    exact ⟨F,hF,a,w,ap,ws,wn,fun k =>
      (evaluation_extend_supported L M C w ln mn wl sub k).symm.trans (he k)⟩

/-- Every independent simplex is a union of simplices in some
full-use triangulation of the entire finite section. -/
theorem section_refining_simplex {L : List E} (ln : L.Nodup) (d : Nat)
    (col : ∀ i∈L, FiniteCoordinates d (C i))
    (norm : ∀ i∈L, C i 0=1) (distinct : ∀ i∈L, ∀ j∈L, C i=C j → i=j)
    (B : List E) (bn : B.Nodup) (sub : ∀ i∈B, i∈L) (ind : Independent B C B) :
    ∃ U : SectionTriangulation L C, UsesAll U ∧ CoversSubcone U B := by
  classical
  let R := L.filter fun j => decide (j∉B)
  have memSame (j : E) : j∈R++B ↔ j∈L := by
    by_cases jb : j∈B
    · simp [jb,sub j jb]
    · simp [R,jb]
  have nd : (R++B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ln.filter _,bn,?_⟩
    intro j hr hb
    exact (of_decide_eq_true (List.mem_filter.mp hr).2 : j∉B) hb
  let start := simplexSection B bn ind
  have startAll : UsesAll start := fun j hj => ⟨by simp,fun i hi => (List.mem_singleton.mp hi).symm ▸ hj⟩
  have startCover : CoversSubcone start B :=
    fun q h => ⟨B,⟨bn,fun _ hb => hb⟩,h,fun _ h => h⟩
  obtain ⟨U,all,cover⟩ := extend_section R B B start nd d
    (fun j h => col j ((memSame j).mp h)) (fun j h => norm j ((memSame j).mp h))
    (fun i hi j hj => distinct i ((memSame i).mp hi) j ((memSame j).mp hj)) startAll startCover
  exact ⟨relabelSection U nd ln memSame,fun j hj => all j ((memSame j).mpr hj),cover⟩

/-- A unique full-use triangulation refines all independent cones
and therefore contains the Radon point of every circuit. -/
theorem unique_section_radon {L : List E} (ln : L.Nodup) (d : Nat)
    (col : ∀ i∈L, FiniteCoordinates d (C i))
    (norm : ∀ i∈L, C i 0=1) (distinct : ∀ i∈L, ∀ j∈L, C i=C j → i=j)
    (T : SectionTriangulation L C) (all : UsesAll T)
    (isUnique : ∀ U : SectionTriangulation L C, UsesAll U → ∀ F, U.face F ↔ T.face F) :
    RadonClosed L C := by
  classical
  apply radon_closed_of_refinement ln norm T
  intro S sub ind q qS
  let B := L.filter fun j => decide (j∈S)
  have bn : B.Nodup := ln.filter _
  have equiv (j : E) : j∈B ↔ j∈S := by
    simp [B,show (j∈L ∧ j∈S) ↔ j∈S from ⟨And.right,fun h => ⟨sub j h,h⟩⟩]
  have bsub (j : E) (hj : j∈B) : j∈L := (List.mem_filter.mp hj).1
  have indB : Independent B C B := by
    intro w ws he
    exact ind w (fun j hj => ws j (fun h => hj ((equiv j).mp h)))
      (fun k => (evaluation_extend_supported B L C w bn ln ws bsub k).symm.trans (he k))
  have qB : PositiveCone L C B q := by
    obtain ⟨a,w,ap,ws,wn,eq⟩ := qS
    exact ⟨a,w,ap,fun j hj => ws j (fun h => hj ((equiv j).mpr h)),wn,eq⟩
  obtain ⟨U,uAll,cover⟩ := section_refining_simplex ln d col norm distinct B bn bsub indB
  obtain ⟨F,hF,hq,hsub⟩ := cover q ((restrict_cone ln bn bsub q).mp qB)
  have tFace := (isUnique U uAll F).mp hF
  have faceCone (y : Nat → Int) := restrict_cone ln (T.distinct F tFace) (T.inside F tFace) y
  refine ⟨F,tFace,(faceCone q).mpr hq,?_⟩
  intro y hy
  obtain ⟨a,w,ap,ws,wn,eq⟩ := (restrict_cone ln bn bsub y).mpr (hsub y ((faceCone y).mp hy))
  exact ⟨a,w,ap,fun j hj => ws j (fun h => hj ((equiv j).mp h)),wn,eq⟩

end Papers.RadonSupport
