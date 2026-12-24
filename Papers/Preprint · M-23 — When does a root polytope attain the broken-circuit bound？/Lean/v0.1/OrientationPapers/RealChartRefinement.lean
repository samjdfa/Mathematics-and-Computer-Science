import OrientationPapers.RealFanTopCount

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.ConeIndicators
  Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

def GenericRealPoint (C : Fin n → Coord) (q : Coord) : Prop :=
  ∀ F : Finset (Fin n), F.card<d → q∉realSpanSpace C F

theorem generic_excludes_small_cone {C : Fin n → Coord} {q : Coord} (gen : GenericRealPoint C q)
    (F : Finset (Fin n)) (len : F.card<d) : ¬InCone C F q :=
  fun ⟨v,hv,eq⟩ => gen F len ((inRealSpan_iff C F q).mp ⟨v,hv.1,eq⟩)

theorem cone_add_scaled {C : Fin n → Coord} {S : Finset (Fin n)} {q r : Coord}
    (a : ℝ) (a0 : 0≤a) (hq : InCone C S q) (hr : InCone C S r) :
    InCone C S (q+a • r) := by
  obtain ⟨v,vp,ve⟩ := hq
  obtain ⟨w,wp,we⟩ := hr
  refine ⟨v+a • w,⟨(support_added _ _).trans (Finset.union_subset vp.1 ((support_scaled _ _).trans wp.1)),
    fun j => add_nonneg (vp.2 j) (mul_nonneg a0 (wp.2 j))⟩,?_⟩
  rw [map_add,map_smul,ve,we]

private theorem finite_negative_window (q r : Coord) (L : List (Module.Dual ℝ Coord))
    (h : ∀ f∈L, f q<0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t, 0≤t → t<δ → ∀ f∈L, f (q+t • r)<0 := by
  induction L with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons f L ih =>
    obtain ⟨δ,pos,keep⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have base := h f List.mem_cons_self
    let ε := -f q/(|f r|+1)
    have en : 0<|f r|+1 := by linarith [abs_nonneg (f r)]
    have ep : 0<ε := div_pos (neg_pos.mpr base) en
    refine ⟨min δ ε,lt_min pos ep,?_⟩
    intro t t0 ht g hg
    rcases List.mem_cons.mp hg with rfl | tail
    · have lt := (lt_div_iff₀ en).mp (ht.trans_le (min_le_right _ _))
      have up := mul_le_mul_of_nonneg_left (le_abs_self (g r)) t0
      have abs := abs_nonneg (g r)
      rw [map_add,map_smul,smul_eq_mul]
      nlinarith
    · exact keep t t0 (ht.trans_le (min_le_left _ _)) g tail

private theorem finite_root_window (L : List ℝ) (δ : ℝ) (pos : 0<δ) :
    ∃ t, 0<t ∧ t<δ ∧ t∉L := by
  induction L generalizing δ with
  | nil => exact ⟨δ/2,by linarith,by linarith,by simp⟩
  | cons a L ih =>
    by_cases h : 0<a
    · obtain ⟨t,tp,ta,miss⟩ := ih (min a δ) (lt_min h pos)
      exact ⟨t,tp,ta.trans_le (min_le_right _ _),by
        simp [miss,ne_of_lt (ta.trans_le (min_le_left _ _))]⟩
    · obtain ⟨t,tp,td,miss⟩ := ih δ pos
      refine ⟨t,tp,td,?_⟩
      have ne : t≠a := fun e => h (e ▸ tp)
      simp [miss,ne]

/-- Move a small positive distance along a generic direction,
preserving any finite set of strict wall inequalities. Each
proper span rules out at most one step length. -/
theorem generic_perturbation (C : Fin n → Coord) (q r : Coord) (gr : GenericRealPoint C r)
    (walls : List (Module.Dual ℝ Coord)) (negative : ∀ f∈walls, f q<0) :
    ∃ t : ℝ, 0<t ∧ GenericRealPoint C (q+t • r) ∧ ∀ f∈walls, f (q+t • r)<0 := by
  classical
  let D := (Finset.univ : Finset (Finset (Fin n))).filter (fun F => F.card<d)
  have split (F : {F : Finset (Fin n) // F∈D}) :
      ∃ f : Module.Dual ℝ Coord, (∀ v∈realSpanSpace C F.val, f v=0) ∧ f r≠0 :=
    separates_subspace (realSpanSpace C F.val) r (gr F.val (Finset.mem_filter.mp F.property).2)
  choose sep vanishes speed using split
  let roots := D.attach.toList.map fun F => -(sep F q)/(sep F r)
  obtain ⟨δ,dp,window⟩ := finite_negative_window q r walls negative
  obtain ⟨t,tp,td,out⟩ := finite_root_window roots δ dp
  refine ⟨t,tp,?_ ,window t tp.le td⟩
  intro F small span
  let f : {F : Finset (Fin n) // F∈D} := ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩⟩
  have e := vanishes f (q+t • r) span
  rw [map_add,map_smul,smul_eq_mul] at e
  have eq : t= -(sep f q)/(sep f r) := (eq_div_iff (speed f)).mpr (by linarith)
  exact out (eq.symm ▸ List.mem_map.mpr ⟨f,by simp, rfl⟩)

private theorem generic_in_full_support {C : Fin n → Coord} {F : Finset (Fin n)} {q : Coord}
    (gen : GenericRealPoint C q) (rank : F.card=d) (w : Fin n → ℝ)
    (wF : NonnegativeOn F w) (eq : combination C w=q) :
    ∀ j∈F, 0<w j := by
  intro j hj
  by_contra! h
  have w0 := le_antisymm h (wF.2 j)
  have small : (F.erase j).card<d := by
    have nonempty := Finset.card_pos.mpr ⟨j,hj⟩
    rw [Finset.card_erase_of_mem hj]
    omega
  have support : weightSupport w⊆F.erase j := fun i hi =>
    Finset.mem_erase.mpr ⟨fun e => (mem_weightSupport _ _).mp hi (e.symm ▸ w0),wF.1 hi⟩
  exact generic_excludes_small_cone gen _ small ⟨w,⟨support,wF.2⟩,eq⟩

theorem generic_top_unique {C : Fin n → Coord} (T : RealTriangulation C)
    (q : Coord) (gen : GenericRealPoint C q) (F G : Finset (Fin n))
    (fF : T.face F) (gF : T.face G) (rankF : F.card=d) (rankG : G.card=d)
    (qF : InCone C F q) (qG : InCone C G q) : F=G := by
  obtain ⟨a,ha,ea⟩ := qF
  obtain ⟨b,hb,eb⟩ := qG
  have same := T.intersection F G fF gF a b ha hb (ea.trans eb.symm)
  have incl : F⊆G := fun j hj =>
    hb.1 ((mem_weightSupport _ _).mpr (same ▸ ne_of_gt (generic_in_full_support gen rankF a ha ea _ hj)))
  exact Finset.eq_of_subset_of_card_le incl (by omega)

theorem real_fan_top_cover {C : Fin n → Coord} (T : RealTriangulation C)
    (q : Coord) (generic : GenericRealPoint C q) (inside : InCone C Finset.univ q) :
    ∃ F, T.face F ∧ F.card=d ∧ InCone C F q := by
  obtain ⟨F,hF,mem⟩ := T.covers q inside
  have small : F.card≤d := by
    have h := Submodule.finrank_mono (show realSpanSpace C F≤⊤ from le_top)
    rw [real_span_rank_eq C F (T.independent F hF),Submodule.finrank_top,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    exact h
  exact ⟨F,hF,le_antisymm small (by by_contra! smaller; exact generic_excludes_small_cone generic F smaller mem),mem⟩

/-- A real top-degree spanning identity implies that the original
basis cone is a union of complete fan cones. The proof preserves
strict wall violations along small generic perturbations, so it
covers the nongeneric boundary points as well. -/
theorem real_top_span_refines_basis (C : Fin n → Coord) (ℓ : Coord →ₗ[ℝ] ℝ)
    (norm : ∀ j, ℓ (C j)=1) (T : RealTriangulation C)
    (fan : List (List (Fin n))) (fn : fan.Nodup)
    (traits : ∀ F∈fan, F.Nodup ∧ F.Pairwise (·<·) ∧ F.length=d ∧ T.face F.toFinset)
    (complete : ∀ F, T.face F.toFinset → F.Pairwise (·<·) → F.length=d → F∈fan)
    (B : List (Fin n)) (bn : B.Nodup) (bLen : B.length=d) (bInd : FaceIndependent C B.toFinset)
    (a : Int) (an : a≠0) (c : List (Fin n) → Int)
    (expand : SameClass (circuitWord (realSpanRules C)) [(a,B)] (fan.map fun F => (c F,F))) :
    CoversCone T B.toFinset := by
  classical
  have test_nonzero (q : Coord) (J : List (Fin n)) (jn : J.Nodup) (jl : J.length=d)
      (ji : FaceIndependent C J.toFinset) (inJ : InCone C J.toFinset q) :
      realConeTest C q J≠0 := by
    rw [realConeTest,if_pos ⟨jn,jl,ji,inJ⟩]
    rcases lt_or_gt_of_ne (real_face_nonzero_det C J jl jn ji) with neg | pos
    · simp [realOrientation,neg,show ¬0<realListDet (coordinateRows C) J by linarith]
    · simp [realOrientation,pos]
  have point_identity (q : Coord) (generic : GenericRealPoint C q) (F : List (Fin n))
      (fF : F∈fan) (inF : InCone C F.toFinset q) :
      a*realConeTest C q B=c F*realConeTest C q F := by
    have test := expand (realConeTest C q) (realConeTest_descends C ℓ norm q
      (fun S h => generic_excludes_small_cone generic S h))
    simp only [evaluate,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at test
    obtain ⟨fND,fSort,fLen,fFace⟩ := traits F fF
    have term (G : List (Fin n)) (hG : G∈fan) :
        c G*realConeTest C q G=Papers.RadonSupport.delta F (c F*realConeTest C q F) G := by
      by_cases eq : G=F
      · simp [eq,Papers.RadonSupport.delta]
      · have notin : ¬ InCone C G.toFinset q := by
          intro inG
          obtain ⟨gND,gSort,gLen,gFace⟩ := traits G hG
          have rankF := (List.toFinset_card_of_nodup fND).trans fLen
          have rankG := (List.toFinset_card_of_nodup gND).trans gLen
          have setEq := generic_top_unique T q generic G.toFinset F.toFinset gFace fFace rankG rankF inG inF
          apply eq
          apply sorted_words_eq G F gSort fSort
          intro j
          have e := congrArg (fun S => j∈S) setEq
          simpa using e.to_iff
        simp [eq,Papers.RadonSupport.delta,realConeTest,notin]
    rw [List.map_congr_left term] at test
    have e := Papers.RadonSupport.evaluation_single fan fn (fun _ (_ : Nat) => (1 : Int)) F fF
      (c F*realConeTest C q F) 0
    simp [Papers.RadonSupport.evaluation] at e
    exact test.trans e
  obtain ⟨wallsB,describesB⟩ := real_subcone_walls C B.toFinset
  have activeSub (F : List (Fin n)) (fF : F∈fan) (nonzero : c F≠0) :
      ∀ y, InCone C F.toFinset y → InCone C B.toFinset y := by
    intro y inside
    by_contra outside
    obtain ⟨f,fw,neg⟩ : ∃ f∈wallsB, f y<0 := by
      by_contra! h
      exact outside ((describesB y).mp h)
    obtain ⟨fND,_,fLen,fFace⟩ := traits F fF
    obtain ⟨r,rF,avoid,_⟩ := real_fan_private_point C T F.toFinset fFace
    have generic : GenericRealPoint C r := by
      intro S h
      exact avoid S (by simpa [List.toFinset_card_of_nodup fND,fLen] using h)
    obtain ⟨t,tp,good,wall⟩ := generic_perturbation C y r generic [f] (by simpa using neg)
    let z := y+t • r
    have inF : InCone C F.toFinset z := cone_add_scaled t tp.le inside rF
    have notB : ¬InCone C B.toFinset z := fun h =>
      (not_lt_of_ge ((describesB z).mpr h f fw)) (wall f List.mem_cons_self)
    have eq := point_identity z good F fF inF
    have zero : realConeTest C z B=0 := by simp [realConeTest,notB]
    rw [zero,mul_zero] at eq
    exact (mul_ne_zero nonzero (test_nonzero z F fND fLen (T.independent _ fFace) inF)) eq.symm
  have coveredGeneric (q : Coord) (good : GenericRealPoint C q) (qB : InCone C B.toFinset q) :
      ∃ F∈fan, c F≠0 ∧ InCone C F.toFinset q := by
    obtain ⟨F,hF,rankF,qF⟩ := real_fan_top_cover T q good (inCone_mono (Finset.subset_univ _) qB)
    let U := faceWord F
    have len : U.length=d := (faceWord_length F).trans rankF
    have face : T.face U.toFinset := by simpa [U,faceWord_set] using hF
    have mem : U∈fan := complete U face (orderWord_sorted F.toList (Finset.nodup_toList F)) len
    have inside : InCone C U.toFinset q := by simpa [U,faceWord_set] using qF
    refine ⟨U,mem,?_ ,inside⟩
    intro zero
    have eq := point_identity q good U mem inside
    rw [zero,zero_mul] at eq
    exact (Int.mul_ne_zero an (test_nonzero q B bn bLen bInd qB)) eq
  intro q qB
  by_cases gen : GenericRealPoint C q
  · obtain ⟨F,hF,coef,inF⟩ := coveredGeneric q gen qB
    exact ⟨F.toFinset,(traits F hF).2.2.2,inF,activeSub F hF coef⟩
  · let active := fan.filter (fun F => decide (c F≠0))
    have refined : ∃ F∈active, InCone C F.toFinset q := by
      by_contra! absent
      have chooseWall (F : {F : List (Fin n) // F∈active}) :
          ∃ f : Module.Dual ℝ Coord, f q<0 ∧ ∀ y, InCone C F.val.toFinset y → 0≤f y := by
        obtain ⟨L,desc⟩ := real_subcone_walls C F.val.toFinset
        have fail : ∃ f∈L, f q<0 := by
          by_contra! no
          exact absent F.val F.property ((desc q).mp no)
        obtain ⟨f,hf,neg⟩ := fail
        exact ⟨f,neg,fun y hy => ((desc y).mpr hy) f hf⟩
      choose wall negative holds using chooseWall
      let walls := active.attach.map wall
      have allNeg (f : Module.Dual ℝ Coord) (hf : f∈walls) : f q<0 := by
        obtain ⟨F,_,rfl⟩ := List.mem_map.mp hf
        exact negative F
      obtain ⟨v,vpos,vpositive,vgen⟩ := real_generic_face_point C B.toFinset bInd
      let r := combination C v
      have genR : GenericRealPoint C r := by
        intro F short
        exact vgen F (by simpa [List.toFinset_card_of_nodup bn,bLen] using short)
      obtain ⟨t,tp,qGen,wallNeg⟩ := generic_perturbation C q r genR walls allNeg
      let z := q+t • r
      have zB : InCone C B.toFinset z := cone_add_scaled t tp.le qB ⟨v,vpos,rfl⟩
      obtain ⟨F,hF,coef,zF⟩ := coveredGeneric z qGen zB
      let F' : {F : List (Fin n) // F∈active} :=
        ⟨F,List.mem_filter.mpr ⟨hF,decide_eq_true coef⟩⟩
      have inWall : wall F'∈walls := List.mem_map.mpr ⟨F',by simp,rfl⟩
      exact (not_lt_of_ge (holds F' z zF)) (wallNeg _ inWall)
    obtain ⟨F,hF,inside⟩ := refined
    have fF := (List.mem_filter.mp hF).1
    have nz : c F≠0 := of_decide_eq_true (List.mem_filter.mp hF).2
    exact ⟨F.toFinset,(traits F fF).2.2.2,inside,activeSub F fF nz⟩

end Papers.RealRadon
