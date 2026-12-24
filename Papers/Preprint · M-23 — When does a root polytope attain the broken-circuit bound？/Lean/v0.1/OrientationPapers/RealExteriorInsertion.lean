import OrientationPapers.RealSupportingWalls
import OrientationPapers.RealStellarInsertion

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V] {C : E → V}

theorem real_subcone_walls {d : ℕ} (C : E → Fin d → ℝ) (L : Finset E) :
    ∃ walls : List (Module.Dual ℝ (Fin d → ℝ)), ∀ q,
      (∀ f∈walls, 0≤f q) ↔ InCone C L q := by
  classical
  let C₀ (e : E) := if e∈L then C e else 0
  let e := Fintype.equivFin E
  let E₀ (i : Fin (Fintype.card E)) := C₀ (e.symm i)
  obtain ⟨walls,h⟩ := real_column_walls E₀
  refine ⟨walls,fun q => (h q).trans ?_⟩
  have convert (w : E → ℝ) : combination E₀ (w ∘ e.symm)=combination C₀ w := by
    change (∑ i, w (e.symm i) • C₀ (e.symm i))=∑ i, w i • C₀ i
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  constructor
  · rintro ⟨a,an,ae⟩
    let w (j : E) := a (e j)
    let u (j : E) := if j∈L then w j else 0
    have eq : w ∘ e.symm=a := by funext i; simp [w]
    refine ⟨u,⟨?_ ,?_⟩,?_⟩
    · intro j hj
      by_contra no
      exact (mem_weightSupport _ _).mp hj (by simp [u,no])
    · intro j
      by_cases h : j∈L <;> simp [u,w,h,an.2]
    · rw [← ae,← eq,convert]
      change (∑ j, u j • C j)=∑ j, w j • C₀ j
      exact Finset.sum_congr rfl (fun j _ => by by_cases a : j∈L <;> simp [u,C₀,a])
  · rintro ⟨w,wn,eq⟩
    refine ⟨w ∘ e.symm,⟨Finset.subset_univ _,fun j => wn.2 _⟩,?_⟩
    rw [convert,← eq]
    change (∑ j,w j • C₀ j)=∑ j,w j • C j
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j∈L
    · simp [C₀,h]
    · have w0 : w j=0 := by by_contra ne; exact h (wn.1 ((mem_weightSupport _ _).mpr ne))
      simp [w0]

def ExteriorPiece {L : Finset E} (T : RealTriangulation C L) (p : E)
    (walls : List (Module.Dual ℝ V)) (F : Finset E) : Prop :=
  ∃ S, T.face S ∧ F.erase p⊆S ∧
    (p∈F → ∃ f∈walls, f (C p)<0 ∧ ∀ j∈S, f (C j)=0)

theorem sum_wall_eval (f : Module.Dual ℝ V) (w : E → ℝ) :
    f (combination C w)=∑ i, w i*f (C i) := by
  change f (∑ i, w i • C i)=_
  simp [map_sum,map_smul,smul_eq_mul]

private theorem wall_nonneg_on_cone {L : Finset E} {q : V} (f : Module.Dual ℝ V)
    (h : ∀ j∈L, 0≤f (C j)) (qL : InCone C L q) : 0≤f q := by
  obtain ⟨w,wn,eq⟩ := qL
  rw [← eq,sum_wall_eval]
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : j∈L
  · exact mul_nonneg (wn.2 j) (h j hj)
  · have z : w j=0 := by by_contra no; exact hj (wn.1 ((mem_weightSupport _ _).mpr no))
    simp [z]

private theorem wall_zero_on_face {S : Finset E} {v : E → ℝ} (f : Module.Dual ℝ V)
    (hs : weightSupport v⊆S) (flat : ∀ j∈S, f (C j)=0) :
    f (combination C v)=0 := by
  rw [sum_wall_eval]
  apply Finset.sum_eq_zero
  intro i _
  by_cases inS : i∈S
  · simp [flat i inS]
  · have z : v i=0 := by by_contra no; exact inS (hs ((mem_weightSupport _ _).mpr no))
    simp [z]

/-- Follow the segment from an old conic point toward the apex
until the first visible supporting wall. The minimum ratio is
chosen over actual walls of the finite cone. -/
theorem real_visible_crossing (L : Finset E) (walls : List (Module.Dual ℝ V))
    (describes : ∀ q, (∀ f∈walls, 0≤f q) ↔ InCone C L q)
    (p : E) (y q : V) (yOld : InCone C L y) (qNew : ¬InCone C L q)
    (a : ℝ) (eq : q=a • C p+y) (ap0 : 0≤a) :
    ∃ f∈walls, f (C p)<0 ∧ ∃ t : ℝ, 0≤t ∧ ∃ z,
      InCone C L z ∧ f z=0 ∧ q=t • C p+z := by
  classical
  have yNon := (describes y).mpr yOld
  obtain ⟨g,hg,gq⟩ : ∃ g∈walls, g q<0 := by
    by_contra! h
    exact qNew ((describes q).mp h)
  have gP : g (C p)<0 := by
    have gY := yNon g hg
    have obs : g q=a*g (C p)+g y := by rw [eq,map_add,map_smul,smul_eq_mul]
    by_contra! no
    have z := mul_nonneg ap0 no
    linarith
  let visible := walls.filter (fun f => decide (f (C p)<0))
  have gP : g (C p)<0 := by
    have gY := yNon g hg
    have obs : g q=a*g (C p)+g y := by rw [eq,map_add,map_smul,smul_eq_mul]
    by_contra! no
    have z := mul_nonneg ap.le no
    linarith
  have gV : g∈visible := List.mem_filter.mpr ⟨hg,decide_eq_true gP⟩
  let ratio (f : Module.Dual ℝ V) := f y/(-f (C p))
  obtain ⟨f,vis,least⟩ := least_list visible ratio (fun h => by simp [h] at gV)
  have hf := (List.mem_filter.mp vis).1
  have fp : f (C p)<0 := of_decide_eq_true (List.mem_filter.mp vis).2
  let s := ratio f
  have s0 : 0≤s := div_nonneg (yNon f hf) (neg_nonneg.mpr fp.le)
  have small : s<a := by
    have min := least g gV
    have obs : g q=a*g (C p)+g y := by rw [eq,map_add,map_smul,smul_eq_mul]
    have q := (div_lt_iff₀ (neg_pos.mpr gP)).mpr (by linarith : g y<a*(-g (C p)))
    exact min.trans_lt q
  let z := s • C p+y
  have zInside : InCone C L z := by
    apply (describes z).mp
    intro k hk
    change 0≤k (s • C p+y)
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hz : k (C p)<0
    · have least := least k (List.mem_filter.mpr ⟨hk,decide_eq_true hz⟩)
      have m := (le_div_iff₀ (neg_pos.mpr hz)).mp least
      linarith
    · exact add_nonneg (mul_nonneg s0 (le_of_not_gt hz)) (yNon k hk)
  have fz : f z=0 := by
    have d := div_mul_cancel₀ (f y) (ne_of_gt (neg_pos.mpr fp))
    change s*(-f (C p))=f y at d
    rw [z,map_add,map_smul,smul_eq_mul]
    linarith
  exact ⟨f,hf,fp,a-s,sub_nonneg.mpr small.le,z,zInside,fz,by
    rw [eq,z,sub_smul]
    abel⟩

/-- The real exterior insertion adjoins the apex to the visible
old faces. Positivity of each supporting wall forces the
coefficients off its zero face to vanish. -/
noncomputable def realExteriorSection {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (walls : List (Module.Dual ℝ V))
    (describes : ∀ q, (∀ f∈walls, 0≤f q) ↔ InCone C L q) :
    RealTriangulation C (insert p L) where
  face := ExteriorPiece T p walls
  inside := by
    rintro F ⟨S,hS,edge,_⟩ i hi
    by_cases e : i=p
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert_of_mem (T.inside S hS (edge (Finset.mem_erase.mpr ⟨e,hi⟩)))
  downward := by
    rintro F G ⟨S,hS,edge,wall⟩ sub
    exact ⟨S,hS,fun j hj => edge (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,sub (Finset.mem_erase.mp hj).2⟩),
      fun a => wall (sub a)⟩
  independent := by
    rintro F ⟨S,hS,edge,wall⟩ v vs zero
    have sup : weightSupport (removeWeight p v)⊆S := by
      intro i hi
      have nz := (mem_weightSupport _ _).mp hi
      rw [removeWeight_apply] at nz
      have ne : i≠p := fun eq => nz (if_pos eq)
      exact edge (Finset.mem_erase.mpr ⟨ne,vs ((mem_weightSupport _ _).mpr (by simpa [ne] using nz))⟩)
    have vp : v p=0 := by
      by_cases present : p∈F
      · obtain ⟨f,_,fp,flat⟩ := wall present
        have h := congrArg f (removed_combination (C := C) p v)
        rw [zero,map_zero,map_add,map_smul,smul_eq_mul,wall_zero_on_face f sup flat,add_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_lt fp)
      · by_contra h
        exact present (vs ((mem_weightSupport _ _).mpr h))
    have rem := removed_combination (C := C) p v
    rw [vp,zero_smul,zero_add,zero] at rem
    have cleared := T.independent S hS (removeWeight p v) sup rem.symm
    funext i
    have h := congrFun cleared i
    by_cases e : i=p <;> simp_all [removeWeight_apply]
  intersection := by
    rintro F G ⟨S,hS,edge,wall⟩ ⟨R,hR,edgeR,wallR⟩ a b av bv eq
    let α := removeWeight p a
    let β := removeWeight p b
    have an := nonnegative_remove p a F av S edge
    have bn := nonnegative_remove p b G bv R edgeR
    have sum : a p • C p+combination C α=b p • C p+combination C β :=
      (removed_combination p a).symm.trans (eq.trans (removed_combination p b))
    have wallComparison (f : Module.Dual ℝ V) :
        a p*f (C p)+f (combination C α)=b p*f (C p)+f (combination C β) := by
      simpa only [map_add,map_smul,smul_eq_mul] using congrArg f sum
    have nonnegative (f : Module.Dual ℝ V) (hf : f∈walls) (q : V) (old : InCone C L q) :
        0≤f q := ((describes q).mpr old) f hf
    have ap : a p≤b p := by
      by_cases present : p∈F
      · obtain ⟨f,hf,fp,flat⟩ := wall present
        have comp := wallComparison f
        rw [wall_zero_on_face f an.1 flat,add_zero] at comp
        have side := nonnegative f hf _ (inCone_mono (T.inside R hR) ⟨β,bn,rfl⟩)
        have h : a p*(-f (C p))≤b p*(-f (C p)) := by linarith
        exact le_of_mul_le_mul_right h (neg_pos.mpr fp)
      · have z : a p=0 := by by_contra h; exact present (av.1 ((mem_weightSupport _ _).mpr h))
        rw [z]
        exact bv.2 p
    have bp : b p≤a p := by
      by_cases present : p∈G
      · obtain ⟨f,hf,fp,flat⟩ := wallR present
        have comp := wallComparison f
        rw [wall_zero_on_face f bn.1 flat,add_zero] at comp
        have side := nonnegative f hf _ (inCone_mono (T.inside S hS) ⟨α,an,rfl⟩)
        have h : b p*(-f (C p))≤a p*(-f (C p)) := by linarith
        exact le_of_mul_le_mul_right h (neg_pos.mpr fp)
      · have z : b p=0 := by by_contra h; exact present (bv.1 ((mem_weightSupport _ _).mpr h))
        rw [z]
        exact av.2 p
    have apex := le_antisymm ap bp
    have tail : α=β := T.intersection S R hS hR α β an bn (by rwa [apex,add_left_cancel_iff] at sum)
    funext i
    by_cases eq : i=p
    · simpa [eq] using apex
    · simpa [α,β,removeWeight_apply,eq] using congrFun tail i
  covers := by
    rintro q ⟨v,vs,eq⟩
    by_cases old : InCone C L q
    · obtain ⟨S,hS,atS⟩ := T.covers q old
      exact ⟨S,⟨S,hS,Finset.erase_subset _ _,fun h => (fresh (T.inside S hS h)).elim⟩,atS⟩
    · let y := combination C (removeWeight p v)
      have yOld : InCone C L y := ⟨removeWeight p v,nonnegative_remove p v _ vs
        (by intro j hj; exact (Finset.mem_insert.mp (Finset.mem_erase.mp hj).2).resolve_left (Finset.mem_erase.mp hj).1),rfl⟩
      obtain ⟨f,hf,fp,t,tp,z,zOld,flat,conic⟩ := real_visible_crossing L walls describes p y q yOld old
        (v p) (eq.symm.trans (removed_combination p v)) (vs.2 p)
      obtain ⟨S,hS,w,wp,we⟩ := T.covers z zOld
      let G := S.filter (fun j => f (C j)=0)
      have gS : G⊆S := Finset.filter_subset _ _
      have gFace := T.downward G S hS gS
      have gWall (j : E) (hj : j∈G) : f (C j)=0 := (Finset.mem_filter.mp hj).2
      have ncol (j : E) (hj : j∈S) : 0≤f (C j) := by
        have one : InCone C {j} (C j) := ⟨vertexWeight j,vertexWeight_nonneg _,vertexWeight_value C _⟩
        exact ((describes (C j)).mpr (inCone_mono (Finset.singleton_subset_iff.mpr (T.inside S hS hj)) one)) f hf
      have all (j : E) : 0≤w j*f (C j) := by
        by_cases h : j∈S
        · exact mul_nonneg (wp.2 j) (ncol j h)
        · have z : w j=0 := by by_contra ne; exact h (wp.1 ((mem_weightSupport _ _).mpr ne))
          simp [z]
      have total : (∑ j,w j*f (C j))=0 := by rw [← sum_wall_eval, we,flat]
      have wg : NonnegativeOn G w := by
        refine ⟨?_ ,wp.2⟩
        intro j hj
        have hS := wp.1 hj
        have le := Finset.single_le_sum (fun i (_ : i∈Finset.univ) => all i) (Finset.mem_univ j)
        rw [total] at le
        have zero := le_antisymm le (all j)
        exact Finset.mem_filter.mpr ⟨hS,(mul_eq_zero.mp zero).resolve_left ((mem_weightSupport _ _).mp hj)⟩
      let F := insert p G
      let a := w+t • vertexWeight p
      refine ⟨F,⟨G,gFace,?_ ,fun _ => ⟨f,hf,fp,gWall⟩⟩,⟨a,⟨?_ ,?_⟩,?_⟩⟩
      · intro j hj
        exact (Finset.mem_insert.mp (Finset.mem_erase.mp hj).2).resolve_left (Finset.mem_erase.mp hj).1
      · intro j hj
        by_contra no
        have w0 : w j=0 := by
          by_contra ne
          exact no (Finset.mem_insert_of_mem (wg.1 ((mem_weightSupport _ _).mpr ne)))
        have jp : j≠p := fun eq => no (Finset.mem_insert.mpr (.inl eq))
        exact (mem_weightSupport _ _).mp hj (by simp [a,w0,jp,vertexWeight,Pi.add_apply,Pi.smul_apply])
      · intro j
        exact add_nonneg (wp.2 j) (mul_nonneg tp ((vertexWeight_nonneg p).2 j))
      · rw [a,map_add,map_smul,vertexWeight_value,we,conic,add_comm]

end Papers.RealRadon
