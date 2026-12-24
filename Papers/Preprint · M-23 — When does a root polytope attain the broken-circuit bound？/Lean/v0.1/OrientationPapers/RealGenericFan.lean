import OrientationPapers.RealSpanRules
import OrientationPapers.RealSupportingWalls
import Mathlib

namespace Papers.RealRadon

open Papers.BrokenCircuit
open scoped BigOperators

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def realSpanSpace (C : Fin n → V) (S : Finset (Fin n)) : Submodule ℝ V :=
  Submodule.span ℝ (C '' (S : Set (Fin n)))

theorem inRealSpan_iff (C : Fin n → V) (S : Finset (Fin n)) (q : V) :
    InRealSpan C S q ↔ q∈realSpanSpace C S := by
  constructor
  · rintro ⟨v,vs,rfl⟩
    change (∑ j, v j • C j)∈realSpanSpace C S
    apply (realSpanSpace C S).sum_mem
    intro j _
    by_cases h : j∈S
    · exact (realSpanSpace C S).smul_mem _
        (Submodule.subset_span ⟨j,h,rfl⟩)
    · have zero : v j=0 := by by_contra ne; exact h (vs ((mem_weightSupport _ _).mpr ne))
      simp [zero]
  · intro h
    have add {a b : V} (ha : InRealSpan C S a) (hb : InRealSpan C S b) :
        InRealSpan C S (a+b) := by
      obtain ⟨x,xs,xe⟩ := ha
      obtain ⟨y,ys,ye⟩ := hb
      exact ⟨x+y,(support_added _ _).trans (Finset.union_subset xs ys),by rw [map_add,xe,ye]⟩
    have smul (a : ℝ) {b : V} (hb : InRealSpan C S b) : InRealSpan C S (a • b) := by
      obtain ⟨x,xs,xe⟩ := hb
      exact ⟨a • x,(support_scaled _ _).trans xs,by rw [map_smul,xe]⟩
    refine Submodule.span_induction (p := fun q _ => InRealSpan C S q) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨vertexWeight i,by rw [vertexWeight_support]; exact Finset.singleton_subset_iff.mpr hi,
        vertexWeight_value _ _⟩
    · exact ⟨0,fun j hj => by simp at hj,map_zero _⟩
    · intro a b _ _ ha hb
      exact add ha hb
    · intro a b _ hb
      exact smul a hb

private noncomputable def coordsExtend (S : Finset (Fin n)) (v : {j : Fin n // j∈S} → ℝ)
    (j : Fin n) : ℝ :=
  if h : j∈S then v ⟨j,h⟩ else 0

noncomputable def finiteSpanEval (C : Fin n → V) (S : Finset (Fin n)) :
    ({j : Fin n // j∈S} → ℝ) →ₗ[ℝ] V where
  toFun := fun w => combination C (coordsExtend S w)
  map_add' := by
    classical
    intro x y
    rw [← map_add]
    congr 1
    funext j
    by_cases h : j∈S <;> simp [coordsExtend,h]
  map_smul' := by
    classical
    intro a w
    rw [← map_smul]
    congr 1
    funext j
    by_cases h : j∈S <;> simp [coordsExtend,h]

theorem finiteSpanEval_range (C : Fin n → V) (S : Finset (Fin n)) :
    (finiteSpanEval C S).range=realSpanSpace C S := by
  ext q
  rw [← inRealSpan_iff]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨coordsExtend S v,?_ ,rfl⟩
    intro i h
    by_contra no
    exact (mem_weightSupport _ _).mp h (by simp [coordsExtend,no])
  · rintro ⟨w,ws,eq⟩
    refine ⟨fun j => w j.val,?_⟩
    have transport : coordsExtend S (fun j => w j.val)=w := by
      funext i
      by_cases h : i∈S
      · simp [coordsExtend,h]
      · have z : w i=0 := by by_contra ne; exact h (ws ((mem_weightSupport _ _).mpr ne))
        simp [coordsExtend,h,z]
    change combination C (coordsExtend S (fun j => w j.val))=q
    rwa [transport]

theorem finiteSpanEval_injective (C : Fin n → V) (S : Finset (Fin n))
    (ind : FaceIndependent C S) : Function.Injective (finiteSpanEval C S) := by
  classical
  intro a b eq
  have zero : combination C (coordsExtend S (a-b))=0 := by
    change finiteSpanEval C S (a-b)=0
    rw [map_sub,eq,sub_self]
  have supp : weightSupport (coordsExtend S (a-b))⊆S := by
    intro j hj
    by_contra no
    exact (mem_weightSupport _ _).mp hj (by simp [coordsExtend,no])
  have found := ind _ supp zero
  funext j
  have h := congrFun found j.val
  simpa [coordsExtend,j.property,Pi.sub_apply,sub_eq_zero] using h

theorem real_span_rank_upper (C : Fin n → V) (S : Finset (Fin n)) :
    Module.finrank ℝ (realSpanSpace C S)≤S.card := by
  classical
  rw [← finiteSpanEval_range]
  have le := LinearMap.finrank_range_le (finiteSpanEval C S)
  simpa [Module.finrank_fintype_fun_eq_card] using le

theorem real_span_rank_eq (C : Fin n → V) (S : Finset (Fin n)) (ind : FaceIndependent C S) :
    Module.finrank ℝ (realSpanSpace C S)=S.card := by
  classical
  rw [← finiteSpanEval_range]
  have h := (LinearEquiv.ofInjective (finiteSpanEval C S) (finiteSpanEval_injective C S ind)).finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using h.symm

/-- A shorter word cannot span all vertices of an independent
face. The rank argument takes place in the real configuration. -/
theorem short_real_span_misses_column (C : Fin n → V) (B F : Finset (Fin n))
    (ind : FaceIndependent C B) (short : F.card<B.card) :
    ∃ b∈B, C b∉realSpanSpace C F := by
  by_contra! all
  have sub : realSpanSpace C B≤realSpanSpace C F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact all j hj
  have dim := Submodule.finrank_mono sub
  rw [real_span_rank_eq C B ind] at dim
  exact (not_le_of_gt short) (dim.trans (real_span_rank_upper C F))

theorem separates_subspace (S : Submodule ℝ V) (v : V) (outside : v∉S) :
    ∃ f : Module.Dual ℝ V, (∀ w∈S, f w=0) ∧ f v≠0 := by
  classical
  let T := V ⧸ S
  let q := S.mkQ
  have vq : q v≠0 := by
    intro h
    exact outside (Submodule.Quotient.mk_eq_zero.mp h)
  let b := Module.Free.chooseBasis ℝ T
  have aNz : b.repr (q v)≠0 := by
    intro h
    exact vq (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ : ∃ i, b.repr (q v) i≠0 := by
    by_contra! h
    exact aNz (Finsupp.ext (by simpa using h))
  let f := (Finsupp.lapply i).comp (b.repr.toLinearMap.comp q)
  refine ⟨f,fun w hw => ?_,hi⟩
  have z : q w=0 := Submodule.Quotient.mk_eq_zero.mpr hw
  simp [f,z]

private theorem positive_grid_avoids_real (m : ℕ) (walls : List ((Fin m → ℝ) × ℝ))
    (nonzero : ∀ f∈walls, f.2≠0 ∨ ∃ i, f.1 i≠0) :
    ∃ x : Fin m → ℝ, (∀ i, 0<x i) ∧ ∀ f∈walls, dot m f.1 x+f.2≠0 := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,?_⟩
    intro f hf
    have h := (nonzero f hf).resolve_right (by rintro ⟨i,_⟩; exact Fin.elim0 i)
    simpa [dot] using h
  | succ m ih =>
    let sub := walls.filter fun f => decide (f.1 0=0)
    let tail (f : (Fin (m+1) → ℝ) × ℝ) := ((fun i : Fin m => f.1 i.succ),f.2)
    have tailNon (f : (Fin m → ℝ) × ℝ) (hf : f∈sub.map tail) :
        f.2≠0 ∨ ∃ i, f.1 i≠0 := by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨mem,h0⟩ := List.mem_filter.mp hg
      have zero : g.1 0=0 := of_decide_eq_true h0
      rcases nonzero g mem with c | ⟨i,hi⟩
      · exact .inl c
      · exact Fin.cases (fun h => (h zero).elim) (fun i h => .inr ⟨i,h⟩) i hi
    obtain ⟨y,yp,avoid⟩ := ih (sub.map tail) tailNon
    let rest (f : (Fin (m+1) → ℝ) × ℝ) := dot m (tail f).1 y+f.2
    let cap := ∑ f ∈ walls.toFinset, |rest f/f.1 0|
    have cap0 : 0≤cap := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    let a := 1+cap
    refine ⟨Fin.cases a y,Fin.cases (by dsimp [a]; linarith) yp,?_⟩
    intro f hf
    change f.1 0*a+dot m (tail f).1 y+f.2≠0
    by_cases zero : f.1 0=0
    · have z := avoid (tail f) (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true zero⟩,rfl⟩)
      simpa [zero,tail] using z
    · intro collision
      have nd : a= -rest f/f.1 0 := (eq_div_iff zero).mpr (by dsimp [rest]; linarith)
      have upper : |rest f/f.1 0|≤cap :=
        Finset.single_le_sum (fun g _ => abs_nonneg (rest g/g.1 0)) (List.mem_toFinset.mpr hf)
      have less := le_abs_self (-rest f/f.1 0)
      rw [neg_div,abs_neg,← nd] at less
      dsimp [a] at less
      linarith

/-- Each real fan face has a relative-interior test point outside
the spans of every smaller face word. This uses a finite positive
grid in the actual real coordinates of the face. -/
theorem real_generic_face_point (C : Fin n → V) (B : Finset (Fin n))
    (ind : FaceIndependent C B) :
    ∃ w : Fin n → ℝ,
      NonnegativeOn B w ∧ (∀ j∈B, 0<w j) ∧
      ∀ F : Finset (Fin n), F.card<B.card → combination C w∉realSpanSpace C F := by
  classical
  let D := (Finset.univ : Finset (Finset (Fin n))).filter (fun F => F.card<B.card)
  have wall (F : {F : Finset (Fin n) // F∈D}) :
      ∃ f : Module.Dual ℝ V, (∀ v∈realSpanSpace C F.val, f v=0) ∧ ∃ e∈B, f (C e)≠0 := by
    obtain ⟨j,jB,out⟩ := short_real_span_misses_column C B F.val ind (Finset.mem_filter.mp F.property).2
    obtain ⟨f,zero,nz⟩ := separates_subspace (realSpanSpace C F.val) (C j) out
    exact ⟨f,zero,j,jB,nz⟩
  choose sep sepZero sepHit using wall
  let e := Fintype.equivFin {j : Fin n // j∈B}
  let forms (F : {F : Finset (Fin n) // F∈D}) : (Fin (Fintype.card {j : Fin n // j∈B}) → ℝ) × ℝ :=
    (fun i => sep F (C (e.symm i).val),0)
  let table := D.attach.toList.map forms
  have formsNonzero (a : (Fin (Fintype.card {j : Fin n // j∈B}) → ℝ) × ℝ) (h : a∈table) :
      a.2≠0 ∨ ∃ i, a.1 i≠0 := by
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,nz⟩ := sepHit F
    exact .inr ⟨e ⟨i,hi⟩,by simpa [forms] using nz⟩
  obtain ⟨x,xp,works⟩ := positive_grid_avoids_real _ table formsNonzero
  let w := coordsExtend B (x ∘ e)
  have wp (j : Fin n) (hj : j∈B) : 0<w j := by simpa [w,coordsExtend,hj] using xp (e ⟨j,hj⟩)
  have support : weightSupport w⊆B := by
    intro j hj
    by_contra no
    exact (mem_weightSupport _ _).mp hj (by simp [w,coordsExtend,no])
  refine ⟨w,⟨support,fun j => by by_cases h : j∈B <;> [exact (wp _ h).le; simp [w,coordsExtend,h]]⟩,
    wp,?_⟩
  intro F less qIn
  let F' : {F : Finset (Fin n) // F∈D} := ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_univ _,less⟩⟩
  have neq := works (forms F') (by simp [table])
  have z := sepZero F' (combination C w) qIn
  rw [sum_wall_eval] at z
  have eval : dot _ (forms F').1 x=∑ j, w j*sep F' (C j) := by
    rw [dot_sum]
    rw [← Finset.sum_subset (Finset.subset_univ B) ?_]
    · simp only [forms]
      apply Finset.sum_bij (fun i _ => (e.symm i).val)
      · intro i _; exact (e.symm i).property
      · intro i _ j _ same; exact e.symm.injective (Subtype.ext same)
      · intro j hj; exact ⟨e ⟨j,hj⟩,Finset.mem_univ _,by simp⟩
      · intro i _
        simp [w,coordsExtend,(e.symm i).property,mul_comm]
    · intro j _ no
      simp [w,coordsExtend,no]
  exact neq (by simp [forms,eval,z])

/-- The generic relative-interior point of a face is private
against every other face of at most the same cardinality. -/
theorem real_fan_private_point (C : Fin n → V) (T : RealTriangulation C) (B : Finset (Fin n))
    (face : T.face B) :
    ∃ q, InCone C B q ∧
      (∀ F, F.card<B.card → q∉realSpanSpace C F) ∧
      ∀ F, T.face F → F.card≤B.card → F≠B → ¬InCone C F q := by
  obtain ⟨w,supp,pos,generic⟩ := real_generic_face_point C B (T.independent B face)
  refine ⟨combination C w,⟨w,supp,rfl⟩,generic,?_⟩
  rintro F hf small diff ⟨v,vs,eq⟩
  have same := T.intersection B F face hf w v supp vs eq.symm
  have incl : B⊆F := by
    intro j hj
    exact vs.1 ((mem_weightSupport _ _).mpr (same ▸ ne_of_gt (pos j hj)))
  exact diff (Finset.eq_of_subset_of_card_le incl small).symm

end Papers.RealRadon
