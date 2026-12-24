import OrientationPapers.RealStellarInsertion
import OrientationPapers.ParallelNBC
import OrientationPapers.DependentWords
import OrientationPapers.ExteriorWordCoordinates

namespace Papers.RealRadon

open Papers.BrokenCircuit Papers.ShellingCohomology
open scoped BigOperators

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def InRealSpan (C : Fin n → V) (S : Finset (Fin n)) (q : V) : Prop :=
  ∃ w, weightSupport w⊆S ∧ combination C w=q

private theorem span_restrict_weight {S : Finset (Fin n)} {w : Fin n → ℝ}
    (h : weightSupport w⊆S) {j : Fin n} (no : j∉S) : w j=0 := by
  by_contra ne
  exact no (h ((mem_weightSupport _ _).mpr ne))

theorem support_scaled (t : ℝ) (w : Fin n → ℝ) :
    weightSupport (t • w)⊆weightSupport w := by
  intro j hj
  by_contra no
  have zero := span_restrict_weight (S := weightSupport w) (w := w) le_rfl no
  exact (mem_weightSupport _ _).mp hj (by simp [Pi.smul_apply,zero])

theorem support_added (x y : Fin n → ℝ) :
    weightSupport (x+y)⊆weightSupport x∪weightSupport y := by
  intro j hj
  by_contra h
  have x0 : x j=0 := by by_contra e; exact h (Finset.mem_union_left _ ((mem_weightSupport _ _).mpr e))
  have y0 : y j=0 := by by_contra e; exact h (Finset.mem_union_right _ ((mem_weightSupport _ _).mpr e))
  exact (mem_weightSupport _ _).mp hj (by simp [Pi.add_apply,x0,y0])

private theorem cut_support (S : Finset (Fin n)) (e : Fin n) (v : Fin n → ℝ)
    (supp : weightSupport v⊆insert e S) : weightSupport (removeWeight e v)⊆S := by
  intro j hj
  have nz := (mem_weightSupport _ _).mp hj
  rw [removeWeight_apply] at nz
  have ne : j≠e := fun x => nz (if_pos x)
  exact (Finset.mem_insert.mp (supp ((mem_weightSupport _ _).mpr (by simpa [ne] using nz)))).resolve_left ne

theorem real_span_cut {C : Fin n → V} {S : Finset (Fin n)} {i : Fin n} {q : V}
    (old : InRealSpan C S (C i)) (new : InRealSpan C (insert i S) q) :
    InRealSpan C S q := by
  obtain ⟨w,ws,we⟩ := old
  obtain ⟨v,vs,ve⟩ := new
  let out := removeWeight i v+v i • w
  refine ⟨out,?_ ,?_⟩
  · exact (support_added _ _).trans
      (Finset.union_subset (cut_support S i v vs) ((support_scaled _ _).trans ws))
  · rw [out,map_add,map_smul,we,← ve,removed_combination (C := C) i v]
    abel

theorem real_span_exchange {C : Fin n → V} {S : Finset (Fin n)} {i j : Fin n}
    (outside : ¬InRealSpan C S (C i)) (member : InRealSpan C (insert j S) (C i)) :
    InRealSpan C (insert i S) (C j) := by
  obtain ⟨v,vs,ve⟩ := member
  let y := removeWeight j v
  have ys := cut_support S j v vs
  have rep : C i=v j • C j+combination C y := ve.symm.trans (removed_combination j v)
  have nonzero : v j≠0 := by
    intro e
    apply outside
    rw [e,zero_smul,zero_add] at rep
    exact ⟨y,ys,rep.symm⟩
  let w := (v j)⁻¹ • (vertexWeight i-y)
  have both : weightSupport (vertexWeight i-y)⊆insert i S := by
    apply supported_sub
    · rw [vertexWeight_support]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · exact ys.trans (Finset.subset_insert _ _)
  refine ⟨w,(support_scaled _ _).trans both,?_⟩
  rw [w,map_smul,map_sub,vertexWeight_value,rep,add_sub_cancel_right,smul_smul,
    inv_mul_cancel₀ nonzero,one_smul]

/-- The NBC combinatorics operate directly on the column spans
over the reals. No rational realization of the real matroid is
required. -/
def realSpanRules (C : Fin n → V) : SpanRules n where
  spans s j := InRealSpan C (selectedSet s) (C j)
  mono := fun sub ⟨v,vs,ve⟩ => ⟨v,vs.trans ((included_iff_selectedSet _ _).mp sub),ve⟩
  cut := fun h k => real_span_cut h (by simpa only [selectedSet_adjoin] using k)
  exchange := fun h k => by
    rw [selectedSet_adjoin]
    exact real_span_exchange h (by simpa only [selectedSet_adjoin] using k)

theorem realSpanRules_self (C : Fin n → V) (s : Mask n) (j : Fin n)
    (h : Selected s j) : (realSpanRules C).spans s j := by
  refine ⟨vertexWeight j,?_ ,vertexWeight_value _ _⟩
  rw [vertexWeight_support]
  exact Finset.singleton_subset_iff.mpr ((mem_selectedSet _ _).mpr h)

theorem realSpanRules_independent (C : Fin n → V) (s : Mask n) :
    Independent (realSpanRules C) s ↔ FaceIndependent C (selectedSet s) := by
  constructor
  · intro ind w ws zero
    funext i
    change w i=0
    by_contra hi
    have has := (mem_selectedSet _ _).mp (ws ((mem_weightSupport _ _).mpr hi))
    apply ind i has
    let v := removeWeight i w
    let u := (- (w i)⁻¹) • v
    have reduced : weightSupport v⊆(selectedSet s).erase i :=
      cut_support ((selectedSet s).erase i) i w (by
        exact ws.trans (by intro j hj; by_cases e : j=i <;> simp [e,hj]))
    have vRep : combination C v=-(w i • C i) := by
      have eq := removed_combination (C := C) i w
      rw [zero] at eq
      calc
        _ = (w i • C i+combination C v)-(w i • C i) := by abel
        _ = _ := by rw [← eq]; simp
    refine ⟨u,(support_scaled _ _).trans (by rwa [selectedSet_omit]),?_⟩
    rw [u,map_smul,vRep,smul_neg,smul_smul,neg_mul,inv_mul_cancel₀ hi,neg_smul,one_smul,neg_neg]
  · intro ind i hs h
    obtain ⟨w,ws,we⟩ := h
    let z := vertexWeight i-w
    have ii : i∈selectedSet s := (mem_selectedSet _ _).mpr hs
    have wr : weightSupport w⊆(selectedSet s).erase i := by simpa only [selectedSet_omit] using ws
    have zs := supported_sub (S := selectedSet s)
      (by rw [vertexWeight_support]; exact Finset.singleton_subset_iff.mpr ii)
      (wr.trans (Finset.erase_subset _ _))
    have z0 : combination C z=0 := by simp [z,map_sub,vertexWeight_value,we]
    have eq := congrFun (ind z zs z0) i
    have w0 : w i=0 := span_restrict_weight wr (Finset.not_mem_erase _ _)
    simp [z,vertexWeight,Pi.sub_apply,w0] at eq

theorem realSpanRules_circuit (C : Fin n → V) (S : Finset (Fin n)) :
    Circuit (realSpanRules C) (setMask S) ↔ RealCircuit C S := by
  rw [Circuit,RealCircuit,realSpanRules_independent,selectedSet_setMask]
  constructor
  · rintro ⟨dep,proper⟩
    refine ⟨dep,?_⟩
    intro F strict w ws eq
    obtain ⟨a,aS,aF⟩ : ∃ a∈S, a∉F := by
      by_contra! h
      exact (not_le_of_gt (Finset.card_lt_card strict)) (Finset.card_le_card h)
    have cut := (realSpanRules_independent C _).mp (proper a ((selected_setMask _ _).mpr aS))
    apply cut w _ eq
    rw [selectedSet_omit,selectedSet_setMask]
    intro j hj
    have jf := ws hj
    exact Finset.mem_erase.mpr ⟨fun e => aF (e ▸ jf),strict.le jf⟩
  · rintro ⟨dep,proper⟩
    refine ⟨dep,?_⟩
    intro j js
    apply (realSpanRules_independent C _).mpr
    have hit := (selected_setMask _ _).mp js
    rw [selectedSet_omit,selectedSet_setMask]
    apply proper _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.erase_subset _ _,fun h => Finset.not_mem_erase j S (h.symm ▸ hit)⟩)

private theorem supportOf_toFinset (L : List (Fin n)) : supportOf L=setMask L.toFinset := by
  apply selectedSet_injective
  ext i
  simp [supportOf_selected]

theorem real_dependent_word (C : Fin n → V) (L : List (Fin n))
    (dep : ¬FaceIndependent C L.toFinset) (f : List (Fin n) → Int)
    (desc : Papers.FaceQuotientBoundary.Descends (circuitWord (realSpanRules C)) f) :
    f L=0 := by
  have d : ¬Independent (realSpanRules C) (supportOf L) := by
    rw [realSpanRules_independent,supportOf_toFinset,selectedSet_setMask]
    exact dep
  obtain ⟨s,circ,sub⟩ := exists_circuit_of_dependent (realSpanRules C) d
  let B := faceWord (selectedSet s)
  have setEq : supportOf B=s := by
    rw [supportOf_toFinset,faceWord_set]
    apply selectedSet_injective
    rw [selectedSet_setMask]
  have bc : circuitWord (realSpanRules C) B := by
    change Circuit (realSpanRules C) (supportOf B)
    rwa [setEq]
  have nonempty : B≠[] := by
    intro eq
    have z : supportOf ([] : List (Fin n))=s := by simpa [eq] using setEq
    apply circ.1
    intro j hj
    simp [← z,supportOf_selected] at hj
  exact Papers.FaceQuotientBoundary.dependent_word_zero _ f desc L B (faceWord_nodup _) nonempty bc
    (fun j hj => (supportOf_selected _ _).mp (sub j (setEq ▸ (supportOf_selected _ _).mpr hj)))

theorem real_dependent_boundary (C : Fin n → V) (L : List (Fin n))
    (dep : ¬FaceIndependent C L.toFinset) (f : List (Fin n) → Int)
    (desc : Papers.FaceQuotientBoundary.Descends (circuitWord (realSpanRules C)) f) :
    Papers.ExteriorBoundary.boundary L f=0 :=
  real_dependent_word C L dep (fun w => Papers.ExteriorBoundary.boundary w f)
    (Papers.FaceQuotientBoundary.descends_boundary _ _ desc)

end Papers.RealRadon
