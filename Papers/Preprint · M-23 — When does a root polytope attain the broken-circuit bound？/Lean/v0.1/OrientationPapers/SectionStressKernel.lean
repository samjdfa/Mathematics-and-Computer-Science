import OrientationPapers.RelativeExteriorComparison

namespace Papers.StressChase

open Papers.ConeIndicators Papers.RadonSupport Papers.FaceQuotientBoundary Papers.BrokenCircuit

structure IntegralWall where
  rows : List Nat
  coefficients : Nat → Int

def IntegralWall.apply (f : IntegralWall) (q : AmbientColumn) : Int :=
  (f.rows.map fun k => f.coefficients k*q k).sum

private theorem wall_evaluate (f : IntegralWall) (C : E → AmbientColumn) (U : List E) (w : E → Int) :
    f.apply (evaluation U C w)=evaluation U (fun j _ => f.apply (C j)) w 0 := by
  have linear (L : List Nat) (x y : AmbientColumn) (a : Int) :
      (L.map fun k => f.coefficients k*(a*x k+y k)).sum =
        a*(L.map fun k => f.coefficients k*x k).sum+(L.map fun k => f.coefficients k*y k).sum := by
    induction L with
    | nil => simp
    | cons k L ih =>
      simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
      have e : f.coefficients k*(a*x k)=a*(f.coefficients k*x k) := by ac_rfl
      omega
  induction U with
  | nil =>
    change (f.rows.map fun k => f.coefficients k*0).sum=0
    induction f.rows <;> simp_all
  | cons j U ih =>
    change (f.rows.map fun k => f.coefficients k*(w j*C j k+evaluation U C w k)).sum =
      w j*f.apply (C j)+evaluation U (fun j _ => f.apply (C j)) w 0
    rw [linear]
    exact congrArg (fun z => w j*f.apply (C j)+z) ih

private theorem wall_scale (f : IntegralWall) (a : Int) (q : AmbientColumn) :
    f.apply (fun k => a*q k)=a*f.apply q := by
  unfold IntegralWall.apply
  induction f.rows with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    rw [Int.mul_left_comm (f.coefficients k) a]

theorem wall_vanishes_on_span {E : Type} [DecidableEq E] (f : IntegralWall)
    (C : E → AmbientColumn) (U : List E) (vanish : ∀ j∈U, f.apply (C j)=0)
    (q : AmbientColumn) (qS : InRationalSpan C U q) : f.apply q=0 := by
  obtain ⟨d,d0,w,_,eq⟩ := qS
  have scalar : f.apply (evaluation U C w)=d*f.apply q := by
    rw [funext eq,wall_scale]
  have v := wall_evaluate f C U w
  have zero : evaluation U (fun j _ => f.apply (C j)) w 0=0 := by
    induction U with
    | nil => rfl
    | cons j U ih =>
      simp [evaluation,vanish j List.mem_cons_self,ih (fun i hi => vanish i (List.mem_cons_of_mem _ hi))]
  exact (Int.mul_eq_zero.mp (scalar.symm.trans (v.trans zero))).resolve_left d0

def SectionBoundary (C : Fin n → AmbientColumn) (U : List (Fin n)) : Prop :=
  ∃ f : IntegralWall, (∀ j, 0≤f.apply (C j)) ∧ (∃ j, 0<f.apply (C j)) ∧ ∀ j∈U, f.apply (C j)=0

noncomputable def sectionCut (C : Fin n → AmbientColumn) : BoundaryCut n := by
  classical
  exact ⟨fun U => decide (SectionBoundary C U),by
    intro U J h contained
    obtain ⟨f,nonnegative,somePositive,zero⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨f,nonnegative,somePositive,fun j hj => zero j (contained j hj)⟩⟩

/-- Being on the section boundary depends only on the full linear
span, as a supporting functional vanishes on the entire span. -/
theorem sectionCut_same_span (C : Fin n → AmbientColumn) (U J : List (Fin n))
    (un : U.Nodup) (jn : J.Nodup)
    (same : SameSpan (integralSpanRules C) (supportOf U) (supportOf J)) :
    (sectionCut C).discarded U=(sectionCut C).discarded J := by
  classical
  have toChart {V W : List (Fin n)} (vND : V.Nodup)
      (sub : ∀ j, (integralSpanRules C).spans (supportOf W) j → (integralSpanRules C).spans (supportOf V) j)
      (a : Fin n) (ha : a∈W) : InRationalSpan C V (C a) := by
    apply (chart_span_iff_clearingSpan C V vND _).mpr
    apply sub
    have e : clearingSpan C (supportOf W) (C a) := by
      refine ⟨1,by decide,delta a 1,?_ ,evaluation_single (List.finRange n) (Papers.Graph.fin_nd n)
        C a (Papers.Graph.fin_mem n a) 1⟩
      intro j hj
      have ne : j≠a := fun h => hj ((supportOf_selected _ _).mpr (h.symm ▸ ha))
      simp [delta,ne]
    exact e
  have eq : SectionBoundary C U ↔ SectionBoundary C J := by
    constructor
    · rintro ⟨f,pos,nz,zero⟩
      exact ⟨f,pos,nz,fun a ha => wall_vanishes_on_span f C U zero _ (toChart un
        (fun j h => (same j).mpr h) a ha)⟩
    · rintro ⟨f,pos,nz,zero⟩
      exact ⟨f,pos,nz,fun a ha => wall_vanishes_on_span f C J zero _ (toChart jn
        (fun j h => (same j).mp h) a ha)⟩
  change decide (SectionBoundary C U)=decide (SectionBoundary C J)
  rw [propext eq]

private theorem expansion_zero_discarded (cut : BoundaryCut n) (L : List (List (Fin n)))
    (expansion : List (Fin n) → WordSum (Fin n)) (q : StressCoefficient i)
    (preserves : ∀ U∈L, ∀ t∈expansion U, cut.discarded t.2=cut.discarded U)
    (J : List (Fin n)) (drop : cut.discarded J=true) (u : Arguments i) :
    (stressExpansion L expansion (stressProject cut q) J).apply u=0 := by
  classical
  simp only [stressExpansion,ExteriorForm.sum_apply,ExteriorForm.scale]
  have term (U : List (Fin n)) (hu : U∈L) :
      expansionMatrix expansion J U*(stressProject cut q U).apply u=0 := by
    by_cases h : cut.discarded U=true
    · simp [stressProject,ExteriorForm.zero,h]
    · have no : ∀ t∈expansion U, t.2≠J := by
        intro t ht eq
        have yes := preserves U hu t ht
        exact h (by simpa [eq,drop] using yes.symm)
      rw [expansionMatrix,coefficient_zero_outside _ _ no,Int.zero_mul]
  rw [List.map_congr_left term]
  induction L <;> simp_all

/-- The relative fan map remains injective when restricted to
retained exterior face coefficients. -/
theorem relative_exterior_injective (C : Fin n → AmbientColumn)
    (T : SectionTriangulation (List.finRange n) C) (positive : ∃ k, ∀ e, 0<C e k)
    (fan nbc : List (List (Fin n))) (fanND : fan.Nodup) (nbcND : nbc.Nodup)
    (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·))
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ U∈fan, SameClass (circuitWord (integralSpanRules C)) [(1,U)] (expansion U))
    (covered : ∀ U∈fan, ∀ t∈expansion U, t.2∈nbc)
    (preserves : ∀ U∈fan, ∀ t∈expansion U, (sectionCut C).discarded t.2=(sectionCut C).discarded U)
    (v w : StressCoefficient i)
    (same : ∀ J∈nbc, ∀ u, (relativeStressExpansion (sectionCut C) fan expansion v J).apply u=
      (relativeStressExpansion (sectionCut C) fan expansion w J).apply u) :
    ∀ U∈fan, (sectionCut C).discarded U=false → ∀ u, (v U).apply u=(w U).apply u := by
  let flag := sectionCut C
  have absolute (J : List (Fin n)) (hJ : J∈nbc) (u : Arguments i) :
      (stressExpansion fan expansion (stressProject flag v) J).apply u=
        (stressExpansion fan expansion (stressProject flag w) J).apply u := by
    cases h : flag.discarded J
    · simpa [relativeStressExpansion,stressProject,h,flag] using same J hJ u
    · rw [expansion_zero_discarded flag fan expansion v preserves J h u,
        expansion_zero_discarded flag fan expansion w preserves J h u]
  intro U hU keep u
  have eq := stressExpansion_injective C T positive fan nbc fanND nbcND faces expansion valid covered
    (stressProject flag v) (stressProject flag w) absolute U hU u
  simpa [stressProject,flag,keep] using eq

end Papers.StressChase
