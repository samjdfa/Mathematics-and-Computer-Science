import OrientationPapers.BarycentricMinors

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary

variable {E : Type} [DecidableEq E]

def barycentricSupport (B : List E) (w : E → Int) : List E := B.filter fun i => decide (0<w i)

def barycentricDependence (p : E) (w : E → Int) (d : Int) (i : E) : Int :=
  if i=p then -d else w i

private theorem barycentric_eval_agree (C : E → Nat → Int) (B : List E) (p : E)
    (notIn : p∉B) (w : E → Int) (d : Int) (k : Nat) :
    evaluation B C (barycentricDependence p w d) k=evaluation B C w k := by
  unfold evaluation
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have ne : i≠p := fun e => notIn (e ▸ hi)
  simp [barycentricDependence,ne]

/-- The circuit controlling a barycentric insertion consists exactly
of the new column and the positive support. Independence of the old
basis gives uniqueness of the relation and hence minimal support. -/
theorem active_barycentric_circuit (C : E → Nat → Int) (B : List E) (p : E)
    (nd : B.Nodup) (notIn : p∉B) (ind : Papers.RadonSupport.Independent B C B)
    (w : E → Int) (d : Int) (dpos : 0<d) (support : Supported B w)
    (nonnegative : ∀ i, 0≤w i) (represented : ∀ k, evaluation B C w k=d*C p k) :
    StrictCircuit (p::barycentricSupport B w) C (p::barycentricSupport B w) (barycentricDependence p w d) := by
  let A := barycentricSupport B w
  let U := p::A
  let z := barycentricDependence p w d
  have inside (i : E) (hi : i∈A) : i∈B := (List.mem_filter.mp hi).1
  have positive (i : E) (hi : i∈A) : 0<w i := by simpa using (List.mem_filter.mp hi).2
  have pNot : p∉A := fun h => notIn (inside p h)
  have aND : A.Nodup := nd.filter _
  have uND : U.Nodup := List.nodup_cons.mpr ⟨pNot,aND⟩
  have wA : Supported A w := by
    intro j hj
    by_cases jb : j∈B
    · by_contra h
      have pos : 0<w j := lt_of_le_of_ne (nonnegative j) (Ne.symm h)
      exact hj (List.mem_filter.mpr ⟨jb,by simp [pos]⟩)
    · exact support j jb
  have zS : Supported U z := by
    intro i hi
    have iP : i≠p := fun e => hi (List.mem_cons.mpr (.inl e))
    have iA : i∉A := fun h => hi (List.mem_cons_of_mem _ h)
    simp [z,barycentricDependence,iP,wA i iA]
  have active (i : E) (hi : i∈U) : z i≠0 := by
    rcases List.mem_cons.mp hi with rfl | ha
    · simp [z,barycentricDependence,Int.ne_of_gt dpos]
    · have ne : i≠p := fun e => pNot (e ▸ ha)
      simp [z,barycentricDependence,ne,Int.ne_of_gt (positive i ha)]
  have null (k : Nat) : evaluation U C z k=0 := by
    change z p*C p k+evaluation A C z k=0
    rw [barycentric_eval_agree C A p pNot w d,
      evaluation_extend_supported A B C w aND nd wA inside,represented]
    simp [z,barycentricDependence,Int.neg_mul]
  have pinject (v : E → Int) (vS : Supported U v) (v0 : ∀ k, evaluation U C v k=0)
      (p0 : v p=0) : ∀ i, v i=0 := by
    have vs : Supported A v := by
      intro i hi
      by_cases z : i=p
      · simpa [z] using p0
      · exact vS i (fun h => (List.mem_cons.mp h).elim z hi)
    have bv : Supported B v := fun i hi => vs i (fun h => hi (inside i h))
    have nullB (k : Nat) : evaluation B C v k=0 := by
      rw [← evaluation_extend_supported A B C v aND nd vs inside]
      have e := v0 k
      change v p*C p k+evaluation A C v k=0 at e
      simpa [p0] using e
    exact ind v bv nullB
  refine ⟨by simp [U],zS,active,null,?_⟩
  intro v vs vn i hi vi j
  let t (i : E) := z p*v i-v p*z i
  have ts : Supported U t := by intro i hi; simp [t,zS i hi,vs i hi]
  have tn (k : Nat) : evaluation U C t k=0 := by
    rw [evaluation_combine,vn,null,Int.mul_zero,Int.mul_zero,Int.sub_zero]
  have tp : t p=0 := by simp [t,Int.mul_comm]
  have gone := pinject t ts tn tp
  have zi : z i≠0 := active i hi
  have vpi := gone i
  simp only [t,vi,Int.mul_zero,Int.zero_sub] at vpi
  have vp : v p=0 := by
    have prod : v p*z i=0 := by omega
    exact (Int.mul_eq_zero.mp prod).resolve_right zi
  exact pinject v vs vn vp j

/-- The oriented basis replacement identity uses the actual
barycentric circuit found inside the extended word. -/
theorem barycentric_replace_class (C : Fin n → Nat → Int) (B : List (Fin n)) (p : Fin n)
    (nd : B.Nodup) (notIn : p∉B) (ind : Papers.RadonSupport.Independent B C B)
    (w : Fin n → Int) (d : Int) (dpos : 0<d) (support : Supported B w)
    (nonnegative : ∀ i, 0≤w i) (represented : ∀ k, evaluation B C w k=d*C p k)
    (f : List (Fin n) → Int) (desc : Descends (circuitWord (integralSpanRules C)) f) :
    f B=Papers.ExteriorBoundary.boundary B (fun J => f (p::J)) := by
  let A := barycentricSupport B w
  let U := p::A
  have full : U.Nodup := List.nodup_cons.mpr ⟨fun h => notIn (List.mem_filter.mp h).1,nd.filter _⟩
  have circuit := strict_integral_circuit_word C U full (barycentricDependence p w d)
    (active_barycentric_circuit C B p nd notIn ind w d dpos support nonnegative represented)
  refine circuit_replacement_class _ f desc p B U full (by simp [U]) circuit ?_
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ina
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.mp ina).1

/-- If a deleted coefficient is zero, the active circuit survives
in the replacement word, so that term vanishes in the quotient. -/
theorem inactive_replacement_zero (C : Fin n → Nat → Int) (L R : List (Fin n)) (a p : Fin n)
    (nd : (L++a::R).Nodup) (notIn : p∉L++a::R)
    (ind : Papers.RadonSupport.Independent (L++a::R) C (L++a::R))
    (w : Fin n → Int) (d : Int) (dpos : 0<d) (support : Supported (L++a::R) w)
    (nonnegative : ∀ i, 0≤w i) (represented : ∀ k, evaluation (L++a::R) C w k=d*C p k)
    (zero : w a=0) (f : List (Fin n) → Int)
    (desc : Descends (circuitWord (integralSpanRules C)) f) : f (p::(L++R))=0 := by
  let B := L++a::R
  let A := barycentricSupport B w
  let U := p::A
  have full : U.Nodup := List.nodup_cons.mpr ⟨fun h => notIn (List.mem_filter.mp h).1,nd.filter _⟩
  have circuit := strict_integral_circuit_word C U full (barycentricDependence p w d)
    (active_barycentric_circuit C B p nd notIn ind w d dpos support nonnegative represented)
  refine dependent_word_zero _ f desc _ U full (by simp [U]) circuit ?_
  intro j hj
  rcases List.mem_cons.mp hj with rfl | rem
  · exact List.mem_cons_self
  · have h := (List.mem_filter.mp rem).1
    have pos : 0<w j := by simpa using (List.mem_filter.mp rem).2
    have different : j≠a := fun e => by subst j; omega
    exact List.mem_cons_of_mem _ (by simpa [B,List.mem_append,List.mem_cons,different] using h)

end Papers.ConeIndicators
