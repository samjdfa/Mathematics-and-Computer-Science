import OrientationPapers.FanPrivateEvaluation
import OrientationPapers.NBCChainMap

namespace Papers.StressChase

open Papers.ConeIndicators Papers.RadonSupport Papers.FaceQuotientBoundary

abbrev AmbientColumn := Nat → Int
abbrev Arguments (i : Nat) := Fin i → AmbientColumn

def replaceArgument (u : Arguments i) (p : Fin i) (x : AmbientColumn) : Arguments i :=
  fun j => if j=p then x else u j

/-- Integral alternating forms encode the exterior coefficient
spaces without choosing a basis separately on every face. -/
structure ExteriorForm (i : Nat) where
  apply : Arguments i → Int
  linear : ∀ u p a b x y,
    apply (replaceArgument u p (fun k => a*x k-b*y k)) =
      a*apply (replaceArgument u p x)-b*apply (replaceArgument u p y)
  alternating : ∀ u (p q : Fin i), p≠q → u p=u q → apply u=0

namespace ExteriorForm

variable {i : Nat}

def zero : ExteriorForm i := ⟨fun _ => 0,by simp,by simp⟩

def add (F G : ExteriorForm i) : ExteriorForm i where
  apply U := F.apply U+G.apply U
  linear := by intro u p a b x y; rw [F.linear,G.linear,Int.mul_add,Int.mul_add]; omega
  alternating := by intro u p q ne same; rw [F.alternating u p q ne same,G.alternating u p q ne same,Int.zero_add]

def scale (a : Int) (F : ExteriorForm i) : ExteriorForm i where
  apply U := a*F.apply U
  linear := by intro u p b c x y; rw [F.linear,Int.mul_sub]; congr 1 <;> ac_rfl
  alternating := by intro u p q ne same; rw [F.alternating u p q ne same,Int.mul_zero]

def annihilates (F : ExteriorForm i) (C : E → AmbientColumn) (J : List E) : Prop :=
  ∀ e∈J, ∀ u p, F.apply (replaceArgument u p (C e))=0

private theorem linear_zero (F : ExteriorForm i) (u : Arguments i) (p : Fin i) :
    F.apply (replaceArgument u p (fun _ => 0))=0 := by
  simpa using F.linear u p 0 0 (fun _ => 0) (fun _ => 0)

private theorem linear_scale (F : ExteriorForm i) (u : Arguments i) (p : Fin i)
    (c : Int) (x : AmbientColumn) :
    F.apply (replaceArgument u p (fun k => c*x k))=c*F.apply (replaceArgument u p x) := by
  simpa only [Int.zero_mul,Int.sub_zero] using F.linear u p c 0 x x

theorem apply_evaluation (F : ExteriorForm i) (u : Arguments i) (p : Fin i)
    (C : E → AmbientColumn) (J : List E) (w : E → Int) :
    F.apply (replaceArgument u p (evaluation J C w)) =
      (J.map fun a => w a*F.apply (replaceArgument u p (C a))).sum := by
  induction J with
  | nil => exact linear_zero F u p
  | cons a J ih =>
    have step : evaluation (a::J) C w =
        (fun k => w a*C a k-(-1)*evaluation J C w k) := by
      funext k
      simp [evaluation,Int.neg_one_mul,Int.sub_neg_eq_add]
    rw [step,F.linear,ih]
    simp [Int.neg_one_mul,Int.sub_neg_eq_add]

theorem annihilates_span [DecidableEq E] (F : ExteriorForm i) (C : E → AmbientColumn) (J : List E)
    (ann : F.annihilates C J) (q : AmbientColumn) (belongs : InRationalSpan C J q) :
    ∀ u p, F.apply (replaceArgument u p q)=0 := by
  intro u p
  obtain ⟨d,d0,w,ws,h⟩ := belongs
  have eq : evaluation J C w=(fun k => d*q k) := funext h
  have test := apply_evaluation F u p C J w
  rw [eq,linear_scale] at test
  have terms : (J.map fun a => w a*F.apply (replaceArgument u p (C a)))=J.map (fun _ => (0 : Int)) :=
    List.map_congr_left fun a ha => by rw [ann a ha u p,Int.mul_zero]
  rw [terms] at test
  have sum0 (L : List E) : (L.map fun _ => (0 : Int)).sum=0 := by induction L <;> simp_all
  exact (Int.mul_eq_zero.mp (test.trans (sum0 J))).resolve_left d0

theorem annihilates_transport [DecidableEq E] (F : ExteriorForm i) (C : E → AmbientColumn)
    (J U : List E) (ann : F.annihilates C J) (contained : ∀ a∈U, InRationalSpan C J (C a)) :
    F.annihilates C U := fun a ha => F.annihilates_span C J ann (C a) (contained a ha)

def sum (L : List A) (f : A → ExteriorForm i) : ExteriorForm i :=
  L.foldr (fun a rest => (f a).add rest) zero

@[simp] theorem sum_apply (L : List A) (f : A → ExteriorForm i) (u : Arguments i) :
    (sum L f).apply u=(L.map fun a => (f a).apply u).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [sum,add,ih]

end ExteriorForm

section Coefficients

variable {n i : Nat} (C : Fin n → AmbientColumn)

abbrev StressCoefficient (i : Nat) := List (Fin n) → ExteriorForm i

def stressExpansion (fan : List (List (Fin n)))
    (expansion : List (Fin n) → WordSum (Fin n)) (v : StressCoefficient i) (J : List (Fin n)) :
    ExteriorForm i := ExteriorForm.sum fan (fun U => (v U).scale (expansionMatrix expansion J U))

theorem coefficient_zero_outside {E : Type} [DecidableEq E] (X : WordSum E) (w : List E)
    (absent : ∀ t∈X, t.2≠w) : coefficient X w=0 := by
  induction X with
  | nil => rfl
  | cons t X ih =>
    simp [coefficient,absent t List.mem_cons_self,
      show coefficient X w=0 from ih (fun u hu => absent u (List.mem_cons_of_mem _ hu))]

/-- The actual geometric expansion leaves exterior coefficients
in the annihilator of their new face. All nonzero terms have
exactly the original span. -/
theorem stressExpansion_annihilates (fan : List (List (Fin n)))
    (expansion : List (Fin n) → WordSum (Fin n)) (v : StressCoefficient i)
    (ann : ∀ U∈fan, (v U).annihilates C U)
    (span : ∀ U∈fan, ∀ t∈expansion U,
      ∀ j∈t.2, InRationalSpan C U (C j)) (J : List (Fin n)) :
    (stressExpansion fan expansion v J).annihilates C J := by
  classical
  intro j hj u p
  simp only [stressExpansion,ExteriorForm.sum_apply,ExteriorForm.scale]
  have terms (U : List (Fin n)) (hU : U∈fan) :
      expansionMatrix expansion J U*(v U).apply (replaceArgument u p (C j))=0 := by
    by_cases h : ∃ t∈expansion U, t.2=J
    · obtain ⟨t,ht,rfl⟩ := h
      rw [(v U).annihilates_span C U (ann U hU) _ (span U hU t ht j hj),Int.mul_zero]
    · have z := coefficient_zero_outside (expansion U) J (fun t ht e => h ⟨t,ht,e⟩)
      simp [expansionMatrix,z]
  have eq := List.map_congr_left terms
  rw [eq]
  induction fan <;> simp_all

/-- Injectivity of the actual fan map with exterior coefficients,
by testing the scalar matrix at each tuple of ambient vectors. -/
theorem stressExpansion_injective (T : SectionTriangulation (List.finRange n) C)
    (positive : ∃ k, ∀ j, 0<C j k) (fan nbc : List (List (Fin n)))
    (fanND : fan.Nodup) (nbcND : nbc.Nodup)
    (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·))
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ U∈fan, SameClass (Papers.BrokenCircuit.circuitWord (Papers.BrokenCircuit.integralSpanRules C))
      [(1,U)] (expansion U))
    (supported : ∀ U∈fan, ∀ z∈expansion U, z.2∈nbc)
    (v w : StressCoefficient i)
    (same : ∀ J∈nbc, ∀ u, (stressExpansion fan expansion v J).apply u=
      (stressExpansion fan expansion w J).apply u) :
    ∀ U∈fan, ∀ u, (v U).apply u=(w U).apply u := by
  intro U hU u
  let c (A : List (Fin n)) := (v A).apply u-(w A).apply u
  have zero (J : List (Fin n)) (hJ : J∈nbc) :
      (fan.map fun A => expansionMatrix expansion J A*c A).sum=0 := by
    have h := same J hJ u
    simp only [stressExpansion,ExteriorForm.sum_apply,ExteriorForm.scale] at h
    have diff (L : List (List (Fin n))) (f g : List (Fin n) → Int) :
        (L.map fun x => f x-g x).sum=(L.map f).sum-(L.map g).sum := by
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    simp only [c,Int.mul_sub,diff,h,Int.sub_self]
  exact Int.sub_eq_zero.mp
    (actual_fan_expansion_injective C T positive fan nbc fanND nbcND faces expansion valid supported c zero U hU)

end Coefficients

end Papers.StressChase
