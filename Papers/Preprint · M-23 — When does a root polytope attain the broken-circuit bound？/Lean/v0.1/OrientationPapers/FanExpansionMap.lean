import OrientationPapers.NBCCoordinates
import OrientationPapers.RelativeStressMap

namespace Papers.FaceQuotientBoundary

variable {E : Type} [DecidableEq E]

def expansionMatrix (expansion : List E → WordSum E) (v w : List E) : Int :=
  coefficient (expansion w) v

private theorem sum_product_order {A B : Type} (L : List A) (R : List B)
    (f : A → B → Int) :
    (L.map fun a => (R.map (f a)).sum).sum =
      (R.map fun b => (L.map fun a => f a b).sum).sum := by
  have plus {X : Type} (S : List X) (g h : X → Int) :
      (S.map fun x => g x+h x).sum=(S.map g).sum+(S.map h).sum := by
    induction S with
    | nil => rfl
    | cons p S ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction L with
  | nil =>
    induction R with
    | nil => rfl
    | cons r R ih => simp [ih]
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [plus]

private theorem sum_product_left {E : Type} (L : List E) (c : Int) (f : E → Int) :
    (L.map fun x => c*f x).sum=c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp [ih,Int.mul_add]

/-- Testing the NBC expansion matrix against a functional on the
actual circuit quotient recovers the original fan-face sum. -/
theorem expansionMatrix_evaluates (circuit : List E → Prop) (fan nbc : List (List E))
    (nbcDistinct : nbc.Nodup) (expansion : List E → WordSum E)
    (valid : ∀ w∈fan, SameClass circuit [(1,w)] (expansion w))
    (supported : ∀ w∈fan, ∀ z∈expansion w, z.2∈nbc)
    (c : List E → Int) (f : List E → Int) (descends : Descends circuit f) :
    (fan.map fun w => c w*f w).sum =
      (nbc.map fun v => (fan.map fun w => expansionMatrix expansion v w*c w).sum*f v).sum := by
  have each (w : List E) (hw : w∈fan) : c w*f w =
      (nbc.map fun v => expansionMatrix expansion v w*c w*f v).sum := by
    have hx := valid w hw f descends
    have h : f w=evaluate (expansion w) f := by simpa [evaluate] using hx
    rw [h,evaluate_coordinates _ nbc nbcDistinct (supported w hw),← sum_product_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    unfold expansionMatrix
    ac_rfl
  rw [List.map_congr_left each,sum_product_order]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  have h := sum_product_left fan (f v) (fun w => expansionMatrix expansion v w*c w)
  simpa only [Int.mul_comm,Int.mul_left_comm] using h

/-- Generic private evaluations force the actual expansion matrix
to be injective on fan-face coefficients. This uses no
independence hypothesis on the expansion matrix. -/
theorem fan_expansion_injective (circuit : List E → Prop) (fan nbc : List (List E))
    (fanDistinct : fan.Nodup) (nbcDistinct : nbc.Nodup) (expansion : List E → WordSum E)
    (valid : ∀ w∈fan, SameClass circuit [(1,w)] (expansion w))
    (supported : ∀ w∈fan, ∀ z∈expansion w, z.2∈nbc)
    (privatePoint : ∀ w∈fan, ∃ f, Descends circuit f ∧ f w≠0 ∧
      ∀ v∈fan, v≠w → f v=0)
    (c : List E → Int) (zero : ∀ v∈nbc, (fan.map fun w => expansionMatrix expansion v w*c w).sum=0) :
    ∀ w∈fan, c w=0 := by
  classical
  intro w hw
  obtain ⟨f,descends,nz,other⟩ := privatePoint w hw
  have eq := expansionMatrix_evaluates circuit fan nbc nbcDistinct expansion valid supported c f descends
  have target : (nbc.map fun v => (fan.map fun w => expansionMatrix expansion v w*c w).sum*f v).sum=0 := by
    have eq' : (nbc.map fun v => (fan.map fun w => expansionMatrix expansion v w*c w).sum*f v) =
        nbc.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro j hj
      rw [zero j hj,Int.zero_mul]
    rw [eq']
    induction nbc with
    | nil => rfl
    | cons j js ih => simp [ih]
  rw [target] at eq
  have only : (fan.map fun v => c v*f v)=fan.map (fun v => RadonSupport.delta w (f w) v*c v) := by
    apply List.map_congr_left
    intro v hv
    by_cases h : v=w
    · subst v
      simp [RadonSupport.delta,Int.mul_comm]
    · simp [RadonSupport.delta,h,other v hv h]
  rw [only] at eq
  change RadonSupport.evaluation fan (fun v (_ : Nat) => c v) (RadonSupport.delta w (f w)) 0=0 at eq
  rw [RadonSupport.evaluation_single fan fanDistinct _ w hw] at eq
  exact (Int.mul_eq_zero.mp eq).resolve_left nz

end Papers.FaceQuotientBoundary
