import OrientationPapers.Circuits
import OrientationPapers.RadonIntersection
import OrientationPapers.GraphBase

namespace Papers.BrokenCircuit

open Papers.RadonSupport (evaluation evaluation_combine delta evaluation_single Supported)

variable {n : Nat}

def SupportedMask (s : Mask n) (v : Fin n → Int) : Prop :=
  ∀ i, ¬ Selected s i → v i = 0

def clearingSpan (b : Fin n → Nat → Int) (s : Mask n) (x : Nat → Int) : Prop :=
  ∃ d : Int, d ≠ 0 ∧ ∃ v : Fin n → Int, SupportedMask s v ∧
    ∀ j, evaluation (List.finRange n) b v j = d * x j

private theorem evaluate_add (labels : List E) (b : E → Nat → Int) (v w : E → Int) (j : Nat) :
    evaluation labels b (fun k => v k + w k) j =
      evaluation labels b v j + evaluation labels b w j := by
  induction labels with
  | nil => simp [evaluation]
  | cons i labels ih =>
    simp only [evaluation, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.add_mul]
    omega

private theorem evaluate_scale (labels : List E) (b : E → Nat → Int)
    (t : Int) (v : E → Int) (j : Nat) :
    evaluation labels b (fun k => t*v k) j = t * evaluation labels b v j := by
  induction labels with
  | nil => simp [evaluation]
  | cons i labels ih =>
    simp only [evaluation, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih, Int.mul_assoc]

private theorem drop_selected (s : Mask n) (i : Fin n) (v : Fin n → Int)
    (vs : SupportedMask (adjoin s i) v) :
    SupportedMask s (fun k => v k - delta i (v i) k) := by
  intro k missing
  by_cases eq : k = i
  · subst k; simp [delta]
  · have no : ¬ Selected (adjoin s i) k := fun h =>
      (selected_adjoin.mp h).elim missing eq
    simp [vs k no, delta, eq]

private theorem evaluate_drop (b : Fin n → Nat → Int) (i : Fin n) (v : Fin n → Int) (j : Nat) :
    evaluation (List.finRange n) b (fun k => v k-delta i (v i) k) j =
      evaluation (List.finRange n) b v j-v i*b i j := by
  have combine := evaluation_combine (List.finRange n) b v (delta i (v i)) 1 1 j
  have one := evaluation_single (List.finRange n) (Papers.Graph.fin_nd n) b i
    (Papers.Graph.fin_mem n i) (v i) j
  simpa [one] using combine

theorem clearingSpan_mono {b : Fin n → Nat → Int} {s t : Mask n} {x : Nat → Int}
    (incl : Included s t) : clearingSpan b s x → clearingSpan b t x := by
  rintro ⟨d, h, v, vs, ev⟩
  exact ⟨d, h, v, fun i no => vs i (fun iS => no (incl i iS)), ev⟩

theorem clearingSpan_cut {b : Fin n → Nat → Int} {s : Mask n} {i : Fin n} {x : Nat → Int}
    (dependent : clearingSpan b s (b i)) (span : clearingSpan b (adjoin s i) x) :
    clearingSpan b s x := by
  obtain ⟨a, an, c, cs, evc⟩ := dependent
  obtain ⟨d, dn, v, vs, evv⟩ := span
  let u := fun k => v k - delta i (v i) k
  have us : SupportedMask s u := drop_selected s i v vs
  let w := fun k => a*u k + v i*c k
  have ws : SupportedMask s w := by intro k hk; simp [w, us k hk, cs k hk]
  refine ⟨a*d, Int.mul_ne_zero an dn, w, ws, ?_⟩
  intro j
  have dropped := evaluate_drop b i v j
  change evaluation (List.finRange n) b u j = _ at dropped
  unfold w
  rw [evaluate_add, evaluate_scale, evaluate_scale, dropped, evv, evc, Int.mul_sub]
  rw [Int.mul_assoc a d, Int.mul_left_comm a (v i)]
  simp [Int.mul_assoc]

theorem clearingSpan_exchange {b : Fin n → Nat → Int} {s : Mask n} {i k : Fin n}
    (outside : ¬ clearingSpan b s (b i))
    (inside : clearingSpan b (adjoin s k) (b i)) :
    clearingSpan b (adjoin s i) (b k) := by
  obtain ⟨d, dn, v, vs, ev⟩ := inside
  let u := fun j => v j - delta k (v k) j
  have us : SupportedMask s u := drop_selected s k v vs
  have nz : v k ≠ 0 := by
    intro zero
    apply outside
    refine ⟨d, dn, u, us, fun j => ?_⟩
    simpa [u, zero, ev j] using evaluate_drop b k v j
  let w := fun j => delta i d j - u j
  have ws : SupportedMask (adjoin s i) w := by
    intro j none
    have ns : ¬ Selected s j := fun h => none (selected_adjoin.mpr (Or.inl h))
    have ne : j ≠ i := fun eq => none (selected_adjoin.mpr (Or.inr eq))
    simp [w, delta, ne, us j ns]
  refine ⟨v k, nz, w, ws, ?_⟩
  intro j
  have dropped := evaluate_drop b k v j
  change evaluation (List.finRange n) b u j = _ at dropped
  have diff := evaluation_combine (List.finRange n) b (delta i d) u 1 1 j
  have eq := evaluation_single (List.finRange n) (Papers.Graph.fin_nd n) b i
    (Papers.Graph.fin_mem n i) d j
  change evaluation (List.finRange n) b w j = _
  simp only [Int.one_mul, ← w] at diff
  rw [diff, eq, dropped, ev j]
  omega

/-- The rational span exchange rule for integral columns, using
cleared denominators throughout. This applies in particular to every
incidence configuration in the root-polytope argument. -/
def integralSpanRules (b : Fin n → Nat → Int) : SpanRules n where
  spans s i := clearingSpan b s (b i)
  mono := clearingSpan_mono
  cut := clearingSpan_cut
  exchange := clearingSpan_exchange

end Papers.BrokenCircuit
