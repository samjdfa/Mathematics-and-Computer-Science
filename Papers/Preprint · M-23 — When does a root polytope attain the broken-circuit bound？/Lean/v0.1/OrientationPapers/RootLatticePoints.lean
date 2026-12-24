import OrientationPapers.EliminateInequalities
import OrientationPapers.LatticeBall

namespace Papers.GraphSupportRule

open Papers.RationalLift Papers.GenericFanPoints CycleReduction FlowRounding

variable {n : Nat} (D : Orientation (Fin n)) (e : Enumeration (Label D))

theorem perm_of_same_members {E : Type} [DecidableEq E] (xs ys : List E)
    (xn : xs.Nodup) (yn : ys.Nodup) (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b _ => exact ((same b).mpr List.mem_cons_self).elim
  | cons a xs ih =>
    obtain ⟨na, tail⟩ := List.nodup_cons.mp xn
    have present : a ∈ ys := (same a).mp List.mem_cons_self
    have perm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase present
    have nd := List.nodup_cons.mp (perm.nodup_iff.mp yn)
    refine (List.Perm.cons a (ih _ tail nd.2 ?_)).trans perm.symm
    intro b
    have both := (same b).trans perm.mem_iff
    simp only [List.mem_cons] at both
    by_cases eq : b = a
    · subst b
      exact ⟨fun h => (na h).elim, fun h => (nd.1 h).elim⟩
    · simpa [eq] using both

private theorem label_arcs_perm : (e.items.map Subtype.val).Perm D.arcs := by
  apply perm_of_same_members _ _ (Graph.nodup_map (fun x y eq => Subtype.ext eq) e.items e.unique) D.unique
  intro a
  constructor
  · rintro ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.property
  · exact fun h => List.mem_map.mpr ⟨⟨a,h⟩, e.full _, rfl⟩

theorem int_sum_perm {xs ys : List Int} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons a _ h => simp [h]
  | swap a b _ => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem net_by_labels (w : Label D → Int) (v : Fin n) :
    (net D).eval w v = (e.items.map fun a => w a * Circulation.incidence a.val v).sum := by
  have h := int_sum_perm ((label_arcs_perm D e).map
    (fun a => extend D w a * Circulation.incidence a v))
  simpa only [net, List.map_map, Function.comp_def, extend_label] using h.symm

theorem linearForm_get (xs : List E) (a w : E → Int) :
    linearForm xs.length (fun j => a (xs.get j)) (fun j => w (xs.get j)) =
      (xs.map fun i => a i*w i).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change a i*w i + linearForm xs.length (fun j => a (xs.get j)) (fun j => w (xs.get j)) =
      a i*w i + (xs.map fun i => a i*w i).sum
    rw [ih]

private theorem negativeForm (m : Nat) (a x : Fin m → Int) :
    linearForm m (fun j => -a j) x = -linearForm m a x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [linearForm, Int.neg_mul, ih]; omega

private theorem unitForm (m : Nat) (i : Fin m) (x : Fin m → Int) :
    linearForm m (fun j => if i=j then 1 else 0) x = x i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      have zero (a : Fin m → Int) : linearForm m (fun _ => 0) a = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => simp [linearForm, ih]
      simp [linearForm, zero]
    | succ i => simp [linearForm, ih]

private noncomputable def locator (a : Label D) : Fin e.items.length :=
  Classical.choose (List.mem_iff_get.mp (e.full a))

private theorem locator_correct (a : Label D) : e.items.get (locator D e a) = a :=
  Classical.choose_spec (List.mem_iff_get.mp (e.full a))

private theorem locator_get (j : Fin e.items.length) : locator D e (e.items.get j) = j := by
  have eq := locator_correct D e (e.items.get j)
  first | exact (List.get_inj_iff e.unique).mp eq
        | exact List.get_injective e.unique eq | exact?

private def incidentRow (v : Fin n) : Fin e.items.length → Int :=
  fun j => Circulation.incidence (e.items.get j).val v

def rootRows (budget : Nat) (v : Fin n → Int) : List (Inequality e.items.length) :=
  ((List.finRange e.items.length).map
    (fun i => ⟨fun j => if i=j then 1 else 0, 0⟩)) ++
  ((List.finRange n).flatMap
    (fun i => [⟨incidentRow D e i, v i⟩, ⟨fun j => -incidentRow D e i j, -v i⟩])) ++
  [⟨fun _ => -1, -(budget : Int)⟩]

/-- Nonnegative weights of total at most j and the given incidence
vector. The leftover coefficient is assigned to zero in conv(0,a_e).
The scalar operations are those of the ambient ordered vector space. -/
def rootHullMembership (A : OrderedCoordinates K) (budget : Nat) (v : Fin n → Int) : Prop :=
  A.Feasible e.items.length (rootRows D e budget v)

theorem rootHull_rational_to_integral (budget : Nat) (v : Fin n → Int)
    (feasible : RationalFeasible e.items.length (rootRows D e budget v)) :
    integralBall D e budget v := by
  obtain ⟨d, dp, x, solves⟩ := feasible
  let w (a : Label D) := x (locator D e a)
  have eq (j : Fin e.items.length) : w (e.items.get j) = x j := by simp [w, locator_get]
  have positive (a : Label D) : 0 ≤ w a := by
    let i := locator D e a
    let row : Inequality e.items.length := ⟨fun j => if i=j then 1 else 0, 0⟩
    have h : row ∈ rootRows D e budget v := by
      apply List.mem_append.mpr
      exact Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨i, Graph.fin_mem _ i, rfl⟩)))
    have bound := solves row h
    simpa [row, unitForm, w, i] using bound
  have formNet (i : Fin n) : linearForm e.items.length (incidentRow D e i) x =
      (net D).eval w i := by
    rw [net_by_labels D e w i]
    have lin := linearForm_get e.items (fun a => Circulation.incidence a.val i) w
    simp only [eq, ← incidentRow] at lin
    simpa only [Int.mul_comm] using lin
  have balances : (net D).eval w = fun i => d * v i := by
    funext i
    let lo : Inequality e.items.length := ⟨incidentRow D e i, v i⟩
    let hi : Inequality e.items.length := ⟨fun j => -incidentRow D e i j, -v i⟩
    have lm : lo ∈ rootRows D e budget v := List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_flatMap.mpr ⟨i, Graph.fin_mem _ i, by simp [lo]⟩))))
    have hm : hi ∈ rootRows D e budget v := List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_flatMap.mpr ⟨i, Graph.fin_mem _ i, by simp [hi]⟩))))
    have l := solves lo lm
    have h := solves hi hm
    simp only [lo, formNet] at l
    simp only [hi, negativeForm, formNet, Int.neg_mul] at h
    rw [Int.mul_comm]
    omega
  have cost : load e w ≤ d*(budget : Int) := by
    let charge : Inequality e.items.length := ⟨fun _ => -1, -(budget : Int)⟩
    have mem : charge ∈ rootRows D e budget v := List.mem_append.mpr (Or.inr (by simp [charge]))
    have h := solves charge mem
    have lin := linearForm_get e.items (fun _ => (1 : Int)) w
    simp only [eq, Int.one_mul, ← load] at lin
    simp only [charge, Int.neg_mul, show (-1 : Int) = -(1 : Int) by rfl,
      negativeForm, lin] at h
    rw [Int.mul_comm]
    omega
  have rep := (integral_load_representation D e budget v).mp
  refine rep ⟨d.toNat, by omega, w, positive, ?_, ?_⟩
  · simpa only [Int.toNat_of_nonneg dp.le] using balances
  · simpa only [Int.toNat_of_nonneg dp.le] using cost

theorem rootHull_lattice_point (A : OrderedCoordinates K) (budget : Nat) (v : Fin n → Int) :
    rootHullMembership D e A budget v → v ∈ successiveNets D e budget :=
  fun h => (successiveNets_mem D e budget v).mpr
    (rootHull_rational_to_integral D e budget v (A.rationalize _ _ h))

private theorem scalar_evaluate_integer (A : OrderedCoordinates K) (m : Nat)
    (a x : Fin m → Int) :
    A.evaluate m a (fun j => A.integer (x j)) = A.integer (linearForm m a x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [RationalLift.OrderedCoordinates.evaluate, linearForm, ih, ← A.integer_scale,
      ← A.integer_add]

/-- The integral load ball gives a scalar representation by embedding
its coefficients. Together with rationalization this is equality of
the two lattice-point sets for every dilation, including zero. -/
theorem integral_rootHull (A : OrderedCoordinates K) (budget : Nat) (v : Fin n → Int)
    (member : integralBall D e budget v) : rootHullMembership D e A budget v := by
  obtain ⟨w, nw, balance, cost⟩ := member
  let x : Fin e.items.length → Int := fun j => w (e.items.get j)
  have flow (i : Fin n) : linearForm e.items.length (incidentRow D e i) x = v i := by
    have f := linearForm_get e.items (fun a => Circulation.incidence a.val i) w
    change _ = v i
    rw [← congrFun balance i, net_by_labels D e w]
    simpa [incidentRow, x, Int.mul_comm] using f
  have total : linearForm e.items.length (fun _ => (1 : Int)) x = load e w := by
    simpa [x, load] using linearForm_get e.items (fun _ => (1 : Int)) w
  refine ⟨fun j => A.integer (x j), ?_⟩
  intro r mem
  rw [scalar_evaluate_integer]
  apply (A.integer_le _ _).mpr
  rcases List.mem_append.mp mem with old | last
  · rcases List.mem_append.mp old with units | balanceRows
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp units
      simpa only [unitForm] using nw (e.items.get i)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp balanceRows
      simp only [List.mem_cons, List.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [flow]
      · simp [negativeForm, flow]
  · have eq := List.mem_singleton.mp last
    subst r
    simp only [show (-1 : Int) = -(1 : Int) by rfl, negativeForm, total]
    omega

theorem rootHull_lattice_iff (A : OrderedCoordinates K) (budget : Nat) (v : Fin n → Int) :
    rootHullMembership D e A budget v ↔ v ∈ successiveNets D e budget :=
  ⟨rootHull_lattice_point D e A budget v, fun h =>
    integral_rootHull D e A budget v ((successiveNets_mem D e budget v).mp h)⟩

end Papers.GraphSupportRule
