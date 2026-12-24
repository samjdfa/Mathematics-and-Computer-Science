import OrientationPapers.FractionalCycle

namespace Papers.GraphSupportRule

open Circulation CycleReduction FlowRounding

variable {V : Type} [DecidableEq V]

def fractionalArcs (D : Orientation V) (den : Int) (w : Label D → Int) : List (Arc V) :=
  D.arcs.filter (fun a => decide (extend D w a % den ≠ 0))

def fractionalSupport (D : Orientation V) (den : Int) (w : Label D → Int) : List (Arc V) :=
  fractionalArcs D den w ++ (fractionalArcs D den w).map reverseArc

theorem fractional_mem {D : Orientation V} {den : Int} {w : Label D → Int} {a : Arc V} :
    a ∈ fractionalArcs D den w ↔ a ∈ D.arcs ∧ extend D w a % den ≠ 0 := by
  simp [fractionalArcs]

theorem support_mem {D : Orientation V} {den : Int} {w : Label D → Int} {a : Arc V} :
    a ∈ fractionalSupport D den w ↔
      a ∈ fractionalArcs D den w ∨ reverseArc a ∈ fractionalArcs D den w := by
  simp only [fractionalSupport, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨b, hb, eq⟩)
    · exact .inl h
    · have h := congrArg reverseArc eq
      exact .inr (by simpa only [reverseArc_twice, ← h] using hb)
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨_, h, reverseArc_twice _⟩

private theorem sum_divides {α : Type} (xs : List α) (f : α → Int) {d : Int}
    (h : ∀ i ∈ xs, d ∣ f i) : d ∣ (xs.map f).sum := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons i xs ih =>
    exact Int.dvd_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem sum_map_perm {α : Type} {xs ys : List α} (perm : xs.Perm ys) (f : α → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b xs => simp [Int.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- At a vertex of integral scaled net, a single fractional incident
edge is impossible. Its contribution would have nonzero remainder. -/
theorem fractional_no_leaf (D : Orientation V) (den : Int) (w : Label D → Int)
    (divides : ∀ v, den ∣ (net D).eval w v)
    {x y : V} (edge : (x,y) ∈ fractionalSupport D den w) :
    ∃ z, z ≠ y ∧ (x,z) ∈ fractionalSupport D den w := by
  classical
  by_cases hasNeighbor : ∃ z, z ≠ y ∧ (x,z) ∈ fractionalSupport D den w
  · exact hasNeighbor
  · exfalso
    have ne : x ≠ y := by
      intro eq
      subst y
      have hm := (support_mem.mp edge).elim id (by simpa [reverseArc])
      have orig := (fractional_mem.mp hm).1
      exact D.direction _ orig (by simpa [reverseArc] using orig)
    obtain ⟨a, orig, frac, shape⟩ : ∃ a, a ∈ D.arcs ∧ extend D w a % den ≠ 0 ∧
        (a = (x,y) ∨ a = (y,x)) := by
      rcases support_mem.mp edge with direct | reverse
      · exact ⟨(x,y), (fractional_mem.mp direct).1, (fractional_mem.mp direct).2, Or.inl rfl⟩
      · exact ⟨(y,x), (fractional_mem.mp reverse).1, (fractional_mem.mp reverse).2, Or.inr rfl⟩
    letI : BEq (Arc V) := @instBEqOfDecidableEq (Arc V) inferInstance
    let rem := D.arcs.erase a
    have perm : D.arcs.Perm (a :: rem) := List.perm_cons_erase orig
    have unique : (a :: rem).Nodup := perm.nodup_iff.mp D.unique
    have ar : a ∉ rem := (List.nodup_cons.mp unique).1
    let val := fun b => extend D w b * incidence b x
    have rest : den ∣ (rem.map val).sum := by
      apply sum_divides
      intro b hb
      have origB : b ∈ D.arcs := perm.mem_iff.mpr (List.mem_cons_of_mem _ hb)
      by_cases integer : extend D w b % den = 0
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero integer
        exact ⟨k * incidence b x, by unfold val; rw [hk, Int.mul_assoc]⟩
      · have br : b ∈ fractionalArcs D den w := fractional_mem.mpr ⟨origB, integer⟩
        have directed : b ∈ fractionalSupport D den w := support_mem.mpr (.inl br)
        have reversed : reverseArc b ∈ fractionalSupport D den w :=
          support_mem.mpr (.inr (by simpa using br))
        have notIncident : b.1 ≠ x ∧ b.2 ≠ x := by
          rcases b with ⟨s,t⟩
          constructor
          · intro eq
            subst s
            have ty : t = y := Classical.byContradiction (fun ne => hasNeighbor ⟨t, ne, directed⟩)
            subst t
            rcases shape with eq | eq
            · exact ar (eq.symm ▸ hb)
            · exact D.direction a orig (by simpa [eq, reverseArc] using origB)
          · intro eq
            subst t
            have sy : s = y := Classical.byContradiction (fun ne => hasNeighbor ⟨s, ne, reversed⟩)
            subst s
            rcases shape with eq | eq
            · exact D.direction a orig (by simpa [eq, reverseArc] using origB)
            · exact ar (eq.symm ▸ hb)
        simp [val, incidence, notIncident.1, notIncident.2]
    have total := divides x
    change den ∣ (D.arcs.map val).sum at total
    rw [sum_map_perm perm val, List.map_cons, List.sum_cons] at total
    have hit : den ∣ val a := by
      have h := Int.dvd_sub total rest
      simpa using h
    have integral : den ∣ extend D w a := by
      rcases shape with shape | shape
      · have plus : incidence a x = 1 := by simp [shape, incidence, Ne.symm ne]
        simpa [val, plus] using hit
      · have minus : incidence a x = -1 := by simp [shape, incidence, Ne.symm ne]
        have h := Int.dvd_neg.mpr hit
        simpa [val, minus] using h
    exact frac (Int.emod_eq_zero_of_dvd integral)

private theorem load_negative (e : Enumeration E) (c : E → Int) :
    load e (fun a => -c a) = -load e c := by
  unfold load
  have h (xs : List E) : (xs.map (fun a => -c a)).sum = -(xs.map c).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Int.neg_add]
  exact h _

/-- A fractional flow with divisible vertex balances has a nonzero
unit circulation using only fractional arcs. Choose its sign so its
total load is non-increasing. -/
theorem fractional_direction (D : Orientation V) (e : Enumeration (Label D))
    (den : Int) (w : Label D → Int) (divides : ∀ v, den ∣ (net D).eval w v)
    (fraction : ∃ a, w a % den ≠ 0) :
    ∃ c, UnitVector c ∧ (net D).eval c = (fun _ => 0) ∧ load e c ≤ 0 ∧
      (∃ a, c a ≠ 0) ∧ ∀ a, c a ≠ 0 → w a % den ≠ 0 := by
  classical
  let edges := fractionalSupport D den w
  have loopless (x : V) : (x,x) ∉ edges := by
    intro mem
    have hm := (support_mem.mp mem).elim id (by simpa [reverseArc])
    have h := (fractional_mem.mp hm).1
    exact D.direction _ h (by simpa [reverseArc] using h)
  have symmetric (x y : V) (h : (x,y) ∈ edges) : (y,x) ∈ edges := by
    rcases support_mem.mp h with h | h
    · exact support_mem.mpr (.inr (by simpa [reverseArc] using h))
    · exact support_mem.mpr (.inl h)
  have nonempty : ∃ x y, (x,y) ∈ edges := by
    obtain ⟨⟨⟨x,y⟩, ha⟩, frac⟩ := fraction
    exact ⟨x, y, support_mem.mpr (.inl (fractional_mem.mpr ⟨ha, by simpa [extend, ha] using frac⟩))⟩
  obtain ⟨cycle, edge, cycleIn, used, only⟩ :=
    nonbacktracking_cycle edges loopless symmetric (fun _ _ => fractional_no_leaf D den w divides) nonempty
  have sub : ∀ a ∈ edges, a ∈ arcSupport D := by
    intro a ha
    rcases support_mem.mp ha with dir | rev
    · exact List.mem_append.mpr (.inl (fractional_mem.mp dir).1)
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_, (fractional_mem.mp rev).1, reverseArc_twice a⟩))
  let c := coefficients D cycle
  obtain ⟨z, route, walk, nonzero, simple, eq⟩ := cycleIn
  have circ : Circuit D c := ⟨cycle, ⟨z, route, walk_mono walk sub, nonzero, simple, eq⟩, rfl⟩
  have memEdges (a : Arc V) (h : a ∈ cycle) : a ∈ edges :=
    walk_arcs walk a (eq ▸ h)
  have positive : 0 < cycle.countP (· == edge) := (countP_pos _ _).mpr ⟨_, used, by simp⟩
  have zero : cycle.countP (· == reverseArc edge) = 0 := by
    by_cases positive : 0 < cycle.countP (· == reverseArc edge)
    · obtain ⟨a, ha, same⟩ := (countP_pos _ _).mp positive
      exact False.elim (only ((show a = reverseArc edge by simpa using same) ▸ ha))
    · omega
  have active : ∃ a, c a ≠ 0 := by
    rcases support_mem.mp (memEdges edge used) with forward | reverse
    · refine ⟨⟨edge, (fractional_mem.mp forward).1⟩, ?_⟩
      change (cycle.countP (· == edge) : Int) - cycle.countP (· == reverseArc edge) ≠ 0
      omega
    · refine ⟨⟨reverseArc edge, (fractional_mem.mp reverse).1⟩, ?_⟩
      change (cycle.countP (· == reverseArc edge) : Int) -
        cycle.countP (· == reverseArc (reverseArc edge)) ≠ 0
      rw [reverseArc_twice]
      omega
  have supported (a : Label D) (yes : c a ≠ 0) : w a % den ≠ 0 := by
    have edgeAppears : a.val ∈ cycle ∨ reverseArc a.val ∈ cycle := by
      have unequal : cycle.countP (· == a.val) ≠ cycle.countP (· == reverseArc a.val) := by
        intro eq
        exact yes (by simp [c, coefficients, signedMultiplicity, eq])
      have counts : 0 < cycle.countP (· == a.val) ∨ 0 < cycle.countP (· == reverseArc a.val) := by omega
      rcases counts with count | count
      · obtain ⟨b, hb, eq⟩ := (countP_pos _ _).mp count
        exact .inl ((show b = a.val by simpa using eq) ▸ hb)
      · obtain ⟨b, hb, eq⟩ := (countP_pos _ _).mp count
        exact .inr ((show b = reverseArc a.val by simpa using eq) ▸ hb)
    rcases edgeAppears with dir | rev
    · rcases support_mem.mp (memEdges _ dir) with valid | impossible
      · simpa using (fractional_mem.mp valid).2
      · exact False.elim (D.direction _ a.property (fractional_mem.mp impossible).1)
    · rcases support_mem.mp (memEdges _ rev) with impossible | valid
      · exact False.elim (D.direction _ a.property (fractional_mem.mp impossible).1)
      · rw [reverseArc_twice] at valid
        simpa using (fractional_mem.mp valid).2
  have uc := circuit_unit D circ
  have nc := circuit_net_zero D circ
  by_cases sign : load e c ≤ 0
  · exact ⟨c, uc, nc, sign, active, supported⟩
  · refine ⟨fun a => -c a, ?_, ?_, by rw [load_negative]; omega, ?_, ?_⟩
    · intro a
      change -1 ≤ -c a ∧ -c a ≤ 1
      have h := uc a
      constructor <;> omega
    · have h := (net D).sub (fun _ => 0) c
      simpa [nc, (net D).zero] using h
    · obtain ⟨a, ha⟩ := active
      exact ⟨a, by simpa using ha⟩
    · exact fun a h => supported a (by simpa using h)

/-- Iterate the circulation perturbation until all scaled weights are
integer multiples of the denominator. -/
theorem round_scaled_flow (D : Orientation V) (e : Enumeration (Label D))
    {den : Int} (hden : 0 < den) (w : Label D → Int) (nonnegative : Nonnegative w)
    (divisible : ∀ v, den ∣ (net D).eval w v) :
    ∃ u, Nonnegative u ∧ (net D).eval u = (net D).eval w ∧ load e u ≤ load e w ∧
      ∀ a, den ∣ u a := by
  classical
  by_cases good : ∀ a, den ∣ w a
  · exact ⟨w, nonnegative, rfl, Int.le_refl _, good⟩
  · have fraction : ∃ a, w a % den ≠ 0 := by
      apply Classical.byContradiction
      intro absent
      apply good
      intro a
      exact Int.dvd_of_emod_eq_zero (Classical.byContradiction (fun h => absent ⟨a,h⟩))
    obtain ⟨c, unit, balanced, nonincrease, active, support⟩ :=
      fractional_direction D e den w divisible fraction
    obtain ⟨w', nn, netEq, cost, lt⟩ :=
      improve_fractional e (net D) hden w c nonnegative unit balanced nonincrease active support
    obtain ⟨u, nu, eq, le, integral⟩ := round_scaled_flow D e hden w' nn (by rwa [netEq])
    exact ⟨u, nu, eq.trans netEq, Int.le_trans le cost, integral⟩
termination_by fractional e den w

theorem additive_int_scale {E V : Type} (A : AdditiveCoordinates E V) (n : Nat)
    (c : E → Int) :
    A.eval (fun b => (n : Int) * c b) = fun v => (n : Int) * A.eval c v := by
  induction n with
  | zero => simpa using A.zero
  | succ n ih =>
    have eq : (fun b => (↑(n + 1) : Int) * c b) =
        fun b => (n : Int) * c b + c b := by funext b; simp [Int.add_mul]
    rw [eq, A.add, ih]
    funext v
    simp [Int.add_mul]

private theorem load_nat_scale (e : Enumeration E) (n : Nat) (c : E → Int) :
    load e (fun b => (n : Int) * c b) = (n : Int) * load e c := by
  unfold load
  have aux (xs : List E) : (xs.map (fun b => (n : Int) * c b)).sum =
      (n : Int) * (xs.map c).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Int.mul_add]
  exact aux _

/-- The integral load ball has the same integer nets as the
denominator-cleared nonnegative rational load ball. -/
theorem integral_load_representation (D : Orientation V) (e : Enumeration (Label D))
    (budget : Nat) (v : V → Int) :
    (∃ denom : Nat, 0 < denom ∧ ∃ w, Nonnegative w ∧
      (net D).eval w = (fun j => (denom : Int) * v j) ∧ load e w ≤ (denom : Int) * budget) ↔
    ∃ u, Nonnegative u ∧ (net D).eval u = v ∧ load e u ≤ budget := by
  constructor
  · rintro ⟨den, hd, w, nw, netW, cost⟩
    have hdZ : 0 < (den : Int) := by omega
    have divisible (j : V) : (den : Int) ∣ (net D).eval w j :=
      ⟨v j, congrFun netW j⟩
    obtain ⟨u, nu, same, le, congruent⟩ := round_scaled_flow D e hdZ w nw divisible
    let q := fun a : Label D => u a / (den : Int)
    have factor : u = fun a => (den : Int) * q a := by
      funext a
      have modZero := Int.emod_eq_zero_of_dvd (congruent a)
      have eq := Int.emod_add_ediv (u a) (den : Int)
      dsimp [q]
      omega
    refine ⟨q, fun a => Int.ediv_nonneg (nu a) (by omega), ?_, ?_⟩
    · have eq := same.trans netW
      rw [factor, additive_int_scale] at eq
      funext j
      have mul := congrFun eq j
      exact (Int.mul_left_cancel (by omega) mul)
    · have h := Int.le_trans le cost
      rw [factor, load_nat_scale] at h
      exact Int.le_of_mul_le_mul_left h hdZ
  · rintro ⟨u, nu, netU, cost⟩
    exact ⟨1, by omega, u, nu, by simpa using netU, by simpa using cost⟩

end Papers.GraphSupportRule
