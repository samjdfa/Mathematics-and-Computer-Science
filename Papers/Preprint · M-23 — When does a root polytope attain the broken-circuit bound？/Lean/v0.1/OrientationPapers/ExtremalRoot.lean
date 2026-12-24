import OrientationPapers.CycleReduction
import OrientationPapers.Finite

namespace Papers.ExtremalRoot

open CycleReduction

abbrev Column (d : Nat) := Fin d → Int

def columnSum (a : E → Column d) (xs : List E) : Column d :=
  sumVectors (xs.map a)

structure SignedCircuit (E : Type) where
  positive : List E
  negative : List E
  sides : positive.Nodup ∧ negative.Nodup
  disjoint : ∀ e ∈ positive, e ∉ negative
  size : 3 ≤ positive.length + negative.length

variable {E : Type} {d : Nat} (a : E → Column d) {S : Type}

def columnValue (ℓ : AdditiveCoordinates (Fin d) Unit) (x : Column d) : Int := ℓ.eval x ()

theorem columnValue_sum (ℓ : AdditiveCoordinates (Fin d) Unit) (xs : List E) :
    columnValue ℓ (columnSum a xs) = (xs.map (fun e => columnValue ℓ (a e))).sum := by
  unfold columnValue columnSum
  rw [ℓ.sum]
  simp [sumVectors, List.map_map, Function.comp_def]

private theorem sum_pos {xs : List E} (f : E → Int) (positive : ∀ e, 0 < f e) :
    0 ≤ (xs.map f).sum ∧ (xs ≠ [] → 0 < (xs.map f).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := positive x
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by omega, fun _ => by omega⟩

private theorem member_le_sum {xs : List E} (f : E → Int) (positive : ∀ e, 0 < f e)
    {p : E} (mem : p ∈ xs) :
    f p ≤ (xs.map f).sum ∧ (xs ≠ [p] → f p < (xs.map f).sum) := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      refine ⟨by have h := (sum_pos f positive (xs := xs)).1; simp; omega, ?_⟩
      intro no
      have tail : xs ≠ [] := fun eq => no (by rw [eq])
      have h := (sum_pos f positive (xs := xs)).2 tail
      simp
      omega
    · have le := (ih tail).1
      have hp := positive x
      exact ⟨by simp; omega, fun _ => by simp; omega⟩

private theorem finite_max (f : E → Int) (xs : List E) (nonempty : xs ≠ []) :
    ∃ p ∈ xs, ∀ e ∈ xs, f e ≤ f p := by
  induction xs with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, by intro e he; have h : e = x := by simpa using he
                                            subst e; omega⟩
    | cons y ys =>
      obtain ⟨p, hp, max⟩ := ih (by simp)
      by_cases h : f x ≤ f p
      · refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | ht
        · exact h
        · exact max e ht
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | ht
        · omega
        · have le := max e ht
          omega

/-- Any circuit containing a maximizing element places it alone on its
sign side. This is the circuit step of Lemma 5.1. -/
theorem maximizing_side (C : SignedCircuit E) (ℓ : AdditiveCoordinates (Fin d) Unit)
    (positive : ∀ e, 0 < columnValue ℓ (a e))
    {p : E} (largest : ∀ e, columnValue ℓ (a e) ≤ columnValue ℓ (a p))
    (relation : columnSum a C.positive = columnSum a C.negative)
    (ray : ∃ w, columnSum a C.positive = a w)
    (mem : p ∈ C.positive ∨ p ∈ C.negative) :
    (C.positive = [p] ∧ a p = columnSum a C.negative) ∨
      (C.negative = [p] ∧ a p = columnSum a C.positive) := by
  obtain ⟨w, eq⟩ := ray
  have posUpper : (C.positive.map (fun e => columnValue ℓ (a e))).sum ≤ columnValue ℓ (a p) := by
    rw [← columnValue_sum, eq]
    exact largest w
  have negUpper : (C.negative.map (fun e => columnValue ℓ (a e))).sum ≤ columnValue ℓ (a p) := by
    rw [← columnValue_sum, ← relation, eq]
    exact largest w
  rcases mem with hp | hp
  · have eqp : C.positive = [p] := by
      by_cases same : C.positive = [p]
      · exact same
      · have strict := (member_le_sum _ positive hp).2 same
        exact False.elim (by omega)
    exact Or.inl ⟨eqp, by simpa [columnSum, sumVectors, eqp] using relation⟩
  · have eqp : C.negative = [p] := by
      by_cases same : C.negative = [p]
      · exact same
      · have strict := (member_le_sum _ positive hp).2 same
        exact False.elim (by omega)
    exact Or.inr ⟨eqp, by simpa [columnSum, sumVectors, eqp] using relation.symm⟩

/-- The root is selected using one functional. Connectedness and the
signed circuit identities force strict maximality for every positive
additive functional on the columns. -/
theorem extremal_root (E₀ : Enumeration E) (nonempty : E₀.items ≠ [])
    (circuits : S → Prop) (data : S → SignedCircuit E)
    (relation : ∀ c, circuits c → columnSum a (data c).positive = columnSum a (data c).negative)
    (ray : ∀ c, circuits c → ∃ w, columnSum a (data c).positive = a w)
    (connected : ∀ x y : E, x ≠ y → ∃ c, circuits c ∧
      (x ∈ (data c).positive ∨ x ∈ (data c).negative) ∧
      (y ∈ (data c).positive ∨ y ∈ (data c).negative))
    (ℓ : AdditiveCoordinates (Fin d) Unit) (positive : ∀ e, 0 < columnValue ℓ (a e)) :
    ∃ p,
      (∀ c, circuits c → p ∈ (data c).positive ∨ p ∈ (data c).negative →
        ((data c).positive = [p] ∧ a p = columnSum a (data c).negative) ∨
          ((data c).negative = [p] ∧ a p = columnSum a (data c).positive)) ∧
      ∀ L : AdditiveCoordinates (Fin d) Unit, (∀ e, 0 < columnValue L (a e)) →
        ∀ e ≠ p, columnValue L (a e) < columnValue L (a p) := by
  obtain ⟨p, _, max⟩ := finite_max (fun e => columnValue ℓ (a e)) E₀.items nonempty
  have single c hc mem := maximizing_side a (data c) ℓ positive
    (fun e => max e (E₀.full e)) (relation c hc) (ray c hc) mem
  refine ⟨p, single, ?_⟩
  intro L hL e ne
  obtain ⟨c, hc, pMem, eMem⟩ := connected p e (Ne.symm ne)
  rcases single c hc pMem with ⟨pos, value⟩ | ⟨neg, value⟩
  · have mem : e ∈ (data c).negative := eMem.resolve_left (by simpa [pos] using ne)
    have notSingle : (data c).negative ≠ [e] := by
      intro eq
      have size := (data c).size
      simp [pos, eq] at size
    rw [value, columnValue_sum]
    exact (member_le_sum _ hL mem).2 notSingle
  · have mem : e ∈ (data c).positive := eMem.resolve_right (by simpa [neg] using ne)
    have notSingle : (data c).positive ≠ [e] := by
      intro eq
      have size := (data c).size
      simp [neg, eq] at size
    rw [value, columnValue_sum]
    exact (member_le_sum _ hL mem).2 notSingle

theorem root_circuit_cover (circuits : S → Prop) (data : S → SignedCircuit E) {p : E}
    (single : ∀ c, circuits c → p ∈ (data c).positive ∨ p ∈ (data c).negative →
      ((data c).positive = [p] ∧ a p = columnSum a (data c).negative) ∨
        ((data c).negative = [p] ∧ a p = columnSum a (data c).positive))
    (connected : ∀ x y : E, x ≠ y → ∃ c, circuits c ∧
      (x ∈ (data c).positive ∨ x ∈ (data c).negative) ∧
      (y ∈ (data c).positive ∨ y ∈ (data c).negative)) :
    ∀ e ≠ p, ∃ xs, e ∈ xs ∧ p ∉ xs ∧ columnSum a xs = a p := by
  intro e ne
  obtain ⟨c, hc, pMem, eMem⟩ := connected p e (Ne.symm ne)
  rcases single c hc pMem with ⟨pos, value⟩ | ⟨neg, value⟩
  · have em : e ∈ (data c).negative := eMem.resolve_left (by simpa [pos] using ne)
    have pm : p ∈ (data c).positive := by simp [pos]
    exact ⟨(data c).negative, em, (data c).disjoint p pm, value.symm⟩
  · have em : e ∈ (data c).positive := eMem.resolve_right (by simpa [neg] using ne)
    have pm : p ∈ (data c).negative := by simp [neg]
    exact ⟨(data c).positive, em, fun hp => (data c).disjoint p hp pm, value.symm⟩

/-- Averaging the root circuit identities gives a positive rational
combination of all the other columns. Here the integer numerator is
given as a list of column summands, with repetitions giving multiplicity. -/
theorem positive_root_numerator [DecidableEq E] (E₀ : Enumeration E) {p : E}
    (nontrivial : ∃ e, e ≠ p)
    (cover : ∀ e ≠ p, ∃ xs, e ∈ xs ∧ p ∉ xs ∧ columnSum a xs = a p) :
    ∃ (n : Nat) (xs : List E), 0 < n ∧ p ∉ xs ∧ (∀ e ≠ p, e ∈ xs) ∧
      ∀ i, columnSum a xs i = (n : Int) * a p i := by
  classical
  let others := E₀.items.filter (fun e => decide (e ≠ p))
  have memOther (e : E) : e ∈ others ↔ e ≠ p := by simp [others, E₀.full e]
  let pieces (e : E) : List E :=
    if h : e ≠ p then Classical.choose (cover e h) else []
  have spec (e : E) (he : e ∈ others) :
      e ∈ pieces e ∧ p ∉ pieces e ∧ columnSum a (pieces e) = a p := by
    have ne := (memOther e).mp he
    simpa only [pieces, dif_pos ne] using Classical.choose_spec (cover e ne)
  refine ⟨others.length, others.flatMap pieces, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, ne⟩ := nontrivial
    have he := (memOther e).mpr ne
    cases others with
    | nil => simp at he
    | cons => simp
  · intro mem
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp mem
    exact (spec e he).2.1 hp
  · intro e ne
    have he := (memOther e).mpr ne
    exact List.mem_flatMap.mpr ⟨e, he, (spec e he).1⟩
  · intro i
    suffices sum : ∀ es : List E, (∀ e ∈ es, e ∈ others) →
        columnSum a (es.flatMap pieces) i = (es.length : Int) * a p i by
      exact sum others (fun _ h => h)
    intro es included
    induction es with
    | nil => simp [columnSum, sumVectors]
    | cons e es ih =>
      have eq := congrFun (spec e (included e List.mem_cons_self)).2.2 i
      have tail := ih (fun e he => included e (List.mem_cons_of_mem _ he))
      have add : columnSum a ((e :: es).flatMap pieces) i =
          columnSum a (pieces e) i + columnSum a (es.flatMap pieces) i := by
        simp [columnSum, sumVectors, List.flatMap_cons, List.map_append, List.sum_append]
      rw [add, eq, tail]
      simp [List.length_cons, Int.add_mul, Int.add_comm]

end Papers.ExtremalRoot
