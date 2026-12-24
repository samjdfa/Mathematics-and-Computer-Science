import P1_PrescribedSubsets.Proofs.DeletionFixedPoint
import P1_PrescribedSubsets.Proofs.CoverSearch

/-! Enumeration of the actual maximal cliques of the retained graph. -/
namespace BasisExchange.P1.BinaryTypes

open Set

variable {E : Type} [Fintype E] {X : Set E} [DecidableEq X] [DecidableEq (Pair X)]

def canInsert (R : FiniteFamily X) (C : Finset (Pair X)) (p : Pair X) : Bool :=
  adjacent R p p && C.toList.all (adjacent R p)

private theorem adjacent_symm (R : FiniteFamily X) (p q : Pair X) :
    adjacent R p q = adjacent R q p := by
  have h : insert p {q} = (insert q {p} : Finset (Pair X)) := by
    ext a
    simp [or_comm]
  simp only [adjacent,h]

theorem cliqueFinite_insert_iff (R : FiniteFamily X) (C : Finset (Pair X)) (p : Pair X) :
    cliqueFinite R (insert p C) ↔ cliqueFinite R C ∧ canInsert R C p = true := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),?_⟩
    simp only [canInsert,Bool.and_eq_true,List.all_eq_true,Finset.mem_toList,adjacent,
      decide_eq_true_eq]
    exact ⟨h p (Finset.mem_insert_self _ _) p (Finset.mem_insert_self _ _),
      fun q hq => h p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)⟩
  · rintro ⟨hC,hi⟩ a ha b hb
    have hh := Bool.and_eq_true.mp hi
    have hi' (q : Pair X) (hq : q ∈ C) : adjacent R p q = true :=
      (List.all_eq_true.mp hh.2) q (Finset.mem_toList.mpr hq)
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact of_decide_eq_true hh.1
    · exact of_decide_eq_true (hi' b hb)
    · exact of_decide_eq_true ((adjacent_symm R a p).trans (hi' a ha))
    · exact hC a ha b hb

def maximalCheck (U : Finset (Pair X)) (R : FiniteFamily X) (C : Finset (Pair X)) : Bool :=
  U.toList.all fun p => decide (p ∈ C) || !(canInsert R C p)

theorem maximalCheck_iff (U : Finset (Pair X)) (R : FiniteFamily X)
    (C : Finset (Pair X)) (hCU : C ⊆ U) (hc : cliqueFinite R C) :
    maximalCheck U R C = true ↔ IsMaximalClique U R C := by
  constructor
  · intro h
    refine ⟨hCU,hc,fun D hDU hD hCD => Finset.Subset.antisymm ?_ hCD⟩
    intro p hp
    have hi := List.all_eq_true.mp h p (Finset.mem_toList.mpr (hDU hp))
    apply of_decide_eq_true
    apply (Bool.or_eq_true.mp hi).resolve_right
    have hinc : insert p C ⊆ D := Finset.insert_subset hp hCD
    have hh := (cliqueFinite_insert_iff R C p).mp
      (fun a ha b hb => hD a (hinc ha) b (hinc hb))
    simp [hh.2]
  · rintro ⟨_,_,h⟩
    apply List.all_eq_true.mpr
    intro p hp
    by_cases he : canInsert R C p = true
    · have hPC := h (insert p C) (Finset.insert_subset (Finset.mem_toList.mp hp) hCU)
        ((cliqueFinite_insert_iff R C p).mpr ⟨hc,he⟩) (Finset.subset_insert _ _)
      have hm : p ∈ C := hPC ▸ Finset.mem_insert_self p C
      simp [hm]
    · have hf : canInsert R C p = false := Bool.eq_false_of_not_eq_true he
      simp [hf]

/-- Search over the included labels, intersecting the remaining candidate
list with a neighborhood whenever a vertex is inserted. The final test
rules out an extension using an earlier vertex. -/
def enumerateCliques (U : Finset (Pair X)) (R : FiniteFamily X) :
    ℕ → Finset (Pair X) → List (Pair X) → List (Finset (Pair X))
  | 0, C, _ => if maximalCheck U R C then [C] else []
  | _+1, C, [] => if maximalCheck U R C then [C] else []
  | k+1, C, p::rest =>
      enumerateCliques U R k C rest ++
        if canInsert R C p then
          enumerateCliques U R k (insert p C) (rest.filter (adjacent R p))
        else []

theorem enumerateCliques_sound (U : Finset (Pair X)) (R : FiniteFamily X)
    (k : ℕ) (C : Finset (Pair X)) (rest : List (Pair X))
    (hC : C ⊆ U) (hc : cliqueFinite R C) (hrest : rest.toFinset ⊆ U)
    {D : Finset (Pair X)} (hD : D ∈ enumerateCliques U R k C rest) :
    IsMaximalClique U R D := by
  induction k generalizing C rest with
  | zero =>
    by_cases hm : maximalCheck U R C = true
    · have he : D = C := by simpa [enumerateCliques,hm] using hD
      subst D
      exact (maximalCheck_iff U R C hC hc).mp hm
    · simp [enumerateCliques,hm] at hD
  | succ k ih =>
    cases rest with
    | nil =>
      by_cases hm : maximalCheck U R C = true
      · have he : D = C := by simpa [enumerateCliques,hm] using hD
        subst D
        exact (maximalCheck_iff U R C hC hc).mp hm
      · simp [enumerateCliques,hm] at hD
    | cons p rest =>
      have hp : p ∈ U :=
        hrest (List.mem_toFinset.mpr List.mem_cons_self)
      have hR : rest.toFinset ⊆ U := fun q hq =>
        hrest (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq)))
      rw [enumerateCliques,List.mem_append] at hD
      rcases hD with hs | hi
      · exact ih C rest hC hc hR hs
      · by_cases he : canInsert R C p = true
        · rw [if_pos he] at hi
          exact ih _ _ (Finset.insert_subset hp hC)
            ((cliqueFinite_insert_iff R C p).mpr ⟨hc,he⟩)
            (fun q hq => hR (List.mem_toFinset.mpr
              (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)) hi
        · simp [he] at hi

theorem enumerateCliques_complete (U : Finset (Pair X)) (R : FiniteFamily X)
    (k : ℕ) (C : Finset (Pair X)) (rest : List (Pair X))
    (hk : rest.length ≤ k) {D : Finset (Pair X)} (hD : IsMaximalClique U R D)
    (hCD : C ⊆ D) (hDR : D ⊆ C ∪ rest.toFinset) :
    D ∈ enumerateCliques U R k C rest := by
  have leaf (h : D ⊆ C) : D ∈ (if maximalCheck U R C then [C] else []) := by
    have he := Finset.Subset.antisymm h hCD
    subst D
    rw [if_pos ((maximalCheck_iff U R C hD.1 hD.2.1).mpr hD)]
    exact List.mem_cons_self
  induction k generalizing C rest with
  | zero =>
    cases rest with
    | nil => exact leaf (by simpa using hDR)
    | cons p rest => simp at hk
  | succ k ih =>
    cases rest with
    | nil => exact leaf (by simpa using hDR)
    | cons p rest =>
      have hlen : rest.length ≤ k := by simpa using hk
      rw [enumerateCliques,List.mem_append]
      by_cases hp : p ∈ D
      · apply Or.inr
        have hnew := Finset.insert_subset hp hCD
        have hc : canInsert R C p = true := ((cliqueFinite_insert_iff R C p).mp
          (fun a ha b hb => hD.2.1 a (hnew ha) b (hnew hb))).2
        rw [if_pos hc]
        apply ih _ _ ((List.length_filter_le ..).trans hlen) hnew
        intro a ha
        rcases Finset.mem_union.mp (hDR ha) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
        · rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | h'
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨h',decide_eq_true_eq.mpr (hD.2.1 p hp a ha)⟩))
      · apply Or.inl
        apply ih _ _ hlen hCD
        intro a ha
        rcases Finset.mem_union.mp (hDR ha) with h | h
        · exact Finset.mem_union_left _ h
        · have hh := (List.mem_cons.mp (List.mem_toFinset.mp h)).resolve_left
            (fun e => hp (e ▸ ha))
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hh)

def maximalCliques (U : Finset (Pair X)) (R : FiniteFamily X) : Finset (Finset (Pair X)) :=
  (enumerateCliques U R U.toList.length ∅ U.toList).toFinset

theorem mem_maximalCliques (U : Finset (Pair X)) (R : FiniteFamily X) (C : Finset (Pair X)) :
    C ∈ maximalCliques U R ↔ IsMaximalClique U R C := by
  rw [maximalCliques,List.mem_toFinset]
  constructor
  · exact enumerateCliques_sound U R _ ∅ _ (Finset.empty_subset _)
      (by intro a ha; simp at ha) (by simp)
  · intro h
    exact enumerateCliques_complete U R _ ∅ _ le_rfl h (Finset.empty_subset _)
      (by simpa using h.1)

def cliqueSizeCount (U : Finset (Pair X)) (R : FiniteFamily X) (k : ℕ) : ℕ :=
  ((maximalCliques U R).filter fun C => C.card = k).card

def spanningCliqueSizeCount (e : Fin n ≃ X × X)
    (U : Finset (Pair X)) (R : FiniteFamily X) (k : ℕ) : ℕ :=
  ((maximalCliques U R).filter fun C => C.card = k ∧ poolSpanTest e C = true).card

/-- A successful finite count can be combined with a template test on
only the spanning members of the maximal-clique list. -/
theorem maximal_template_test_sound (e : Fin n ≃ X × X)
    (U : Finset (Pair X)) (R : FiniteFamily X) (templates : List (Finset (Pair X)))
    (hcheck : (maximalCliques U R).toList.all
      (fun C => !(poolSpanTest e C) || fitsSome templates C) = true)
    (C : Finset (Pair X)) (hC : C ⊆ U) (hc : cliqueFinite R C)
    (hs : delta X ∈ Submodule.span F (outer '' (↑C : Set (Pair X)))) :
    ∃ T ∈ templates, C ⊆ T := by
  obtain ⟨D,hCD,hD⟩ := maximalClique_extension U R C hC hc
  have hm := (mem_maximalCliques U R D).mpr hD
  have hh := List.all_eq_true.mp hcheck D (Finset.mem_toList.mpr hm)
  have hspan := (poolSpanTest_iff e D).mpr
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hCD)) hs)
  simp only [hspan,Bool.not_true,Bool.false_or] at hh
  obtain ⟨T,hT,hDT⟩ := List.any_eq_true.mp hh
  exact ⟨T,hT,hCD.trans (of_decide_eq_true hDT)⟩

end BasisExchange.P1.BinaryTypes
