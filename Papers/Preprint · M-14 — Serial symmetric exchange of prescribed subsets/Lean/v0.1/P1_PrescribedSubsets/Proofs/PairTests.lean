import P1_PrescribedSubsets.Proofs.TripleTests

/-! The two-step reachability test from Appendix A. -/
namespace BasisExchange.P1.BinaryTypes

open Set
open scoped BigOperators Classical

section TwoCoordinates

variable {K : Type} [Field K]

def pairDet (u : Fin 2 → Fin 2 → K) : K :=
  u 0 0 * u 1 1 - u 1 0 * u 0 1

theorem independent_pair_iff_det (u : Fin 2 → Fin 2 → K) :
    LinearIndependent K u ↔ pairDet u ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hi hz
    have ha : ∑ i, (![u 1 0, -u 0 0] : Fin 2 → K) i • u i = 0 := by
      funext j
      fin_cases j
      · simp only [Finset.sum_apply, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Pi.zero_apply] <;> ring
      · simp [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        unfold pairDet at hz
        linear_combination -hz
    have hb : ∑ i, (![u 1 1, -u 0 1] : Fin 2 → K) i • u i = 0 := by
      funext j
      fin_cases j
      · simp [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        unfold pairDet at hz
        linear_combination hz
      · simp [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    have h₀ := hi _ ha 1
    have h₁ := hi _ hb 1
    have hu₀ : u 0 0 = 0 := by simpa using h₀
    have hu₁ : u 0 1 = 0 := by simpa using h₁
    have hzero : ∑ i, (![1,0] : Fin 2 → K) i • u i = 0 := by
      funext j
      fin_cases j <;> simp [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, hu₀, hu₁]
    exact one_ne_zero (hi _ hzero 0)
  · intro hd c h i
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h₀ h₁
    fin_cases i
    · have he : c 0 * pairDet u = 0 := by
        unfold pairDet
        linear_combination u 1 1 * h₀ - u 1 0 * h₁
      exact (mul_eq_zero.mp he).resolve_right hd
    · have he : c 1 * pairDet u = 0 := by
        unfold pairDet
        linear_combination u 0 0 * h₁ - u 0 1 * h₀
      exact (mul_eq_zero.mp he).resolve_right hd

end TwoCoordinates

variable {E : Type} [Fintype E] {X : Set E}

private theorem independent_on_singleton {α W : Type} [AddCommGroup W] [Module F W]
    (u : α → W) (a : α) :
    LinearIndepOn F u ({a} : Set α) ↔ u a ≠ 0 := by
  classical
  let i : ↥({a} : Set α) := ⟨a,mem_singleton a⟩
  have he (j : ↥({a} : Set α)) : j = i := Subtype.ext (mem_singleton_iff.mp j.property)
  letI : Unique ↥({a} : Set α) := {default := i, uniq := he}
  change LinearIndependent F (fun j : ↥({a} : Set α) => u j.val) ↔ _
  rw [Fintype.linearIndependent_iff]
  have huniv : (Finset.univ : Finset ↥({a} : Set α)) = {i} := by
    ext j
    simp [he j]
  constructor
  · intro h hz
    have hc := h (fun _ => 1) (by simp [huniv,i,hz]) i
    exact one_ne_zero hc
  · intro hn c hc j
    have h : c i • u a = 0 := by simpa [huniv,i] using hc
    rw [he j]
    exact (smul_eq_zero.mp h).resolve_right hn

theorem singleton_legal_iff {x : E} (hx : x ∈ X) (t : Pair X) :
    Legal ({x} : Set E) {t} ↔ t.1 ⟨x,hx⟩ ≠ 0 ∧ t.2 ⟨x,hx⟩ ≠ 0 := by
  constructor
  · rintro ⟨hs,_,hl,hr⟩
    rw [independent_on_singleton] at hl hr
    exact ⟨fun h => hl (by funext j; obtain rfl := mem_singleton_iff.mp j.property; exact h),
      fun h => hr (by funext j; obtain rfl := mem_singleton_iff.mp j.property; exact h)⟩
  · rintro ⟨hl,hr⟩
    refine ⟨singleton_subset_iff.mpr hx,by simp,?_ ,?_⟩
    · rw [independent_on_singleton]
      exact fun h => hl (congrFun h ⟨x,mem_singleton _⟩)
    · rw [independent_on_singleton]
      exact fun h => hr (congrFun h ⟨x,mem_singleton _⟩)

/-- For a fixed pair of coordinates and a fixed pair of distinct types,
a legal two-step state is reachable exactly when one of its subpairs
can make the first step. -/
theorem chain_two_iff {i j : E} {p q : Pair X}
    (hi : i ∈ X) (hj : j ∈ X) (hn : i ≠ j) (hpq : p ≠ q) :
    Chain X 2 ({i,j} : Set E) {p,q} ↔
      Legal ({i,j} : Set E) {p,q} ∧
      ∃ x ∈ ({i,j} : Set E), ∃ t ∈ ({p,q} : Set (Pair X)), Legal ({x} : Set E) {t} := by
  constructor
  · intro h
    cases h with
    | step old _ _ _ last =>
      refine ⟨last,?_⟩
      cases old with
      | step first _ _ _ hfirst =>
        cases first
        exact ⟨_,mem_insert_of_mem _ (mem_insert _ _),_,mem_insert_of_mem _ (mem_insert _ _),
          by simpa using hfirst⟩
  · rintro ⟨h₂,x,hx,t,ht,h₁⟩
    have first (a : E) (b : Pair X) (ha : a ∈ X) (h : Legal ({a} : Set E) {b}) :
        Chain X 1 ({a} : Set E) {b} := by
      simpa using Chain.step (Chain.start (X := X)) ha (not_mem_empty _) (not_mem_empty _) h
    rcases (show x = i ∨ x = j by simpa using hx) with rfl | rfl <;>
      rcases (show t = p ∨ t = q by simpa using ht) with rfl | rfl
    · have h := Chain.step (first i p hi h₁) hj (by simpa using hn.symm)
        (by simpa using hpq.symm)
        (show Legal (insert j ({i} : Set E)) (insert q ({p} : Set (Pair X))) from
          by simpa [pair_comm] using h₂)
      simpa [pair_comm] using h
    · have h := Chain.step (first i q hi h₁) hj (by simpa using hn.symm)
        (by simpa using hpq)
        (show Legal (insert j ({i} : Set E)) (insert p ({q} : Set (Pair X))) from
          by simpa [pair_comm] using h₂)
      simpa [pair_comm] using h
    · have h := Chain.step (first j p hj h₁) hi (by simpa using hn)
        (by simpa using hpq.symm)
        (show Legal (insert i ({j} : Set E)) (insert q ({p} : Set (Pair X))) from
          by simpa [pair_comm] using h₂)
      simpa [pair_comm] using h
    · exact Chain.step (first j q hj h₁) hi (by simpa using hn) (by simpa using hpq) h₂

end BasisExchange.P1.BinaryTypes
