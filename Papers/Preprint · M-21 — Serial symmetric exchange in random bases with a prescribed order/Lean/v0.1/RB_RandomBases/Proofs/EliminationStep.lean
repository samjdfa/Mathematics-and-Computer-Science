import RB_RandomBases.Proofs.MainRate
import RB_RandomBases.Proofs.OrderedMinors

namespace BasisExchange.RB

open scoped BigOperators Classical

variable {K J : Type} [Field K]

/-- Remove the new pivot coordinate from a residual row. -/
def eliminateAt (pivot : Rows J K) (j : J) (row : Rows J K) : Rows J K :=
  row - (row j / pivot j) • pivot

theorem eliminateAt_pivot (pivot row : Rows J K) {j : J} (hj : pivot j ≠ 0) :
    eliminateAt pivot j row j = 0 := by
  simp [eliminateAt,Pi.smul_apply,smul_eq_mul,hj]

theorem eliminateAt_old (pivot row : Rows J K) (j k : J)
    (hp : pivot k = 0) (hr : row k = 0) :
    eliminateAt pivot j row k = 0 := by simp [eliminateAt,Pi.smul_apply,hp,hr]

section ResidualUnique

variable {W : Type} [AddCommGroup W] [Module K W]

/-- A coefficient residual is the original row modulo selected rows,
with value zero on the selected columns. -/
def IsResidual (columns : Set J) (leading : Submodule K (Rows J K))
    (original residual : Rows J K) : Prop :=
  original-residual ∈ leading ∧ ∀ j ∈ columns, residual j = 0

theorem residual_unique (columns : Set J) (leading : Submodule K (Rows J K))
    (nondegenerate : ∀ u ∈ leading, (∀ j ∈ columns, u j = 0) → u = 0)
    (original u v : Rows J K) (hu : IsResidual columns leading original u)
    (hv : IsResidual columns leading original v) : u = v := by
  have hmem : u-v ∈ leading := by
    have h := leading.sub_mem hv.1 hu.1
    have h' : (original-v)-(original-u) = u-v := by abel
    rwa [h'] at h
  apply sub_eq_zero.mp
  apply nondegenerate _ hmem
  intro j hj
  change u j-v j = 0
  rw [hu.2 j hj,hv.2 j hj,sub_self]

theorem selected_nondegenerate_insert (columns : Set J) (leading : Submodule K (Rows J K))
    (nondegenerate : ∀ u ∈ leading, (∀ i ∈ columns, u i = 0) → u = 0)
    (pivot original : Rows J K) (j : J)
    (hp : IsResidual columns leading original pivot) (hj : pivot j ≠ 0) :
    ∀ u ∈ leading ⊔ Submodule.span K ({original} : Set (Rows J K)),
      (∀ i ∈ insert j columns, u i = 0) → u = 0 := by
  intro u hu hz
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hu
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hb
  have hsum : a+t • (original-pivot) ∈ leading := leading.add_mem ha (leading.smul_mem t hp.1)
  have hzero (i : J) (hi : i ∈ columns) : (a+t • (original-pivot)) i = 0 := by
    have h' := congrFun hab i
    rw [← ht] at h'
    have hi' := hz i (Set.mem_insert_of_mem j hi)
    rw [hi'] at h'
    simpa [Pi.smul_apply,smul_eq_mul,hp.2 i hi] using h'
  have he := nondegenerate _ hsum hzero
  have hu' : u = t • pivot := by
    rw [← hab,← ht]
    rw [← sub_eq_zero] at *
    convert he using 1 <;> simp [smul_sub] <;> abel
  have hlast := hz j (Set.mem_insert _ _)
  rw [hu'] at hlast
  change t * pivot j = 0 at hlast
  rw [(mul_eq_zero.mp hlast).resolve_right hj,zero_smul] at hu'
  exact hu'

/-- The in-place rank-one update computes the same residual as
eliminating the entire enlarged leading block from scratch. -/
theorem residual_elimination_update
    (columns : Set J) (leading : Submodule K (Rows J K)) (j : J)
    (pivot original row residual : Rows J K)
    (hp : IsResidual columns leading original pivot) (hj : pivot j ≠ 0)
    (hr : IsResidual columns leading row residual) :
    IsResidual (insert j columns)
      (leading ⊔ Submodule.span K ({original} : Set (Rows J K)))
      row (eliminateAt pivot j residual) := by
  have hsub : pivot ∈ leading ⊔ Submodule.span K ({original} : Set (Rows J K)) := by
    have hh : original-pivot ∈ leading ⊔ Submodule.span K ({original} : Set (Rows J K)) :=
      le_sup_left hp.1
    have hO : original ∈ leading ⊔ Submodule.span K ({original} : Set (Rows J K)) :=
      le_sup_right (Submodule.subset_span (Set.mem_singleton _))
    simpa only [sub_sub_cancel] using sub_mem hO hh
  refine ⟨?_,?_⟩
  · have he : row-eliminateAt pivot j residual = (row-residual)+(residual j/pivot j) • pivot := by
      unfold eliminateAt
      abel
    rw [he]
    exact add_mem (le_sup_left hr.1) (Submodule.smul_mem _ _ hsub)
  · intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact eliminateAt_pivot pivot residual hj
    · exact eliminateAt_old pivot residual j k (hp.2 k hk) (hr.2 k hk)

theorem residual_elimination_matches
    (columns : Set J) (leading : Submodule K (Rows J K))
    (nondegenerate : ∀ u ∈ leading, (∀ i ∈ columns, u i = 0) → u = 0)
    (j : J) (pivot original row residual byLeadingMinor : Rows J K)
    (hp : IsResidual columns leading original pivot) (hj : pivot j ≠ 0)
    (hr : IsResidual columns leading row residual)
    (hb : IsResidual (insert j columns)
      (leading ⊔ Submodule.span K ({original} : Set (Rows J K))) row byLeadingMinor) :
    eliminateAt pivot j residual = byLeadingMinor :=
  residual_unique _ _ (selected_nondegenerate_insert columns leading nondegenerate pivot original j hp hj)
    _ _ _ (residual_elimination_update columns leading j pivot original row residual hp hj hr) hb

end ResidualUnique

/-- Each row uses one division and at most two operations per column.
The given schedule may leave arbitrary already-inspected and bottom
rows untouched. -/
def eliminationWork (n : ℕ) (remainingRows remainingCols : Fin n → ℕ) : ℕ :=
  ∑ t, 2 * (remainingRows t * (1+2*remainingCols t))

theorem eliminationWork_cubic (n : ℕ) (row col : Fin n → ℕ)
    (hr : ∀ t, row t ≤ n) (hc : ∀ t, col t ≤ n) :
    eliminationWork n row col ≤ 2*n^2+4*n^3 := by
  calc
    _ ≤ ∑ _ : Fin n, 2*(n*(1+2*n)) := by
      apply Finset.sum_le_sum
      intro t _
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hr t) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc t)) _))
    _ = _ := by simp; ring

end BasisExchange.RB
