import OrientationPapers.ClosedChartLimits

namespace Papers.OrientedMinors

/-- The absolute determinant is invariant under row permutations,
by the anticommutation of their Laplace contractions. -/
theorem determinant_rows_perm {E : Type} [DecidableEq E] {R S : List (E → Int)}
    (perm : R.Perm S) : ∃ a : Int, a*a=1 ∧ ∀ U, determinant R U=a*determinant S U := by
  induction perm with
  | nil => exact ⟨1,by simp,by simp⟩
  | cons head pm ih =>
    obtain ⟨a,h,e⟩ := ih
    refine ⟨a,h,?_⟩
    intro U
    change contract head U (determinant _) = a*contract head U (determinant _)
    rw [show determinant _=(fun V => a*determinant _ V) from funext e,contract_scale]
  | swap r s rows =>
    refine ⟨-1,by simp,?_⟩
    intro U
    have e := contract_anticommute s r U (determinant rows)
    change contract s U (fun V => contract r V (determinant rows)) =
      (-1)*contract r U (fun V => contract s V (determinant rows))
    rw [Int.neg_one_mul]
    omega
  | trans pm pn ih₀ ih₁ =>
    obtain ⟨a,ha,e⟩ := ih₀
    obtain ⟨b,hb,g⟩ := ih₁
    refine ⟨a*b,?_ ,?_⟩
    · rw [show (a*b)*(a*b)=(a*a)*(b*b) by ac_rfl,ha,hb,Int.one_mul]
    · intro U; rw [e,g,Int.mul_assoc]

end Papers.OrientedMinors

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.OrientedMinors

private theorem perm_of_equal_length_and_inclusion {A : Type} [DecidableEq A] (L R : List A)
    (ln : L.Nodup) (rn : R.Nodup) (count : L.length=R.length)
    (inc : ∀ j∈L, j∈R) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    have e : R=[] := List.length_eq_zero_iff.mp count.symm
    subst R
    exact .nil
  | cons a L ih =>
    have aR := inc a List.mem_cons_self
    have rotate : R.Perm (a::R.erase a) := List.perm_cons_erase aR
    have nd := List.nodup_cons.mp (rotate.nodup_iff.mp rn)
    have no := List.nodup_cons.mp ln
    have len := rotate.length_eq
    have e : L.length=(R.erase a).length := by simp only [List.length_cons] at count len; omega
    refine (List.Perm.cons a (ih _ no.2 nd.2 e ?_)).trans rotate.symm
    intro i hi
    have inside := rotate.mem_iff.mp (inc i (List.mem_cons_of_mem _ hi))
    exact (List.mem_cons.mp inside).resolve_left (fun e => no.1 (e ▸ hi))

/-- Any independent word in a full chart, with the chart's rank,
has a nonzero determinant on the chosen chart rows. -/
theorem full_chart_det (C : E → Nat → Int) (B U : List E) (rows : List Nat)
    (rowND : rows.Nodup) (nd : U.Nodup) (size : U.length=rows.length)
    (ind : Independent U C U) (inside : ∀ i∈U, InRationalSpan C B (C i))
    (detect : ∀ v, Supported B v → (∀ k∈rows, evaluation B C v k=0) → ∀ i, v i=0) :
    determinant (rows.map fun k i => C i k) U≠0 := by
  classical
  let C' (i : E) (k : Nat) := if k∈rows then C i k else 0
  have same (v : E → Int) (k : Nat) (hk : k∈rows) : evaluation U C' v k=evaluation U C v k := by
    unfold evaluation
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp [C',hk]
  have ind' : Independent U C' U := by
    intro v vs vn
    apply ind v vs
    exact span_detected_on_rows C B rows detect (span_evaluation C B U inside v)
      (fun k hk => (same v k hk).symm.trans (vn k))
  obtain ⟨rs,rad,card,active,nz,_⟩ := independent_coordinate_minor U C' nd ind'
  have sub (k : Nat) (hk : k∈rs) : k∈rows := by
    obtain ⟨j,_,hn⟩ := active k hk
    by_contra no
    exact hn (by simp [C',no])
  have perm := perm_of_equal_length_and_inclusion rs rows rad rowND (card.trans size) sub
  have equal : rs.map (fun k i => C' i k)=rs.map (fun k i => C i k) := by
    apply List.map_congr_left
    intro k hk
    funext i
    simp [C',sub k hk]
  rw [equal] at nz
  obtain ⟨z,_,e⟩ := determinant_rows_perm (perm.map (fun k i => C i k))
  exact fun null => nz (by rw [e, null, Int.mul_zero])

/-- A nonzero full basis is maximal by membership in the chart
span. Any other independent set in that same span has at most the
chart's number of rows. -/
theorem full_chart_rank_le (C : E → Nat → Int) (B U : List E) (rows : List Nat)
    (nd : U.Nodup) (ind : Independent U C U) (inside : ∀ i∈U, InRationalSpan C B (C i))
    (detect : ∀ v, Supported B v → (∀ k∈rows, evaluation B C v k=0) → ∀ i, v i=0) :
    U.length≤rows.length := by
  apply finite_matrix_count U rows nd (fun i k => C i k)
  intro v eq i hi
  let w (i : E) := if i∈U then v i else 0
  have ws : Supported U w := by intro i hi; simp [w,hi]
  have equal (k : Nat) (hk : k∈rows) : evaluation U C w k=0 := by
    suffices evaluation U C w k=bracket U v (fun i => C i k) by rwa [eq k hk] at this
    unfold evaluation bracket
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hp
    simp [w,hp]
  have gone := ind w ws (span_detected_on_rows C B rows detect (span_evaluation C B U inside w) equal) i
  simpa [w,hi] using gone

end Papers.ConeIndicators
