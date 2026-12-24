import P1_PrescribedSubsets.Proofs.Blocks
/-! Theorem 1.3, sufficiency. All vectors are over the supplied field. -/
namespace BasisExchange.P1.Blocks
open Set Matroid Cut Serial Realize Represented
noncomputable section

theorem separation (K : Type) [Field K] (n : ℕ) (hn : (n : K) = -1) :
    Separated (mat (U K n) (T K n)) (A (U K n)) (B (U K n)) (X (U K n)) :=
  separate identity (by simp [J,two_mul]) (Q K n) surjective (P K n) injective
    (G n) (H n) (disjoint n) (offG hn) (offH hn) (diagonal K n)

/-- An actual labelled matroid, with finite ground, exact rank and disjoint
bases, separation, and consequently no prescribed ordering. -/
theorem construction (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) :
    let n := p - 1
    let E := Realize.Label (U K n)
    ∃ (M : Matroid E) (v : E → I n → K) (A B X : Set E),
      M = vectorMatroid (K := K) v ∧ M.E.Finite ∧ M.eRank = (↑(2*p+4) : ℕ∞) ∧
      M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ X ⊆ A \ B ∧ X.ncard = 2*p ∧
      Separated M A B X ∧ ¬ OrderedExchange M A B X := by
  let n := p-1
  have hn : n + 1 = p := by unfold n; omega
  have hcast : (n : K) = -1 := by
    have hc : ((n+1 : ℕ) : K) = 0 := by rw [hn,CharP.cast_eq_zero K p]
    rw [Nat.cast_add,Nat.cast_one] at hc
    exact eq_neg_of_add_eq_zero_left hc
  let u := U K n
  let t' := T K n
  have ha := left_base u t' identity
  have hb := right_base u t'
  have sep := separation K n hcast
  have hj : (X u).ncard = 2*p := by
    rw [cardX]; simp [J,D,hn,two_mul]
  have hi : Fintype.card (I n) = 2*p+4 := by
    simp [I,Gp,D,hn]; omega
  have hne : (X u).Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  exact ⟨mat u t',col u t',A u,B u,X u,rfl,toFinite _,by rw [full_rank,hi],
    ha,hb,disj u,marked u,hj,sep,no_order ha hb hne sep⟩
end
end BasisExchange.P1.Blocks
