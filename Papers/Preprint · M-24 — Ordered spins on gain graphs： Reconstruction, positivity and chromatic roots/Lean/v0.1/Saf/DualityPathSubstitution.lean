import Saf.DualityOddPathWeights

open scoped BigOperators

namespace Saf

open DualityTests

variable {L R E G Q : Type*} [Fintype L] [Fintype R] [Fintype E] [Fintype Q]

def subdivisionAssignments (k : E → ℕ) :
    (((L ⊕ OddInternal k) → Q) × ((R ⊕ OddInternal k) → Q)) ≃
      (((L → Q) × (R → Q)) × (∀ e, (Fin (k e) → Q) × (Fin (k e) → Q))) where
  toFun f :=
    ((f.1 ∘ Sum.inl,f.2 ∘ Sum.inl),fun e => (fun j => f.1 (.inr ⟨e,j⟩),fun j => f.2 (.inr ⟨e,j⟩)))
  invFun f :=
    (Sum.elim f.1.1 (fun j => (f.2 j.1).1 j.2),Sum.elim f.1.2 (fun j => (f.2 j.1).2 j.2))
  left_inv f := by
    apply Prod.ext
    · funext x; cases x <;> rfl
    · funext y; cases y <;> rfl
  right_inv _ := rfl

/-- The transfer factors independently on the actual path
interiors of a subdivided test. Its original endpoint variables
continue to be shared exactly where the old arcs shared them. -/
theorem oddSubdivision_transfer [DecidableEq Q] (T : BipartiteTest L R E G)
    (K : G → Matrix Q Q ℝ) (k : E → ℕ) :
    bipartiteValue (oddSubdivision T k) K=
      ∑ f : (L → Q) × (R → Q), ∏ e : E,
        (K (T.gain e)*gram (K (T.gain e))^(k e)) (f.1 (T.left e)) (f.2 (T.right e)) := by
  classical
  let I (e : E) := (Fin (k e) → Q) × (Fin (k e) → Q)
  let W (f : (L → Q) × (R → Q)) (e : E) (p : I e) :=
    oddPathWeight (K (T.gain e)) (k e) (f.1 (T.left e)) (f.2 (T.right e)) p.1 p.2
  let e₀ := subdivisionAssignments (L := L) (R := R) (Q := Q) k
  have hTerm (f : (((L ⊕ OddInternal k) → Q) × ((R ⊕ OddInternal k) → Q))) :
      (∏ e : OddEdges k, K ((oddSubdivision T k).gain e)
        (f.1 ((oddSubdivision T k).left e)) (f.2 ((oddSubdivision T k).right e))) =
        ∏ e : E, W (e₀ f).1 e ((e₀ f).2 e) := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro e _
    rw [Fintype.prod_sum_type]
    unfold W oddPathWeight
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      have hl : f.1 (oddLeft T k e i)=pathLeftSpin (f.1 (.inl (T.left e))) (fun j => f.1 (.inr ⟨e,j⟩)) i := by
        unfold oddLeft pathLeftSpin
        split <;> rfl
      have hr : f.2 (oddRight T k e i)=pathRightSpin (f.2 (.inl (T.right e))) (fun j => f.2 (.inr ⟨e,j⟩)) i := by
        unfold oddRight pathRightSpin
        split <;> rfl
      exact congrArg₂ (K (T.gain e)) hl hr
    · rfl
  unfold bipartiteValue
  rw [Fintype.sum_equiv e₀ _ _ hTerm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  have he : (∑ p : ∀ e, I e, ∏ e, W f e (p e))=∏ e, ∑ p : I e, W f e p := by
    symm
    first
    | exact Fintype.prod_sum (W f)
    | exact Finset.prod_univ_sum (W f)
  rw [he]
  apply Finset.prod_congr rfl
  intro e _
  exact congrFun (congrFun (oddKernel_eq (K (T.gain e)) (k e)) (f.1 (T.left e))) (f.2 (T.right e))

private theorem shared_path_value [DecidableEq Q] (T : BipartiteTest L R E G)
    (K : G → Matrix Q Q ℝ) (s : ℕ) (c : Fin (s+1) → ℝ) (hc : c 0=0)
    (hK : ∀ g, (∑ i : Fin (s+1), c i • (K g*gram (K g)^i.val))=K g) :
    bipartiteValue T K =
      ∑ k : E → Fin s, (∏ e, c (k e).succ)*
        bipartiteValue (oddSubdivision T (fun e => (k e).val+1)) K := by
  classical
  have hK' (g : G) (x y : Q) : K g x y =
      ∑ i : Fin s, c i.succ*(K g*gram (K g)^(i.val+1)) x y := by
    have he := congrFun (congrFun (hK g) x) y
    rw [Fin.sum_univ_succ,hc,zero_smul,zero_add] at he
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using he.symm
  let K' (e : E) (i : Fin s) (f : (L → Q) × (R → Q)) :=
    (K (T.gain e)*gram (K (T.gain e))^(i.val+1)) (f.1 (T.left e)) (f.2 (T.right e))
  calc
    bipartiteValue T K = ∑ f : (L → Q) × (R → Q), ∏ e, ∑ i : Fin s, c i.succ*K' e i f := by
      unfold bipartiteValue
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.prod_congr rfl (fun e _ => hK' _ _ _)
    _ = ∑ f : (L → Q) × (R → Q), ∑ k : E → Fin s, ∏ e, c (k e).succ*K' e (k e) f := by
      apply Finset.sum_congr rfl
      intro f _
      first
      | exact Fintype.prod_sum (fun e i => c i.succ*K' e i f)
      | exact Finset.prod_univ_sum (fun e i => c i.succ*K' e i f)
    _ = ∑ k : E → Fin s, (∏ e, c (k e).succ)*
        ∑ f : (L → Q) × (R → Q), ∏ e, K' e (k e) f := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.prod_mul_distrib,Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [oddSubdivision_transfer]

variable [DecidableEq Q] [PartialOrder Q] [DecidableLE Q] [Group G]

/-- Equality on the bounded simple tests extends to the
multigraphs needed by the injective witness. Every term uses
only the same gain set and fits the stated vertex bound. -/
theorem reversal_of_bounded_simple_tests (A : RightAction G Q) (S : Finset G)
    (hgen : Subgroup.closure (↑S : Set G)=⊤) (u : ℝ) (hu : 0≤u) (hu₁ : u≠1)
    (h : ∀ {L R E : Type*} [Fintype L] [Fintype R] [Fintype E] (T : BipartiteTest L R E G),
      SimpleBipartite T →
      Fintype.card (L ⊕ R)≤2*Fintype.card Q*(1+Nat.card (Tests S Q)) →
      (∀ e, T.gain e∈insert 1 S) →
      bipartiteValue T (forwardArcWeight A u)=bipartiteValue T (reverseArcWeight A u)) :
    Nonempty (Duality A) := by
  classical
  obtain ⟨c,hc,hK⟩ := reversal_shared_path_coefficients A u
  apply reversal_of_bounded_multigraph_tests A S hgen u hu hu₁
  intro L R E _ _ _ T hL hR hE hGain
  rw [shared_path_value T (forwardArcWeight A u) _ c hc (fun g => (hK g).1),
    shared_path_value T (reverseArcWeight A u) _ c hc (fun g => (hK g).2)]
  apply Finset.sum_congr rfl
  intro k _
  let len (e : E) := (k e).val+1
  have hPos (e : E) : 0<len e := by dsimp [len]; omega
  have hBound (e : E) : len e≤Fintype.card Q := (k e).isLt
  exact congrArg ((∏ e, c (k e).succ)*·)
    (h (oddSubdivision T len) (oddSubdivision_simple T len hPos)
      (oddSubdivision_order T len _ _ hL hR hE hBound)
      (oddSubdivision_gains T len (↑(insert 1 S):Set G) hGain))

end Saf
