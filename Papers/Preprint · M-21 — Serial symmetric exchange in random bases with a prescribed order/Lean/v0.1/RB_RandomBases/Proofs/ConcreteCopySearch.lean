import RB_RandomBases.Proofs.TailConditioning

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable {K L R T : Type} [Field K] [Fintype K] [Fintype L] [Fintype R] [Fintype T]
  {k w m : ℕ}

abbrev ColumnWord (k : ℕ) (K : Type) := Rows (Fin k) K × Rows (Fin k) K

def pairedColumns : ((L → Rows (Fin k) K) × (Fin k → Rows L K)) ≃
    (L → ColumnWord k K) :=
  ⟨fun x j => (x.1 j,fun i => x.2 i j),
    fun z => (fun j => (z j).1,fun i j => (z j).2 i),fun _ => rfl,fun _ => rfl⟩

def firstGroups (layout : ((Fin w × Fin m) ⊕ T) ≃ L) :
    (L → ColumnWord k K) ≃ Samples w m (ColumnWord k K) × (T → ColumnWord k K) where
  toFun x := (fun i j => x (layout (.inl (i,j))),fun t => x (layout (.inr t)))
  invFun x j :=
    match layout.symm j with
    | .inl (i,j) => x.1 i j
    | .inr t => x.2 t
  left_inv x := by
    funext j
    obtain ⟨a,rfl⟩ := layout.surjective j
    cases a with
    | inl a => obtain ⟨i,j⟩ := a; simp
    | inr t => simp
  right_inv x := by
    apply Prod.ext
    · funext i j; simp
    · funext j; simp

def actualGroups (layout : ((Fin w × Fin m) ⊕ T) ≃ L)
    (b : BottomSample (K := K) (I := Fin k) (L := L) (R := R)) : Samples w m (ColumnWord k K) :=
  (firstGroups layout (pairedColumns (leadingA b,leadingB b))).1

def goodGroupCopy (target : Fin w → ColumnWord k K) (s : Samples w m (ColumnWord k K)) : Prop :=
  ∀ i : Fin w, ∃ j : Fin m, s i j = target i

/-- The actual reserves use the least hit in each group. Since the
groups are disjoint, the resulting original labels are distinct. -/
def firstHitLabels (layout : ((Fin w × Fin m) ⊕ T) ≃ L)
    (target : Fin w → ColumnWord k K) (s : Samples w m (ColumnWord k K))
    (h : goodGroupCopy target s) : Fin w ↪ L := by
  let S (i : Fin w) := Finset.univ.filter fun j => s i j = target i
  have hS (i : Fin w) : (S i).Nonempty := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  exact ⟨fun i => layout (.inl (i,(S i).min' (hS i))),fun _ _ he =>
    congrArg Prod.fst (Sum.inl.inj (layout.injective he))⟩

theorem firstHitLabels_hit (layout : ((Fin w × Fin m) ⊕ T) ≃ L)
    (target : Fin w → ColumnWord k K)
    (b : BottomSample (K := K) (I := Fin k) (L := L) (R := R))
    (h : goodGroupCopy target (actualGroups layout b)) (i : Fin w) :
    pairedColumns (leadingA b,leadingB b) (firstHitLabels layout target (actualGroups layout b) h i) =
      target i := by
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- The paper's group-search error on the actual leading column
pairs, conditional on a full-rank tail of the concrete bottom pair. -/
theorem concrete_group_miss
    [Nonempty (GoodTail (Fin k) R K)]
    (layout : ((Fin w × Fin m) ⊕ T) ≃ L) (target : Fin w → ColumnWord k K) :
    (Nat.card {b : GoodMatrixBottom (Fin k) L R K //
      ¬ goodGroupCopy target (actualGroups layout b.val)} : ℝ) /
      Nat.card (GoodMatrixBottom (Fin k) L R K) ≤
    (w : ℝ)*Real.exp (-(m : ℝ)*((Fintype.card K : ℝ)^(2*k))⁻¹) := by
  let Ω := Σ t : GoodTail (Fin k) R K, Fin k → LinearMap.ker (synthRows t.val)
  letI : Finite Ω := inferInstanceAs (Finite
    (Σ t : {a : R → Rows (Fin k) K // Function.Surjective (synthRows a)},
      Fin k → LinearMap.ker (synthRows t.val)))
  letI : Fintype Ω := Fintype.ofFinite _
  letI : Nonempty Ω := ⟨⟨Classical.choice (inferInstance : Nonempty (GoodTail (Fin k) R K)),fun _ => 0⟩⟩
  let E (a : (L → Rows (Fin k) K) × (Fin k → Rows L K)) :=
    ¬ goodGroupCopy target (firstGroups layout (pairedColumns a)).1
  have hh := concrete_leading_pair_uniform (I := Fin k) (R := R) (L := L) E
  change (Nat.card {b : GoodMatrixBottom (Fin k) L R K //
    ¬ goodGroupCopy target (actualGroups layout b.val)} : ℝ) / _ = _ at hh
  rw [hh, uniform_first_factor (pairedColumns.trans (firstGroups layout))]
  have he (s : Samples w m (ColumnWord k K)) :
      ¬ goodGroupCopy target s ↔ ∃ i, GroupMiss target s i := by
    unfold goodGroupCopy GroupMiss
    push_neg
    rfl
  simpa only [he,Nat.card_eq_fintype_card] using uniform_column_search target

end
end BasisExchange.RB
