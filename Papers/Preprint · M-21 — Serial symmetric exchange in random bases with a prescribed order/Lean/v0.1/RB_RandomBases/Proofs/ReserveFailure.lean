import RB_RandomBases.Proofs.CompleteExecution

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

def uniformProbability (Ω : Type) (event : Ω → Prop) : ℝ :=
  (Nat.card {x : Ω // event x} : ℝ) / Nat.card Ω

theorem uniformProbability_equiv {Ω Ω' : Type} (e : Ω ≃ Ω') (p : Ω' → Prop) :
    uniformProbability Ω (fun x => p (e x)) = uniformProbability Ω' p := by
  unfold uniformProbability
  have he : {x : Ω // p (e x)} ≃ {y : Ω' // p y} :=
    ⟨fun x => ⟨e x.val,x.property⟩,fun y => ⟨e.symm y.val,by simpa using y.property⟩,
      fun _ => Subtype.ext (e.symm_apply_apply _),fun _ => Subtype.ext (e.apply_symm_apply _)⟩
  rw [Nat.card_congr he,Nat.card_congr e]

theorem uniformProbability_filter {Ω : Type} [Fintype Ω] (p : Ω → Prop) :
    uniformProbability Ω p =
      (((Finset.univ : Finset Ω).filter p).card : ℝ)/Fintype.card Ω := by
  unfold uniformProbability
  let e : {x : Ω // p x} ≃ ↥((Finset.univ : Finset Ω).filter p) :=
    ⟨fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩,
      fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩,fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem uniformProbability_condition {Ω : Type} [Fintype Ω] (S : Finset Ω)
    (p : Ω → Prop) :
    uniformProbability ↥S (fun x => p x.val) = ((S.filter p).card : ℝ)/S.card := by
  unfold uniformProbability
  let e : {x : ↥S // p x.val} ≃ ↥(S.filter p) :=
    ⟨fun x => ⟨x.val.val,Finset.mem_filter.mpr ⟨x.val.property,x.property⟩⟩,
      fun x => ⟨⟨x.val,(Finset.mem_filter.mp x.property).1⟩,(Finset.mem_filter.mp x.property).2⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),fun _ => Subtype.ext rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe]

variable {K J T : Type} [Field K] [Fintype K] [Fintype J] [Fintype T]
variable {k N R w m : ℕ}

def blockPairReindex {U V W : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) : BlockPair K U V ≃ BlockPair K U W :=
  ⟨fun p => ⟨e.toLinearMap.comp p.bottom,p.dual.comp e.symm.toLinearMap,
      fun u => by simp [p.normalized]⟩,
    fun p => ⟨e.symm.toLinearMap.comp p.bottom,p.dual.comp e.toLinearMap,
      fun u => by simp [p.normalized]⟩,
    fun p => by
      cases p
      congr 1 <;> ext x <;> simp,
    fun p => by
      cases p
      congr 1 <;> ext x <;> simp⟩

def tailGood (b : BottomSample (K := K) (I := Fin k) (L := Fin N) (R := Fin R)) : Prop :=
  Function.Surjective (synthRows (trailingA b))

/-- Independent uniform leading and trailing column arrays before
conditioning on full rank. -/
private def tailFirst :
    (Fin N ⊕ Fin R → Rows (Fin k) K) ≃
      (Fin R → Rows (Fin k) K) × (Fin N → Rows (Fin k) K) :=
  ⟨fun a => (a ∘ Sum.inr,a ∘ Sum.inl),fun x => Sum.elim x.2 x.1,
    fun _ => funext fun i => by cases i <;> rfl,fun _ => rfl⟩

/-- The unconditional bottom-pair tail error after full rank
conditioning. This is the first term of the reserve-search bound. -/
theorem concrete_tail_error
    (col : (Fin N ⊕ Fin R) ≃ J ⊕ Fin k)
    [Nonempty (GoodTail (Fin k) (Fin R) K)] :
    uniformProbability (BlockPair K (Rows (Fin k) K) (Rows (J ⊕ Fin k) K))
      (fun p => ¬ tailGood (blockPairReindex (LinearEquiv.funCongrLeft K K col) p)) ≤
        ((Fintype.card K : ℝ)^k-1)*((Fintype.card K : ℝ)⁻¹)^R := by
  let A := Fin N ⊕ Fin R → Rows (Fin k) K
  let good : Finset A := Finset.univ.filter
    (fun a => Function.Surjective (synthRows (fun j : Fin R => a (.inr j))))
  let full : Finset A := Finset.univ.filter
    (fun a => Function.Injective (coordinateTranspose a))
  have hg : ∀ a, a ∈ good ↔ Function.Surjective (synthRows (fun j : Fin R => a (.inr j))) := by
    simp [good]
  have hf : ∀ a, a ∈ full ↔ Function.Injective (coordinateTranspose a) := by simp [full]
  obtain ⟨⟨ta,hta⟩⟩ := (inferInstance : Nonempty (GoodTail (Fin k) (Fin R) K))
  let a : A := Sum.elim (fun _ => 0) ta
  have hF : full.Nonempty := ⟨a,(hf a).mpr (good_tail_implies_full_rank a hta)⟩
  let U : InjectiveBottom K (Fin k) J ≃ ↥full :=
    { toFun := fun p =>
        let a (j : Fin N ⊕ Fin R) (i : Fin k) := p.val (unitRow i) (col j)
        ⟨a,(hf a).mpr (by
          have hh : coordinateTranspose a = (LinearEquiv.funCongrLeft K K col).toLinearMap.comp p.val := by
            rw [← reconstruct_from_column ((LinearEquiv.funCongrLeft K K col).toLinearMap.comp p.val)]
            rfl
          rw [hh]
          exact (LinearEquiv.funCongrLeft K K col).injective.comp p.property)⟩
      invFun := fun a =>
        ⟨(LinearEquiv.funCongrLeft K K col.symm).toLinearMap.comp (coordinateTranspose a.val),
          (LinearEquiv.funCongrLeft K K col.symm).injective.comp ((hf _).mp a.property)⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        have he := congrFun (congrArg
          (fun L : Rows (Fin k) K →ₗ[K] Rows (Fin N ⊕ Fin R) K =>
            (L : Rows (Fin k) K → Rows (Fin N ⊕ Fin R) K))
          (reconstruct_from_column ((LinearEquiv.funCongrLeft K K col).toLinearMap.comp p.val))) v
        simpa using congrArg (LinearEquiv.funCongrLeft K K col.symm) he
      right_inv := by
        intro a
        apply Subtype.ext
        funext j i
        simp [coordinateTranspose_unit] }
  let bad (a : A) := ¬ Function.Surjective (synthRows (fun j : Fin R => a (.inr j)))
  have hRaw := bottomMarginal_uniform (K := K) (I := Fin k) (J := J)
    (fun M => bad (fun j i => M (unitRow i) (col j)))
  change uniformProbability _ (fun p => ¬ tailGood
    (blockPairReindex (LinearEquiv.funCongrLeft K K col) p)) =
      uniformProbability (InjectiveBottom K (Fin k) J) (fun p => bad (U p).val) at hRaw
  rw [hRaw,uniformProbability_equiv U,uniformProbability_condition]
  have he : full.filter bad = full \ good := by ext a; simp [bad,hg]
  have he' : (Finset.univ : Finset A) \ good = Finset.univ.filter bad := by ext a; simp [bad,hg]
  rw [he]
  refine (normalized_bottom_bad_tail_le_unconditional full good hf hg hF).trans ?_
  rw [he',← uniformProbability_filter]
  have h' := uniform_first_factor (tailFirst (K := K) (k := k) (N := N) (R := R))
    (fun a => ¬ Function.Surjective (synthRows a))
  change uniformProbability A bad = _ at h'
  rw [h']
  have he'' (a : Fin R → Rows (Fin k) K) :
      (¬ Function.Surjective (synthRows a)) ↔
        ∃ z : {z : Rows (Fin k) K // z ≠ 0}, ∀ j, rowEval z.val (a j) = 0 := by
    exact tail_deficiency_from_rank (Sum.elim (fun _ : Empty => 0) a)
  simpa only [uniformProbability,he'',Nat.card_eq_fintype_card,Fintype.card_fin] using
    deficient_tail_bound (I := Fin k) (K := K) R

/-- Both reserve contributions, on the original paired matrices.
The bottom-row marginal and conditional leading terms are the
concrete laws, without an independence assumption on failures. -/
theorem paired_matrix_reserve_error [DecidableEq J]
    (col : (Fin N ⊕ Fin R) ≃ J ⊕ Fin k)
    (groups : ((Fin w × Fin m) ⊕ T) ≃ Fin N)
    [Nonempty (GoodTail (Fin k) (Fin R) K)]
    (target : Fin w → ColumnWord k K) :
    let read := fun p : PairedMatrices (J ⊕ Fin k) K =>
      blockPairReindex (LinearEquiv.funCongrLeft K K col) (concreteBottom p)
    uniformProbability (PairedMatrices (J ⊕ Fin k) K)
      (fun p => ¬ (tailGood (read p) ∧ goodGroupCopy target (actualGroups groups (read p)))) ≤
      ((Fintype.card K : ℝ)^k-1)*((Fintype.card K : ℝ)⁻¹)^R +
        (w : ℝ)*Real.exp (-(m : ℝ)*((Fintype.card K : ℝ)^(2*k))⁻¹) := by
  let Ω := BlockPair K (Rows (Fin k) K) (Rows (Fin N ⊕ Fin R) K)
  let e := blockPairReindex (LinearEquiv.funCongrLeft K K col)
  let fail (B : Ω) := ¬ (tailGood B ∧ goodGroupCopy target (actualGroups groups B))
  have ht := concrete_tail_error (K := K) col
  rw [uniformProbability_equiv e] at ht
  have he := concreteBottom_uniform (K := K) (J := J) (I := Fin k) (fun q => fail (e q))
  change uniformProbability _ _ = uniformProbability _ _ at he
  dsimp only
  rw [he,uniformProbability_equiv e]
  letI : Finite Ω := Finite.of_injective
    (fun b : Ω => (b.bottom,b.dual)) (by intro x y h; cases x; cases y; cases h; rfl)
  letI : Fintype Ω := Fintype.ofFinite _
  letI : Nonempty Ω := ⟨e (concreteBottom (⟨(1,1),by simp⟩ : PairedMatrices (J ⊕ Fin k) K))⟩
  let good := (Finset.univ : Finset Ω).filter tailGood
  let bad := (Finset.univ : Finset Ω).filter fail
  rw [uniformProbability_filter]
  have ht' : (Finset.univ : Finset Ω) \ good = Finset.univ.filter (fun b => ¬ tailGood b) := by
    ext b; simp [good]
  apply partition_failure (good := good) (fail := bad) (by positivity)
  · rw [ht',← uniformProbability_filter]
    exact ht
  · intro _
    have h := concrete_group_miss groups target
    change uniformProbability (GoodMatrixBottom (Fin k) (Fin N) (Fin R) K) _ ≤ _ at h
    let f : ↥good ≃ GoodMatrixBottom (Fin k) (Fin N) (Fin R) K :=
      ⟨fun b => ⟨b.val,(Finset.mem_filter.mp b.property).2⟩,
        fun b => ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property⟩⟩,
        fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
    rw [← uniformProbability_equiv f,uniformProbability_condition] at h
    have he' : bad ∩ good = good.filter (fun b => ¬ goodGroupCopy target (actualGroups groups b)) := by
      ext b
      simp [bad,good,fail,and_comm,and_left_comm]
    simpa [he'] using h

end
end BasisExchange.RB
