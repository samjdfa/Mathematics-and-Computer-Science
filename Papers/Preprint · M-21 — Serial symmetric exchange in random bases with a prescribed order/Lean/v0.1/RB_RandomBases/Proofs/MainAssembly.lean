import RB_RandomBases.Proofs.GoodReserveAssembly

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

theorem reserve_length_bound {q d n : ℕ} (hq : 2 ≤ q) (h : q^(10*d) ≤ n) :
    10*d ≤ n := by
  by_cases hd : d = 0
  · simp [hd]
  · have hpow : 2 ≤ q^d := hq.trans (Nat.le_self_pow hd _)
    have h10 : 10 ≤ (q^d)^9 := by
      have h' : 2^9 ≤ (q^d)^9 := Nat.pow_le_pow_left hpow _
      omega
    have hh := Nat.mul_le_mul (index_le_power hq d) h10
    rw [← pow_succ',show 9+1=10 by decide,← pow_mul,Nat.mul_comm d 10] at hh
    exact (by simpa [Nat.mul_comm 10 d] using hh : 10*d ≤ q^(10*d)).trans h

def reserveGroupLayout (N w : ℕ) :
    ((Fin w × Fin (N/w)) ⊕ Fin (N-w*(N/w))) ≃ Fin N :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by have hh := Nat.mul_div_le N w; omega)))

private theorem goodTail_nonempty {k l : ℕ} (hkl : k ≤ l) : Nonempty (GoodTail (Fin k) (Fin l) K) := by
  let a (j : Fin l) : Rows (Fin k) K :=
    if h : j.val < k then unitRow ⟨j.val,h⟩ else 0
  refine ⟨⟨a,(columns_surjective_iff_transpose_injective a).mpr ?_⟩⟩
  intro u v he
  funext i
  have hh := congrFun he (⟨i.val,i.isLt.trans_le hkl⟩ : Fin l)
  simpa [coordinateTranspose,a,i.isLt,rowFunctional_unit,rowFunctional_apply,unitRow,ite_mul] using hh

private theorem bottomForSearch_stable {k : ℕ} (hk : k ≤ n) (P Q : Sample n K)
    (h : RowsSeen (lastRowSet hk) 0 P Q) : bottomForSearch hk P = bottomForSearch hk Q := by
  apply (blockPairReindex _).injective
  let r := reserveRows hk
  let A := reindexPaired r r P
  let B := reindexPaired r r Q
  have hv (i : Fin k) :
      A.val.1 (.inr i) = B.val.1 (.inr i) ∧ A.val.2 (.inr i) = B.val.2 (.inr i) := by
    have hh := h (lastRows hk i) (Or.inl (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    exact ⟨funext fun j => congrFun (congrArg Prod.fst hh) (r j),
      funext fun j => congrFun (congrArg Prod.snd hh) (r j)⟩
  have hb : (concreteBottom A).bottom = (concreteBottom B).bottom := by
    apply LinearMap.ext
    intro u
    have hu : (∑ i, u i • unitRow i) = u := by
      funext i
      simp [unitRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
    rw [← hu,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul]
    congr 1
    change rowSynthesis A.val.1 (joinRows (0,unitRow i)) =
      rowSynthesis B.val.1 (joinRows (0,unitRow i))
    rw [joinRows_rightUnit,rowSynthesis_unit,rowSynthesis_unit,(hv i).1]
  have hB : (concreteBottom A).dual = (concreteBottom B).dual := by
    ext u i
    change rowFunctional (A.val.2 (.inr i)) u = rowFunctional (B.val.2 (.inr i)) u
    rw [(hv i).2]
  cases concreteBottom A
  cases concreteBottom B
  cases hb
  cases hB
  rfl

/-- A partition by observed data composes the history-specific abort
bound without an independence hypothesis. -/
theorem uniform_fiber_failure_bound {Ω O : Type} [Fintype Ω] [Nonempty Ω]
    (good fail : Finset Ω) (observe : Ω → O) (b : ℝ)
    (h : ∀ o ∈ good.image observe,
      ((revealFiber good observe o ∩ fail).card : ℝ) /
        (revealFiber good observe o).card ≤ b) (hg : good.Nonempty) :
    ((good ∩ fail).card : ℝ)/good.card ≤ b := by
  have hp : 0 < (good.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hg
  apply (div_le_iff₀ hp).mpr
  rw [← revealFiber_event_sum good fail observe, Nat.cast_sum,
    ← revealFiber_card_sum good observe, Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o ho
  have hpos : 0 < ((revealFiber good observe o).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (revealFiber_nonempty ho)
  exact (div_le_iff₀ hpos).mp (h o ho)

structure ReserveScheme (n d : ℕ) (K : Type) [Field K] [Fintype K] where
  good : Finset (Sample n K)
  chosen : ∀ P ∈ good, ReserveLayout n (4*d)
  copy : ∀ P (h : P ∈ good), ActualReserve P (by
    have hh := Fintype.card_le_of_injective (chosen P h).protected (chosen P h).protected.injective
    simpa using hh) (Fin (4*d) ⊕ Fin d)
  protectedGood : ∀ P (h : P ∈ good), GoodProtected (chosen P h) (by
    have hh := Fintype.card_le_of_injective (chosen P h).protected (chosen P h).protected.injective
    simpa using hh) P
  spareSize : ∀ P (h : P ∈ good), (chosen P h).spare.card = d
  coversCopy : ∀ P (h : P ∈ good),
    ∀ j ∈ (chosen P h).spare ∪ Finset.univ.map (chosen P h).protected, j ∈ range (copy P h).labels

/-- Data used by the deterministic bottom search are exactly the
original paired bottom rows. -/
def bottomObservation (hk : k ≤ n) (P : Sample n K) :
    Fin k → Rows (Fin n) K × Rows (Fin n) K :=
  fun i => actualRead P (lastRows hk i)

theorem bottomObservation_eq_iff (hk : k ≤ n) (P Q : Sample n K) :
    bottomObservation hk P = bottomObservation hk Q ↔ RowsSeen (lastRowSet hk) 0 P Q := by
  constructor
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (hi.resolve_right (by omega))
    exact congrFun h j
  · intro h
    funext j
    exact h _ (Or.inl (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))

/-- Deterministic reserve search from the manuscript. For d=0 the
systematic word has width zero and the chosen reserve is empty. -/
def makeReserveScheme (q d : ℕ) (hq : 2 ≤ q) (hscale : q^(10*d) ≤ n)
    (V : Fin (4*d) → Rows (Fin d) K) (hV : Intersecting (reserveCheck V)) :
    ReserveScheme n d K := by
  let k := 4*d
  let w := k+d
  have hlen := reserve_length_bound hq hscale
  have hk : k ≤ n := by dsimp [k]; omega
  let groups := reserveGroupLayout (n/2) w
  let hit (P : Sample n K) := goodGroupCopy (systematicTarget V)
    (actualGroups groups (bottomForSearch hk P))
  let good := Finset.univ.filter (fun P => tailGood (bottomForSearch hk P) ∧ hit P)
  let labels (P : Sample n K) (h : P ∈ good) : Fin k ⊕ Fin d ↪ Fin n :=
    (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin w).toEmbedding.trans
      ((firstHitLabels groups (systematicTarget V) _
        (Finset.mem_filter.mp h).2.2).trans (leadingOriginal n))
  have hcols (P : Sample n K) (h : P ∈ good) (a : Fin k ⊕ Fin d) (z : Fin k) :
      P.val.1 (lastRows hk z) (labels P h a) = reserveCheck V (unitRow a) z ∧
      P.val.2 (lastRows hk z) (labels P h a) = reserveCheck V (unitRow a) z := by
    have hh := firstHitLabels_hit groups (systematicTarget V) (bottomForSearch hk P)
      (Finset.mem_filter.mp h).2.2 (finSumFinEquiv a)
    obtain ⟨h₁,h₂⟩ := leading_actual_pair hk P
      (firstHitLabels groups (systematicTarget V) _ (Finset.mem_filter.mp h).2.2 (finSumFinEquiv a)) z
    exact ⟨h₁.symm.trans (by simpa [pairedColumns,systematicTarget] using congrFun (congrArg Prod.fst hh) z),
      h₂.symm.trans (by simpa [pairedColumns,systematicTarget] using congrFun (congrArg Prod.snd hh) z)⟩
  let existsCopy (P : Sample n K) (h : P ∈ good) :=
    actualReserve_of_systematic hk P V hV (labels P h)
      (fun a z => (hcols P h a z).1) (fun a z => (hcols P h a z).2)
  refine
    { good := good
      chosen := fun P h => reserveLayoutOfCopy (labels P h)
      copy := fun P h => (existsCopy P h).choose
      protectedGood := fun P h => protected_of_systematic hk P V (labels P h)
        (fun a z => (hcols P h a z).1) (fun a z => (hcols P h a z).2)
      spareSize := fun P h => reserveLayoutOfCopy_spares (labels P h)
      coversCopy := fun P h => (existsCopy P h).choose_spec }

/-- The good event and the deterministic chosen labels depend only
on the initially read bottom rows. -/
theorem reserveScheme_stable (q d : ℕ) (hq : 2 ≤ q) (hscale : q^(10*d) ≤ n)
    (V : Fin (4*d) → Rows (Fin d) K) (hV : Intersecting (reserveCheck V))
    (P Q : Sample n K) (hk : 4*d ≤ n) (h : RowsSeen (lastRowSet hk) 0 P Q) :
    let S := makeReserveScheme q d hq hscale V hV
    (P ∈ S.good ↔ Q ∈ S.good) ∧
      ∀ (hp : P ∈ S.good) (hq : Q ∈ S.good), S.chosen P hp = S.chosen Q hq := by
  have he := bottomForSearch_stable hk P Q h
  dsimp [makeReserveScheme]
  constructor
  · simp [he]
  · intro hp hq
    simp only [he]

theorem reserveScheme_search_bound (q d : ℕ) (hq : 2 ≤ q) (hscale : q^(10*d) ≤ n)
    (hField : Fintype.card K = q) (V : Fin (4*d) → Rows (Fin d) K)
    (hV : Intersecting (reserveCheck V)) :
    let S := makeReserveScheme q d hq hscale V hV
    (((Finset.univ : Finset (Sample n K)) \ S.good).card : ℝ)/Fintype.card (Sample n K) ≤
      if d = 0 then 0 else (q : ℝ)^(4*d)/(q : ℝ)^(n-n/2) +
        ((5*d : ℕ) : ℝ)*Real.exp (-((n/2/(5*d) : ℕ) : ℝ)*((q : ℝ)^(8*d))⁻¹) := by
  let k := 4*d
  let w := k+d
  have hlen := reserve_length_bound hq hscale
  have hk : k ≤ n := by dsimp [k]; omega
  let r := reserveRows hk
  let col : Fin (n/2) ⊕ Fin (n-n/2) ≃ Fin (n-k) ⊕ Fin k :=
    ((Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)).trans
      (reserveRows (k := n-n/2) (n := n) (by omega))).trans r.symm
  let groups := reserveGroupLayout (n/2) w
  letI : Nonempty (GoodTail (Fin k) (Fin (n-n/2)) K) :=
    goodTail_nonempty (by dsimp [k]; omega)
  by_cases hd : d = 0
  · subst d
    have he : (makeReserveScheme q 0 hq hscale V hV).good = Finset.univ := by
      ext P
      simp [makeReserveScheme,tailGood,goodGroupCopy,Function.Surjective]
    simp [he]
  · dsimp only
    rw [if_neg hd]
    let bad (P : Sample n K) := ¬ (tailGood (bottomForSearch hk P) ∧
      goodGroupCopy (systematicTarget V) (actualGroups groups (bottomForSearch hk P)))
    have he : (Finset.univ : Finset (Sample n K)) \ (makeReserveScheme q d hq hscale V hV).good =
        Finset.univ.filter bad := by ext x; simp [bad,makeReserveScheme,groups]
    rw [he,← uniformProbability_filter]
    have hh := paired_matrix_reserve_error (K := K) col groups (systematicTarget V)
    have hh' := (uniformProbability_equiv (reindexPaired r r)).trans_le hh
    change uniformProbability _ bad ≤ _ at hh'
    rw [hField, show w=5*d by dsimp [w,k]; omega,show 2*k=8*d by dsimp [k]; omega] at hh'
    refine hh'.trans ?_
    rw [sub_mul,← inv_pow,← div_eq_mul_inv]
    positivity

end
end BasisExchange.RB
