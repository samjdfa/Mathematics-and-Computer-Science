import RB_RandomBases.Proofs.ReserveFailure

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n k d : ℕ}

def reindexPaired {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (r c : A ≃ B) : PairedMatrices B K ≃ PairedMatrices A K := by
  let construct {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (r c : A ≃ B) (P : PairedMatrices B K) : PairedMatrices A K :=
    ⟨(fun i j => P.val.1 (r i) (c j),fun i j => P.val.2 (r i) (c j)),by
      ext i j
      rw [Matrix.mul_apply,Matrix.transpose_apply]
      have h := congrFun (congrFun P.property (r i)) (r j)
      rw [Matrix.mul_apply,Matrix.one_apply] at h
      rw [Fintype.sum_equiv c _ _ (fun _ => rfl)]
      simpa [Matrix.one_apply,r.injective.eq_iff] using h⟩
  exact ⟨construct r c,construct r.symm c.symm,fun P => by
    apply Subtype.ext
    apply Prod.ext <;> ext i j <;> simp [construct],fun P => by
      apply Subtype.ext
      apply Prod.ext <;> ext i j <;> simp [construct]⟩

def reserveRows (hk : k ≤ n) : Fin (n-k) ⊕ Fin k ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem reserveRows_bottom (hk : k ≤ n) (z : Fin k) :
    reserveRows hk (.inr z) = lastRows hk z := Fin.ext rfl

def bottomForSearch (hk : k ≤ n) (P : Sample n K) :
    BottomSample (K := K) (I := Fin k) (L := Fin (n/2)) (R := Fin (n-n/2)) :=
  let r := reserveRows hk
  let c := reserveRows (k := n-n/2) (n := n) (by omega)
  let col : Fin (n/2) ⊕ Fin (n-n/2) ≃ Fin (n-k) ⊕ Fin k :=
    ((Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)).trans c).trans r.symm
  blockPairReindex (LinearEquiv.funCongrLeft K K col)
    (concreteBottom (reindexPaired r r P))

def leadingOriginal (n : ℕ) : Fin (n/2) ↪ Fin n :=
  ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg Fin.val h)⟩

theorem leading_actual_pair (hk : k ≤ n) (P : Sample n K) (j : Fin (n/2)) (i : Fin k) :
    leadingA (bottomForSearch hk P) j i = P.val.1 (lastRows hk i) (leadingOriginal n j) ∧
      leadingB (bottomForSearch hk P) i j = P.val.2 (lastRows hk i) (leadingOriginal n j) := by
  constructor
  · unfold leadingA bottomForSearch
    dsimp [blockPairReindex,concreteBottom]
    rw [joinRows_rightUnit,rowSynthesis_unit]
    simp [reindexPaired,reserveRows_bottom,leadingOriginal,reserveRows]
  · unfold leadingB bottomForSearch
    dsimp [blockPairReindex,concreteBottom]
    rw [show (LinearEquiv.funCongrLeft K K _).symm (unitRow (Sum.inl j)) =
      unitRow _ by funext q; simp [unitRow]]
    rw [rowFunctional_unit]
    simp [reindexPaired,reserveRows_bottom,leadingOriginal,reserveRows]

def systematicTarget (V : Fin k → Rows (Fin d) K) :
    Fin (k+d) → ColumnWord k K :=
  fun j => let t := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)).symm j
    (reserveCheck V (unitRow t),reserveCheck V (unitRow t))

def reserveLayoutOfCopy (j : Fin k ⊕ Fin d ↪ Fin n) : ReserveLayout n k := by
  let p : Fin k ↪ Fin n := ⟨fun i => j (.inl i),fun _ _ he => Sum.inl.inj (j.injective he)⟩
  let s : Fin d ↪ Fin n := ⟨fun i => j (.inr i),fun _ _ he => Sum.inr.inj (j.injective he)⟩
  let spare := Finset.univ.map s
  let ordinary := Finset.univ \ Finset.univ.map j
  refine ⟨p,ordinary,spare,?_ ,?_ ,?_⟩
  · exact Finset.disjoint_left.mpr (fun x ho hs =>
      (Finset.mem_sdiff.mp ho).2 (by
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hs
        exact Finset.mem_map.mpr ⟨.inr b,Finset.mem_univ _,rfl⟩))
  · intro x hx ⟨i,hi⟩
    rcases Finset.mem_union.mp hx with ho | hsp
    · exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_map.mpr ⟨.inl i,Finset.mem_univ _,hi⟩)
    · obtain ⟨j',_,he⟩ := Finset.mem_map.mp hsp
      have : Sum.inl i = Sum.inr j' := j.injective (hi.trans he.symm)
      contradiction
  · intro x hx
    by_cases h : x ∈ Finset.univ.map j
    · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp h
      cases t with
      | inl i => exact (hx ⟨i,rfl⟩).elim
      | inr i => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)

theorem reserveLayoutOfCopy_spares (j : Fin k ⊕ Fin d ↪ Fin n) :
    (reserveLayoutOfCopy j).spare.card = d := by
  unfold reserveLayoutOfCopy
  simp

theorem protected_of_systematic (hk : k ≤ n) (P : Sample n K) (V : Fin k → Rows (Fin d) K)
    (j : Fin k ⊕ Fin d ↪ Fin n)
    (h₁ : ∀ a z, P.val.1 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z)
    (h₂ : ∀ a z, P.val.2 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z) :
    GoodProtected (reserveLayoutOfCopy j) hk P := by
  have hI (i z : Fin k) : reserveCheck V (unitRow (Sum.inl i)) z = unitRow i z := by
    simp [reserveCheck_apply,unitRow]
  have he (A : Matrix (Fin n) (Fin n) K)
      (h : ∀ a z, A (lastRows hk z) (j a) = reserveCheck V (unitRow a) z) :
      protectedMinor (reserveLayoutOfCopy j) hk A = LinearMap.id := by
    apply LinearMap.ext
    intro u
    funext i
    simp [protectedMinor,synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      reserveLayoutOfCopy,h,hI,unitRow,mul_ite,eq_comm]
  exact ⟨by rw [he _ h₁]; exact Function.bijective_id,
    by rw [he _ h₂]; exact Function.bijective_id⟩

theorem actualReserve_of_systematic (hk : k ≤ n) (P : Sample n K) (V : Fin k → Rows (Fin d) K)
    (hV : Intersecting (reserveCheck V)) (j : Fin k ⊕ Fin d ↪ Fin n)
    (h₁ : ∀ a z, P.val.1 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z)
    (h₂ : ∀ a z, P.val.2 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z) :
    ∃ copy : ActualReserve P hk (Fin k ⊕ Fin d),
      ∀ i ∈ (reserveLayoutOfCopy j).spare ∪ Finset.univ.map (reserveLayoutOfCopy j).protected,
        i ∈ range copy.labels := by
  let code (a : Fin k ⊕ Fin d) := reserveCheck V (unitRow a)
  have he : synthRows code = reserveCheck V := by
    apply LinearMap.ext
    intro u
    have hu : (∑ a, u a • unitRow a) = u := by
      funext i
      simp [Finset.sum_apply,unitRow,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
    have hh := congrArg (reserveCheck V) hu
    rw [map_sum] at hh
    simpa only [synthRows_apply,code,map_smul] using hh
  refine ⟨⟨j,code,h₁,h₂,by rw [he]; exact hV⟩,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    exact ⟨.inr a,ha⟩
  · obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    exact ⟨.inl a,ha⟩

/-- Convert a successful search for the prescribed word in the real
bottom blocks into the actual protected, spare and ordinary labels. -/
theorem group_hits_actual_reserve {m : ℕ} {T : Type} [Fintype T]
    (hk : k ≤ n) (P : Sample n K) (V : Fin k → Rows (Fin d) K)
    (hV : Intersecting (reserveCheck V))
    (groups : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2))
    (h : goodGroupCopy (systematicTarget V) (actualGroups groups (bottomForSearch hk P))) :
    ∃ (L : ReserveLayout n k) (copy : ActualReserve P hk (Fin k ⊕ Fin d)),
      L.spare.card = d ∧ GoodProtected L hk P ∧
        ∀ i ∈ L.spare ∪ Finset.univ.map L.protected, i ∈ range copy.labels := by
  let j := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)).toEmbedding.trans
    ((firstHitLabels groups (systematicTarget V) _ h).trans (leadingOriginal n))
  have he (a : Fin k ⊕ Fin d) (z : Fin k) :
      P.val.1 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z ∧
      P.val.2 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z := by
    have hp := firstHitLabels_hit groups (systematicTarget V) (bottomForSearch hk P) h
      (finSumFinEquiv a)
    have h₁ := congrFun (congrArg Prod.fst hp) z
    have h₂ := congrFun (congrArg Prod.snd hp) z
    obtain ⟨ha,hb⟩ := leading_actual_pair hk P
      (firstHitLabels groups (systematicTarget V) _ h (finSumFinEquiv a)) z
    exact ⟨ha.symm.trans (by simpa [pairedColumns,systematicTarget] using h₁),
      hb.symm.trans (by simpa [pairedColumns,systematicTarget] using h₂)⟩
  obtain ⟨copy,hc⟩ := actualReserve_of_systematic hk P V hV j
    (fun a z => (he a z).1) (fun a z => (he a z).2)
  exact ⟨reserveLayoutOfCopy j,copy,reserveLayoutOfCopy_spares j,
    protected_of_systematic hk P V j (fun a z => (he a z).1) (fun a z => (he a z).2),hc⟩

end
end BasisExchange.RB
