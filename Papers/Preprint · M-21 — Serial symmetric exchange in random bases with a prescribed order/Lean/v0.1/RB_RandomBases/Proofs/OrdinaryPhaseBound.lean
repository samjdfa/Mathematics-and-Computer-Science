import RB_RandomBases.Proofs.ReserveHistoryLayout

namespace BasisExchange.RB

open Set
open scoped BigOperators Classical

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n k : ℕ}

def protectedMinor (L : ReserveLayout n k) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    Rows (Fin k) K →ₗ[K] Rows (Fin k) K :=
  synthRows (fun i j => A (lastRows hk i) (L.protected j))

def GoodProtected (L : ReserveLayout n k) (hk : k ≤ n) (P : Sample n K) : Prop :=
  Function.Bijective (protectedMinor L hk P.val.1) ∧
    Function.Bijective (protectedMinor L hk P.val.2)

theorem goodProtected_stable (L : ReserveLayout n k) (hk : k ≤ n) (P Q : Sample n K)
    (h : GoodProtected L hk P) (he : RowsSeen (lastRowSet hk) 0 P Q) :
    GoodProtected L hk Q := by
  have hl (i : Fin k) :
      P.val.1 (lastRows hk i) = Q.val.1 (lastRows hk i) ∧
        P.val.2 (lastRows hk i) = Q.val.2 (lastRows hk i) := by
    have hh := he (lastRows hk i) (Or.inl (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have h₁ : protectedMinor L hk P.val.1 = protectedMinor L hk Q.val.1 := by
    simp [protectedMinor,fun i => (hl i).1]
  have h₂ : protectedMinor L hk P.val.2 = protectedMinor L hk Q.val.2 := by
    simp [protectedMinor,fun i => (hl i).2]
  exact ⟨h₁ ▸ h.1,h₂ ▸ h.2⟩

private theorem fiber_ratio_eq {A : Type} [Fintype A] (S : Finset A) (p : A → Prop) :
    ((S.filter p).card : ℝ)/S.card = (Nat.card {x : ↥S // p x.val} : ℝ)/Nat.card ↥S := by
  have he : ↥(S.filter p) ≃ {x : ↥S // p x.val} :=
    ⟨fun x => ⟨⟨x.val,(Finset.mem_filter.mp x.property).1⟩,(Finset.mem_filter.mp x.property).2⟩,
      fun x => ⟨x.val.val,Finset.mem_filter.mpr ⟨x.val.property,x.property⟩⟩,
      fun _ => Subtype.ext rfl,fun _ => Subtype.ext (Subtype.ext rfl)⟩
  rw [← Nat.card_congr he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,
    Fintype.card_coe]

/-- The exact local miss inequality on a reachable prefix, restricted
to any subset of the actual remaining unprotected labels. -/
theorem reachable_ordinary_ceiling (L : ReserveLayout n k) (hk : k ≤ n)
    {s r : ℕ} (h : ActualHistory L.ordinary L.spare (GoodProtected (K := K) L hk) (s+1) r)
    (S : Finset (Fin n))
    (hS : S ⊆ remainingLabels L.ordinary h.chosen ∪ remainingLabels L.spare h.chosen) :
    let F := executionFiber (lastRowSet hk) h.chosen.length h.sample
    ((F.filter (fun P => ∀ j ∈ S, matrixEligible P h.chosen j = false)).card : ℝ) /
      F.card ≤ missCeiling (Fintype.card K) (n-h.chosen.length-k) S.card := by
  let c := h.chosen
  let P := h.sample
  have ht := h.prefix.within_middle L
  have hsum := h.prefix.remaining_sum L.disjoint
  have hrLen : c.length < n-k := by
    have hcard : ((L.ordinary ∪ L.spare).card + k) ≤ n := by
      have hd : Disjoint (L.ordinary ∪ L.spare) ((Finset.univ : Finset (Fin k)).map L.protected) := by
        apply Finset.disjoint_left.mpr
        rintro i hi hj
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
        exact L.excludesProtected _ hi ⟨j,rfl⟩
      have h := Finset.card_le_univ ((L.ordinary ∪ L.spare) ∪ Finset.univ.map L.protected)
      rwa [Finset.card_union_of_disjoint hd, Finset.card_map,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin] at h
    rw [Finset.card_union_of_disjoint L.disjoint] at hcard
    rw [h.ordinaryCount,h.spareCount] at hsum
    omega
  let M := Fin (n-c.length-k)
  let i : M := ⟨0,by omega⟩
  let rows := revBottomIndex ht
  let cols := actualColumnPartition L h.prefix
  have hRows j := revBottomIndex_top ht j
  have hCols j := actualColumnPartition_top L h.prefix j
  have hi := revBottomIndex_next ht i.isLt
  have htop := h.prefix.leading_invertible (by omega)
  let A₁ := LinearEquiv.ofBijective (selectedRowMap P.val.1 c (by omega)) htop.1
  let A₂ := LinearEquiv.ofBijective (selectedRowMap P.val.2 c (by omega)) htop.2
  let B₁ := LinearEquiv.ofBijective (protectedMinor L hk P.val.1) h.permitted.1
  let B₂ := LinearEquiv.ofBijective (protectedMinor L hk P.val.2) h.permitted.2
  have hA₁ (u : Rows (Fin c.length) K) :
      ((exposeMatrix rows cols P).left (u,0,0)).1 = A₁ u :=
    (exposed_selected_maps P c _ rows cols hRows hCols u).1
  have hA₂ (u : Rows (Fin c.length) K) :
      ((exposeMatrix rows cols P).right (u,0,0)).1 = A₂ u :=
    (exposed_selected_maps P c _ rows cols hRows hCols u).2
  have hB₁ (u : Rows (Fin k) K) :
      ((exposeMatrix rows cols P).left (0,0,u)).2.2 = B₁ u := by
    have he := congrArg (splitRows cols) (expose_left_bottom_eval rows cols P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    funext j
    have h' := congrFun (congrArg (fun x : ExposureRows (Fin c.length) M (Fin k) K => x.2.2) he) j
    simpa [B₁,protectedMinor,synthRows_apply,splitRows,cols,rows,revBottomIndex_last,
      actualColumnPartition_protected,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h'
  have hB₂ (u : Rows (Fin k) K) :
      ((exposeMatrix rows cols P).right (0,0,u)).2.2 = B₂ u := by
    have he := congrArg (splitRows cols) (expose_right_bottom_eval rows cols P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    funext j
    have h' := congrFun (congrArg (fun x : ExposureRows (Fin c.length) M (Fin k) K => x.2.2) he) j
    simpa [B₂,protectedMinor,synthRows_apply,splitRows,cols,rows,revBottomIndex_last,
      actualColumnPartition_protected,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h'
  let e : M ↪ Fin n := ⟨fun j => cols (.inr (.inl j)),
    fun _ _ he => Sum.inl.inj (Sum.inr.inj (cols.injective he))⟩
  let S' := (Finset.univ : Finset M).filter fun j => e j ∈ S
  have himage : S'.map e = S := by
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp ha).2
    · intro hj
      have he := hS hj
      rw [← actualColumnPartition_free L h.prefix] at he
      obtain ⟨a,rfl⟩ := he
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  have hcard : S'.card = S.card := by rw [← himage,Finset.card_map]
  letI : Nonempty M := ⟨i⟩
  have hmiss := concrete_history_turn_ceiling P c (by omega) rows cols hRows hCols i hi
    A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ S'
  let F := executionFiber (lastRowSet hk) c.length P
  have hFiber (Q : Sample n K) :
      Q ∈ F ↔ SameHistory (exposeMatrix rows cols P) (exposeMatrix rows cols Q) := by
    simp only [F,executionFiber,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (actual_history_fiber L h.prefix).symm
  have hset (Q : Sample n K) :
      (∀ j ∈ S, matrixEligible Q c j = false) ↔
      (∀ j ∈ S', matrixEligible Q c (e j) = false) := by
    constructor
    · exact fun hp j hj => hp _ ((Finset.mem_filter.mp hj).2)
    · intro hp j hj
      rw [← himage] at hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      exact hp a ha
  let Ef : ↥F ≃ {Q : Sample n K // SameHistory (exposeMatrix rows cols P) (exposeMatrix rows cols Q)} :=
    ⟨fun Q => ⟨Q.val,(hFiber Q.val).mp Q.property⟩,
      fun Q => ⟨Q.val,(hFiber Q.val).mpr Q.property⟩,fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  have hn : Nat.card {Q : ↥F // ∀ j ∈ S, matrixEligible Q.val c j = false} =
      Nat.card {Q : {Q : Sample n K // SameHistory (exposeMatrix rows cols P) (exposeMatrix rows cols Q)} //
        ∀ j ∈ S', matrixEligible Q.val.val c (e j) = false} := by
    exact Nat.card_congr
      ⟨fun Q => ⟨Ef Q.val,(hset _).mp Q.property⟩,
        fun Q => ⟨Ef.symm Q.val,(hset _).mpr Q.property⟩,
        fun Q => Subtype.ext (Ef.symm_apply_apply Q.val),fun Q => Subtype.ext (Ef.apply_symm_apply Q.val)⟩
  rw [fiber_ratio_eq F,hn,Nat.card_congr Ef,← hcard]
  simpa only [M,Fintype.card_fin] using hmiss

theorem reachable_ordinary_miss (L : ReserveLayout n k) (hk : k ≤ n)
    {s r : ℕ} (h : ActualHistory L.ordinary L.spare (GoodProtected (K := K) L hk) (s+1) r)
    (S : Finset (Fin n))
    (hS : S ⊆ remainingLabels L.ordinary h.chosen ∪ remainingLabels L.spare h.chosen) :
    let F := executionFiber (lastRowSet hk) h.chosen.length h.sample
    ((F.filter (fun P => ∀ j ∈ S, matrixEligible P h.chosen j = false)).card : ℝ) /
      F.card ≤ rho (Fintype.card K)^S.card := by
  exact (reachable_ordinary_ceiling L hk h S hS).trans
    (missCeiling_le_power _ _ _)

/-- The ordinary phase of the actual matrix algorithm, conditional
on a fixed set of good bottom observations. -/
theorem ordinary_phase_conditional_bound (L : ReserveLayout n k) (hk : k ≤ n)
    (P : Sample n K) (hP : GoodProtected L hk P)
    (hq : 2 ≤ Fintype.card K) :
    let F := executionFiber (lastRowSet hk) 0 P
    ((F ∩ executionFails (K := K) L.ordinary L.spare).card : ℝ)/F.card ≤
      1000*(L.spare.card+1)*(rho (Fintype.card K))^(L.spare.card+1) := by
  let ρ := rho (Fintype.card K)
  have hm (s r : ℕ) (h : ActualHistory L.ordinary L.spare (GoodProtected (K := K) L hk) (s+1) r) :
      let F := executionFiber (lastRowSet hk) h.chosen.length h.sample
      let elig (Q : Sample n K) := matrixEligible Q h.chosen
      (((F.filter (fun Q => ∀ j ∈ remainingLabels L.ordinary h.chosen, elig Q j = false)).card : ℝ) /
        F.card ≤ ρ^(s+1)) ∧
      (((F.filter (fun Q => ∀ j ∈ remainingLabels L.ordinary h.chosen ∪ remainingLabels L.spare h.chosen,
        elig Q j = false)).card : ℝ) / F.card ≤ ρ^((s+1)+r))) := by
    dsimp only
    have h₁ := reachable_ordinary_miss L hk h (remainingLabels L.ordinary h.chosen)
      Finset.subset_union_left
    have h₂ := reachable_ordinary_miss L hk h
      (remainingLabels L.ordinary h.chosen ∪ remainingLabels L.spare h.chosen) Finset.Subset.rfl
    have hd : Disjoint (remainingLabels L.ordinary h.chosen) (remainingLabels L.spare h.chosen) :=
      L.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
    exact ⟨by simpa only [ρ,h.ordinaryCount] using h₁,
      by simpa only [ρ,Finset.card_union_of_disjoint hd,h.ordinaryCount,h.spareCount] using h₂⟩
  let T := concreteCountedExecution L.ordinary L.spare (lastRowSet hk) L.disjoint
    (goodProtected_stable L hk) ρ hm
  let h₀ : ActualHistory L.ordinary L.spare (GoodProtected (K := K) L hk) L.ordinary.card L.spare.card :=
    ⟨P,hP,[],ActualPrefix.start,by simp [remainingLabels],by simp [remainingLabels]⟩
  have hq' : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
  have hρ := rho_range hq'
  exact T.bound hρ.1 hρ.2 L.ordinary.card L.spare.card h₀

end
end BasisExchange.RB
