import PmrLogGap.PartitionStop

open scoped BigOperators

namespace PmrLogGap.SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

def partOf {k : ℕ} (color : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun x => color x = i)

def cutColor {k : ℕ} (color : V → Fin k) (U : Finset V) (x : V) : Fin (k+1) :=
  if x ∈ U then Fin.last k else (color x).castSucc

private theorem cutColor_fibers {k : ℕ} (color : V → Fin k) (U : Finset V)
    (i : Fin k) :
    partOf (cutColor color U) (Fin.last k) = U ∧
    partOf (cutColor color U) i.castSucc = partOf color i \ U := by
  constructor
  · ext x
    by_cases hx : x ∈ U
    · simp [partOf,cutColor,hx]
    · simp [partOf,cutColor,hx,Fin.castSucc_ne_last]
  · ext x
    by_cases hx : x ∈ U
    · simp [partOf,cutColor,hx,Ne.symm (Fin.castSucc_ne_last i)]
    · simp [partOf,cutColor,hx]

private theorem cutColor_equal {k : ℕ} (color : V → Fin k) (U : Finset V) (i : Fin k)
    (hU : U ⊆ partOf color i) (x y : V) :
    cutColor color U x = cutColor color U y ↔ (color x,x ∈ U) = (color y,y ∈ U) := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · have h₁ := (Finset.mem_filter.mp (hU hx)).2
    have h₂ := (Finset.mem_filter.mp (hU hy)).2
    simp [cutColor,hx,hy,h₁,h₂]
  · simp [cutColor,hx,hy,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last (color y))]
  · simp [cutColor,hx,hy,Fin.castSucc_ne_last]
  · simp [cutColor,hx,hy]

private theorem all_parts_card {k : ℕ} (color : V → Fin k) (d : ℕ)
    (hparts : ∀ i, d ≤ (partOf color i).card) : k*d ≤ Fintype.card V := by
  classical
  have hs (x : V) : (∑ i : Fin k, if x ∈ partOf color i then 1 else 0) = 1 := by
    simp [partOf]
  have hsum : (∑ i : Fin k, (partOf color i).card) = Fintype.card V := by
    calc
      _ = ∑ i : Fin k, ∑ x : V, if x ∈ partOf color i then 1 else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_filter]
        simp
      _ = _ := by rw [Finset.sum_comm]; simp [hs]
  rw [← hsum]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hparts i)
  simpa using hh

private theorem exists_split_color {k : ℕ} (arc : V → V → Prop) (color : V → Fin k)
    (d q c : ℕ) (hparts : ∀ i, d ≤ (partOf color i).card)
    (hMatch : ∀ σ : V ≃ V, (∀ x, arc x (σ x)) → (crossing color σ).card ≤ q)
    (i : Fin k) (Z U : Finset V)
    (hZ : Z.card ≤ q+c) (hU : U ⊆ partOf color i)
    (hSmall : d ≤ U.card) (hRoom : U.card+d ≤ (partOf color i).card)
    (hexit : ∀ x ∈ U, ∀ y ∈ partOf color i \ U, arc x y → y ∈ Z) :
    (∀ i, d ≤ (partOf (cutColor color U) i).card) ∧
    (∀ σ : V ≃ V, (∀ x, arc x (σ x)) → (crossing (cutColor color U) σ).card ≤ 5*q+2*c) := by
  classical
  constructor
  · intro j
    by_cases h : j = Fin.last k
    · rw [h,(cutColor_fibers color U i).1]
      exact hSmall
    · have hj : j.val < k := by
        have hn : j.val ≠ k := fun he => h (Fin.ext he)
        have := j.isLt
        omega
      let j' : Fin k := ⟨j.val,hj⟩
      have he : j'.castSucc = j := Fin.ext rfl
      rw [← he,(cutColor_fibers color U j').2]
      by_cases hji : j' = i
      · subst j'
        have hc := Finset.card_sdiff_add_card_eq_card hU
        omega
      · have hd : Disjoint (partOf color j') U := Finset.disjoint_left.mpr (fun x h₁ h₂ =>
          hji (((Finset.mem_filter.mp h₁).2).symm.trans ((Finset.mem_filter.mp (hU h₂)).2)))
        rw [Finset.sdiff_eq_left.mpr hd]
        exact hparts j'
  · intro σ hσ
    have hSame : crossing (cutColor color U) σ = crossing (fun x => (color x,x ∈ U)) σ := by
      ext x
      simp [crossing,cutColor_equal color U i hU]
    rw [hSame]
    refine split_crossing color σ i U Z q c
      (fun x hx => (Finset.mem_filter.mp (hU hx)).2) (hMatch σ hσ) hZ ?_
    exact fun x hx hnx hy => hexit x hx (σ x)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,hnx⟩) (hσ x)

/-- Recursive splitting produces a bounded partition that certifies
the residual cap for every feasible set of crossing endpoints.
The number of parts and the total crossing budget have explicit bounds. -/
theorem sparse_partition (arc : V → V → Prop) (ref : ∀ x, arc x x)
    (p h : ℕ) (hp : Fintype.card V ≤ p) (hh : 5 ≤ h)
    (hbig : (h+1)/6 ≤ Fintype.card V) :
    let d := (h+1)/6
    let c := (p+d-1)/d
    ∃ (k : ℕ) (color : V → Fin k),
      0 < k ∧ k*d ≤ Fintype.card V ∧
      (∀ σ : V ≃ V, (∀ x, arc x (σ x)) → (crossing color σ).card ≤ crossingBound c (k-1)) ∧
      ∀ i : Fin k, ∀ L R : Finset V, L ⊆ partOf color i → R ⊆ partOf color i →
        ((partOf color i) \ R).card ≤ crossingBound c (k-1) →
        RelativeRoute.globalCap (fun (x : L) (y : R) => arc x.val y.val) ≤ h := by
  classical
  let d := (h+1)/6
  let c := (p+d-1)/d
  have hd : 0 < d := by dsimp [d]; omega
  let good {k : ℕ} (color : V → Fin k) :=
    ∀ σ : V ≃ V, (∀ x, arc x (σ x)) → (crossing color σ).card ≤ crossingBound c (k-1)
  let stopped {k : ℕ} (color : V → Fin k) (i : Fin k) :=
    ¬ ∃ Z U : Finset V, Z ⊆ partOf color i ∧ Z.card ≤ crossingBound c (k-1)+c ∧
      U ⊆ (partOf color i) \ Z ∧ d ≤ U.card ∧ U.card+d ≤ (partOf color i).card ∧
      ∀ x ∈ U, ∀ y ∈ (partOf color i) \ U, arc x y → y ∈ Z
  have hFind (k : ℕ) (color : V → Fin k) (hk : 0 < k)
      (hs : ∀ i, d ≤ (partOf color i).card) (hg : good color) :
      ∃ (l : ℕ) (color' : V → Fin l), 0 < l ∧ l*d ≤ Fintype.card V ∧ good color' ∧
        ∀ i, stopped color' i := by
    induction hn : Fintype.card V-k using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases H : ∀ i, stopped color i
      · exact ⟨k,color,hk,all_parts_card color d hs,hg,H⟩
      · push_neg at H
        obtain ⟨i,Z,U,_,hZ,hU,hSmall,hRoom,hExit⟩ := H
        obtain ⟨hP,hB⟩ := exists_split_color arc color d (crossingBound c (k-1)) c hs hg
          i Z U hZ (hU.trans Finset.sdiff_subset) hSmall hRoom hExit
        have hg' : good (cutColor color U) := by
          intro σ hσ
          have he : k+1-1 = (k-1)+1 := by omega
          simpa [he,crossingBound] using hB σ hσ
        have hc : k+1 ≤ Fintype.card V := by
          have hh := all_parts_card (cutColor color U) d hP
          exact (Nat.le_mul_of_pos_right _ hd).trans hh
        have hlt : Fintype.card V-(k+1) < n := by omega
        exact ih _ hlt (k+1) (cutColor color U) (by omega) hP hg' rfl
  let color₀ (_ : V) : Fin 1 := 0
  have h₀ (i : Fin 1) : d ≤ (partOf color₀ i).card := by
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [partOf,color₀,hi] using hbig
  have hg₀ : good color₀ := by intro σ _; simp [crossing,color₀,crossingBound]
  obtain ⟨k,color,hk,hcard,hBound,hStop⟩ := hFind 1 color₀ (by decide) h₀ hg₀
  refine ⟨k,color,hk,hcard,hBound,?_⟩
  intro i L R hL hR hDel
  exact stopped_part_cap arc ref (partOf color i) L R hL hR p (crossingBound c (k-1)) h
    ((Finset.card_le_card hL).trans ((Finset.card_le_univ _).trans hp)) hh hDel (hStop i)

end PmrLogGap.SparsePartition
