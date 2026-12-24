import Mathlib
import P2_GroupLabelProximity.Proofs.Proximity

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E] {M : Matroid E} {A B : Finset E}

/-- The exchange graph tests the resulting basis on the B side. -/
noncomputable def neighbors (M : Matroid E) (A B : Finset E) (b : E) : Finset E := by
  classical
  exact A.filter fun a => M.IsBase (insert a ((B : Set E) \ {b}))

theorem mem_neighbors {a b : E} :
    a ∈ neighbors M A B b ↔ a ∈ A ∧ M.IsBase (insert a ((B : Set E) \ {b})) := by
  classical
  simp [neighbors]

/-- Extend a subset of one basis by using only elements of the other
basis. At each step exchange away an element outside the desired union. -/
theorem extend_from_basis {S T : Finset E}
    (hT : M.IsBase (T : Set E)) (hB : M.IsBase (B : Set E)) (hS : S ⊆ T) :
    ∃ D : Finset E, M.IsBase (D : Set E) ∧ S ⊆ D ∧ D ⊆ S ∪ B := by
  classical
  suffices extend : ∀ l : ℕ, ∀ T : Finset E, (T \ (S ∪ B)).card ≤ l →
      M.IsBase (T : Set E) → S ⊆ T →
      ∃ D : Finset E, M.IsBase (D : Set E) ∧ S ⊆ D ∧ D ⊆ S ∪ B by
    exact extend _ T le_rfl hT hS
  intro l
  induction l with
  | zero =>
    intro T hbad hT hS
    refine ⟨T, hT, hS, ?_⟩
    have empty : T \ (S ∪ B) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hbad)
    intro x hx
    by_contra h
    simpa [empty] using (mem_sdiff.mpr ⟨hx, h⟩ : x ∈ T \ (S ∪ B))
  | succ l ih =>
    intro T hbad hT hS
    by_cases sub : T ⊆ S ∪ B
    · exact ⟨T, hT, hS, sub⟩
    have ex : ∃ x ∈ T, x ∉ S ∪ B := by
      by_contra h
      exact sub (fun x hx => by
        by_contra hnot
        exact h ⟨x, hx, hnot⟩)
    obtain ⟨x, hxT, hx⟩ := ex
    have hxS : x ∉ S := fun h => hx (mem_union.mpr (Or.inl h))
    have hxB : x ∉ B := fun h => hx (mem_union.mpr (Or.inr h))
    obtain ⟨y, hy, hE⟩ := hT.exchange hB (e := x) ⟨hxT, hxB⟩
    let D := insert y (T.erase x)
    have hD : M.IsBase (D : Set E) := by simpa [D, coe_erase] using hE
    have hSD : S ⊆ D := by
      intro z hz
      have ne : z ≠ x := fun e => hxS (by simpa only [e] using hz)
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨ne, hS hz⟩))
    have eq : D \ (S ∪ B) = (T \ (S ∪ B)).erase x := by
      ext z
      have hyUnion : y ∈ S ∪ B := mem_union.mpr (Or.inr hy.1)
      by_cases e : z = y
      · subst z
        simp [hyUnion]
      · simp only [D, mem_sdiff, mem_erase, mem_insert, e, false_or]
        tauto
    apply ih D _ hD hSD
    rw [eq]
    have strict := card_erase_lt_of_mem (mem_sdiff.mpr ⟨hxT, hx⟩)
    omega

theorem bases_card_eq {T D : Finset E}
    (hT : M.IsBase (T : Set E)) (hD : M.IsBase (D : Set E)) : T.card = D.card := by
  have eq : (T : Set E).ncard = (D : Set E).ncard := by
    first
    | exact hT.ncard_eq hD
    | exact hT.ncard_eq_ncard hD
    | simpa using congrArg ENat.toNat (hT.encard_eq hD)
    | simpa using congrArg ENat.toNat (hT.encard_eq_encard hD)
    | exact?
  simpa using eq

/-- The neighborhood inequality `eq:neighbors`. Extend the independent
set of nonneighbors using B. If too many nonneighbors exist, the resulting
basis omits some member of U. Exchanging that member out of B produces
a neighbor among the nonneighbors, a contradiction. -/
theorem neighbor_bound {U : Finset E} (hA : M.IsBase (A : Set E))
    (hB : M.IsBase (B : Set E)) (disj : Disjoint A B) (hU : U ⊆ B) :
    U.card ≤ (U.biUnion (neighbors M A B)).card := by
  classical
  let V := U.biUnion (neighbors M A B)
  let S := A \ V
  have vSub : V ⊆ A := by
    intro a ha
    obtain ⟨b, _, hab⟩ := mem_biUnion.mp ha
    exact (mem_neighbors.mp hab).1
  obtain ⟨D, hD, hSD, hDS⟩ := extend_from_basis hA hB
    (show S ⊆ A from sdiff_subset)
  have size := bases_card_eq hD hA
  have sSize : S.card = A.card - V.card := Finset.card_sdiff vSub
  have vSize := card_le_card vSub
  change U.card ≤ V.card
  apply Classical.byContradiction
  intro smaller
  have few : V.card < U.card := lt_of_not_ge smaller
  have missed : ∃ b ∈ U, b ∉ D := by
    apply Classical.byContradiction
    intro nobody
    have all : U ⊆ D := fun b hb => Classical.byContradiction (fun absent => nobody ⟨b, hb, absent⟩)
    have unionSub : U ∪ S ⊆ D := union_subset all hSD
    have unionDisj : Disjoint U S := disjoint_left.mpr fun x hx hs =>
      disjoint_left.mp disj (mem_sdiff.mp hs).1 (hU hx)
    have bound := card_le_card unionSub
    rw [card_union_of_disjoint unionDisj] at bound
    omega
  obtain ⟨b, hb, missed⟩ := missed
  obtain ⟨a, ha, exchanged⟩ := hB.exchange hD (e := b) ⟨hU hb, missed⟩
  have haS : a ∈ S := (mem_union.mp (hDS ha.1)).resolve_right ha.2
  exact (mem_sdiff.mp haS).2 (mem_biUnion.mpr
    ⟨b, hb, mem_neighbors.mpr ⟨(mem_sdiff.mp haS).1, exchanged⟩⟩)

/-- The triangular condition in Lemma 3.1 suffices for every subexchange.
The second exchange in the proof tests whether a proposed replacement
could lie in the closure of the original basis with one element deleted. -/
theorem triangular_exchange (hB : M.IsBase (B : Set E)) {m : ℕ}
    (a b : ℕ → E)
    (ends : ∀ i < m, a i ∈ A \ B ∧ b i ∈ B)
    (injB : ∀ i < m, ∀ j < m, b i = b j → i = j)
    (edge : ∀ i < m, M.IsBase (insert (a i) ((B : Set E) \ {b i})))
    (tri : ∀ i j, i < j → j < m →
      ¬ M.IsBase (insert (a j) ((B : Set E) \ {b i})))
    (J : Finset ℕ) (bounded : ∀ j ∈ J, j < m) :
    M.IsBase (↑((B \ J.image b) ∪ J.image a) : Set E) := by
  classical
  revert bounded
  refine Finset.strongInductionOn J ?_
  intro J ih bounded
  by_cases nonempty : J.Nonempty
  · let i := J.min' nonempty
    have hi : i ∈ J := J.min'_mem nonempty
    let K := J.erase i
    have hK : K ⊂ J := erase_ssubset hi
    have hKm : ∀ j ∈ K, j < m := fun j hj => bounded j (mem_erase.mp hj).2
    have him := bounded i hi
    have hb := (ends i him).2
    have hai := (mem_sdiff.mp (ends i him).1).2
    have noEdge : ∀ j ∈ K, ¬ M.IsBase (insert (a j) ((B : Set E) \ {b i})) := by
      intro j hj
      have hji := mem_erase.mp hj
      have hij : i < j := lt_of_le_of_ne (J.min'_le j hji.2) (Ne.symm hji.1)
      exact tri i j hij (hKm j hj)
    let T : Finset E := (B \ K.image b) ∪ K.image a
    have hT : M.IsBase (T : Set E) := ih K hK hKm
    have hbK : b i ∉ K.image b := by
      intro hm
      obtain ⟨j, hj, eq⟩ := mem_image.mp hm
      exact (mem_erase.mp hj).1 (injB j (hKm j hj) i him eq)
    have haK : a i ∉ T := by
      intro hm
      rcases mem_union.mp hm with hm | hm
      · exact hai (mem_sdiff.mp hm).1
      · obtain ⟨j, hj, eq⟩ := mem_image.mp hm
        apply noEdge j hj
        rw [eq]
        exact edge i him
    have hbT : b i ∈ T := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hb, hbK⟩))
    have hbi : b i ∉ insert (a i) ((B : Set E) \ {b i}) := by
      have ne : b i ≠ a i := fun e => hai (e ▸ hb)
      simp [ne]
    obtain ⟨x, hx, hD⟩ := hT.exchange (edge i him) (e := b i) ⟨hbT, hbi⟩
    have xeq : x = a i := by
      by_contra xne
      have hxB : x ∈ B := ((Set.mem_insert_iff.mp hx.1).resolve_left xne).1
      let D := insert x ((T : Set E) \ {b i})
      have hbD : b i ∉ D := by
        have ne : b i ≠ x := fun e => hx.2 (e ▸ hbT)
        simp [D, ne]
      obtain ⟨y, hy, hyBase⟩ := hB.exchange hD (e := b i) ⟨hb, hbD⟩
      have hyT : y ∈ T := ((Set.mem_insert_iff.mp hy.1).resolve_left
        (fun e => hy.2 (e ▸ hxB))).1
      have hyA := (mem_union.mp hyT).resolve_left
        (fun h => hy.2 (mem_sdiff.mp h).1)
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hyA
      exact noEdge j hj hyBase
    subst x
    have hJ : insert i K = J := insert_erase hi
    rw [← hJ, image_insert, image_insert]
    convert hD using 1
    ext z
    have noB : b i ∉ K.image a := by
      intro hz
      obtain ⟨j, hj, he⟩ := mem_image.mp hz
      exact (mem_sdiff.mp (ends j (hKm j hj)).1).2 (he.symm ▸ hb)
    by_cases hz : z = b i
    · subst z
      have ne : b i ≠ a i := fun e => hai (e ▸ hb)
      simp [T, ne, noB]
      exact fun j hj he => noB (mem_image.mpr ⟨j, hj, he⟩)
    · simp only [coe_union, coe_sdiff, coe_insert, Set.mem_union, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe, hz, false_or, not_false_eq_true,
        and_true, T, mem_union, mem_sdiff]
      tauto
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    simpa using hB

/-- Greedy construction of the triangular exchange pattern. The union of the
low neighborhoods must cover at least as many elements as the low side. -/
theorem choose_triangular {U : Finset E} {m : ℕ}
    (hU : U ⊆ B) (hd : Disjoint A B) (hn : 0 < A.card)
    (cover : U.card ≤ (U.biUnion (neighbors M A B)).card)
    (many : A.card ≤ 2 * U.card)
    (low : ∀ b ∈ U, (2 * m) * (neighbors M A B b).card ≤ A.card)
    (k : ℕ) (hk : k ≤ m) :
    ∃ a b : ℕ → E,
      (∀ j < k, a j ∈ A \ B ∧ b j ∈ U) ∧
      (∀ j < k, a j ∈ neighbors M A B (b j)) ∧
      (∀ i j, i < j → j < k → a j ∉ neighbors M A B (b i)) := by
  classical
  obtain ⟨e, _⟩ := card_pos.mp hn
  induction k with
  | zero =>
    exact ⟨fun _ => e, fun _ => e, by simp, by simp, by omega⟩
  | succ k ih =>
    obtain ⟨a, b, ends, edge, tri⟩ := ih (by omega)
    let old := (range k).biUnion fun i => neighbors M A B (b i)
    have hcard : old.card ≤ ∑ i ∈ range k, (neighbors M A B (b i)).card :=
      by first | exact card_biUnion_le | exact card_biUnion_le _ _
    have hscaled : (2 * m) * old.card ≤ k * A.card := by
      calc
        _ ≤ (2 * m) * ∑ i ∈ range k, (neighbors M A B (b i)).card :=
          Nat.mul_le_mul_left _ hcard
        _ = ∑ i ∈ range k, (2 * m) * (neighbors M A B (b i)).card := by
          rw [mul_sum]
        _ ≤ ∑ _i ∈ range k, A.card :=
          sum_le_sum fun i hi => low (b i) (ends i (mem_range.mp hi)).2
        _ = _ := by simp [Nat.mul_comm]
    have hlt : old.card < U.card := by
      by_contra! h
      have hmk : k < m := by omega
      have h1 := Nat.mul_le_mul_left (2 * m) h
      have h2 : m * A.card ≤ (2 * m) * U.card := by
        calc
          _ ≤ m * (2 * U.card) := Nat.mul_le_mul_left m many
          _ = _ := by ac_rfl
      have h3 := Nat.mul_lt_mul_of_pos_right hmk hn
      exact (not_lt_of_ge (h2.trans (h1.trans hscaled))) h3
    obtain ⟨z, hz, hzold⟩ := Finset.exists_mem_not_mem_of_card_lt_card (hlt.trans_le cover)
    obtain ⟨w, hw, hzw⟩ := mem_biUnion.mp hz
    refine ⟨fun j => if j = k then z else a j, fun j => if j = k then w else b j, ?_, ?_, ?_⟩
    · intro j hj
      by_cases eq : j = k
      · subst j
        have hzA := (mem_neighbors.mp hzw).1
        simp [mem_sdiff, hzA, disjoint_left.mp hd hzA, hw]
      · simpa [eq] using ends j (by omega)
    · intro j hj
      by_cases eq : j = k
      · simpa [eq] using hzw
      · simpa [eq] using edge j (by omega)
    · intro i j hij hj
      have hi : i ≠ k := by omega
      by_cases eq : j = k
      · simp only [eq, if_pos rfl, if_neg hi]
        intro h
        exact hzold (mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), h⟩)
      · simpa [eq, hi] using tri i j hij (by omega)

/-- Sparse-case block construction from the neighborhood inequality for the
set of low vertices. -/
theorem sparse_of_neighbor_bound {U : Finset E} {m : ℕ}
    (hB : M.IsBase (B : Set E)) (hU : U ⊆ B) (hd : Disjoint A B)
    (hn : 0 < A.card)
    (cover : U.card ≤ (U.biUnion (neighbors M A B)).card)
    (many : A.card ≤ 2 * U.card)
    (low : ∀ b ∈ U, (2 * m) * (neighbors M A B b).card ≤ A.card) :
    Block M A B m := by
  obtain ⟨a, b, ends, edge, tri⟩ :=
    choose_triangular hU hd hn cover many low m le_rfl
  have ha : ∀ j < m, ∀ k < m, a j = a k → j = k := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with lt | rfl | lt
    · exact (tri j k lt hk (eq ▸ edge j hj)).elim
    · exact rfl
    · exact (tri k j lt hj (eq.symm ▸ edge k hk)).elim
  have hb : ∀ j < m, ∀ k < m, b j = b k → j = k := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with lt | rfl | lt
    · exact (tri j k lt hk (eq.symm ▸ edge k hk)).elim
    · exact rfl
    · exact (tri k j lt hj (eq ▸ edge j hj)).elim
  refine ⟨a, b, ?_, ha, hb, ?_⟩
  · intro j hj
    have h := hU (ends j hj).2
    exact ⟨(ends j hj).1, mem_sdiff.mpr ⟨h, disjoint_left.mp hd.symm h⟩⟩
  · intro u v _ hv
    apply triangular_exchange hB a b (m := m)
    · exact fun i hi => ⟨(ends i hi).1, hU (ends i hi).2⟩
    · exact hb
    · exact fun i hi => (mem_neighbors.mp (edge i hi)).2
    · exact fun i j hij hj he => tri i j hij hj
        (mem_neighbors.mpr ⟨(mem_sdiff.mp (ends j hj).1).1, he⟩)
    · exact fun j hj => ((mem_Ico.mp hj).2).trans_le hv

/-- The sparse case of §4 constructs the exchange block and then invokes
the interval argument to improve the feasible basis. -/
theorem sparse_improve {ι : Type} {G : ι → Type} [∀ i, AddCommGroup (G i)]
    {s : Finset ι} {ψ : E → (i : ι) → G i} {f : (i : ι) → G i}
    {U : Finset E} (hA : M.IsBase (A : Set E)) (hB : Feasible M s ψ f B)
    (disj : Disjoint A B) (hn : 0 < A.card) (hU : U ⊆ B)
    (many : A.card ≤ 2 * U.card)
    (low : ∀ b ∈ U, (2 * 2 ^ s.card) * (neighbors M A B b).card ≤ A.card) :
    ∃ T : Finset E, Feasible M s ψ f T ∧ (T \ A).card < (B \ A).card :=
  improve hB (sparse_of_neighbor_bound hB.1 hU disj hn
    (neighbor_bound hA hB.1 disj hU) many low)

end BasisExchange.P2
