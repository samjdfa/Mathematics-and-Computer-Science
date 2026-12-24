import P2_GroupLabelProximity.Proofs.DenseCount
import P2_GroupLabelProximity.Proofs.Exchange

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]
variable {M : Matroid E} {s : Finset ι} {ψ : E → (i : ι) → G i}
variable {f : (i : ι) → G i} {A B X Y : Finset E}

structure ValidExchange (M : Matroid E) (A B X Y : Finset E) : Prop where
  outgoing : X ⊆ B
  incoming : Y ⊆ A
  base : M.IsBase (↑((B \ X) ∪ Y) : Set E)

theorem ValidExchange.card_eq (h : ValidExchange M A B X Y)
    (hB : M.IsBase (B : Set E)) (dis : Disjoint A B) :
    X.card = Y.card := by
  have d : Disjoint (B \ X) Y := dis.symm.mono sdiff_subset h.incoming
  have rank := bases_card_eq h.base hB
  rw [card_union_of_disjoint d, card_sdiff_of_subset h.outgoing] at rank
  have bound := card_le_card h.outgoing
  omega

theorem exchange_on {Y : Finset E} (pair : UniquePair M s ψ f A B) (hY : Y ⊆ A) :
    ∃ X, ValidExchange M A B X Y := by
  obtain ⟨C, hC, _, hc⟩ :=
    complementary_extension pair.first_base pair.feasible.1 pair.disjoint hY
  have eq : B \ (B \ C) = C := by
    ext e
    have h := fun hc : e ∈ C => hC hc
    simp only [mem_sdiff]
    tauto
  exact ⟨B \ C, sdiff_subset, hY, by
    simpa only [eq, union_comm] using hc⟩

theorem subset_with_member {a : E} {r : ℕ} (ha : a ∈ A)
    (rpos : 0 < r) (rle : r ≤ A.card) :
    ∃ Y ⊆ A, Y.card = r ∧ a ∈ Y := by
  have h : r - 1 ≤ (A.erase a).card := by
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨U, hU, size⟩ : ∃ U ⊆ A.erase a, U.card = r - 1 := by
    first | exact exists_subset_card_eq h | exact?
  have ne : a ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
  refine ⟨insert a U, ?_, ?_, mem_insert_self _ _⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · exact (mem_erase.mp (hU hx)).2
  · rw [card_insert_of_notMem ne, size]
    omega

theorem ValidExchange.vary_outgoing {a b : E}
    (h : ValidExchange M A B X Y) (dis : Disjoint A B) (ha : a ∈ Y)
    (hb : b ∈ B) (edge : a ∈ neighbors M A B b) :
    ∃ x ∈ X, b ∉ X.erase x ∧ ValidExchange M A B (insert b (X.erase x)) Y := by
  by_cases hx : b ∈ X
  · exact ⟨b, hx, notMem_erase _ _, by simpa [insert_erase hx] using h⟩
  have no : Disjoint (B : Set E) (Y : Set E) :=
    Set.disjoint_left.mpr fun _ hb hy => Finset.disjoint_left.mp dis.symm hb (h.incoming hy)
  have current : M.IsBase (((B : Set E) \ X) ∪ Y) := by simpa using h.base
  obtain ⟨x, hx', bs⟩ := vary_out (fun _ hz => h.outgoing hz) no hb ha current
    (mem_neighbors.mp edge).2
  refine ⟨x, hx', fun h => hx (mem_erase.mp h).2, ?_⟩
  exact ⟨fun e he => (mem_insert.mp he).elim (fun eq => by simpa only [eq] using hb)
    (fun hz => h.outgoing (mem_erase.mp hz).2), h.incoming, by simpa [coe_erase] using bs⟩

theorem ValidExchange.vary_incoming {a b : E}
    (h : ValidExchange M A B X Y) (dis : Disjoint A B) (hb : b ∈ X)
    (edge : a ∈ neighbors M A B b) :
    ∃ y ∈ Y, a ∉ Y.erase y ∧ ValidExchange M A B X (insert a (Y.erase y)) := by
  by_cases hy : a ∈ Y
  · exact ⟨a, hy, notMem_erase _ _, by simpa [insert_erase hy] using h⟩
  have ha := (mem_neighbors.mp edge).1
  have hnot : a ∉ B := Finset.disjoint_left.mp dis ha
  have current : M.IsBase (((B : Set E) \ X) ∪ Y) := by simpa using h.base
  obtain ⟨y, hy', bs⟩ := vary_in hb hnot current (mem_neighbors.mp edge).2
  refine ⟨y, hy', fun h => hy (mem_erase.mp h).2, ?_⟩
  exact ⟨h.outgoing, fun e he => (mem_insert.mp he).elim (fun eq => by simpa only [eq] using ha)
    (fun hz => h.incoming (mem_erase.mp hz).2), by simpa [coe_erase] using bs⟩

theorem ValidExchange.feasible_iff (h : ValidExchange M A B X Y) (dis : Disjoint A B) :
    Feasible M s ψ f ((B \ X) ∪ Y) ↔
      ∀ i ∈ s, (∑ y ∈ Y, ψ y i) - (∑ x ∈ X, ψ x i) ≠
        f i - ∑ b ∈ B, ψ b i := by
  have dj : Disjoint (B \ X) Y := dis.symm.mono sdiff_subset h.incoming
  have sums (i : ι) : (∑ e ∈ (B \ X) ∪ Y, ψ e i) =
      (∑ e ∈ B, ψ e i) + ((∑ e ∈ Y, ψ e i) - (∑ e ∈ X, ψ e i)) := by
    rw [sum_union dj, ← sum_sdiff (f := fun e => ψ e i) h.outgoing]
    abel
  constructor
  · intro ok i hi eq
    exact ok.2 i hi (by rw [sums, eq]; abel)
  · intro avoid
    refine ⟨h.base, ?_⟩
    intro i hi eq
    apply avoid i hi
    rw [sums] at eq
    exact eq_sub_of_add_eq (by rw [add_comm]; exact eq)

private theorem const_sum {L T : Finset E} {g : E → G i} {v : G i}
    (sub : T ⊆ L) (h : ∀ a ∈ L, g a = v) :
    ∑ a ∈ T, g a = T.card • v := by
  calc
    _ = ∑ _a ∈ T, v := sum_congr rfl fun a ha => h a (sub ha)
    _ = _ := by simp

/-- Dense case of §4. Size, outgoing choice, and incoming choice
settle the three coordinate families in that order. -/
theorem dense_impossible [DecidableEq ι] (pair : UniquePair M s ψ f A B)
    (rank : 2 ^ s.card ≤ A.card)
    (balanced : Balanced s ψ (2 * s.card * (2 ^ s.card) ^ 2) A B)
    {U : Finset E} (subU : U ⊆ B) (many : A.card < 2 * U.card)
    (high : ∀ b ∈ U, A.card < (2 * 2 ^ s.card) * (neighbors M A B b).card) :
    False := by
  classical
  let m := 2 ^ s.card
  let H := 2 * s.card * m ^ 2
  let h := fun i => f i - ∑ e ∈ B, ψ e i
  have hn : 0 < A.card := (pow_pos (by decide : (0 : ℕ) < 2) _).trans_le rank
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hn
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (show 0 < B.card by
    rwa [bases_card_eq pair.feasible.1 pair.first_base])
  let α := fun i => ψ a₀ i
  let β := fun i => ψ b₀ i
  let C := s.filter fun i => ConstantOn A (fun a => ψ a i) ∧ ConstantOn B (fun b => ψ b i)
  let I := s.filter fun i => ConstantOn A (fun a => ψ a i) ∧ ¬ ConstantOn B (fun b => ψ b i)
  let J := s.filter fun i => ¬ ConstantOn A (fun a => ψ a i)
  obtain ⟨r, hr, bound, size_avoids⟩ := choose_exchange_size C α β h (fun i hi =>
    sub_ne_zero.mpr (pair.feasible.2 i (mem_filter.mp hi).1).symm)
  have rm : r ≤ m := bound.trans (Nat.pow_le_pow_right (by decide) (card_filter_le _ _))
  have sumC₁ {Y : Finset E} (hY : Y ⊆ A) {i : ι} (hi : i ∈ C) :
      ∑ y ∈ Y, ψ y i = Y.card • α i :=
    const_sum hY fun a ha => (mem_filter.mp hi).2.1 a ha a₀ ha₀
  have sumC₂ {X : Finset E} (hX : X ⊆ B) {i : ι} (hi : i ∈ C) :
      ∑ x ∈ X, ψ x i = X.card • β i :=
    const_sum hX fun b hb => (mem_filter.mp hi).2.2 b hb b₀ hb₀
  have sumI {Y : Finset E} (hY : Y ⊆ A) {i : ι} (hi : i ∈ I) :
      ∑ y ∈ Y, ψ y i = Y.card • α i :=
    const_sum hY fun a ha => (mem_filter.mp hi).2.1 a ha a₀ ha₀
  have contradiction {X Y : Finset E} (hx : ValidExchange M A B X Y)
      (sy : Y.card = r)
      (avoid : ∀ i ∈ s, (∑ y ∈ Y, ψ y i) - (∑ x ∈ X, ψ x i) ≠ h i) :
      False := by
    have feasible := (hx.feasible_iff pair.disjoint).2 avoid
    have equal := pair.unique _ feasible
    obtain ⟨y, hy⟩ := card_pos.mp (by rwa [sy] : 0 < Y.card)
    have mem : y ∈ B := by rw [← equal]; exact mem_union.mpr (.inr hy)
    exact Finset.disjoint_left.mp pair.disjoint (hx.incoming hy) mem
  have proper : C ⊂ s := by
    refine (ssubset_iff_of_subset (filter_subset _ _)).2 ?_
    by_contra hsub
    obtain ⟨Y, hY, sy, _⟩ := subset_with_member ha₀ hr (rm.trans rank)
    obtain ⟨X, good⟩ := exchange_on pair hY
    have sx := (good.card_eq pair.feasible.1 pair.disjoint).trans sy
    exact contradiction good sy fun i hi => by
      have hiC : i ∈ C := by
        by_contra no
        exact hsub ⟨i, hi, no⟩
      rw [sumC₁ good.incoming hiC, sumC₂ good.outgoing hiC, sx, sy]
      exact size_avoids i hiC
  have cardC := card_lt_card proper
  have hk : 0 < s.card := by omega
  have half : 2 * r ≤ m := by
    have le : 2 ^ (C.card + 1) ≤ m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ, Nat.mul_comm] at le
    exact (Nat.mul_le_mul_left 2 bound).trans le
  let edge : E → E → Prop := fun b a => a ∈ neighbors M A B b
  have row (b : E) : A.filter (edge b) = neighbors M A B b := by
    ext a
    simp only [mem_filter, edge]
    exact ⟨And.right, fun e => ⟨(mem_neighbors.mp e).1, e⟩⟩
  obtain ⟨a, ha, hd⟩ := high_column edge hn many
    (fun b hb => by rw [row]; exact high b hb)
  let D := U.filter fun b => edge b a
  obtain ⟨Y₀, ySub, sy₀, ya⟩ := subset_with_member ha hr (rm.trans rank)
  obtain ⟨X₀, xy₀⟩ := exchange_on pair ySub
  have sx₀ := (xy₀.card_eq pair.feasible.1 pair.disjoint).trans sy₀
  let badOut := fun x i => r • α i - (∑ e ∈ X₀.erase x, ψ e i) - h i
  have outSmall (i : ι) (hi : i ∈ I) (v : G i) :
      H * (labelClass B (fun e => ψ e i) v).card ≤ A.card := by
    have t := (balanced i (mem_filter.mp hi).1 false).resolve_left (by
      simpa [side] using (mem_filter.mp hi).2.2)
    simpa [side, bases_card_eq pair.feasible.1 pair.first_base] using t v
  have outMore : X₀.card * I.card * A.card < H * D.card := by
    rw [sx₀]
    exact dense_budget hr hk (card_filter_le _ _) half hd
  obtain ⟨b, hbD, x, hx, ⟨fresh, out⟩, allowedOut⟩ := escapes_label_classes
    ψ badOut (fun b x => b ∉ X₀.erase x ∧ ValidExchange M A B (insert b (X₀.erase x)) Y₀)
    (fun b hb => subU (mem_filter.mp hb).1)
    (fun b hb => xy₀.vary_outgoing pair.disjoint ya (subU (mem_filter.mp hb).1)
      (mem_filter.mp hb).2)
    outSmall outMore
  let X := insert b (X₀.erase x)
  have hbX : b ∈ X := mem_insert_self _ _
  have sx : X.card = r := (out.card_eq pair.feasible.1 pair.disjoint).trans sy₀
  have settledI (i : ι) (hi : i ∈ I) :
      r • α i - (∑ e ∈ X, ψ e i) ≠ h i := by
    intro fail
    apply allowedOut i hi
    change r • α i - (∑ e ∈ insert b (X₀.erase x), ψ e i) = h i at fail
    rw [sum_insert fresh] at fail
    dsimp [badOut]
    rw [sub_eq_iff_eq_add.mp fail]
    abel
  let P := neighbors M A B b
  let badIn := fun y i => h i + (∑ e ∈ X, ψ e i) - (∑ e ∈ Y₀.erase y, ψ e i)
  have inSmall (i : ι) (hi : i ∈ J) (v : G i) :
      H * (labelClass A (fun e => ψ e i) v).card ≤ A.card := by
    have t := (balanced i (mem_filter.mp hi).1 true).resolve_left (by
      simpa [side] using (mem_filter.mp hi).2)
    simpa [side] using t v
  have inMore : Y₀.card * J.card * A.card < H * P.card := by
    rw [sy₀]
    have big := high b (mem_filter.mp hbD).1
    apply dense_budget hr hk (card_filter_le _ _) half
    exact big.trans_le (Nat.mul_le_mul_right _ (by omega : 2 * m ≤ 4 * m))
  obtain ⟨a', ha'P, y, hy, ⟨fresh', final⟩, allowedIn⟩ := escapes_label_classes
    ψ badIn (fun a y => a ∉ Y₀.erase y ∧ ValidExchange M A B X (insert a (Y₀.erase y)))
    (fun a ha => (mem_neighbors.mp ha).1)
    (fun a ha => out.vary_incoming pair.disjoint hbX ha)
    inSmall inMore
  let Y := insert a' (Y₀.erase y)
  have sy : Y.card = r := (final.card_eq pair.feasible.1 pair.disjoint).symm.trans sx
  apply contradiction final sy
  intro i hi
  by_cases constA : ConstantOn A (fun a => ψ a i)
  · by_cases constB : ConstantOn B (fun b => ψ b i)
    · have mem : i ∈ C := mem_filter.mpr ⟨hi, constA, constB⟩
      rw [sumC₁ final.incoming mem, sumC₂ final.outgoing mem, sy, sx]
      exact size_avoids i mem
    · have mem : i ∈ I := mem_filter.mpr ⟨hi, constA, constB⟩
      rw [sumI final.incoming mem, sy]
      exact settledI i mem
  · have mem : i ∈ J := mem_filter.mpr ⟨hi, constA⟩
    intro fail
    apply allowedIn i mem
    change (∑ e ∈ insert a' (Y₀.erase y), ψ e i) - (∑ e ∈ X, ψ e i) = h i at fail
    rw [sum_insert fresh'] at fail
    dsimp [badIn]
    rw [← sub_eq_iff_eq_add.mp fail]
    abel

end BasisExchange.P2
