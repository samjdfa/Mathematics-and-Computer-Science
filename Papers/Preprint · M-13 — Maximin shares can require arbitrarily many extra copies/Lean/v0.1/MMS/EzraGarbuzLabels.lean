import MMS.EzraGarbuzObstruction

open scoped BigOperators

namespace MMS.EG

private def labelLow (h : ℕ) (i : Fin h) (b : Bool) : Fin (2*(2*h)) :=
  ⟨4*i.val+(if b then 1 else 0),by have := i.isLt; cases b <;> simp <;> omega⟩

private def labelHigh (h : ℕ) (i : Fin h) (b : Bool) : Fin (2*(2*h)) :=
  ⟨4*i.val+(if b then 2 else 3),by have := i.isLt; cases b <;> simp <;> omega⟩

def balancedLabels (h : ℕ) (word : Fin h → Bool) : Finset (Fin (2*(2*h))) :=
  Finset.univ.biUnion (fun i => {labelLow h i (word i),labelHigh h i (word i)})

private theorem label_block_index (h : ℕ) (i : Fin h) (b : Bool)
    (j : Fin (2*(2*h))) (hj : j ∈ ({labelLow h i b,labelHigh h i b} : Finset _)) :
    j.val/4=i.val := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> cases b <;> dsimp [labelLow,labelHigh] <;> omega

private theorem label_blocks_disjoint (h : ℕ) (word : Fin h → Bool) :
    (↑(Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
      (fun i => ({labelLow h i (word i),labelHigh h i (word i)} : Finset (Fin (2*(2*h))))) := by
  intro i _ j _ hNe
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact hNe (Fin.ext ((label_block_index h i _ x hi).symm.trans (label_block_index h j _ x hj)))

theorem balancedLabels_card (h : ℕ) (word : Fin h → Bool) :
    (balancedLabels h word).card=2*h := by
  classical
  rw [balancedLabels,Finset.card_biUnion (label_blocks_disjoint h word)]
  have hf (i : Fin h) : labelLow h i (word i) ≠ labelHigh h i (word i) := by
    intro he
    have ht := congrArg Fin.val he
    cases hB : word i <;> simp [labelLow,labelHigh,hB] at ht
  simp [Finset.card_insert_of_notMem,Finset.card_singleton,hf,mul_comm]

theorem balancedLabels_injective (h : ℕ) : Function.Injective (balancedLabels h) := by
  intro f g he
  funext i
  have hi : labelLow h i (f i) ∈ balancedLabels h f :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
  rw [he] at hi
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  have hIndex := label_block_index h j (g j) (labelLow h i (f i)) hj
  have heq : j=i := Fin.ext (hIndex.symm.trans (label_block_index h i (f i) (labelLow h i (f i))
    (Finset.mem_insert_self _ _)))
  subst j
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  cases hf : f i <;> cases hg : g i <;> try rfl <;>
    rcases hj with he | he <;> have hh := congrArg Fin.val he <;>
    simp [labelLow,labelHigh,hf,hg] at hh

private theorem label_index_sum (h : ℕ) :
    (∑ i : Fin h, (8:ℤ)*i.val+3) = 4*(h:ℤ)^2-h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin h, (8:ℤ)*i.val+3)+(8:ℤ)*h+3=4*((h+1:ℕ):ℤ)^2-(h+1:ℕ)
    rw [ih,Nat.cast_succ]
    ring

theorem balancedLabels_index_sum (h : ℕ) (word : Fin h → Bool) :
    (∑ j ∈ balancedLabels h word, (j.val:ℤ)) = 4*(h:ℤ)^2-h := by
  classical
  rw [balancedLabels,Finset.sum_biUnion (label_blocks_disjoint h word),← label_index_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hn : labelLow h i (word i) ≠ labelHigh h i (word i) := by
    intro he
    have ht := congrArg Fin.val he
    cases hB : word i <;> simp [labelLow,labelHigh,hB] at ht
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton]
  cases hB : word i <;> push_cast <;> simp [labelLow,labelHigh,hB] <;> ring

theorem balancedLabels_weight (h : ℕ) (word : Fin h → Bool) :
    (∑ j ∈ balancedLabels h word, x j)=U (2*h) := by
  have hHalf : (2*h)^2/2=2*h^2 := by
    rw [show (2*h)^2=2*(h^2)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  simp only [x,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    balancedLabels_card,balancedLabels_index_sum,U,hHalf]
  push_cast
  ring

/-- A binary word chooses complementary label pairs in each block
of four. This gives the full supply of distinct k-label sets
with the exact required weight, including k=8d in the manuscript. -/
theorem large_label_family (n d : ℕ) (hn : n≤2^d) (hSize : 2*(8*d)+2≤n) :
    ∃ labels : Slot n (8*d) → Finset (Fin (2*(8*d))),
      Function.Injective labels ∧ (∀ a, (labels a).card=8*d) ∧
      ∀ a, ∑ j ∈ labels a, x j=U (8*d) := by
  classical
  have hOrder : Fintype.card (Slot n (8*d))=n := by
    simp [Slot]
    omega
  have hWords : Fintype.card (Slot n (8*d)) ≤ Fintype.card (Fin (4*d) → Bool) := by
    rw [hOrder,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact hn.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  let words := (Fintype.equivFin (Slot n (8*d))).toEmbedding.trans
    ((Fin.castLEEmb hWords).trans (Fintype.equivFin (Fin (4*d) → Bool)).symm.toEmbedding)
  have hK : 2*(4*d)=8*d := by ring
  let e : Fin (2*(2*(4*d))) ≃ Fin (2*(8*d)) := finCongr (congrArg (2*·) hK)
  let labels (a : Slot n (8*d)) := (balancedLabels (4*d) (words a)).map e.toEmbedding
  refine ⟨labels,?_,?_,?_⟩
  · intro a b he
    apply words.injective
    apply balancedLabels_injective (4*d)
    exact Finset.map_injective e.toEmbedding he
  · intro a
    rw [show (labels a).card=(balancedLabels (4*d) (words a)).card by simp [labels],
      balancedLabels_card,hK]
  · intro a
    rw [labels,Finset.sum_map]
    have hX (j : Fin (2*(2*(4*d)))) : x (e j)=x j := by
      change (8*d:ℤ)*(6*(8*d:ℤ)+j.val) =
        ((2*(4*d):ℕ):ℤ)*(6*((2*(4*d):ℕ):ℤ)+j.val)
      rw [hK]
    simp_rw [Function.Embedding.coe_toEmbedding,hX]
    rw [balancedLabels_weight,hK]

end MMS.EG

namespace MMS.EG

private theorem exists_binary_exponent (n : ℕ) : ∃ d : ℕ, n≤2^d := by
  refine ⟨n,?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0<(2:ℕ)^n := by positivity
    rw [pow_succ]
    omega

def leastBinaryExponent (n : ℕ) : ℕ := Nat.find (exists_binary_exponent n)

private theorem large_labels_fit (n : ℕ) (hn : 2^16≤n) :
    2*(8*leastBinaryExponent n)+2≤n := by
  let d := leastBinaryExponent n
  have hN : n≤2^d := Nat.find_spec (exists_binary_exponent n)
  have hd : 16≤d := by
    by_contra h
    have hPow : 2^d≤(2:ℕ)^15 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    exact (show ¬ (2:ℕ)^16≤2^15 by decide) (hn.trans (hN.trans hPow))
  have hGrow (i : ℕ) : 16≤i → 16*i+2≤2^(i-1) := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      by_cases h : i=15
      · subst i
        decide
      · have hOld := ih (by omega)
        have he : 2^i=(2:ℕ)^(i-1)*2 := by
          have hi' : i=i-1+1 := by omega
          conv_lhs => rw [hi',pow_succ]
        rw [show i+1-1=i by omega,he]
        omega
  have hMinimal : 2^(d-1)<n := by
    by_contra h
    have hn' : n≤2^(d-1) := by omega
    have h := Nat.find_min' (exists_binary_exponent n) hn'
    change d≤d-1 at h
    omega
  have hD := hGrow d hd
  change 2*(8*d)+2≤n
  omega

/-- The large Ezra–Garbuz family has the exact stated MMS and
admits the prescribed-copy repair for each original good. A
disjoint allocation on the originals cannot attain it. -/
theorem large_example_prescribed_copy_and_obstruction (n : ℕ) (hn : 2^16≤n) :
    let k := 8*leastBinaryExponent n
    ∃ labels : Slot n k → Finset (Fin (2*k)),
      Function.Injective labels ∧
      (∀ a, (∃ B : Slot n k → Finset (Good n k), FullDivision B ∧
        ∀ j, (∑ g ∈ B j, value (labels a) g)=3*T k) ∧
        (∀ C : Slot n k → Finset (Good n k), FullDivision C →
          ∃ j, (∑ g ∈ C j, value (labels a) g)≤3*T k)) ∧
      (∀ copy : Good n k, ∃ C B : Slot n k → Finset (Good n k), FullDivision B ∧
        (∀ a, 3*T k≤∑ g ∈ C a, value (labels a) g) ∧
        ∃ P : Slot n k ≃ Slot n k, ∃ recipient : Slot n k,
          ∀ a, C a=if a=recipient then insert copy (B (P a)) else B (P a)) ∧
      ¬ ∃ B : Slot n k → Finset (Good n k),
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, 3*T k≤∑ g ∈ B i, value (labels i) g := by
  let d := leastBinaryExponent n
  let k := 8*d
  have hSize : 2*k+2≤n := large_labels_fit n hn
  have hN : n≤2^d := Nat.find_spec (exists_binary_exponent n)
  have hd : 0<d := by
    by_contra h
    have hZero : d=0 := by omega
    simp [hZero] at hN
    omega
  have hk : 1≤k := by dsimp [k]; omega
  have he : 2∣k := ⟨4*d,by dsimp [k]; ring⟩
  obtain ⟨labels,hInj,hCard,hSum⟩ := large_label_family n d hN hSize
  refine ⟨labels,hInj,?_,?_,no_copy_for_distinct_labels hk he labels hInj hCard hSum⟩
  · exact fun a => (exact_share hSize (labels a) (hCard a) (hSum a)).2
  · exact fun g => (prescribed_copy_at_MMS hSize hk labels hCard hSum g).2

end MMS.EG
