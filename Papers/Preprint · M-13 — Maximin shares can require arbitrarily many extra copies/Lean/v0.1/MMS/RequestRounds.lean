import MMS.Blocks
import MMS.Matching

namespace MMS.Rounding

open scoped BigOperators

variable {I A : Type*}

private def splitBlocks (s : ℕ) (l : List I) : List (List I) × List I :=
  match s with
  | 0 => ([],l)
  | n+1 =>
    let r := splitBlocks n (l.drop 12)
    (l.take 12 :: r.1,r.2)

private theorem splitBlocks_spec (s : ℕ) (l : List I) (hs : 12*s ≤ l.length) :
    (splitBlocks s l).1.length = s ∧
    (∀ b ∈ (splitBlocks s l).1, b.length = 12) ∧
    (splitBlocks s l).2.length = l.length-12*s ∧
    (splitBlocks s l).1.flatten ++ (splitBlocks s l).2 = l := by
  induction s generalizing l with
  | zero => simp [splitBlocks]
  | succ s ih =>
    have hd : 12*s ≤ (l.drop 12).length := by simp [List.length_drop]; omega
    obtain ⟨hlen,hblock,ht,hflat⟩ := ih (l.drop 12) hd
    refine ⟨by simp [splitBlocks, hlen], ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [List.length_take]
        omega
      · exact hblock b hb
    · simp only [splitBlocks]
      rw [ht, List.length_drop]
      omega
    · change (l.take 12 ++ (splitBlocks s (l.drop 12)).1.flatten) ++
          (splitBlocks s (l.drop 12)).2 = l
      rw [List.append_assoc, hflat, List.take_append_drop]

private theorem totals_occurrences [Fintype I] [DecidableEq I] (x : I → ℚ) (l : List I) :
    (∑ i : I, (l.count i : ℚ) * x i) = mass x l := by
  induction l with
  | nil => simp [mass]
  | cons j js ih =>
    have he (i : I) : ((j::js).count i : ℚ) =
        (if i = j then 1 else 0) + (js.count i : ℚ) := by
      by_cases h : i = j
      · subst i
        simp [List.count_cons, add_comm]
      · simp [List.count_cons, h, h.symm]
    simp only [he, add_mul, Finset.sum_add_distrib, ih, mass, List.map_cons, List.sum_cons]
    congr 1
    simp [ite_mul]

private theorem sorted_filter_eq_take {T : Type*} (r : T → ℕ) (k : ℕ) (l : List T)
    (hl : l.Pairwise (fun a b => r a ≤ r b)) :
    l.filter (fun a => decide (r a ≤ k)) = l.take (l.filter (fun a => decide (r a ≤ k))).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,has⟩ := List.pairwise_cons.mp hl
    by_cases h : r a ≤ k
    · simp [List.filter_cons, h, ih has]
    · have he : as.filter (fun a => decide (r a ≤ k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have hnot : ¬ r b ≤ k := fun hkb => h ((ha b hb).trans hkb)
        simp [hnot]
      simp [List.filter_cons, h, he]

private theorem mass_sub (x y : I → ℚ) (l : List I) :
    mass (fun i => y i - x i) l = mass y l - mass x l := by
  induction l with
  | nil => simp [mass]
  | cons i is ih =>
    change (y i - x i) + mass (fun j => y j - x j) is =
      (y i + mass y is) - (x i + mass x is)
    rw [ih]
    ring

private theorem zero_frozen_mass [Fintype I] (x d : I → ℚ)
    (hz : ∀ i ∉ fractional x, d i = 0) (h : (∑ i : I, d i) = 0) :
    mass d (fractional x).toList = 0 := by
  classical
  have he : (∑ i ∈ fractional x, d i) = ∑ i : I, d i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz i hi)
  simpa only [mass, Finset.sum_toList, he] using h

section Round

variable [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

abbrev Request (I : Type*) := I × Fin 3

def prefixMass (rank : Request I → ℕ) (x : I → ℚ) (k : ℕ) : ℚ :=
  ∑ r : Request I, if rank r ≤ k then x r.1 else 0

private theorem sum_agent_fibers (agent : I → A) (x : I → ℚ) :
    (∑ a : A, ∑ i ∈ Finset.univ.filter (fun i => agent i = a), x i) = ∑ i : I, x i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem prefix_difference (rank : Request I → ℕ) (x d : I → ℚ)
    (hz : ∀ i ∉ fractional x, d i = 0) (k : ℕ)
    (l : List (Request I)) (hl : l.Perm
      ((fractional x).toList.map (fun i => (i,0)) ++
       (fractional x).toList.map (fun i => (i,1)) ++
       (fractional x).toList.map (fun i => (i,2)))) :
    prefixMass rank d k = mass d ((l.filter (fun r => decide (rank r ≤ k))).map Prod.fst) := by
  classical
  let g (r : Request I) : ℚ := if rank r ≤ k then d r.1 else 0
  have hmass (r : List (Request I)) :
      (r.map g).sum = mass d ((r.filter (fun a => decide (rank a ≤ k))).map Prod.fst) := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      by_cases h : rank a ≤ k <;> simp [List.filter_cons, h, g, mass] at ih ⊢ <;> rw [ih]
  rw [← hmass]
  change (∑ r : Request I, g r) = (l.map g).sum
  rw [(hl.map g).sum_eq]
  have hfull : (∑ r : Request I, g r) = ∑ i : I, (g (i,0) + g (i,1) + g (i,2)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_three, add_assoc]
  rw [hfull]
  have hsum (j : Fin 3) : (∑ i : I, g (i,j)) =
      (((fractional x).toList.map (fun i => (i,j))).map g).sum := by
    change _ = (((fractional x).toList.map (fun i => (i,j))).map g).sum
    rw [List.map_map, Finset.sum_toList]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [g, hz i hi])).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum 0, hsum 1, hsum 2]
  simp

/-- One actual twelve-request-block round, with all rank-prefix
errors bounded by six simultaneously. -/
theorem round_requests (agent : I → A) (rank : Request I → ℕ) (x : I → ℚ)
    (hx : InBox x) (hunit : ∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), x i = 1) :
    ∃ y, InBox y ∧
      (∀ a, ∑ i ∈ (Finset.univ.filter fun i => agent i = a), y i = 1) ∧
      (∀ i ∉ fractional x, y i = x i) ∧
      4*(fractional y).card ≤ 3*(fractional x).card ∧
      ∀ k, |prefixMass rank y k - prefixMass rank x k| ≤ 6 := by
  classical
  let vars := (fractional x).toList
  let raw : List (Request I) :=
    vars.map (fun i => (i,0)) ++ vars.map (fun i => (i,1)) ++ vars.map (fun i => (i,2))
  let l := MMS.orderByNat raw rank
  obtain ⟨hp, hsorted⟩ := MMS.sort_ok raw rank
  let n := l.length / 12
  have hlen : l.length = 3*(fractional x).card := by
    rw [show l.length = raw.length from hp.length_eq]
    simp [raw, vars]
    omega
  have hfit : 12*n ≤ l.length := by dsimp [n]; omega
  have hsmall : 4*n ≤ (fractional x).card := by omega
  obtain ⟨hblockCount,hfull,hlast,hparts⟩ := splitBlocks_spec n l hfit
  let full := (splitBlocks n l).1
  let last := (splitBlocks n l).2
  let block (j : Fin n) := full.get ⟨j.val, by rw [show full.length = n from hblockCount]; exact j.isLt⟩
  let rows (j : Fin n) (i : I) : ℚ := (((block j).map Prod.fst).count i : ℚ)
  obtain ⟨y,hy,hyunit,hrows,hfreeze,hshrink⟩ := block_round agent x hx hunit n hsmall rows
  refine ⟨y,hy,hyunit,hfreeze,hshrink,?_⟩
  let δ := fun i => y i - x i
  have hz (i : I) (hi : i ∉ fractional x) : δ i = 0 := by simp [δ, hfreeze i hi]
  have hδ (i : I) : |δ i| ≤ 1 := by
    apply abs_le.mpr
    have h₁ := hy i
    have h₂ := hx i
    dsimp [δ]
    constructor <;> linarith
  have hnet : (∑ i : I, δ i) = 0 := by
    change (∑ i : I, y i - x i) = 0
    rw [Finset.sum_sub_distrib, ← sum_agent_fibers agent y, ← sum_agent_fibers agent x]
    simp [hunit,hyunit]
  have hfull' : ∀ b ∈ full, mass δ (b.map Prod.fst) = 0 := by
    intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    let j : Fin n := ⟨i.val, by rw [← hblockCount]; exact i.isLt⟩
    have he : block j = b := hi
    have hr := congrFun hrows j
    change (∑ i, (((block j).map Prod.fst).count i : ℚ) * y i) =
      (∑ i, (((block j).map Prod.fst).count i : ℚ) * x i) at hr
    rw [totals_occurrences, totals_occurrences, he] at hr
    rw [mass_sub, hr, sub_self]
  have hocc : List.Perm ((full.map (List.map Prod.fst)).flatten ++ last.map Prod.fst)
      (vars ++ vars ++ vars) := by
    have he : (full.map (List.map Prod.fst)).flatten ++ last.map Prod.fst = l.map Prod.fst := by
      rw [List.flatten_map, ← List.map_append, hparts]
    rw [he]
    simpa [raw, List.map_append, List.map_map, Function.comp_def] using hp.map Prod.fst
  have hlast' : mass δ (last.map Prod.fst) = 0 :=
    last_block_preserved δ vars _ _ (zero_frozen_mass x δ hz hnet)
      (fun b hb => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
        exact hfull' r hr) hocc
  let blocks := (full ++ [last]).map (List.map Prod.fst)
  have hblocksLen : ∀ b ∈ blocks, b.length ≤ 12 := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    rw [List.length_map]
    rcases List.mem_append.mp hr with hr | hr
    · exact (hfull r hr).le
    · have hr' : r = last := List.mem_singleton.mp hr
      rw [hr', show last.length = l.length-12*n from hlast]
      dsimp [n]
      omega
  have hblocksSum : ∀ b ∈ blocks, mass δ b = 0 := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp hr with hr | hr
    · exact hfull' r hr
    · simpa only [List.mem_singleton.mp hr] using hlast'
  have hflat : blocks.flatten = l.map Prod.fst := by
    simp only [blocks, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.flatten_map, ← List.map_append, hparts]
  intro k
  have hdifference : prefixMass rank y k - prefixMass rank x k = prefixMass rank δ k := by
    rw [prefixMass, prefixMass, prefixMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : rank r ≤ k <;> simp [δ,hr]
  rw [hdifference, prefix_difference rank x δ hz k l hp]
  rw [sorted_filter_eq_take rank k l hsorted, List.map_take, ← hflat]
  exact prefix_change_le_six δ hδ blocks hblocksLen hblocksSum _

end Round

end MMS.Rounding
