import ConditionalKolmogorov.WindowAssembly

namespace ConditionalKolmogorov

/-- UNCHECKED. Fixed-weight words are the corresponding subsequence
of the binary lexicographic list. -/
theorem fixedWords_filter (n k : ℕ) :
    fixedWords n k = (posteriorWords n).filter fun p => p.count true = k := by
  induction n generalizing k with
  | zero => cases k <;> simp [fixedWords,posteriorWords]
  | succ n ih =>
      cases k with
      | zero =>
          simp [fixedWords,posteriorWords,List.filter_append,List.filter_map,
            Function.comp_def,List.count_cons,ih]
      | succ k =>
          simp [fixedWords,posteriorWords,List.filter_append,List.filter_map,
            Function.comp_def,List.count_cons,ih,Nat.succ_eq_add_one]

theorem nameIndex_takeWhile (name : Str) (xs : List Str) :
    nameIndex name xs = (xs.takeWhile fun x => x ≠ name).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : x = name <;> simp [nameIndex,List.takeWhile,h,ih]

def codeOfBySearch (j : ℕ) : Str :=
  ((wordsByIteration (Nat.log2 j)).find? fun b => decodeRank b = j).getD []

theorem decodeRank_pos (b : Str) : 0 < decodeRank b := by
  have h (n : ℕ) (hn : 0 < n) (xs : Str) :
      0 < xs.foldl (fun a b => 2*a+if b then 1 else 0) n := by
    induction xs generalizing n with
    | nil => exact hn
    | cons x xs ih =>
        exact ih _ (by cases x <;> simp <;> omega)
  exact h 1 (by decide) b

theorem codeOfBySearch_eq (j : ℕ) : codeOfBySearch j = codeOf j := by
  unfold codeOfBySearch
  by_cases hj : j = 0
  · subst j
    simp [wordsByIteration_eq,posteriorWords,decodeRank,codeOf]
  · have hpos := Nat.pos_of_ne_zero hj
    have hm : codeOf j ∈ wordsByIteration (Nat.log2 j) := by
      rw [wordsByIteration_eq,mem_posteriorWords,length_codeOf,blog_eq_log2]
    cases h : (wordsByIteration (Nat.log2 j)).find? (fun b => decide (decodeRank b = j)) with
    | none =>
        have hn := List.find?_eq_none.mp h (codeOf j) hm
        simp [decodeRank_codeOf j hpos] at hn
    | some b =>
        have hscore := List.find?_some h
        have he : decodeRank b = j := of_decide_eq_true hscore
        rw [Option.getD_some,← he,codeOf_decodeRank]

/-- UNCHECKED. One fixed reader computes b=floor(log₂ choose(q,k))
from the binary catalogue name itself. -/
def fixedCatalogueReader (name : Str) : Str :=
  let names := (wordsByIteration name.length).filter fun p => p.count true = name.count true
  let b := Nat.log2 names.length
  let i := (names.takeWhile fun x => x ≠ name).length
  if i < 2^b then codeOfBySearch (2^b+i) else []

theorem computable_fixedCatalogueReader : Computable fixedCatalogueReader := by
  have hw := computable_wordsByIteration
  unfold fixedCatalogueReader codeOfBySearch decodeRank
  computability

theorem fixedCatalogueReader_spells (q k : ℕ) (prefix : Str)
    (hlen : prefix.length = blog (q.choose k)) (hK : 0 < q.choose k) :
    ∃ name : Str, name.length = q ∧ name.count true = k ∧ fixedCatalogueReader name = prefix := by
  obtain ⟨name,hq,hk,hdec⟩ := fixed_catalogue_spells q k prefix (by
    rw [hlen]
    exact (pow_blog_le _ hK).1)
  refine ⟨name,hq,hk,?_⟩
  unfold fixedCatalogueReader
  simp only [wordsByIteration_eq,← fixedWords_filter,hq,hk,length_fixedWords,← blog_eq_log2,
    ← hlen,← nameIndex_takeWhile,codeOfBySearch_eq]
  unfold decodeFixedName at hdec
  split at hdec <;> rename_i hi
  · exact (if_pos hi).trans (Option.some.inj hdec)
  · simp at hdec

/-- UNCHECKED. The fixed-size catalogue requires one program overhead
uniformly in q, k and the prefix length given by the catalogue. -/
theorem fixed_catalogue_uniform_saving (U : OptimalComputer) :
    ∃ c : ℕ, ∀ (q k u : ℕ) (B empty : Str),
      0 < q.choose k → blog (q.choose k) ≤ B.length →
      B.length-u ≤ C U.run B empty →
      ∃ name : Str, name.length = q ∧ name.count true = k ∧
        (blog (q.choose k) : ℤ)-u-c ≤ (C U.run B empty : ℤ)-C U.run B name := by
  obtain ⟨c,hc⟩ := C_le_of_decodable_prefix_uniform U fixedCatalogueReader computable_fixedCatalogueReader
  refine ⟨c,fun q k u B empty hK hB hlo => ?_⟩
  let b := blog (q.choose k)
  obtain ⟨name,hq,hk,hname⟩ := fixedCatalogueReader_spells q k (B.take b)
    (by simp [List.length_take,Nat.min_eq_left hB,b]) hK
  exact ⟨name,hq,hk,by have h := hc B name b hname; omega⟩

end ConditionalKolmogorov
