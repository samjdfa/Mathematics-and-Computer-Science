import P1_PrescribedSubsets.Proofs.CliqueCover

/-! Branching on cliques, with the two mathematically sound pruning
conditions used to test the spanning-clique cover. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule

variable {E : Type} {X : Set E}

def adjacent [DecidableEq (Pair X)] (R : FiniteFamily X) (p q : Pair X) : Bool :=
  decide (insert p {q} ∈ R)

def fitsSome [DecidableEq (Pair X)] (templates : List (Finset (Pair X))) (U : Finset (Pair X)) :
    Bool :=
  templates.any fun T => decide (U ⊆ T)

/-- The exclusion branch keeps all later candidates. The inclusion
branch keeps only neighbors of the newly included type. The search
can stop on either a nonspanning pool or a pool inside a template. -/
def coverSearch [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ} (e : Fin n ≃ X × X)
    (templates : List (Finset (Pair X))) (R : FiniteFamily X) :
    Finset (Pair X) → List (Pair X) → Bool
  | picked, rest =>
    if poolSpanTest e (picked ∪ rest.toFinset) = false then true
    else if fitsSome templates (picked ∪ rest.toFinset) = true then true
    else match rest with
      | [] => false
      | p :: more =>
        coverSearch e templates R picked more &&
          coverSearch e templates R (insert p picked) (more.filter (adjacent R p))
termination_by _ rest => rest.length
decreasing_by
  · simp
  · exact (List.length_filter_le ..).trans_lt (by simp)

theorem coverSearch_sound [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ} (e : Fin n ≃ X × X)
    (templates : List (Finset (Pair X))) (R : FiniteFamily X)
    (picked : Finset (Pair X)) (rest : List (Pair X))
    (H : Finset (Pair X)) (hclique : cliqueFinite R H)
    (hspan : delta X ∈ span F (outer '' (↑H : Set (Pair X))))
    (hsub : picked ⊆ H) (hH : H ⊆ picked ∪ rest.toFinset)
    (hcheck : coverSearch e templates R picked rest = true) :
    ∃ T ∈ templates, H ⊆ T := by
  classical
  induction h : rest.length using Nat.strong_induction_on generalizing picked rest with
  | h k ih =>
    rw [coverSearch] at hcheck
    split_ifs at hcheck with hbad hfits
    · have hs := span_mono (image_mono (Finset.coe_subset.mpr hH)) hspan
      have hh := (poolSpanTest_iff e (picked ∪ rest.toFinset)).mpr hs
      rw [hh] at hbad
      contradiction
    · obtain ⟨T,hT,hh⟩ := List.any_eq_true.mp hfits
      exact ⟨T,hT,hH.trans (decide_eq_true_eq.mp hh)⟩
    · cases rest with
      | nil => contradiction
      | cons p more =>
        obtain ⟨hskip,hinclude⟩ := Bool.and_eq_true.mp hcheck
        by_cases hp : p ∈ H
        · let new := more.filter (adjacent R p)
          have hlength : new.length < k := by
            have hh := List.length_filter_le (adjacent R p) more
            simp only [List.length_cons] at h
            dsimp [new]
            omega
          apply ih new.length hlength (insert p picked) new (Finset.insert_subset hp hsub)
            ?_ hinclude rfl
          intro q hq
          have he := Finset.mem_union.mp (hH hq)
          rcases he with hq' | hq'
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hq')
          · have hh : q ∈ p :: more := List.mem_toFinset.mp hq'
            rcases List.mem_cons.mp hh with rfl | hm
            · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (List.mem_filter.mpr ⟨hm,decide_eq_true_eq.mpr (hclique p hp q hq)⟩))
        · have hlength : more.length < k := by simpa using Nat.lt_succ_self more.length
          apply ih more.length hlength picked more hsub ?_ hskip rfl
          intro q hq
          rcases Finset.mem_union.mp (hH hq) with hq' | hq'
          · exact Finset.mem_union_left _ hq'
          · have hh := List.mem_cons.mp (List.mem_toFinset.mp hq')
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hh.resolve_left
              (fun e => hp (e ▸ hq))))

/-- A successful finite branch search certifies the desired template
cover of every spanning clique in the surviving universe. -/
theorem spanning_clique_inside_template [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ}
    (e : Fin n ≃ X × X) (templates : List (Finset (Pair X))) (R : FiniteFamily X)
    (U : Finset (Pair X)) (hcheck : coverSearch e templates R ∅ U.toList = true)
    (H : Finset (Pair X)) (hclique : cliqueFinite R H)
    (hspan : delta X ∈ span F (outer '' (↑H : Set (Pair X)))) (hH : H ⊆ U) :
    ∃ T ∈ templates, H ⊆ T :=
  coverSearch_sound e templates R ∅ U.toList H hclique hspan (Finset.empty_subset _)
    (by simpa using hH) hcheck

end BasisExchange.P1.BinaryTypes
