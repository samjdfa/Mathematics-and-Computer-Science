import P1_PrescribedSubsets.Proofs.Compression
/-! Consequences in Appendix A. We separate out the exact missing premise
of failure implying separation. The nonseparated extension statement itself
does not use the computer-assisted classification. -/
namespace BasisExchange.P1.Appendix
open Set Matroid Submodule Represented Cut Serial Coordinates Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X : Set E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def FailureSeparates (M : Matroid E) (A B : Set E) : Prop :=
  ∀ Z ⊆ A \ B, Z.ncard = 4 → ¬ OrderedExchange M A B Z → Separated M A B Z

theorem four_of_other_characteristic (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hx : X ⊆ A \ B) (hc : X.ncard = 4) (hK : ringChar K ≠ 2)
    (hclass : FailureSeparates (VM K v) A B) : OrderedExchange (VM K v) A B X := by
  by_contra hn
  obtain ⟨hp,_,hle,_⟩ := necessary ha hb hx ((ncard_pos (toFinite _)).mp (by omega))
    (hclass X hx hc hn)
  have := hp.two_le
  omega

section Binary
variable [Module F V] [FiniteDimensional F V]

/-- Every prescribed triple has an extension for which some first
partner is also final. This conclusion requires no enumeration. -/
theorem nonseparated_extension (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (hc : X.ncard = 3) (hr : 4 ≤ (A \ B).ncard) :
    ∃ Z ⊆ A \ B, X ⊆ Z ∧ Z.ncard = 4 ∧ ¬ Separated (VM F v) A B Z := by
  by_contra! hno
  let R := (A \ B) \ X
  have hcR : R.ncard + X.ncard = (A \ B).ncard := ncard_diff_add_ncard_of_subset hx
  have hh (e : E) (he : e ∈ R) : Separated (VM F v) A B (insert e X) :=
    hno _ (insert_subset he.1 hx) (subset_insert _ _) (by rw [ncard_insert_of_not_mem he.2,hc])
  obtain ⟨e,he⟩ := (ncard_pos (toFinite R)).mp (by omega)
  have hr' := (rank_bound ha hb (toFinite _) (insert_subset he.1 hx) (insert_nonempty _ _) (hh e he)).2
  rw [ncard_insert_of_not_mem he.2] at hr'
  obtain ⟨i,hi,j,hj,hij⟩ := (one_lt_ncard (toFinite R)).mp (by omega)
  obtain ⟨f,hf⟩ := coords ha
  obtain ⟨g,hg⟩ := coords hb
  have hnon (d : E) (hd : d ∈ B \ A) (k : E) (hk : k ∈ R) : f k (v d) ≠ 0 := by
    intro hn
    let a : E → F := fun l => f l (v d) * g d (v l)
    have hsum (S : Set E) : g d (proj v f S (v d)) = ∑ l ∈ S.toFinset, a l := by
      rw [proj_apply,sumOn,map_sum]; simp only [map_smul,smul_eq_mul,a]
    have hs (l : E) (hl : l ∈ R) : a l + ∑ x ∈ X.toFinset, a x = 0 := by
      have hxl := insert_subset hl.1 hx
      obtain ⟨Y,hy,_,h₁,h₂⟩ := multiple_exchange ha hb (toFinite _) hxl
      have hz := diagonal_zero ha hb hf hg hxl hy ⟨h₁,h₂⟩ (hh l hl) d hd.1
      rw [hsum] at hz
      have heq : ∀ S : Set E, S = insert l X → S.toFinset = insert l X.toFinset := by
        intro S hS; ext m; simp only [mem_toFinset,Finset.mem_insert]; rw [hS]; rfl
      rw [heq _ rfl,Finset.sum_insert (by simpa using hl.2)] at hz
      exact hz
    have hz := hs k hk
    have hk0 : a k = 0 := by simp [a,hn]
    rw [hk0,zero_add] at hz
    have hall : ∑ l ∈ A.toFinset, a l = 0 := by
      refine Eq.trans (Finset.sum_subset
        (Set.toFinset_subset_toFinset.mpr (hx.trans diff_subset)) ?_).symm hz
      intro l hl hnl
      have hla := mem_toFinset.mp hl
      by_cases hlb : l ∈ B
      · have hz' : g d (v l) = 0 := (hg _ hd.1 _ hlb).trans
          (if_neg (fun (he : d = l) => hd.2 (he.symm ▸ hla)))
        simp [a,hz']
      · have h' := hs l ⟨⟨hla,hlb⟩,fun h => hnl (mem_toFinset.mpr h)⟩
        rwa [hz,add_zero] at h'
    have htot := hsum A
    rw [proj_apply,expand hf Subset.rfl (base_span ha d),hg _ hd.1 _ hd.1,if_pos rfl,hall] at htot
    exact one_ne_zero htot
  have eq : ∀ d ∈ B, (f i - f j) (v d) = 0 := by
    intro d hd
    rw [LinearMap.sub_apply,sub_eq_zero]
    by_cases hda : d ∈ A
    · have hne (l : E) (hl : l ∈ R) : l ≠ d := fun h => hl.1.2 (h.symm ▸ hd)
      rw [hf _ hi.1.1 _ hda,hf _ hj.1.1 _ hda,if_neg (hne i hi),if_neg (hne j hj)]
    · have hunit : ∀ a : F, a ≠ 0 → a = 1 := by decide
      rw [hunit _ (hnon d ⟨hd,hda⟩ i hi),hunit _ (hnon d ⟨hd,hda⟩ j hj)]
  have heq := span_zero eq (base_span hb i)
  rw [LinearMap.sub_apply,hf _ hi.1.1 _ hi.1.1,hf _ hj.1.1 _ hi.1.1,if_pos rfl,
    if_neg hij.symm,sub_zero] at heq
  exact one_ne_zero heq

theorem triple_of_classification (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hx : X ⊆ A \ B) (hc : X.ncard = 3) (hr : 4 ≤ (A \ B).ncard)
    (hclass : FailureSeparates (VM F v) A B) :
    ∃ Z ⊆ A \ B, X ⊆ Z ∧ Z.ncard = 4 ∧ OrderedExchange (VM F v) A B Z := by
  obtain ⟨Z,hz,hs,hn,hne⟩ := nonseparated_extension ha hb hx hc hr
  exact ⟨Z,hz,hs,hn,by by_contra h; exact hne (hclass Z hz hn h)⟩
end Binary
end
end BasisExchange.P1.Appendix
