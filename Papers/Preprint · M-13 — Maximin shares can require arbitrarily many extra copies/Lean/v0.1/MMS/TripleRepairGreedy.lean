import MMS.RankedInput

open scoped BigOperators

namespace MMS.Rounding

variable {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G]

def tripleLoad (load : G → ℕ) (B : Finset G) : ℕ := ∑ g ∈ B, load g

/-- Given a partition into candidate triples, the number of
choices meeting a twice-used good is at most the number of such
goods. Disjointness of the triples provides the injection. -/
theorem busy_triple_count (B : J → Finset G) (load : G → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ((Finset.univ : Finset J).filter (fun j => ∃ g ∈ B j, load g=2)).card ≤
      ((Finset.univ : Finset G).filter (fun g => load g=2)).card := by
  classical
  let bad := (Finset.univ : Finset J).filter (fun j => ∃ g ∈ B j, load g=2)
  let busy := (Finset.univ : Finset G).filter (fun g => load g=2)
  let f (j : bad) : busy :=
    ⟨Classical.choose (Finset.mem_filter.mp j.property).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Classical.choose_spec
        (Finset.mem_filter.mp j.property).2).2⟩⟩
  have hInj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    have h₁ := (Classical.choose_spec (Finset.mem_filter.mp i.property).2).1
    have h₂ := (Classical.choose_spec (Finset.mem_filter.mp j.property).2).1
    have hf : (f i).val=(f j).val := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (hDis hn) h₁ (hf.symm ▸ h₂)
  simpa [bad,busy] using Fintype.card_le_of_injective f hInj

/-- An exact load inequality gives a triple that adds at most c
copies while using no twice-used original. This allows a short
population to be handled without linear rounding whenever the
count of busy goods stays within the bound. -/
theorem choose_low_load_triple (B : J → Finset G) (load : G → ℕ) (c : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hCover : ∀ g, ∃ j, g ∈ B j)
    (hRoom : (∑ g, load g)+(c-1)*((Finset.univ : Finset G).filter
      (fun g => load g=2)).card < (c+1)*Fintype.card J) :
    ∃ j, (∀ g ∈ B j, load g≠2) ∧ tripleLoad load (B j)≤c := by
  classical
  by_contra hn
  push_neg at hn
  let bad := (Finset.univ : Finset J).filter (fun j => ∃ g ∈ B j, load g=2)
  let good := (Finset.univ : Finset J).filter (fun j => ∀ g ∈ B j, load g≠2)
  have hD : Disjoint bad good := Finset.disjoint_left.mpr (by
    intro j hj hj'
    obtain ⟨g,hg,hLoad⟩ := (Finset.mem_filter.mp hj).2
    exact (Finset.mem_filter.mp hj').2 g hg hLoad)
  have hu : bad ∪ good=Finset.univ := by
    ext j
    by_cases h : ∃ g ∈ B j, load g=2
    · simp [bad,good,h]
    · have hh : ∀ g ∈ B j, load g≠2 := fun g hg he => h ⟨g,hg,he⟩
      simp [bad,good,h,hh]
  have hCards : bad.card+good.card=Fintype.card J := by
    rw [← Finset.card_union_of_disjoint hD,hu,Finset.card_univ]
  have hBad (j : J) (hj : j ∈ bad) : 2≤tripleLoad load (B j) := by
    obtain ⟨g,hg,hL⟩ := (Finset.mem_filter.mp hj).2
    have h := Finset.single_le_sum (f := load) (fun _ _ => Nat.zero_le _) hg
    rwa [hL] at h
  have hGood (j : J) (hj : j ∈ good) : c+1≤tripleLoad load (B j) :=
    Nat.succ_le_of_lt (hn j (Finset.mem_filter.mp hj).2)
  have hBoth : 2*bad.card+(c+1)*good.card≤∑ g, load g := by
    have h₁ : 2*bad.card≤∑ j ∈ bad, tripleLoad load (B j) := by
      simpa [mul_comm] using Finset.sum_le_sum hBad
    have h₂ : (c+1)*good.card≤∑ j ∈ good, tripleLoad load (B j) := by
      simpa [mul_comm] using Finset.sum_le_sum hGood
    have hAll : (Finset.univ : Finset J).biUnion B=Finset.univ := by
      ext g
      obtain ⟨j,hj⟩ := hCover g
      exact ⟨fun _ => Finset.mem_univ _,fun _ => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩⟩
    have hSum : (∑ j ∈ bad, tripleLoad load (B j))+
        (∑ j ∈ good, tripleLoad load (B j))=∑ g, load g := by
      rw [← Finset.sum_union hD,hu]
      unfold tripleLoad
      rw [← Finset.sum_biUnion,hAll]
      exact fun i _ j _ he => hDis he
    omega
  have hBusy := busy_triple_count B load hDis
  change bad.card ≤ _ at hBusy
  cases c with
  | zero =>
    simp only [zero_tsub,zero_mul,add_zero,zero_add,one_mul] at hRoom
    simp only [zero_add,one_mul] at hBoth
    omega
  | succ c =>
    have hA : (c+1+1)*Fintype.card J =
        2*bad.card+(c+1+1)*good.card+c*bad.card := by rw [← hCards]; ring
    have hB := Nat.mul_le_mul_left c hBusy
    simp only [Nat.succ_sub_one] at hRoom
    rw [hA] at hRoom
    omega

/-- An admissible greedy choice raises the count of twice-used
goods by at most the number of copies it adds. -/
theorem doubled_goods_after_triple (load : G → ℕ) (B : Finset G)
    (hLoad : ∀ g, load g≤2) (hFresh : ∀ g ∈ B, load g≠2) :
    let next (g : G) := load g+if g ∈ B then 1 else 0
    (∀ g, next g≤2) ∧
      ((Finset.univ : Finset G).filter (fun g => next g=2)).card ≤
        ((Finset.univ : Finset G).filter (fun g => load g=2)).card+tripleLoad load B := by
  classical
  let next (g : G) := load g+if g ∈ B then 1 else 0
  let old := (Finset.univ : Finset G).filter (fun g => load g=2)
  let new := B.filter (fun g => load g=1)
  have hUnion : (Finset.univ.filter (fun g => next g=2)) ⊆ old ∪ new := by
    intro g hg
    have h := (Finset.mem_filter.mp hg).2
    by_cases hB : g ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB,by simp [next,hB] at h; omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [next,hB] using h⟩)
  have hNew : new.card≤tripleLoad load B := by
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum (fun g hg => by have h := (Finset.mem_filter.mp hg).2; omega)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  refine ⟨fun g => ?_,?_⟩
  · by_cases hB : g ∈ B
    · have h := hFresh g hB
      have hL := hLoad g
      simp [next,hB]
      omega
    · simpa [next,hB] using hLoad g
  · exact (Finset.card_le_card hUnion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hNew _))

end MMS.Rounding
