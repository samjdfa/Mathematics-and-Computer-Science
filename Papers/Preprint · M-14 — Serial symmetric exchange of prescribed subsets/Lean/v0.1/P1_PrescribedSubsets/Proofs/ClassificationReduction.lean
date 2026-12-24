import P1_PrescribedSubsets.Proofs.CoverSearch

/-! Assemble the executable certificate and transport its conclusion to
the matroid. The finite successful-cover assertion has its own statement. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule Matroid Coordinates Represented Cut Serial

variable {E : Type} {X : Set E}

def fourSquare : Fin 16 ≃ Fin 4 × Fin 4 where
  toFun i := (⟨i.val/4,by have := i.isLt; omega⟩,⟨i.val%4,by omega⟩)
  invFun ij := ⟨4*ij.1.val+ij.2.val,by have := ij.1.isLt; have := ij.2.isLt; omega⟩
  left_inv i := by apply Fin.ext; have := i.isLt; simp only; omega
  right_inv ij := by
    rcases ij with ⟨i,j⟩
    apply Prod.ext <;> apply Fin.ext <;> have := i.isLt <;> have := j.isLt <;> simp only <;> omega

def templateSet [DecidableEq (Pair X)] (a : Fin 4 ≃ X) : Finset (Pair X) :=
  (template.map fun p => (fun j => p.1 (a.symm j), fun j => p.2 (a.symm j))).toFinset

/-- Representatives of the six placements of the unique weight-two
vector of the canonical plane. -/
def templatePlacements [DecidableEq (Fin 4)] (a : Fin 4 ≃ X) : List (Fin 4 ≃ X) :=
  [a, (Equiv.swap 2 0).trans a, (Equiv.swap 2 1).trans a,
    (Equiv.swap 3 0).trans a, (Equiv.swap 3 1).trans a,
    ((Equiv.swap 2 0).trans (Equiv.swap 3 1)).trans a]

def nonzeroUniverse [Fintype X] [DecidableEq X] [DecidableEq (Pair X)] : Finset (Pair X) :=
  Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0

theorem nonzeroUniverse_coe [Fintype X] [DecidableEq X] [DecidableEq (Pair X)] :
    ((↑nonzeroUniverse : Set (Pair X))) = nonzero X := by
  ext p
  change p ∈ nonzeroUniverse ↔ _
  simp [nonzeroUniverse,nonzero]

def classificationRounds [Fintype X] [DecidableEq X] [DecidableEq (Pair X)]
    (a : Fin 4 ≃ X) (k : ℕ) : FiniteFamily X :=
  (finitePrune (fourSquare.trans (a.prodCongr a)) completesTest nonzeroUniverse)^[k]
    (initialFinite nonzeroUniverse)

def survivorsIn [Fintype X] [DecidableEq X] [DecidableEq (Pair X)]
    (R : FiniteFamily X) : Finset (Pair X) :=
  nonzeroUniverse.filter fun p => {p} ∈ R

def canonicalCoverCheck [Fintype X] [DecidableEq X] [DecidableEq (Pair X)]
    (a : Fin 4 ≃ X) (k : ℕ) : Bool :=
  let R := classificationRounds a k
  coverSearch (fourSquare.trans (a.prodCongr a))
    ((templatePlacements a).map templateSet) R ∅ (survivorsIn R).toList

theorem support_inside_some_template [Fintype E] [Fintype X] [DecidableEq X]
    [DecidableEq (Pair X)] {a : Fin 4 ≃ X} {k : ℕ} (hcheck : canonicalCoverCheck a k = true)
    {H : Set (Pair X)} (hH : candidate H) :
    ∃ b : Fin 4 ≃ X, H ⊆ (↑(templateSet b) : Set (Pair X)) := by
  classical
  let R := classificationRounds a k
  have hr : Run X (asFamily R) :=
    finiteRounds_run (fourSquare.trans (a.prodCongr a)) completesTest completesTest_iff
      nonzeroUniverse nonzeroUniverse_coe k
  let S := H.toFinset
  have hS : (↑S : Set (Pair X)) = H := Set.coe_toFinset _
  have hclique : cliqueFinite R S := (cliqueFinite_iff R S).mpr (hS.symm ▸ clique_of_run hH hr)
  have hsub : S ⊆ survivorsIn R := by
    intro p hp
    have hu : p ∈ nonzeroUniverse := by
      change p ∈ (↑nonzeroUniverse : Set (Pair X))
      rw [nonzeroUniverse_coe]
      exact hH.1 (hS ▸ hp)
    have hs : ({p} : Finset (Pair X)) ∈ R := by simpa using hclique p hp p hp
    exact Finset.mem_filter.mpr ⟨hu,hs⟩
  have hspan : delta X ∈ span F (outer '' (↑S : Set (Pair X))) := hS.symm ▸ hH.2.1
  obtain ⟨M,hM,hSM⟩ :=
    spanning_clique_inside_template (fourSquare.trans (a.prodCongr a))
      ((templatePlacements a).map templateSet) R (survivorsIn R) hcheck S hclique hspan hsub
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hM
  exact ⟨b,hS ▸ Finset.coe_subset.mpr hSM⟩

variable {V : Type} [Fintype E] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {v : E → V} {A B : Set E} {f g : E → V →ₗ[F] F}

theorem readSupport_template_of_subset [DecidableEq (Pair X)] (a : Fin 4 ≃ X)
    (h : support v f g A B X ⊆ (↑(templateSet a) : Set (Pair X))) :
    ∀ p ∈ readSupport v f g (fun i => (a i).val) A B, p ∈ template := by
  rintro p ⟨b,hb,rfl,hu,hv⟩
  have hnp : pairOf v f g X b ∈ nonzero X := by
    refine ⟨⟨mem_univ _,?_⟩,⟨mem_univ _,?_⟩⟩
    · intro hz
      apply hu
      funext j
      exact congrFun (mem_singleton_iff.mp hz) (a j)
    · intro hz
      apply hv
      funext j
      exact congrFun (mem_singleton_iff.mp hz) (a j)
  have hm := h ⟨⟨b,hb,rfl⟩,hnp⟩
  obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hp : readType v f g (fun i => (a i).val) b = w := by
    apply Prod.ext
    · funext i
      have h := congrFun (congrArg Prod.fst he) (a i)
      simpa only [a.symm_apply_apply] using h.symm
    · funext i
      have h := congrFun (congrArg Prod.snd he) (a i)
      simpa only [a.symm_apply_apply] using h.symm
  exact hp.symm ▸ hw

/-- The exact necessity conclusion of Appendix A from the one finite
Boolean assertion. Sufficiency is `separated_of_template`. -/
theorem template_from_successful_scan [Fintype X] [DecidableEq X] [DecidableEq (Pair X)]
    (a : Fin 4 ≃ X) {k : ℕ} (check : canonicalCoverCheck a k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B)
    (h : ¬ OrderedExchange (VM F v) A B X) :
    ∃ b : Fin 4 ≃ X,
      ∀ p ∈ readSupport v f g (fun i => (b i).val) A B, p ∈ template := by
  have hc : X.ncard = 4 := by rw [← Nat.card_coe_set_eq, ← Nat.card_congr a]; simp
  obtain ⟨b,hb'⟩ := support_inside_some_template check (failure_candidate ha hb hf hg hx hc h)
  exact ⟨b,readSupport_template_of_subset b hb'⟩

theorem at_most_five_from_successful_scan [Fintype X] [DecidableEq X] [DecidableEq (Pair X)]
    (a : Fin 4 ≃ X) {k : ℕ} (check : canonicalCoverCheck a k = true)
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B) (hx : X ⊆ A \ B) :
    ∃ n ≤ 5, ∃ Y ⊆ B \ A, Walk (VM F v) A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X) := by
  classical
  by_cases he : OrderedExchange (VM F v) A B X
  · obtain ⟨Y,hpath⟩ := (serial_iff_ordered ha hb).mpr he
    have hc : X.ncard = 4 := by rw [← Nat.card_coe_set_eq, ← Nat.card_congr a]; simp
    exact ⟨X.ncard,by omega,Y,(path_subsets hpath).2,fresh_walk ha hb hpath⟩
  · obtain ⟨f,hf⟩ := coords ha
    obtain ⟨g,hg⟩ := coords hb
    obtain ⟨b,hb'⟩ := template_from_successful_scan a check ha hb hf hg hx he
    exact ⟨5,le_rfl,five_of_template ha hb hf hg hx b hb'⟩

end BasisExchange.P1.BinaryTypes.FiveTrades
