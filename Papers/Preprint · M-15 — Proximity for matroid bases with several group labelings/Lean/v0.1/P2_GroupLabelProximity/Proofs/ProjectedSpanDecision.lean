import P2_GroupLabelProximity.Proofs.DeterminantIndex

namespace BasisExchange.P2

open Finset

variable {k n : ℕ}

def generatorCombination (g : Fin k → IntVector n) (c : Fin k → ℤ) : IntVector n :=
  ∑ j, c j • g j

theorem span_range_generatorCombination (g : Fin k → IntVector n) (x : IntVector n) :
    x∈Submodule.span ℤ (Set.range g) ↔ ∃ c, generatorCombination g c=x := by
  constructor
  · intro h
    refine Submodule.span_induction (p := fun v _ => ∃ c, generatorCombination g c=v)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨j,rfl⟩
      refine ⟨fun i => if i=j then 1 else 0,?_⟩
      rw [generatorCombination,Finset.sum_eq_single j]
      · simp
      · intro i _ ne; simp [ne]
      · simp
    · exact ⟨0,by simp [generatorCombination]⟩
    · rintro a b _ _ ⟨s,hs⟩ ⟨t,ht⟩
      refine ⟨s+t,?_⟩
      rw [← hs,← ht]
      simp [generatorCombination,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    · rintro a b _ ⟨s,hs⟩
      refine ⟨a • s,?_⟩
      rw [← hs]
      simp [generatorCombination,Pi.smul_apply,smul_smul,Finset.smul_sum]
  · rintro ⟨c,rfl⟩
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩))

/-- Every multiple of the absolute determinant belongs to the column
lattice. This provides a computable modulus for the projected span test. -/
theorem absDet_smul_mem_lattice (A : IntMatrix n) (v : IntVector n) :
    (A.det.natAbs : ℤ) • v ∈ (latticeMap A).range := by
  have eq : A.mulVec (A.adjugate.mulVec v)=A.det • v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hv : A.det • v∈(latticeMap A).range := ⟨A.adjugate.mulVec v,eq⟩
  rcases le_or_gt 0 A.det with pos | neg
  · have cast : (A.det.natAbs : ℤ)=A.det := by omega
    rwa [cast]
  · have cast : (A.det.natAbs : ℤ)= -A.det := by omega
    rw [cast,neg_smul]
    exact (latticeMap A).range.neg_mem hv

def sameResidues (m : ℕ) (x y : IntVector n) : Prop :=
  ∀ i, x i % (m : ℤ)=y i % (m : ℤ)

/-- Residues lift to an integral difference with a known coefficient
vector. The formula also holds when the determinant is negative. -/
theorem sameResidues_difference (m : ℕ) (x y : IntVector n) (h : sameResidues m x y) :
    x-y=(m : ℤ) • (fun i => x i/(m : ℤ)-y i/(m : ℤ)) := by
  funext i
  change x i-y i=(m : ℤ)*(x i/(m : ℤ)-y i/(m : ℤ))
  rw [mul_sub]
  have a := Int.emod_add_ediv (x i) (m : ℤ)
  have b := Int.emod_add_ediv (y i) (m : ℤ)
  rw [h i] at a
  omega

def projectedSpanTest (A : IntMatrix n) (g : Fin k → IntVector n) (x : IntVector n) : Bool :=
  decide (∃ c : Fin k → Fin A.det.natAbs,
    ∀ i, x i % (A.det.natAbs : ℤ)=
      generatorCombination g (fun j => (c j).val) i % (A.det.natAbs : ℤ))

/-- A finite modular search tests integer membership in the projected
span itself. A successful residue certificate lifts through the adjugate;
reducing each genuine coefficient supplies a certificate in the search. -/
theorem projectedSpanTest_correct (A : IntMatrix n) (g : Fin k → IntVector n) (x : IntVector n)
    (nonzero : A.det≠0) (inside : (latticeMap A).range≤Submodule.span ℤ (Set.range g)) :
    projectedSpanTest A g x=true ↔ x∈Submodule.span ℤ (Set.range g) := by
  let m := A.det.natAbs
  have mp : 0<(m : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr nonzero
  unfold projectedSpanTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc⟩
    let y : IntVector n := generatorCombination g (fun j => (c j).val)
    have yy : y∈Submodule.span ℤ (Set.range g) :=
      (span_range_generatorCombination g y).mpr ⟨_,rfl⟩
    have difference : x-y=(m : ℤ) • (fun i => x i/(m : ℤ)-y i/(m : ℤ)) :=
      sameResidues_difference m x y hc
    have diff : x-y∈Submodule.span ℤ (Set.range g) := difference.symm ▸ inside (absDet_smul_mem_lattice A _)
    simpa only [sub_add_cancel] using Submodule.add_mem _ diff yy
  · intro hx
    obtain ⟨c,eq⟩ := (span_range_generatorCombination g x).mp hx
    let r (j : Fin k) : Fin m := ⟨(c j % (m : ℤ)).toNat,by
      have low := Int.emod_nonneg (c j) (ne_of_gt mp)
      have high := Int.emod_lt_of_pos (c j) mp
      exact_mod_cast (show ((c j % (m : ℤ)).toNat : ℤ)<m by rwa [Int.toNat_of_nonneg low])⟩
    have cast (j : Fin k) : ((r j).val : ℤ)=c j % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt mp))
    let y := generatorCombination g (fun j => (r j).val)
    let v := generatorCombination g (fun j => c j/(m : ℤ))
    have cv : x=y+(m : ℤ) • v := by
      rw [← eq]
      unfold y v generatorCombination
      rw [Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,← add_smul,cast,Int.emod_add_ediv]
    refine ⟨r,?_⟩
    intro i
    change x i%(m : ℤ)=y i%(m : ℤ)
    rw [cv]
    change (y i+(m : ℤ)*v i)%(m : ℤ)=y i%(m : ℤ)
    rw [Int.add_emod]
    simp [Int.mul_emod]

end BasisExchange.P2
