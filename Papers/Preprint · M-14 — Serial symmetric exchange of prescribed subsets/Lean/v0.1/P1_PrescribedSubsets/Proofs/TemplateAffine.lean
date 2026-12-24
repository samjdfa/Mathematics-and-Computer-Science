import P1_PrescribedSubsets.Proofs.ClassificationReduction

namespace BasisExchange.P1.BinaryTypes.FiveTrades

open scoped BigOperators

def templateAt (i : Fin 17) : Type4 :=
  template[i.val]'(by simpa [template] using i.isLt)

private theorem templateAt_injective : Function.Injective templateAt := by decide +kernel

def templateEmbedding : Fin 17 ↪ Type4 := ⟨templateAt,templateAt_injective⟩

theorem templateIndexed : Finset.univ.map templateEmbedding = template.toFinset := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · intro ht
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    exact Finset.mem_map.mpr ⟨⟨i,by simpa [template] using hi⟩,Finset.mem_univ _,he⟩

def freeIndex : Fin 7 → Fin 17 := ![2,5,6,7,8,12,14]

private def bits (n : ℕ) (m : ℕ) (i : Fin n) : F :=
  if m.testBit i.val then 1 else 0

def templateSum (c : Fin 17 → F) : Entries := ∑ i, c i • entry (templateAt i)

private def particular := bits 17 110091
private def direction (i : Fin 7) := bits 17 (![7,56,73,146,283,6145,24577] i)

def affineCoeffs (x : Fin 7 → F) : Fin 17 → F :=
  particular + ∑ i, x i • direction i

private def pivotDual (j : Fin 17) (A : Entries) : F :=
  ∑ i : Fin 16, bits 16 (![4865,1024,0,32,33,0,0,0,0,34,17,4353,0,1792,0,7,11] j) i *
    A (fourSquare i)

private theorem templateSum_add (a b : Fin 17 → F) :
    templateSum (a+b) = templateSum a+templateSum b := by
  simp only [templateSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem templateSum_sub (a b : Fin 17 → F) :
    templateSum (a-b) = templateSum a-templateSum b := by
  simp only [templateSum,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem templateSum_smul (a : F) (b : Fin 17 → F) :
    templateSum (a • b) = a • templateSum b := by
  simp [templateSum,Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

private theorem templateSum_sum {T : Type} [Fintype T] (b : T → Fin 17 → F) :
    templateSum (∑ i, b i) = ∑ i, templateSum (b i) := by
  simp only [templateSum,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem particular_ok : templateSum particular = identity := by decide
private theorem direction_ok (i : Fin 7) : templateSum (direction i) = 0 := by
  fin_cases i <;> decide
private theorem particular_free (i : Fin 7) : particular (freeIndex i) = 0 := by
  fin_cases i <;> decide
private theorem direction_free (i j : Fin 7) :
    direction i (freeIndex j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem affineCoeffs_sum (x : Fin 7 → F) : templateSum (affineCoeffs x) = identity := by
  simp [affineCoeffs,templateSum_add,templateSum_sum,templateSum_smul,particular_ok,direction_ok]

theorem affineCoeffs_free (x : Fin 7 → F) (i : Fin 7) :
    affineCoeffs x (freeIndex i) = x i := by
  simp [affineCoeffs,particular_free,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,direction_free,mul_ite]

private theorem dual_test (i j : Fin 17) (hi : i ∉ Set.range freeIndex)
    (hj : j ∉ Set.range freeIndex) :
    pivotDual i (entry (templateAt j)) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hi ⟨0,by decide⟩).elim
    | exact (hi ⟨1,by decide⟩).elim
    | exact (hi ⟨2,by decide⟩).elim
    | exact (hi ⟨3,by decide⟩).elim
    | exact (hi ⟨4,by decide⟩).elim
    | exact (hi ⟨5,by decide⟩).elim
    | exact (hi ⟨6,by decide⟩).elim
    | exact (hj ⟨0,by decide⟩).elim
    | exact (hj ⟨1,by decide⟩).elim
    | exact (hj ⟨2,by decide⟩).elim
    | exact (hj ⟨3,by decide⟩).elim
    | exact (hj ⟨4,by decide⟩).elim
    | exact (hj ⟨5,by decide⟩).elim
    | exact (hj ⟨6,by decide⟩).elim
    | decide

private theorem dual_apply_sum (j : Fin 17) (c : Fin 17 → F) :
    pivotDual j (templateSum c) = ∑ i, c i * pivotDual j (entry (templateAt i)) := by
  simp only [pivotDual,templateSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem affineCoeffs_complete (c : Fin 17 → F) (hc : templateSum c = identity) :
    affineCoeffs (c ∘ freeIndex) = c := by
  let d := c-affineCoeffs (c ∘ freeIndex)
  have hd : templateSum d = 0 := by
    rw [d,templateSum_sub,hc,affineCoeffs_sum,sub_self]
  have hfree (i : Fin 7) : d (freeIndex i) = 0 := by
    rw [show d (freeIndex i) = c (freeIndex i)-affineCoeffs (c ∘ freeIndex) (freeIndex i) from rfl,
      affineCoeffs_free,Function.comp_apply,sub_self]
  have hzero (j : Fin 17) : d j = 0 := by
    by_cases hj : j ∈ Set.range freeIndex
    · obtain ⟨i,rfl⟩ := hj
      exact hfree i
    have h := dual_apply_sum j d
    rw [hd,show pivotDual j 0 = 0 by simp [pivotDual]] at h
    have he (i : Fin 17) :
        d i * pivotDual j (entry (templateAt i)) = if j = i then d j else 0 := by
      by_cases hi : i ∈ Set.range freeIndex
      · obtain ⟨k,rfl⟩ := hi
        have hne : j ≠ freeIndex k := fun e => hj ⟨k,e.symm⟩
        simp [hfree,hne]
      · simp only [dual_test j i hj hi,mul_ite,mul_one,mul_zero]
        split_ifs with h <;> simp_all
    simpa only [he,Finset.sum_ite_eq,Finset.mem_univ,if_true] using h.symm
  exact (sub_eq_zero.mp (funext hzero)).symm

def coefficientSupport (c : Fin 17 → F) : Finset Type4 :=
  (Finset.univ.filter fun i => c i ≠ 0).map templateEmbedding

theorem coefficientSupport_sum (c : Fin 17 → F) :
    (∑ p ∈ coefficientSupport c, entry p) = templateSum c := by
  rw [coefficientSupport,Finset.sum_map,Finset.sum_filter,templateSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = 0
  · simp [h]
  · have h₁ := (binary_nonzero_iff_one _).mp h
    simp [h₁,templateEmbedding]

theorem coefficientSupport_injective : Function.Injective coefficientSupport := by
  intro a b h
  have hh := Finset.map_injective templateEmbedding h
  funext i
  have hi : (a i ≠ 0) ↔ (b i ≠ 0) := by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (show i ∈ Finset.univ.filter (fun j => a j ≠ 0) ↔
        i ∈ Finset.univ.filter (fun j => b j ≠ 0) by rw [hh])
  by_cases hz : a i = 0
  · have he : b i = 0 := by by_contra hne; exact (hi.mpr hne) hz
    rw [hz,he]
  · rw [(binary_nonzero_iff_one _).mp hz,(binary_nonzero_iff_one _).mp (hi.mp hz)]

theorem coefficientSupport_onto (S : Finset Type4) (hS : S ⊆ template.toFinset) :
    ∃ c : Fin 17 → F, coefficientSupport c = S := by
  let c (i : Fin 17) : F := if templateAt i ∈ S then 1 else 0
  refine ⟨c,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    have h := (Finset.mem_filter.mp hi).2
    change (if templateAt i ∈ S then (1 : F) else 0) ≠ 0 at h
    simpa [templateEmbedding] using h
  · intro hp
    have h := hS hp
    rw [← templateIndexed] at h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change (if templateAt i ∈ S then (1 : F) else 0) ≠ 0
      simpa only [templateEmbedding,if_pos hp] using (one_ne_zero : (1 : F) ≠ 0)⟩,rfl⟩

def affineSupports (k : ℕ) : Finset (Finset Type4) :=
  (Finset.univ.filter fun x : Fin 7 → F => (coefficientSupport (affineCoeffs x)).card = k).image
    (coefficientSupport ∘ affineCoeffs)

theorem affineSupports_eq (k : ℕ) :
    affineSupports k = (template.toFinset.powersetCard k).filter
      (fun S => (∑ p ∈ S, entry p) = identity) := by
  ext S
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_ ,(Finset.mem_filter.mp hx).2⟩,?_⟩
    · rw [← templateIndexed]
      exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)
    · exact (coefficientSupport_sum _).trans (affineCoeffs_sum x)
  · intro h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨hsub,hk⟩ := Finset.mem_powersetCard.mp h₁
    obtain ⟨c,rfl⟩ := coefficientSupport_onto S hsub
    rw [coefficientSupport_sum] at h₂
    refine Finset.mem_image.mpr ⟨c ∘ freeIndex,?_ ,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [affineCoeffs_complete c h₂,hk]⟩
    · exact congrArg coefficientSupport (affineCoeffs_complete c h₂)

theorem affineSupports_card (k : ℕ) :
    (affineSupports k).card =
      (Finset.univ.filter fun x : Fin 7 → F => (coefficientSupport (affineCoeffs x)).card = k).card := by
  apply Finset.card_image_of_injective
  intro x y h
  have he := coefficientSupport_injective h
  funext i
  simpa only [affineCoeffs_free] using congrFun he (freeIndex i)

end BasisExchange.P1.BinaryTypes.FiveTrades
