import RB_RandomBases.Proofs.ResidualAlgorithm
import RB_RandomBases.Proofs.GreedyRule
import RB_RandomBases.Proofs.TailConditioning

namespace BasisExchange.RB

open Set Submodule
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] {k : ℕ}

structure BottomState (k : ℕ) (K : Type) where
  chosen : List (Fin k)
  residual : Matrix (Fin k) (Fin k) K
  work : ℕ

def BottomState.start (M : Matrix (Fin k) (Fin k) K) : BottomState k K := ⟨[], M, 0⟩

def BottomState.live (s : BottomState k K) : Finset (Fin k) :=
  Finset.univ.filter fun i => s.chosen.length < i.val

def BottomState.pivot (s : BottomState k K) (p j : Fin k) : BottomState k K :=
  ⟨s.chosen ++ [j], eagerEliminate s.residual p j s.live,
    s.work + s.live.card * (1 + 2*k)⟩

def bottomChoices [DecidableEq K] (s : BottomState k K) (p : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j => s.residual p j ≠ 0

/-- The input matrix is indexed from the last manuscript row upwards. -/
def eagerBottom [DecidableEq K] : ℕ → BottomState k K → Option (BottomState k K)
  | 0, s => if s.chosen.length = k then some s else none
  | fuel+1, s =>
    if h : s.chosen.length < k then
      let p : Fin k := ⟨s.chosen.length,h⟩
      (firstLabel (bottomChoices s p)).bind fun j => eagerBottom fuel (s.pivot p j)
    else if s.chosen.length = k then some s else none

section Proofs
noncomputable section

def BottomState.valid (M : Matrix (Fin k) (Fin k) K) (s : BottomState k K) : Prop :=
  s.chosen.Nodup ∧ ∃ hk : s.chosen.length ≤ k,
    (∀ t (ht : t ≤ s.chosen.length),
      Function.Injective (selectedRowMap M (s.chosen.take t) (by simpa [List.length_take,ht] using ht.trans hk))) ∧
    ∀ i : Fin k, s.chosen.length ≤ i.val →
      IsResidual (↑s.chosen.toFinset : Set (Fin k)) (selectedRowSpan M s.chosen hk)
        (M i) (s.residual i)

theorem BottomState.start_valid (M : Matrix (Fin k) (Fin k) K) : (start M).valid M := by
  refine ⟨by simp [start],by simp [start],?_,?_⟩
  · intro t ht
    have he : t = 0 := by simpa [start] using ht
    subst t
    exact fun _ _ _ => Subsingleton.elim _ _
  · intro i _
    exact ⟨by simp [start],by simp [start]⟩

private theorem prefix_lt_take_append {α : Type} (c : List α) (a : α)
    (t : ℕ) (ht : t ≤ c.length) : (c ++ [a]).take t = c.take t := by
  induction c generalizing t with
  | nil => have : t = 0 := Nat.eq_zero_of_le_zero ht; subst t; rfl
  | cons x c ih =>
    cases t with
    | zero => rfl
    | succ t => simp [ih t (by simpa using ht)]

private theorem row_next_not_span (M : Matrix (Fin k) (Fin k) K)
    (hinj : Function.Injective (synthRows M)) (c : List (Fin k)) (ht : c.length+1 ≤ k) :
    M (stepRow c ht) ∉ selectedRowSpan M c (by omega) := by
  classical
  intro hm
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).mp hm
  have ha' : synthRows (sourceRows M (by omega : c.length ≤ k)) a = M (stepRow c ht) := ha
  let E (u : Rows (Fin c.length) K) : Rows (Fin k) K :=
    fun i => if hi : i.val < c.length then u ⟨i.val,hi⟩ else 0
  let e : Fin c.length ↪ Fin k :=
    ⟨fun i => rowPrefixEquiv (by omega : c.length ≤ k) (.inl i),
      fun i j h => Fin.ext (congrArg Fin.val h)⟩
  have hsum : synthRows M (E a) = synthRows (sourceRows M (by omega : c.length ≤ k)) a := by
    rw [synthRows_apply,synthRows_apply]
    calc
      _ = ∑ i ∈ Finset.univ.map e, E a i • M i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have h' : ¬ i.val < c.length := fun h => hi
          (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
        simp [E,h']
      _ = _ := by rw [Finset.sum_map]; simp [e,E,sourceRows,rowPrefix_left]
  have hu : synthRows M (unitRow (stepRow c ht)) = M (stepRow c ht) := by
    simp [synthRows_apply,unitRow,ite_smul]
  have he := congrFun (hinj (hsum.trans (ha'.trans hu.symm))) (stepRow c ht)
  simpa [E,stepRow,unitRow] using he

theorem bottomChoices_nonempty [DecidableEq K] (M : Matrix (Fin k) (Fin k) K)
    (hinj : Function.Injective (synthRows M)) (s : BottomState k K) (hs : s.valid M)
    (ht : s.chosen.length+1 ≤ k) : (bottomChoices s (stepRow s.chosen ht)).Nonempty := by
  obtain ⟨_,hk,_,hr⟩ := hs
  by_contra h
  have hzero : s.residual (stepRow s.chosen ht) = 0 := by
    funext j
    by_contra hne
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
  have hmem := (hr (stepRow s.chosen ht) le_rfl).1
  rw [hzero,sub_zero] at hmem
  exact row_next_not_span M hinj s.chosen ht hmem

private theorem selected_after_pivot (M : Matrix (Fin k) (Fin k) K)
    (hinj : Function.Injective (synthRows M)) (c : List (Fin k)) (ht : c.length+1 ≤ k)
    (hOld : Function.Injective (selectedRowMap M c (by omega))) (j : Fin k)
    (pivot : Rows (Fin k) K) (hr : IsResidual (↑c.toFinset : Set (Fin k))
      (selectedRowSpan M c (by omega)) (M (stepRow c ht)) pivot) (hj : pivot j ≠ 0) :
    Function.Injective (selectedRowMap M (c ++ [j]) (by simpa using ht)) := by
  classical
  let next := c ++ [j]
  have hn : next.length ≤ k := by simpa [next] using ht
  have hp := selected_nondegenerate_insert (↑c.toFinset : Set (Fin k))
    (selectedRowSpan M c (by omega)) (selectedRowSpan_nondegenerate M c _ hOld)
    pivot (M (stepRow c ht)) j hr hj
  have hnondeg : ∀ v ∈ selectedRowSpan M next hn,
      (∀ l ∈ (↑next.toFinset : Set (Fin k)), v l = 0) → v = 0 := by
    have he : (↑next.toFinset : Set (Fin k)) = insert j (↑c.toFinset : Set (Fin k)) := by
      ext l
      simp [next,List.toFinset_append,or_comm]
    rw [he,selectedRowSpan_append M c ht j]
    exact hp
  have hsynth : Function.Injective (synthRows (sourceRows M hn)) := by
    let e : Fin next.length ↪ Fin k :=
      ⟨fun i => rowPrefixEquiv hn (.inl i),fun i j h => Fin.ext (congrArg Fin.val h)⟩
    let extend (x : Rows (Fin next.length) K) : Rows (Fin k) K :=
      fun i => if hi : i.val < next.length then x ⟨i.val,hi⟩ else 0
    have hE (x : Rows (Fin next.length) K) :
        synthRows M (extend x) = synthRows (sourceRows M hn) x := by
      rw [synthRows_apply,synthRows_apply]
      calc
        _ = ∑ i ∈ Finset.univ.map e, extend x i • M i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          have h' : ¬ i.val < next.length := fun h => hi
            (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
          simp [extend,h']
        _ = _ := by rw [Finset.sum_map]; simp [e,extend,sourceRows,rowPrefix_left]
    intro u v huv
    have h := hinj ((hE u).trans (huv.trans (hE v).symm))
    funext i
    simpa [extend,i.isLt] using congrFun h (e i)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  apply hsynth
  rw [map_zero]
  apply hnondeg
  · exact (mem_span_range_iff_exists_fun K).mpr ⟨u,rfl⟩
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hl)
    rw [← synth_select_eq] at hu
    exact congrFun hu ⟨i,hi⟩

theorem BottomState.pivot_valid [DecidableEq K] (M : Matrix (Fin k) (Fin k) K)
    (hinj : Function.Injective (synthRows M)) (s : BottomState k K) (hs : s.valid M)
    (ht : s.chosen.length+1 ≤ k) {j : Fin k}
    (hj : j ∈ bottomChoices s (stepRow s.chosen ht)) :
    (s.pivot (stepRow s.chosen ht) j).valid M := by
  classical
  obtain ⟨hnodup,hk,hminor,hr⟩ := hs
  have hnz := (Finset.mem_filter.mp hj).2
  have hrp := hr (stepRow s.chosen ht) le_rfl
  have hnew : j ∉ s.chosen := fun hh => hnz (hrp.2 j (List.mem_toFinset.mpr hh))
  have hold : Function.Injective (selectedRowMap M s.chosen hk) := by
    simpa using hminor s.chosen.length le_rfl
  refine ⟨by simp [pivot,List.nodup_append,hnodup,hnew],by simpa [pivot] using ht,?_,?_⟩
  · intro t htt
    by_cases h : t ≤ s.chosen.length
    · simpa only [pivot,prefix_lt_take_append _ _ _ h] using hminor t h
    · have he : t = (s.chosen ++ [j]).length := by simp [pivot] at htt; simp; omega
      simpa [pivot,he] using selected_after_pivot M hinj s.chosen ht hold j _ hrp hnz
  · intro i hi
    have hi' : s.chosen.length < i.val := by simp [pivot] at hi; omega
    apply eagerEliminate_residual M s.residual s.chosen ht j s.live hnz _ i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hrp
    · exact hr z (Nat.le_of_lt (Finset.mem_filter.mp hz).2)

theorem eagerBottom_completes [DecidableEq K] (M : Matrix (Fin k) (Fin k) K)
    (hinj : Function.Injective (synthRows M)) (s : BottomState k K) (hs : s.valid M)
    (fuel : ℕ) (hf : k ≤ s.chosen.length + fuel) :
    ∃ out, eagerBottom fuel s = some out ∧ out.valid M ∧ out.chosen.length = k ∧
      out.work ≤ s.work + fuel * (k * (1+2*k)) := by
  induction fuel generalizing s with
  | zero =>
    have he : s.chosen.length = k := by obtain ⟨hs',_⟩ := hs.2; omega
    exact ⟨s,by simp [eagerBottom,he],hs,he,by simp⟩
  | succ fuel ih =>
    by_cases ht : s.chosen.length < k
    · let p := stepRow s.chosen (by omega : s.chosen.length+1 ≤ k)
      have hn := bottomChoices_nonempty M hinj s hs (by omega : s.chosen.length+1 ≤ k)
      cases hh : firstLabel (bottomChoices s p) with
      | none => exact (hn.ne_empty ((firstLabel_none _).mp hh)).elim
      | some j =>
        have hNext := BottomState.pivot_valid M hinj s hs (by omega : s.chosen.length+1 ≤ k)
          (firstLabel_mem hh)
        obtain ⟨out,hout,hv,hl,hw⟩ := ih (s.pivot p j) hNext (by simp [BottomState.pivot]; omega)
        refine ⟨out,by simpa [eagerBottom,ht,p,stepRow,hh] using hout,hv,hl,?_⟩
        have hc : s.live.card ≤ k := by simpa using Finset.card_le_univ s.live
        have hm := Nat.mul_le_mul_right (1+2*k) hc
        simp only [BottomState.pivot] at hw
        rw [Nat.succ_mul]
        omega
    · have he : s.chosen.length = k := by obtain ⟨hs',_⟩ := hs.2; omega
      exact ⟨s,by simp [eagerBottom,ht,he],hs,he,Nat.le_add_right _ _⟩

theorem bottom_ordered_prefix (M : Matrix (Fin k) (Fin k) K) (out : BottomState k K)
    (hv : out.valid M) (hl : out.chosen.length = k) :
    OrderedPrefix (fun j i => M i j) le_rfl
      (fun i : Fin k => out.chosen.get (Fin.cast hl.symm i)) := by
  obtain ⟨hnodup,hk,hminor,_⟩ := hv
  refine ⟨?_,?_⟩
  · intro i j h
    have he := (List.nodup_iff_injective_get.mp hnodup) h
    exact Fin.ext (congrArg Fin.val he)
  · intro t ht
    let c := out.chosen.take t
    have ht' : t ≤ out.chosen.length := by omega
    have hc : c.length = t := by simp [c,List.length_take,ht']
    let e := LinearEquiv.funCongrLeft K K (finCongr hc)
    let D := coordinateTranspose (fun j : Fin t => fun i : Fin t =>
      M (prefixIndex ht i) (out.chosen.get (Fin.cast hl.symm (prefixIndex ht j))))
    have hD : (D : Rows (Fin t) K →ₗ[K] Rows (Fin t) K) =
        e.toLinearMap.comp ((selectedRowMap M c (by omega)).comp e.symm.toLinearMap) := by
      ext v j
      simp [D,e,coordinateTranspose,rowFunctional_apply,selectedRowMap,synthRows_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← (finCongr hc).sum_comp,
        c,List.getElem_take,prefixIndex,rowPrefix_left,mul_comm]
    have hi : Function.Injective D := by
      rw [hD]
      exact e.injective.comp ((hminor t ht').comp e.symm.injective)
    have hs := (columns_surjective_iff_transpose_injective _).mpr hi
    exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

/-- The eager backwards elimination computes all nested cuts with at most
one division per updated row and two operations per row entry. -/
theorem eager_bottom_order [DecidableEq K] (M : Matrix (Fin k) (Fin k) K)
    (h : Function.Surjective (synthRows (fun j i => M i j))) :
    ∃ out, eagerBottom k (BottomState.start M) = some out ∧
      out.work ≤ k^2+2*k^3 ∧ ∃ hl : out.chosen.length = k,
      OrderedPrefix (fun j i => M i j) le_rfl (fun i => out.chosen.get (Fin.cast hl.symm i)) := by
  have he : synthRows M = coordinateTranspose (fun j i => M i j) := by
    ext u j
    simp [synthRows_apply,coordinateTranspose,rowFunctional_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  have hinj : Function.Injective (synthRows M) :=
    he.symm ▸ (columns_surjective_iff_transpose_injective (fun j i => M i j)).mp h
  obtain ⟨out,hr,hv,hl,hw⟩ := eagerBottom_completes M hinj _ (BottomState.start_valid M) k (by simp)
  refine ⟨out,hr,?_,hl,bottom_ordered_prefix M out hv hl⟩
  simp only [BottomState.start,zero_add] at hw
  exact hw.trans_eq (by ring)

end
end Proofs
end BasisExchange.RB
