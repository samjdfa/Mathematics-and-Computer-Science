import RB_RandomBases.Proofs.ReleaseExecution
import RB_RandomBases.Proofs.EagerBottom

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

def backwardRows {t : ℕ} (ht : t ≤ n) : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.emptySum _).trans Fin.revPerm)).trans
    (rowPrefixEquiv ht)

theorem backwardRows_top {t : ℕ} (ht : t ≤ n) (i : Fin t) :
    backwardRows ht (.inl i) = rowPrefixEquiv ht (.inl i) := rfl

theorem backwardRows_bottom {t : ℕ} (ht : t ≤ n) (i : Fin (n-t)) :
    (backwardRows ht (.inr (.inr i))).val = n-1-i.val := by
  change t+(n-t-1-i.val) = n-1-i.val
  have := i.isLt
  omega

def orderCut (P : Sample n K) (order : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) : Prop :=
  let r := backwardRows ht
  let F := exposeMatrix r (r.trans order) P
  Function.Bijective (leadingMinor F) ∧ Function.Bijective (leadingMinor (swapFrame F))

def FullSerialCuts (P : Sample n K) (order : Equiv.Perm (Fin n)) : Prop :=
  ∀ t (ht : t ≤ n), orderCut P order t ht

private theorem trailing_column_read {t : ℕ} (ht : t ≤ n)
    (rows cols : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n) (P : Sample n K) :
    trailingMinor (exposeMatrix rows cols P) =
      coordinateTranspose (fun j i => P.val.1 (rows (.inr (.inr i))) (cols (.inr (.inr j)))) ∧
    trailingMinor (swapFrame (exposeMatrix rows cols P)) =
      coordinateTranspose (fun j i => P.val.2 (rows (.inr (.inr i))) (cols (.inr (.inr j)))) := by
  constructor
  · apply LinearMap.ext
    intro u
    funext j
    have he := congrArg (splitRows cols) (expose_left_bottom_eval rows cols P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    have hh := congrFun (congrArg (fun v : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => v.2.2) he) j
    simpa [trailingMinor,coordinateTranspose,rowFunctional_apply,splitRows,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  · apply LinearMap.ext
    intro u
    funext j
    have he := congrArg (splitRows cols) (expose_right_bottom_eval rows cols P u)
    rw [LinearEquiv.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    have hh := congrFun (congrArg (fun v : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => v.2.2) he) j
    simpa [trailingMinor,coordinateTranspose,rowFunctional_apply,splitRows,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm,swapFrame] using hh

/-- The forward cut condition is precisely the condition that the
two backwards-read trailing column matrices span. -/
theorem orderCut_iff_trailing (P : Sample n K) (order : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) :
    orderCut P order t ht ↔
    let r := backwardRows ht
    let c := r.trans order
    Function.Surjective (synthRows (fun j : Fin (n-t) => fun i : Fin (n-t) =>
      P.val.1 (r (.inr (.inr i))) (c (.inr (.inr j))))) ∧
    Function.Surjective (synthRows (fun j : Fin (n-t) => fun i : Fin (n-t) =>
      P.val.2 (r (.inr (.inr i))) (c (.inr (.inr j))))) := by
  let r := backwardRows ht
  let c := r.trans order
  let F := exposeMatrix r c P
  obtain ⟨hA,hB⟩ := trailing_column_read ht r c P
  have hs : swapFrame (swapFrame F) = F := by cases F; rfl
  have ha := paired_complementary_minor (swapFrame F)
  have hb := paired_complementary_minor F
  rw [hs,hB] at ha
  rw [hA] at hb
  change _ ↔ (Function.Surjective (synthRows (_ : Fin (n-t) → Rows (Fin (n-t)) K)) ∧ _)
  simp only [columns_surjective_iff_transpose_injective,
    ← Finite.injective_iff_surjective, and_self] at ha hb
  change (Function.Bijective (leadingMinor F) ∧ Function.Bijective (leadingMinor (swapFrame F))) ↔ _
  rw [← ha,← hb,and_comm]

/-- The common bottom block used by the actual backwards elimination. -/
def commonBottomMatrix {t : ℕ} (r c : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n)
    (P : Sample n K) : Matrix (Fin (n-t)) (Fin (n-t)) K :=
  fun i j => P.val.1 (r (.inr (.inr i))) (c (.inr (.inr j)))

/-- The complementary cut makes the bottom array full rank, so the
deterministic elimination completes with the stated field-operation count. -/
theorem finish_bottom_computes [DecidableEq K] (P : Sample n K) {t : ℕ} (ht : t ≤ n)
    (cols : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n)
    (hCut : Function.Bijective (leadingMinor (swapFrame (exposeMatrix (backwardRows ht) cols P)))) :
    let M := commonBottomMatrix (backwardRows ht) cols P
    ∃ out, eagerBottom (n-t) (BottomState.start M) = some out ∧
      out.work ≤ (n-t)^2+2*(n-t)^3 ∧ ∃ hl : out.chosen.length = n-t,
      OrderedPrefix (fun j i => M i j) le_rfl (fun i => out.chosen.get (Fin.cast hl.symm i)) := by
  let r := backwardRows ht
  let F := exposeMatrix r cols P
  obtain ⟨hA,_⟩ := trailing_column_read ht r cols P
  have hb := (paired_complementary_minor F).mpr hCut
  rw [hA] at hb
  exact eager_bottom_order (commonBottomMatrix r cols P)
    ((columns_surjective_iff_transpose_injective _).mpr hb.1)

def bottomPermutation {t : ℕ} (r cols : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n)
    (chosen : List (Fin (n-t))) (hL : chosen.length = n-t) (hD : chosen.Nodup) :
    Equiv.Perm (Fin n) :=
  let oEq := permutationOfList chosen hL hD
  let swapTail := Equiv.sumCongr (Equiv.refl (Fin t)) (Equiv.sumCongr (Equiv.refl (Fin 0)) oEq)
  r.symm.trans (swapTail.trans cols)

def finishSuffix [DecidableEq K] (P : Sample n K) {t : ℕ} (ht : t ≤ n)
    (cols : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n) :
    Option (Equiv.Perm (Fin n) × ℕ) := do
  let r := backwardRows ht
  let out ← eagerBottom (n-t) (BottomState.start (commonBottomMatrix r cols P))
  if h : out.chosen.length = n-t ∧ out.chosen.Nodup then
    some (bottomPermutation r cols out.chosen h.1 h.2,out.work)
  else none

/-- Reversing the common backwards order at the end of the release
phase gives all of the remaining forward cuts. The fixed prefix
of the permutation is preserved. -/
theorem finish_serial_suffix_computes [DecidableEq K] (P : Sample n K) {t : ℕ} (ht : t ≤ n)
    (colLabels : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n)
    (hCut : Function.Bijective (leadingMinor (swapFrame
      (exposeMatrix (backwardRows ht) colLabels P))))
    (hCommon : ∀ z : Rows (Fin (n-t)) K,
      ((exposeMatrix (backwardRows ht) colLabels P).left (0,0,z)).2.2 =
      ((exposeMatrix (backwardRows ht) colLabels P).right (0,0,z)).2.2) :
    ∃ (order : Equiv.Perm (Fin n)) (work : ℕ),
      finishSuffix P ht colLabels = some (order,work) ∧ work ≤ (n-t)^2+2*(n-t)^3 ∧
      (∀ i : Fin t, order (backwardRows ht (.inl i)) = colLabels (.inl i)) ∧
      ∀ u (hu : u ≤ n), t ≤ u → orderCut P order u hu := by
  let r := backwardRows ht
  let F := exposeMatrix r colLabels P
  obtain ⟨out,hOut,hWork,hLength,hComputed⟩ := finish_bottom_computes P ht colLabels hCut
  let o (i : Fin (n-t)) := out.chosen.get (Fin.cast hLength.symm i)
  have hLeftEntry (i j : Fin (n-t)) :
      (F.left (0,0,unitRow i)).2.2 j =
        commonBottomMatrix r colLabels P i j := by
    have he := congrArg (splitRows colLabels)
      (expose_left_bottom_eval r colLabels P (unitRow i))
    rw [LinearEquiv.apply_symm_apply] at he
    have hsum : (∑ a : Fin (n-t), (unitRow i) a • P.val.1 (r (.inr (.inr a)))) =
        P.val.1 (r (.inr (.inr i))) := by simp [unitRow,ite_smul]
    rw [hsum] at he
    exact congrFun (congrArg (fun z : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => z.2.2) he) j
  have hO₁ : OrderedPrefix (fun j i => (F.left (0,0,unitRow i)).2.2 j) le_rfl o := by
    simp_rw [hLeftEntry]
    exact hComputed
  have hO₂ : OrderedPrefix (fun j i => (F.right (0,0,unitRow i)).2.2 j) le_rfl o := by
    have he (i j : Fin (n-t)) := (congrFun (hCommon (unitRow i)) j).symm
    simp_rw [he]
    exact hO₁
  have hD : out.chosen.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j he
    have h := hO₁.1 (show o (Fin.cast hLength i) = o (Fin.cast hLength j) by simpa [o] using he)
    exact Fin.ext (congrArg Fin.val h)
  let w := bottomPermutation r colLabels out.chosen hLength hD
  refine ⟨w,out.work,?_,hWork,fun i => by simp [w,bottomPermutation,r],?_⟩
  · simp [finishSuffix,r,hOut,hLength,hD,w]
  intro u hu htu
  rw [orderCut_iff_trailing]
  dsimp only
  let hle : n-u ≤ n-t := by omega
  have hR (i : Fin (n-u)) :
      backwardRows hu (.inr (.inr i)) = r (.inr (.inr (prefixIndex hle i))) := by
    apply Fin.ext
    rw [backwardRows_bottom,backwardRows_bottom]
    rfl
  have hC (j : Fin (n-u)) :
      w (backwardRows hu (.inr (.inr j))) = colLabels (.inr (.inr (o (prefixIndex hle j)))) := by
    rw [hR]
    simp [w,bottomPermutation,permutationOfList,o]
  have hLeft (i j : Fin (n-t)) :
      (F.left (0,0,unitRow i)).2.2 j =
        P.val.1 (r (.inr (.inr i))) (colLabels (.inr (.inr j))) := by
    have he := congrArg (splitRows colLabels) (expose_left_bottom_eval r colLabels P (unitRow i))
    rw [LinearEquiv.apply_symm_apply] at he
    have hsum : (∑ a : Fin (n-t), (unitRow i) a • P.val.1 (r (.inr (.inr a)))) =
        P.val.1 (r (.inr (.inr i))) := by simp [unitRow,ite_smul]
    rw [hsum] at he
    exact congrFun (congrArg (fun z : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => z.2.2) he) j
  have hRight (i j : Fin (n-t)) :
      (F.right (0,0,unitRow i)).2.2 j =
        P.val.2 (r (.inr (.inr i))) (colLabels (.inr (.inr j))) := by
    have he := congrArg (splitRows colLabels) (expose_right_bottom_eval r colLabels P (unitRow i))
    rw [LinearEquiv.apply_symm_apply] at he
    have hsum : (∑ a : Fin (n-t), (unitRow i) a • P.val.2 (r (.inr (.inr a)))) =
        P.val.2 (r (.inr (.inr i))) := by simp [unitRow,ite_smul]
    rw [hsum] at he
    exact congrFun (congrArg (fun z : ExposureRows (Fin t) (Fin 0) (Fin (n-t)) K => z.2.2) he) j
  simp only [Equiv.trans_apply,hR, hC]
  exact ⟨by simpa [prefixColumn,hLeft] using (hO₁.2 (n-u) hle).2,
    by simpa [prefixColumn,hRight] using (hO₂.2 (n-u) hle).2⟩

theorem finish_serial_suffix (P : Sample n K) {t : ℕ} (ht : t ≤ n)
    (cols : Fin t ⊕ (Fin 0 ⊕ Fin (n-t)) ≃ Fin n)
    (hCut : Function.Bijective (leadingMinor (swapFrame
      (exposeMatrix (backwardRows ht) cols P))))
    (hCommon : ∀ z : Rows (Fin (n-t)) K,
      ((exposeMatrix (backwardRows ht) cols P).left (0,0,z)).2.2 =
      ((exposeMatrix (backwardRows ht) cols P).right (0,0,z)).2.2) :
    ∃ order : Equiv.Perm (Fin n),
      (∀ i : Fin t, order (backwardRows ht (.inl i)) = cols (.inl i)) ∧
      ∀ u (hu : u ≤ n), t ≤ u → orderCut P order u hu := by
  classical
  obtain ⟨o,_,_,_,ho,hs⟩ := finish_serial_suffix_computes P ht cols hCut hCommon
  exact ⟨o,ho,hs⟩

end
end BasisExchange.RB
