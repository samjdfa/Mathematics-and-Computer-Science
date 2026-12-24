import RB_RandomBases.Proofs.OrderedBasisInterpretation

namespace BasisExchange.RB

open scoped BigOperators
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

/-- Apply the pivot normalization and rank-one update to a second block,
with the rates taken from the same pivot column of the first block. -/
def jordanUpdate (M B : Matrix (Fin n) (Fin n) K) (p j : Fin n) : Matrix (Fin n) (Fin n) K :=
  let rates := Array.ofFn (fun i : Fin n => M i j/M p j)
  let a := (M p j)⁻¹
  let data := Array.ofFn (fun i : Fin n => Array.ofFn (fun l : Fin n =>
    if i = p then a*B p l else B i l-rates[i.val]'(by simp [rates,i.isLt])*B p l))
  fun i l => data[i.val]'(by simp [data,i.isLt])[l.val]'(by simp [data,l.isLt])

theorem jordanUpdate_entry (M B : Matrix (Fin n) (Fin n) K) (p j i l : Fin n) :
    jordanUpdate M B p j i l =
      if i = p then (M p j)⁻¹*B p l else B i l-(M i j/M p j)*B p l := by
  simp [jordanUpdate]

theorem jordanUpdate_product (M B P : Matrix (Fin n) (Fin n) K) (p j : Fin n) :
    (jordanUpdate M B p j)*P = jordanUpdate M (B*P) p j := by
  ext i l
  simp only [Matrix.mul_apply,jordanUpdate_entry]
  by_cases h : i = p
  · simp only [h,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · simp only [h,if_false,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring

structure JordanState (n : ℕ) (K : Type) where
  bottom : BottomState n K
  reduced : Matrix (Fin n) (Fin n) K
  companion : Matrix (Fin n) (Fin n) K
  work : ℕ

def JordanState.start (P : Matrix (Fin n) (Fin n) K) : JordanState n K :=
  ⟨BottomState.start P,P,1,0⟩

def JordanState.advance (s : JordanState n K) (p j : Fin n) : JordanState n K :=
  ⟨s.bottom.pivot p j,jordanUpdate s.reduced s.reduced p j,
    jordanUpdate s.reduced s.companion p j,s.work+2+3*n*(1+2*n)⟩

def JordanState.valid (P : Matrix (Fin n) (Fin n) K) (s : JordanState n K) : Prop :=
  s.companion * P = s.reduced ∧
    (∀ a : Fin s.bottom.chosen.length, ∀ i : Fin n,
      s.reduced i (s.bottom.chosen.get a) = if i.val = a.val then 1 else 0) ∧
    (∀ i : Fin n, s.bottom.chosen.length ≤ i.val → s.reduced i = s.bottom.residual i)

theorem JordanState.start_valid (P : Matrix (Fin n) (Fin n) K) : (start P).valid P := by
  refine ⟨by simp [start],fun a => Fin.elim0 a,fun _ _ => rfl⟩

theorem JordanState.advance_valid (P : Matrix (Fin n) (Fin n) K) (s : JordanState n K)
    (hs : s.valid P) (ht : s.bottom.chosen.length+1 ≤ n)
    (j : Fin n) (hj : s.bottom.residual (stepRow s.bottom.chosen ht) j ≠ 0) :
    (s.advance (stepRow s.bottom.chosen ht) j).valid P := by
  let p := stepRow s.bottom.chosen ht
  have hp : p.val = s.bottom.chosen.length := rfl
  have he : s.reduced p = s.bottom.residual p := hs.2.2 p le_rfl
  have hj' : s.reduced p j ≠ 0 := by rwa [he]
  refine ⟨by simp only [advance,jordanUpdate_product,hs.1],?_,?_⟩
  · intro a i
    change jordanUpdate s.reduced s.reduced p j i ((s.bottom.chosen ++ [j]).get a) = _
    rw [jordanUpdate_entry]
    by_cases ha : a.val < s.bottom.chosen.length
    · let b : Fin s.bottom.chosen.length := ⟨a.val,ha⟩
      have hl : (s.bottom.chosen ++ [j]).get a = s.bottom.chosen.get b := by
        simp [b,List.getElem_append_left,ha]
      have h0 : s.reduced p (s.bottom.chosen.get b) = 0 := by
        rw [hs.2.1 b p,if_neg]
        exact fun h => (Nat.ne_of_lt ha) h.symm
      rw [hl,h0]
      by_cases hi : i = p
      · subst i
        have hn : p.val ≠ a.val := by omega
        simp [hn]
      · simp [hi,hs.2.1 b i,b]
    · have hEq : a.val = s.bottom.chosen.length := by
        have ha' := a.isLt
        change a.val < (s.bottom.chosen ++ [j]).length at ha'
        simp at ha'
        omega
      have hl : (s.bottom.chosen ++ [j]).get a = j := by simp [List.getElem_append_right,hEq,ha]
      have hi : i = p ↔ i.val = a.val := by rw [hEq,← hp]; exact Fin.ext_iff.symm
      rw [hl,← hi]
      split_ifs with hi'
      · subst i
        exact inv_mul_cancel₀ hj'
      · field_simp [hj']
  · intro i hi
    have hi' : s.bottom.chosen.length < i.val := by
      simpa only [advance,BottomState.pivot,List.length_append,List.length_singleton] using hi
    have hne : i ≠ p := fun h => by rw [h,hp] at hi'; exact (Nat.lt_irrefl _) hi'
    have hm : i ∈ s.bottom.live := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩
    change jordanUpdate s.reduced s.reduced p j i = eagerEliminate s.bottom.residual p j s.bottom.live i
    rw [eagerEliminate_eq _ _ _ _ _ hm]
    funext l
    rw [jordanUpdate_entry,if_neg hne,hs.2.2 i hi'.le,he]
    rfl

def runJordan : ℕ → JordanState n K → Option (JordanState n K)
  | 0, s => if s.bottom.chosen.length = n then some s else none
  | fuel+1, s =>
    if h : s.bottom.chosen.length < n then
      let p : Fin n := ⟨s.bottom.chosen.length,h⟩
      (firstLabel (bottomChoices s.bottom p)).bind fun j => runJordan fuel (s.advance p j)
    else if s.bottom.chosen.length = n then some s else none

theorem runJordan_bottom (fuel : ℕ) (s : JordanState n K) :
    (runJordan fuel s).map JordanState.bottom = eagerBottom fuel s.bottom := by
  induction fuel generalizing s with
  | zero => by_cases h : s.bottom.chosen.length = n <;> simp [runJordan,eagerBottom,h]
  | succ fuel ih =>
    by_cases h : s.bottom.chosen.length < n
    · simp only [runJordan,eagerBottom,dif_pos h]
      cases hJ : firstLabel (bottomChoices s.bottom ⟨s.bottom.chosen.length,h⟩) with
      | none => rfl
      | some j => exact ih _
    · by_cases he : s.bottom.chosen.length = n <;> simp [runJordan,eagerBottom,h,he]

theorem runJordan_valid (P : Matrix (Fin n) (Fin n) K) (fuel : ℕ) (s out : JordanState n K)
    (hs : s.valid P) (hr : runJordan fuel s = some out) :
    out.valid P ∧ out.work ≤ s.work + fuel*(2+3*n*(1+2*n)) := by
  induction fuel generalizing s with
  | zero =>
    rw [runJordan] at hr
    split_ifs at hr
    · cases hr
      exact ⟨hs,by simp⟩
    · contradiction
  | succ fuel ih =>
    by_cases h : s.bottom.chosen.length < n
    · let p := stepRow s.bottom.chosen (show s.bottom.chosen.length+1 ≤ n by omega)
      cases hb : firstLabel (bottomChoices s.bottom p) with
      | none => simp [runJordan,h,p,stepRow,hb] at hr
      | some j =>
        have hj := (Finset.mem_filter.mp (firstLabel_mem hb)).2
        have hs' := JordanState.advance_valid P s hs (by omega : s.bottom.chosen.length+1 ≤ n) j hj
        obtain ⟨hv,hw⟩ := ih (s.advance p j) hs' (by simpa [runJordan,h,p,stepRow,hb] using hr)
        exact ⟨hv,by simpa [JordanState.advance,Nat.succ_mul,add_assoc,add_comm,add_left_comm] using hw⟩
    · simp only [runJordan,dif_neg h] at hr
      split_ifs at hr
      · cases hr
        exact ⟨hs,Nat.le_add_right _ _⟩
      · contradiction

def JordanState.inverse (s : JordanState n K) (hL : s.bottom.chosen.length = n)
    (hD : s.bottom.chosen.Nodup) : Matrix (Fin n) (Fin n) K :=
  fun i j => s.companion (Fin.cast hL (positionIn i _ (finList_contains_all _ hL hD i))) j

theorem JordanState.inverse_mul (P : Matrix (Fin n) (Fin n) K) (s : JordanState n K)
    (h : s.valid P) (hL : s.bottom.chosen.length = n) (hD : s.bottom.chosen.Nodup) :
    s.inverse hL hD * P = 1 := by
  ext i j
  let a := positionIn i _ (finList_contains_all _ hL hD i)
  let b := positionIn j _ (finList_contains_all _ hL hD j)
  have ha : s.bottom.chosen.get a = i := get_positionIn _ _ _
  have hb : s.bottom.chosen.get b = j := get_positionIn _ _ _
  change (s.companion*P) (Fin.cast hL a) j = (1 : Matrix (Fin n) (Fin n) K) i j
  rw [h.1,← hb,h.2.1 b (Fin.cast hL a),Matrix.one_apply]
  have he : a.val = b.val ↔ i = j := by
    rw [← ha,← hb]
    exact ⟨fun he => congrArg _ (Fin.ext he),fun he => congrArg Fin.val
      ((List.nodup_iff_injective_get.mp hD) he)⟩
  simp [he]

def inverseFromPivots (P : Matrix (Fin n) (Fin n) K) :
    Option (Matrix (Fin n) (Fin n) K × ℕ) := do
  let s ← runJordan n (JordanState.start P)
  if h : s.bottom.chosen.length = n ∧ s.bottom.chosen.Nodup then
    some (s.inverse h.1 h.2,s.work)
  else none

theorem inverseFromPivots_computes (P : Matrix (Fin n) (Fin n) K)
    (hinj : Function.Injective (synthRows P)) :
    ∃ Q work, inverseFromPivots P = some (Q,work) ∧ Q*P = 1 ∧
      work ≤ 2*n+3*n^2+6*n^3 := by
  obtain ⟨out,ho,hv,hl,_⟩ := eagerBottom_completes P hinj _ (BottomState.start_valid P) n (by simp [BottomState.start])
  have hmap := runJordan_bottom n (JordanState.start P)
  change _ = eagerBottom n (BottomState.start P) at hmap
  rw [ho] at hmap
  obtain ⟨s,hr,he⟩ : ∃ s, runJordan n (JordanState.start P) = some s ∧ s.bottom = out := by
    cases h : runJordan n (JordanState.start P) with
    | none => simp [h] at hmap
    | some s => exact ⟨s,rfl,by simpa [h] using hmap⟩
  obtain ⟨hs,hw⟩ := runJordan_valid P n _ s (JordanState.start_valid P) hr
  have hL : s.bottom.chosen.length = n := he.symm ▸ hl
  have hD : s.bottom.chosen.Nodup := he.symm ▸ hv.1
  refine ⟨s.inverse hL hD,s.work,by simp [inverseFromPivots,hr,hL,hD],
    JordanState.inverse_mul P s hs hL hD,?_⟩
  exact hw.trans_eq (by simp [JordanState.start]; ring)

end
end BasisExchange.RB
