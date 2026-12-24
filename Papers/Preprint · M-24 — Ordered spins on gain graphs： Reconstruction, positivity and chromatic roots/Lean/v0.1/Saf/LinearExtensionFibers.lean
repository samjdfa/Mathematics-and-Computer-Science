import Saf.ReciprocalChains

open scoped BigOperators

namespace Saf.OrderPolynomial

variable {P : Type*} [Fintype P] [PartialOrder P] {n q : ℕ}

abbrev Extensions (P : Type*) [PartialOrder P] (n : ℕ) :=
  {σ : Fin (n+1) ≃ P // StrictMono σ.symm}

def tieIndex (lab : P ≃ Fin (n+1)) (strict : Bool) (x : P) : ℕ :=
  if strict then n-(lab x).val else (lab x).val

theorem tie_le (lab : P ≃ Fin (n+1)) (strict : Bool) (x : P) :
    tieIndex lab strict x ≤ n := by
  have := (lab x).isLt
  unfold tieIndex
  split <;> omega

theorem tie_injective (lab : P ≃ Fin (n+1)) (strict : Bool) :
    Function.Injective (tieIndex lab strict) := by
  intro x y h
  apply lab.injective
  apply Fin.ext
  have hx := (lab x).isLt
  have hy := (lab y).isLt
  cases strict <;> simp [tieIndex] at h <;> omega

def levelCode (lab : P ≃ Fin (n+1)) (strict : Bool) (f : P → Fin q) (x : P) :=
  (n+1)*(f x).val+tieIndex lab strict x

theorem levelCode_lt (lab : P ≃ Fin (n+1)) (strict : Bool) (f : P → Fin q) (x y : P) :
    levelCode lab strict f x < levelCode lab strict f y ↔
      f x < f y ∨ (f x = f y ∧ tieIndex lab strict x < tieIndex lab strict y) := by
  have hx := tie_le lab strict x
  have hy := tie_le lab strict y
  have aux (u v : P) (h : f u < f v) : levelCode lab strict f u < levelCode lab strict f v := by
    have hm : (n+1)*((f u).val+1) ≤ (n+1)*(f v).val :=
      Nat.mul_le_mul_left _ (show (f u).val+1 ≤ (f v).val from h)
    have hu := tie_le lab strict u
    rw [Nat.mul_succ] at hm
    unfold levelCode
    omega
  constructor
  · intro h
    rcases lt_trichotomy (f x) (f y) with hl | he | hg
    · exact Or.inl hl
    · right
      unfold levelCode at h
      rw [he] at h
      exact ⟨he,by omega⟩
    · exact (Nat.lt_asymm h (aux y x hg)).elim
  · rintro (h | ⟨he,h⟩)
    · exact aux x y h
    · unfold levelCode
      rw [he]
      omega

theorem levelCode_injective (lab : P ≃ Fin (n+1)) (strict : Bool) (f : P → Fin q) :
    Function.Injective (levelCode lab strict f) := by
  intro x y h
  rcases lt_trichotomy (f x) (f y) with h₁ | h₁ | h₁
  · exact ((levelCode_lt lab strict f x y).mpr (Or.inl h₁)).ne.elim h
  · apply tie_injective lab strict
    unfold levelCode at h
    rw [h₁] at h
    omega
  · exact ((levelCode_lt lab strict f y x).mpr (Or.inl h₁)).ne.elim h.symm

private theorem adjacent_strict {m : ℕ} (c : Fin (m+1) → ℕ)
    (h : ∀ i : Fin m, c i.castSucc < c i.succ) : StrictMono c := by
  intro i j hij
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    let p : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
    have hp : p.succ = j := Fin.ext (by change j.val-1+1=j.val; omega)
    have hstep := h p
    rw [hp] at hstep
    by_cases he : i = p.castSucc
    · exact he.symm ▸ hstep
    · have hi : i < p.castSucc := by
        have hne : i.val ≠ p.val := fun hb => he (Fin.ext hb)
        change i.val < j.val-1
        omega
      have hlt : p.val < k := by change j.val-1 < k; omega
      exact (ih p.val hlt p.castSucc hi rfl).trans hstep

private noncomputable def codeImage (c : P → ℕ) (hc : Function.Injective c) :
    P ≃ (Finset.univ.image c : Finset ℕ) := by
  classical
  exact Equiv.ofBijective
    (fun x => ⟨c x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hc (congrArg Subtype.val h),fun y => by
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩

private theorem codeImage_card (lab : P ≃ Fin (n+1)) (c : P → ℕ)
    (hc : Function.Injective c) :
    (Finset.univ.image c).card = n+1 := by
  classical
  rw [Finset.card_image_of_injective _ hc,Finset.card_univ,Fintype.card_congr lab,Fintype.card_fin]

/-- Unique increasing enumeration of the values of an injective code. -/
noncomputable def codeEnumeration (lab : P ≃ Fin (n+1))
    (c : P → ℕ) (hc : Function.Injective c) : Fin (n+1) ≃ P :=
  ((Finset.univ.image c).orderIsoOfFin (codeImage_card lab c hc)).toEquiv.trans (codeImage c hc).symm

theorem codeEnumeration_mono (lab : P ≃ Fin (n+1))
    (c : P → ℕ) (hc : Function.Injective c) : StrictMono (c ∘ codeEnumeration lab c hc) := by
  classical
  let e := (Finset.univ.image c).orderIsoOfFin (codeImage_card lab c hc)
  have he (i : Fin (n+1)) :
      c (codeEnumeration lab c hc i) = (e i).val :=
    congrArg Subtype.val ((codeImage c hc).apply_symm_apply (e i))
  intro i j hij
  simp only [Function.comp_apply,he]
  exact e.strictMono hij

theorem two_sorted_enumerations (c : P → ℕ) (e e' : Fin (n+1) ≃ P)
    (he : StrictMono (c ∘ e)) (he' : StrictMono (c ∘ e')) : e = e' := by
  let d := e.trans e'.symm
  have hd : StrictMono d := by
    intro i j hij
    by_contra H
    have ho : d j ≤ d i := le_of_not_gt H
    have hle := he'.monotone ho
    change c (e' (e'.symm (e j))) ≤ c (e' (e'.symm (e i))) at hle
    simp only [Equiv.apply_symm_apply] at hle
    exact (not_le_of_gt (he hij)) hle
  have hstep (i : Fin (n+1)) : i.val ≤ (d i).val := by
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases hz : k = 0
      · omega
      · let j : Fin (n+1) := ⟨k-1,by have := i.isLt; omega⟩
        have hj : j < i := by change k-1 < i.val; omega
        have hl : (d j).val < (d i).val := hd hj
        have hp := ih j.val (by change k-1 < k; omega) j rfl
        change k-1 ≤ (d j).val at hp
        omega
  have hId (i : Fin (n+1)) : d i = i := by
    apply le_antisymm _ (hstep i)
    by_contra H
    have hi : i < d i := lt_of_not_ge H
    obtain ⟨j,hj⟩ := d.surjective i
    have hh : i < j := by
      by_contra hn
      have ho := hd.monotone (le_of_not_gt hn)
      rw [hj] at ho
      exact (not_le_of_gt hi) ho
    rw [← hj] at hh
    exact (not_lt_of_ge (hstep j)) hh
  apply Equiv.ext
  intro i
  exact (e'.apply_symm_apply (e i)).symm.trans (congrArg e' (hId i))

noncomputable def descentSteps (lab : P ≃ Fin (n+1)) (strict : Bool)
    (σ : Fin (n+1) ≃ P) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => ∃ i : Fin n, i.val = j ∧
    tieIndex lab strict (σ i.succ) < tieIndex lab strict (σ i.castSucc))

theorem descentSteps_subset (lab : P ≃ Fin (n+1)) (strict : Bool)
    (σ : Fin (n+1) ≃ P) : descentSteps lab strict σ ⊆ Finset.range n :=
  Finset.filter_subset _ _

theorem mem_descentSteps (lab : P ≃ Fin (n+1)) (strict : Bool)
    (σ : Fin (n+1) ≃ P) (i : Fin n) :
    i.val ∈ descentSteps lab strict σ ↔
      tieIndex lab strict (σ i.succ) < tieIndex lab strict (σ i.castSucc) := by
  classical
  simp only [descentSteps,Finset.mem_filter,Finset.mem_range,i.isLt,true_and]
  exact ⟨fun ⟨j,he,h⟩ => (Fin.ext he : j = i) ▸ h,fun h => ⟨i,rfl,h⟩⟩

theorem complementary_steps (lab : P ≃ Fin (n+1)) (σ : Fin (n+1) ≃ P) :
    (descentSteps lab false σ).card + (descentSteps lab true σ).card = n := by
  classical
  have h (i : Fin n) : i.val ∈ descentSteps lab false σ ↔ i.val ∉ descentSteps lab true σ := by
    rw [mem_descentSteps,mem_descentSteps]
    have h₁ := (lab (σ i.succ)).isLt
    have h₂ := (lab (σ i.castSucc)).isLt
    have hn : (lab (σ i.succ)).val ≠ (lab (σ i.castSucc)).val := by
      intro he
      have hi := congrArg Fin.val (σ.injective (lab.injective (Fin.ext he)))
      simp at hi
    simp [tieIndex]
    omega
  have hd : Disjoint (descentSteps lab false σ) (descentSteps lab true σ) :=
    Finset.disjoint_left.mpr (fun j hj ht =>
      (h ⟨j,Finset.mem_range.mp (descentSteps_subset lab false σ hj)⟩).mp hj ht)
  have hu : descentSteps lab false σ ∪ descentSteps lab true σ = Finset.range n := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (descentSteps_subset lab false σ) (descentSteps_subset lab true σ)
    · intro j hj
      by_cases ht : j ∈ descentSteps lab true σ
      · exact Finset.mem_union_right _ ht
      · exact Finset.mem_union_left _ ((h ⟨j,Finset.mem_range.mp hj⟩).mpr ht)
  rw [← Finset.card_union_of_disjoint hd,hu,Finset.card_range]

private theorem ordered_code (lab : P ≃ Fin (n+1)) (hlab : StrictMono lab)
    (strict : Bool) (f : Maps P strict q) : StrictMono (levelCode lab strict f.val) := by
  intro x y hxy
  apply (levelCode_lt lab strict f.val x y).mpr
  cases strict with
  | true => exact Or.inl (f.property hxy)
  | false =>
    have h := f.property hxy.le
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,hlab hxy⟩

private theorem code_chain (lab : P ≃ Fin (n+1)) (strict : Bool)
    (σ : Fin (n+1) ≃ P) (f : P → Fin q)
    (hc : StrictMono (levelCode lab strict f ∘ σ)) :
    (∀ i : Fin n, (f (σ i.castSucc)).val +
      (if i.val ∈ descentSteps lab strict σ then 1 else 0) ≤ (f (σ i.succ)).val) := by
  intro i
  have h := (levelCode_lt lab strict f _ _).mp (hc (show i.castSucc < i.succ from Nat.lt_succ_self _))
  rw [mem_descentSteps]
  rcases h with h | ⟨he,ht⟩
  · change (f (σ i.castSucc)).val < (f (σ i.succ)).val at h
    split <;> omega
  · rw [he,if_neg (Nat.not_lt_of_ge ht.le),add_zero]

private theorem chain_code (lab : P ≃ Fin (n+1)) (strict : Bool)
    (σ : Fin (n+1) ≃ P) (a : ChainSteps n q (descentSteps lab strict σ)) :
    StrictMono (levelCode lab strict (a.val ∘ σ.symm) ∘ σ) := by
  apply adjacent_strict
  intro i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  apply (levelCode_lt lab strict (a.val ∘ σ.symm) _ _).mpr
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  have hs := a.property i
  rw [mem_descentSteps] at hs
  rcases lt_trichotomy (a.val i.castSucc) (a.val i.succ) with hl | he | hg
  · exact Or.inl hl
  · right
    have ht : tieIndex lab strict (σ i.succ) ≠ tieIndex lab strict (σ i.castSucc) := by
      intro h
      have h' := σ.injective (tie_injective lab strict h)
      have := congrArg Fin.val h'
      simp at this
    refine ⟨he,?_⟩
    rw [he] at hs
    by_contra H
    have hn := lt_of_le_of_ne (le_of_not_gt H) ht
    rw [if_pos hn] at hs
    omega
  · change (a.val i.succ).val < (a.val i.castSucc).val at hg
    split at hs <;> omega

/-- Stable sorting by level gives the linear extension fiber of each
weak or strict map. The opposite tie orders encode complementary
strict positions. -/
noncomputable def linearExtensionFiber (lab : P ≃ Fin (n+1)) (hlab : StrictMono lab)
    (strict : Bool) (q : ℕ) :
    Maps P strict q ≃ Σ σ : Extensions P n, ChainSteps n q (descentSteps lab strict σ.val) := by
  classical
  let forward (f : Maps P strict q) :
      Σ σ : Extensions P n, ChainSteps n q (descentSteps lab strict σ.val) := by
    let c := levelCode lab strict f.val
    let σ := codeEnumeration lab c (levelCode_injective lab strict f.val)
    have hc : StrictMono (c ∘ σ) := codeEnumeration_mono lab c _
    have he : StrictMono σ.symm := by
      intro x y h
      by_contra H
      have hh := hc.monotone (le_of_not_gt H)
      change c (σ (σ.symm y)) ≤ c (σ (σ.symm x)) at hh
      simp only [Equiv.apply_symm_apply] at hh
      exact (not_le_of_gt (ordered_code lab hlab strict f h)) hh
    exact ⟨⟨σ,he⟩,⟨f.val ∘ σ,code_chain lab strict σ f.val hc⟩⟩
  let back (d : Σ σ : Extensions P n, ChainSteps n q (descentSteps lab strict σ.val)) :
      Maps P strict q := by
    let σ := d.1.val
    let f := d.2.val ∘ σ.symm
    have hc : StrictMono (levelCode lab strict f ∘ σ) := chain_code lab strict σ d.2
    have ho (x y : P) (hxy : x < y) : levelCode lab strict f x < levelCode lab strict f y := by
      have h := hc (d.1.property hxy)
      simpa [Function.comp_def,Equiv.apply_symm_apply] using h
    refine ⟨f,?_⟩
    cases hstrict : strict with
    | false =>
      intro x y hxy
      rcases lt_or_eq_of_le hxy with hl | rfl
      · rcases (levelCode_lt lab strict f x y).mp (ho x y hl) with ht | ⟨ht,_⟩
        · exact ht.le
        · exact ht.le
      · exact le_rfl
    | true =>
      intro x y hxy
      rcases (levelCode_lt lab strict f x y).mp (ho x y hxy) with ht | ⟨_,ht⟩
      · exact ht
      · have h₁ := (lab x).isLt
        have h₂ := (lab y).isLt
        have h₃ : (lab x).val < (lab y).val := hlab hxy
        simp [tieIndex,hstrict] at ht
        omega
  refine ⟨forward,back,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    simp [forward,back]
  · intro d
    have hσ : (forward (back d)).1.val = d.1.val := by
      apply two_sorted_enumerations (levelCode lab strict (back d).val)
      · exact codeEnumeration_mono lab _ _
      · exact chain_code lab strict d.1.val d.2
    obtain ⟨σ,a⟩ := d
    have hEq : (forward (back ⟨σ,a⟩)).1 = σ := Subtype.ext hσ
    apply Sigma.ext hEq
    cases hEq
    apply heq_of_eq
    apply Subtype.ext
    funext i
    change a.val (σ.val.symm (σ.val i)) = a.val i
    rw [Equiv.symm_apply_apply]

end Saf.OrderPolynomial
