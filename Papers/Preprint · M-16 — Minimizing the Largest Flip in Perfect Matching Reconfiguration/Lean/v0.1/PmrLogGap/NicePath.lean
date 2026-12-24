import PmrLogGap.DirectRoute

namespace PmrLogGap.NicePath

variable {B W : Type*}

/-- Each opposite-color terminal is the extra vertex on its shore. -/
structure FullMatching (adj : Option B → Option W → Prop) where
  partner : Option B ≃ Option W
  edge : ∀ b, adj b (partner b)

structure InteriorMatching (adj : Option B → Option W → Prop) where
  partner : B ≃ W
  edge : ∀ b, adj (some b) (some (partner b))

def withTerminal (N : B ≃ W) : Option B ≃ Option W where
  toFun := Option.map N
  invFun := Option.map N.symm
  left_inv b := by cases b <;> simp
  right_inv w := by cases w <;> simp

/-- Odd path length 2k+1 is represented by its k+1 vertices of each
color in travel order. The matching completing the diagonal path
edges is the witness that deleting the path leaves a perfect matching. -/
structure Path (adj : Option B → Option W → Prop) (k : ℕ) where
  black : Fin (k+1) → Option B
  white : Fin (k+1) → Option W
  black_injective : Function.Injective black
  white_injective : Function.Injective white
  start : black 0 = none
  finish : white (Fin.last k) = none
  completed : FullMatching adj
  diagonal : ∀ i, completed.partner (black i) = white i
  between : ∀ i : Fin k, adj (black i.succ) (white i.castSucc)

def difference [Fintype B] (M : FullMatching adj) (N : InteriorMatching adj) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : B => M.partner (some b) ≠ some (N.partner b))).card

/-- The terminal-to-terminal component of the difference is simple.
All other components can be ignored by keeping their old matching. -/
theorem path_of_matchings {adj : Option B → Option W → Prop} [Fintype B]
    (M : FullMatching adj) (N : InteriorMatching adj) :
    ∃ k ≤ difference M N, Nonempty (Path adj k) := by
  classical
  let σ := M.partner.trans (withTerminal N.partner).symm
  have hpartner (b : Option B) : M.partner b = withTerminal N.partner (σ b) :=
    ((withTerminal N.partner).apply_symm_apply _).symm
  have hdiag (h : σ none = none) : M.partner none = none := by
    rw [hpartner,h]
    rfl
  by_cases h : σ none = none
  · refine ⟨0,Nat.zero_le _,⟨?_⟩⟩
    exact ⟨fun _ => none,fun _ => none,fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _,rfl,rfl,M,fun _ => hdiag h,fun i => Fin.elim0 i⟩
  · obtain ⟨p,c,hp,_,hc,⟨j,hj⟩,hstep⟩ :=
      Subdivision.permutation_cycle σ none h
    let shift : Fin p → Fin p := fun i => ⟨(j.val+i.val)%p,Nat.mod_lt _ (by omega)⟩
    have hs0 : shift ⟨0,by omega⟩ = j := by
      apply Fin.ext
      simp [shift,Nat.mod_eq_of_lt j.isLt]
    have hsi : Function.Injective shift := by
      intro i i' hi
      have he := congrArg Fin.val hi
      change (j.val+i.val)%p = (j.val+i'.val)%p at he
      have h₁ := Nat.mod_add_div (j.val+i.val) p
      have h₂ := Nat.mod_add_div (j.val+i'.val) p
      have hi₁ := i.isLt
      have hi₂ := i'.isLt
      have hj' := j.isLt
      have hd₁ : (j.val+i.val)/p ≤ 1 := by
        have := Nat.div_mul_le_self (j.val+i.val) p
        by_contra H
        have hh : 2*p ≤ (j.val+i.val)/p*p := Nat.mul_le_mul_right _ (by omega)
        omega
      have hd₂ : (j.val+i'.val)/p ≤ 1 := by
        have := Nat.div_mul_le_self (j.val+i'.val) p
        by_contra H
        have hh : 2*p ≤ (j.val+i'.val)/p*p := Nat.mul_le_mul_right _ (by omega)
        omega
      apply Fin.ext
      interval_cases (j.val+i.val)/p <;> interval_cases (j.val+i'.val)/p <;> omega
    let cyc := c ∘ shift
    have hcyc : Function.Injective cyc := hc.comp hsi
    have hstart : cyc ⟨0,by omega⟩ = none := by simpa [cyc,hs0] using hj
    have hcyc_step (i : Fin p) :
        σ (cyc i) = cyc ⟨(i.val+1)%p,Nat.mod_lt _ (by omega)⟩ := by
      change σ (c (shift i)) = c (shift _)
      rw [hstep]
      congr 1
      apply Fin.ext
      change ((j.val+i.val)%p+1)%p = (j.val+(i.val+1)%p)%p
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    let k := p-1
    have hpk : k+1 = p := by dsimp [k]; omega
    let cast (i : Fin (k+1)) : Fin p := Fin.cast hpk i
    let b (i : Fin (k+1)) := cyc (cast i)
    let w (i : Fin (k+1)) := M.partner (b i)
    have hb : Function.Injective b := hcyc.comp (Fin.cast_injective _)
    have hz : b 0 = none := hstart
    have hlast : σ (b (Fin.last k)) = none := by
      change σ (cyc (cast (Fin.last k))) = none
      rw [hcyc_step]
      have he : (cast (Fin.last k)).val+1 = p := hpk
      simpa only [he,Nat.mod_self] using hstart
    have hnext (i : Fin k) : σ (b i.castSucc) = b i.succ := by
      change σ (cyc (cast i.castSucc)) = cyc (cast i.succ)
      rw [hcyc_step]
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by have := i.isLt; change i.val+1 < p; omega)
    let P : Path adj k :=
      { black := b
        white := w
        black_injective := hb
        white_injective := M.partner.injective.comp hb
        start := hz
        finish := by rw [show w (Fin.last k) = M.partner (b (Fin.last k)) from rfl,
          hpartner,hlast]; rfl
        completed := M
        diagonal := fun _ => rfl
        between := fun i => by
          have hi : b i.succ ≠ none := by
            intro he
            have := congrArg Fin.val (hb (he.trans hz.symm))
            simp at this
          obtain ⟨x,hx⟩ : ∃ x, b i.succ = some x := by
            cases he : b i.succ with
            | none => exact (hi he).elim
            | some x => exact ⟨x,rfl⟩
          change adj (b i.succ) (M.partner (b i.castSucc))
          rw [hpartner,hnext,hx]
          exact N.edge x }
    have hD (i : Fin k) : ∃ x : B, b i.succ = some x ∧
        M.partner (some x) ≠ some (N.partner x) := by
      have hi : b i.succ ≠ none := by
        intro he
        have := congrArg Fin.val (hb (he.trans hz.symm))
        simp at this
      obtain ⟨x,hx⟩ : ∃ x, b i.succ = some x := by
        cases he : b i.succ with
        | none => exact (hi he).elim
        | some x => exact ⟨x,rfl⟩
      refine ⟨x,hx,fun he => ?_⟩
      have he' : M.partner (b i.succ) = M.partner (b i.castSucc) := by
        rw [hpartner (b i.castSucc),hnext,hx,he]
        rfl
      have := congrArg Fin.val (hb (M.partner.injective he'))
      simp at this
    let f (i : Fin k) := (hD i).choose
    let S := Finset.univ.filter (fun x : B => M.partner (some x) ≠ some (N.partner x))
    let F (i : Fin k) : S := ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hD i).choose_spec.2⟩⟩
    have hF : Function.Injective F := by
      intro i j hij
      apply Fin.ext
      have he := congrArg (fun x : S => some x.val) hij
      exact congrArg Fin.val (hb ((hD i).choose_spec.1.trans (he.trans (hD j).choose_spec.1.symm)))
        |> Nat.succ.inj
    exact ⟨k,by simpa [difference,S] using Fintype.card_le_of_injective F hF,⟨P⟩⟩

/-- Cycle the path indices one step backwards. The first black vertex
is sent to the index of the last white vertex. -/
def previous (k : ℕ) : Fin (k+1) ≃ Fin (k+1) where
  toFun i := if i.val = 0 then Fin.last k else ⟨i.val-1,by omega⟩
  invFun i := if i.val = k then 0 else ⟨i.val+1,by have := i.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val = 0
    · simp [h]
    · have hi := i.isLt
      simp [h,show i.val-1 ≠ k by omega,show i.val-1+1 = i.val by omega]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = k <;> simp [h]

theorem previous_first (k : ℕ) : previous k 0 = Fin.last k := by simp [previous]

theorem previous_succ {k : ℕ} (i : Fin k) : previous k i.succ = i.castSucc := by
  apply Fin.ext
  simp [previous]

noncomputable def extendPermutation {X I : Type*} (b : I → X)
    (hb : Function.Injective b) (τ : I ≃ I) : X ≃ X := by
  classical
  let f (x : X) := if h : ∃ i, b i = x then b (τ h.choose) else x
  have hf (i : I) : f (b i) = b (τ i) := by
    have h : ∃ j, b j = b i := ⟨i,rfl⟩
    rw [show f (b i) = b (τ h.choose) from dif_pos h,hb h.choose_spec]
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    by_cases hx : ∃ i, b i = x <;> by_cases hy : ∃ i, b i = y
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      rw [hf,hf] at he
      exact congrArg b (τ.injective (hb he))
    · obtain ⟨i,rfl⟩ := hx
      rw [hf,show f y = y from dif_neg hy] at he
      exact (hy ⟨τ i,he⟩).elim
    · obtain ⟨j,rfl⟩ := hy
      rw [hf,show f x = x from dif_neg hx] at he
      exact (hx ⟨τ j,he.symm⟩).elim
    · simpa only [f,dif_neg hx,dif_neg hy] using he
  · intro x
    by_cases hx : ∃ i, b i = x
    · obtain ⟨i,rfl⟩ := hx
      exact ⟨b (τ.symm i),by rw [hf,Equiv.apply_symm_apply]⟩
    · exact ⟨x,dif_neg hx⟩

theorem extendPermutation_on {X I : Type*} (b : I → X)
    (hb : Function.Injective b) (τ : I ≃ I) (i : I) :
    extendPermutation b hb τ (b i) = b (τ i) := by
  classical
  have h : ∃ j, b j = b i := ⟨i,rfl⟩
  change (if h : ∃ j, b j = b i then b (τ h.choose) else b i) = _
  rw [dif_pos h,hb h.choose_spec]

theorem extendPermutation_off {X I : Type*} (b : I → X)
    (hb : Function.Injective b) (τ : I ≃ I) (x : X) (hx : ¬ ∃ i, b i = x) :
    extendPermutation b hb τ x = x := by
  classical
  exact dif_neg hx

private theorem some_partner (p : Option B ≃ Option W) (hn : p none = none) (b : B) :
    ∃ w, p (some b) = some w := by
  cases h : p (some b) with
  | some w => exact ⟨w,rfl⟩
  | none => exact (Option.noConfusion (p.injective (h.trans hn.symm))).elim

private noncomputable def removeTerminals (p : Option B ≃ Option W)
    (hn : p none = none) : B ≃ W :=
  Equiv.ofBijective (fun b => (some_partner p hn b).choose) (by
    constructor
    · intro b b' h
      exact Option.some.inj (p.injective ((some_partner p hn b).choose_spec.trans
        ((congrArg some h).trans (some_partner p hn b').choose_spec.symm)))
    · intro w
      obtain ⟨a,ha⟩ := p.surjective (some w)
      cases a with
      | none => simp [hn] at ha
      | some b => exact ⟨b,Option.some.inj ((some_partner p hn b).choose_spec.symm.trans ha)⟩)

private theorem removeTerminals_apply (p : Option B ≃ Option W)
    (hn : p none = none) (b : B) : some (removeTerminals p hn b) = p (some b) :=
  (some_partner p hn b).choose_spec.symm

/-- A nice path gives two boundary matchings differing exactly on
its nonterminal black vertices, attaining the lower bound. -/
theorem matchings_of_path {adj : Option B → Option W → Prop} [Fintype B]
    {k : ℕ} (P : Path adj k) :
    ∃ N : InteriorMatching adj, difference P.completed N = k := by
  classical
  let σ := extendPermutation P.black P.black_injective (previous k)
  let p := σ.trans P.completed.partner
  have hOn (i : Fin (k+1)) : p (P.black i) = P.white (previous k i) := by
    change P.completed.partner (σ (P.black i)) = _
    rw [extendPermutation_on,P.diagonal]
  have hNone : p none = none := by
    rw [← P.start,hOn,previous_first,P.finish]
  let N : InteriorMatching adj :=
    { partner := removeTerminals p hNone
      edge := fun b => by
        rw [removeTerminals_apply]
        by_cases h : ∃ i, P.black i = some b
        · obtain ⟨i,hi⟩ := h
          have hn : i.val ≠ 0 := by
            intro he
            have hi0 : i = 0 := Fin.ext he
            rw [hi0,P.start] at hi
            contradiction
          let j : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
          have hj : j.succ = i := Fin.ext (by change i.val-1+1 = i.val; omega)
          rw [← hi,← hj,hOn,previous_succ]
          exact P.between j
        · change adj (some b) (P.completed.partner (σ (some b)))
          rw [extendPermutation_off P.black P.black_injective _ _ h]
          exact P.completed.edge _ }
  have hSome (j : Fin k) : ∃ b, P.black j.succ = some b := by
    cases h : P.black j.succ with
    | some b => exact ⟨b,rfl⟩
    | none =>
      have he := congrArg Fin.val (P.black_injective (h.trans P.start.symm))
      simp at he
  let f (j : Fin k) := (hSome j).choose
  have hf (j : Fin k) : P.black j.succ = some (f j) := (hSome j).choose_spec
  have hfi : Function.Injective f := by
    intro i j h
    have he := P.black_injective ((hf i).trans ((congrArg some h).trans (hf j).symm))
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val he))
  have hSet : Finset.univ.filter (fun x : B =>
      P.completed.partner (some x) ≠ some (N.partner x)) = Finset.univ.image f := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    change (P.completed.partner (some b) ≠ some (removeTerminals p hNone b)) ↔ _
    rw [removeTerminals_apply]
    constructor
    · intro h
      by_contra H
      apply h
      change P.completed.partner (some b) = P.completed.partner (σ (some b))
      congr 1
      symm
      apply extendPermutation_off
      rintro ⟨i,hi⟩
      have hinz : i.val ≠ 0 := by
        intro he
        rw [show i = 0 from Fin.ext he,P.start] at hi
        contradiction
      let j : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
      have hj : j.succ = i := Fin.ext (by change i.val-1+1 = i.val; omega)
      exact H ⟨j,Option.some.inj ((hf j).symm.trans (hj ▸ hi))⟩
    · rintro ⟨j,rfl⟩
      rw [← hf,P.diagonal,hOn,previous_succ]
      intro he
      have h := congrArg Fin.val (P.white_injective he)
      simp at h
  exact ⟨N,by rw [difference,hSet,Finset.card_image_of_injective _ hfi]; simp⟩

/-- This is the exact equality between the shortest nice path and
the minimum boundary mismatch, expressed at every cap. -/
theorem boundary_cap_iff {adj : Option B → Option W → Prop} [Fintype B] (q : ℕ) :
    (∃ (M : FullMatching adj) (N : InteriorMatching adj), difference M N ≤ q) ↔
      (∃ k ≤ q, Nonempty (Path adj k)) := by
  constructor
  · rintro ⟨M,N,h⟩
    obtain ⟨k,hk,P⟩ := path_of_matchings M N
    exact ⟨k,hk.trans h,P⟩
  · rintro ⟨k,hk,⟨P⟩⟩
    obtain ⟨N,he⟩ := matchings_of_path P
    exact ⟨P.completed,N,he ▸ hk⟩

end PmrLogGap.NicePath
