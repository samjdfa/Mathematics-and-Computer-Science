import PmrLogGap.CycleMetric

namespace PmrLogGap.RelativeRoute

open DirectedBall

variable {B W : Type*} [Fintype B] {adj : B → W → Prop}

private def rotate {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨(i.val+j.val)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem rotate_zero {n : ℕ} (i : Fin n) :
    rotate i ⟨0,by have := i.isLt; omega⟩ = i := by
  apply Fin.ext
  simp [rotate,Nat.mod_eq_of_lt i.isLt]

private theorem rotate_injective {n : ℕ} (i : Fin n) : Function.Injective (rotate i) := by
  intro j k he
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hf := congrArg Fin.val he
  change (i.val+j.val)%n = (i.val+k.val)%n at hf
  have hrem₁ := Nat.mod_add_div (i.val+j.val) n
  have hrem₂ := Nat.mod_add_div (i.val+k.val) n
  have hb (a : Fin n) : (i.val+a.val)/n ≤ 1 := by
    by_contra h
    have hh := Nat.mul_le_mul_right n (show 2 ≤ (i.val+a.val)/n by omega)
    have hl := Nat.div_mul_le_self (i.val+a.val) n
    have := a.isLt
    omega
  have hb₁ := hb j
  have hb₂ := hb k
  apply Fin.ext
  interval_cases (i.val+j.val)/n <;> interval_cases (i.val+k.val)/n <;> omega

private theorem rotate_next {n : ℕ} (i j : Fin n) :
    rotate i (next j) = next (rotate i j) := by
  apply Fin.ext
  change (i.val+(j.val+1)%n)%n = ((i.val+j.val)%n+1)%n
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

private theorem relative_metric (M N : Perfect adj) {n : ℕ} (hN : 2 ≤ n)
    (c : Fin n → B) (hc : Function.Injective c)
    (hcyc : ∀ i, N.val (c i) = M.val (c (next i)))
    (hoff : ∀ x, x ∉ Set.range c → N.val x = M.val x)
    (hcrit : ¬ Ear.CapRoute Cycle (n-1) M N) :
    ∀ (i j : Fin n) (l : ℕ), Walk (fun x y => adj x (M.val y)) (c i) (c j) l →
      cycleDistance i j ≤ l := by
  apply metric_from_segments c
  intro i j l s hs₀ hs₁ htrack hs hpriv
  by_cases hEq : i = j
  · subst j
    simp [cycleDistance_self]
  · have hne : i.val ≠ j.val := fun he => hEq (Fin.ext he)
    have hi := i.isLt
    have hj := j.isLt
    let a := if i.val ≤ j.val then j.val-i.val else n+j.val-i.val
    let b := n-a
    have ha : 0 < a := by dsimp [a]; split <;> omega
    have hAn : a < n := by dsimp [a]; split <;> omega
    have hb : 0 < b := by dsimp [b]; omega
    have hab : a+b = n := by dsimp [b]; omega
    have hdist : cycleDistance i j = min a b := by
      rcases lt_or_gt_of_ne hne with ht | ht
      · simp [cycleDistance,a,b,max_eq_right ht.le,min_eq_left ht.le,ht.le]
      · have hba : n-(n+j.val-i.val) = i.val-j.val := by omega
        have haa : n+j.val-i.val = n-(i.val-j.val) := by omega
        rw [cycleDistance,max_eq_left ht.le,min_eq_right ht.le]
        simp [a,b,not_le_of_gt ht,hba,haa,min_comm]
    have hr : rotate i ⟨a,hAn⟩ = j := by
      apply Fin.ext
      change (i.val+a)%n = j.val
      by_cases h : i.val ≤ j.val
      · have he : i.val+a = j.val := by simp [a,h]; omega
        rw [he,Nat.mod_eq_of_lt hj]
      · have he : i.val+a = j.val+n := by simp [a,h]; omega
        rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
    let c' (k : Fin (a+b)) := c (rotate i (Fin.cast hab k))
    have hc' : Function.Injective c' := hc.comp ((rotate_injective i).comp (Fin.cast_injective _))
    have hcyc' (k : Fin (a+b)) : N.val (c' k) = M.val (c' (next k)) := by
      change N.val (c (rotate i (Fin.cast hab k))) = M.val (c (rotate i (Fin.cast hab (next k))))
      rw [hcyc,← rotate_next]
      rfl
    have hRange : Set.range c' = Set.range c := by
      ext x
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨k,rfl⟩
        have hsurj : Function.Surjective (rotate i) :=
          Finite.surjective_of_injective (rotate_injective i)
        obtain ⟨j',hj'⟩ := hsurj k
        exact ⟨Fin.cast hab.symm j',by simp [c',hj']⟩
    have hs₀' : s 0 = c' ⟨0,by omega⟩ :=
      hs₀.trans (congrArg c (rotate_zero i)).symm
    have hs₁' : s (Fin.last l) = c' ⟨a,by omega⟩ := hs₁.trans (congrArg c hr).symm
    have hl : 0 < l := by
      by_contra hn
      have he : l = 0 := by omega
      subst l
      exact hEq (hc (hs₀.symm.trans hs₁))
    rw [hdist]
    exact critical_no_shortcut M N a b l ha hb hl c' hc' hcyc'
      (by simpa [hRange] using hoff) (by simpa [hab] using hcrit) s hs hs₀' hs₁'
      (by simpa [hRange] using hpriv) htrack

private theorem uniform_cap_all :
    ∀ M N : Perfect adj, Ear.CapRoute Cycle (Fintype.card B) M N :=
  fun M N => Ear.cap_mono (Finset.card_le_univ _) (route M N)

noncomputable def globalCap (adj : B → W → Prop) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∀ M N : Perfect adj, Ear.CapRoute Cycle k M N from
    ⟨Fintype.card B,uniform_cap_all⟩)

theorem critical_cycle (h : 0 < globalCap adj) :
    ∃ M N : Perfect adj, Cycle M N (globalCap adj) ∧
      ¬ Ear.CapRoute Cycle (globalCap adj-1) M N := by
  classical
  let k := globalCap adj
  have hall : ∀ M N : Perfect adj, Ear.CapRoute Cycle k M N := Nat.find_spec _
  by_contra H
  have hreplace (M N : Perfect adj) (j : ℕ) (hj : j ≤ k) (hf : Cycle M N j) :
      Ear.CapRoute Cycle (k-1) M N := by
    by_cases he : j = k
    · subst j
      by_contra H'
      exact H ⟨M,N,hf,H'⟩
    · exact Relation.ReflTransGen.single ⟨j,by omega,hf⟩
  have hLift {M N : Perfect adj} (p : Ear.CapRoute Cycle k M N) :
      Ear.CapRoute Cycle (k-1) M N := by
    induction p with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨j,hj,hs⟩ := hs
      exact ih.trans (hreplace _ _ j hj hs)
  have hsmall : ∀ M N : Perfect adj, Ear.CapRoute Cycle (k-1) M N :=
    fun M N => hLift (hall M N)
  have hk : k ≤ k-1 := Nat.find_min' _ hsmall
  omega

/-- The forced-cut cardinalities in the manuscript. All right
neighbors of the ball are either matched to the ball or lie in
its next directed layer. -/
theorem forced_cut [Fintype W] [DecidableEq B] [DecidableEq W]
    (p h : ℕ) (hp : Fintype.card B ≤ p) (hh : 5 ≤ h) (hK : h < globalCap adj) :
    ∃ U : Finset B, (h+1)/6 ≤ U.card ∧ U.card+2*((h+1)/6) ≤ Fintype.card B ∧
      ((Finset.univ : Finset W).filter (fun w => ∃ x ∈ U, adj x w)).card ≤
        U.card+(p+(h+1)/6-1)/((h+1)/6) := by
  classical
  let d := (h+1)/6
  let k := globalCap adj
  have hd : 0 < d := by dsimp [d]; omega
  have hk : 6*d ≤ k := by
    dsimp [d,k]
    omega
  obtain ⟨M,N,⟨c,hc₀,hci,hc,hoff⟩,hcrit⟩ := critical_cycle (adj := adj) (by omega)
  let arc (x y : B) := adj x (M.val y)
  have hC (i : Fin k) : arc (c i) (c (next i)) := by
    change adj (c i) (M.val (c (next i)))
    rw [← hc]
    exact N.property _
  have hmetric (i : Fin k) (l : ℕ) (h : Walk arc (c ⟨0,by omega⟩) (c i) l) :
      min i.val (k-i.val) ≤ l := by
    rw [← cycleDistance_zero (by omega : 0 < k) i]
    exact relative_metric M N hc₀ c hci hc hoff hcrit _ i l h
  obtain ⟨U,hU₀,hU₁,hNext⟩ := forced_ball arc p d k hp hd hk c hci hC hmetric
  let A := Finset.univ.filter (fun w : W => ∃ x ∈ U, adj x w)
  let T := Finset.univ.filter (fun y : B => ∃ x ∈ U, arc x y)
  have hmap : T.map M.val.toEmbedding = A := by
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
    · intro hw
      obtain ⟨x,hx,h⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_map.mpr ⟨M.val.symm w,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,hx,by simpa [arc] using h⟩,M.val.apply_symm_apply _⟩
  have hsub : T ⊆ U ∪ (T \ U) := by
    intro x hx
    by_cases h : x ∈ U
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have hCount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hEq := congrArg Finset.card hmap
  rw [Finset.card_map] at hEq
  exact ⟨U,hU₀,hU₁,by change A.card ≤ U.card+(p+d-1)/d; omega⟩

end PmrLogGap.RelativeRoute
