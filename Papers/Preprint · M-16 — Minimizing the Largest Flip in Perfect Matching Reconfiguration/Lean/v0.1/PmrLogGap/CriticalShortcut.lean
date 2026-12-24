import PmrLogGap.DirectedBall

namespace PmrLogGap.RelativeRoute

variable {B W : Type*} [Fintype B] {adj : B → W → Prop}

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem next_mid {n : ℕ} (i : Fin n) (h : i.val+1 < n) :
    next i = ⟨i.val+1,h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

private theorem next_end {n : ℕ} (i : Fin n) (h : i.val+1 = n) :
    next i = ⟨0,by have := i.isLt; omega⟩ := by
  apply Fin.ext
  simp [next,h]

def cycleShift {n : ℕ} (h : 0 < n) : Fin n ≃ Fin n :=
  (Fin.castOrderIso (show n = (n-1)+1 by omega)).toEquiv.trans
    ((NicePath.previous (n-1)).symm.trans (Fin.castOrderIso (show (n-1)+1=n by omega)).toEquiv)

theorem cycleShift_apply {n : ℕ} (h : 0 < n) (i : Fin n) :
    cycleShift h i = next i := by
  apply Fin.ext
  change (if i.val = n-1 then 0 else i.val+1) = (i.val+1)%n
  have hi := i.isLt
  by_cases hs : i.val+1 < n
  · rw [if_neg (by omega),Nat.mod_eq_of_lt hs]
  · rw [if_pos (by omega),show i.val+1 = n by omega,Nat.mod_self]

/-- A shortcut through private matched pairs splits one exchange into
two shorter cycle flips. The second flip traverses the private pairs
in reverse order, restoring their original partners. -/
theorem split_shortcut (M N : Perfect adj) (a b l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hla : l < a) (hlb : l < b)
    (c : Fin (a+b) → B) (hc : Function.Injective c)
    (hcyc : ∀ i, N.val (c i) = M.val (c (next i)))
    (hoff : ∀ x, x ∉ Set.range c → N.val x = M.val x)
    (s : Fin (l+1) → B) (hs : Function.Injective s)
    (hs₀ : s 0 = c ⟨0,by omega⟩) (hs₁ : s (Fin.last l) = c ⟨a,by omega⟩)
    (hsOff : ∀ i : Fin (l+1), 0 < i.val → i.val < l → s i ∉ Set.range c)
    (hstep : ∀ i : Fin l, adj (s i.castSucc) (M.val (s i.succ))) :
    ∃ T : Perfect adj, Cycle M T (b+l) ∧ Cycle T N (a+l-1) := by
  classical
  let d (i : Fin (b+l)) :=
    if h : i.val < l then s ⟨i.val,by omega⟩ else c ⟨a+(i.val-l),by have := i.isLt; omega⟩
  have dS (i : Fin (b+l)) (hi : i.val < l) : d i = s ⟨i.val,by omega⟩ := dif_pos hi
  have dC (i : Fin (b+l)) (hi : l ≤ i.val) :
      d i = c ⟨a+(i.val-l),by have := i.isLt; omega⟩ := dif_neg (not_lt_of_ge hi)
  have hs_ne_c (i : Fin (l+1)) (hi : i.val < l) (j : Fin (a+b)) (hj : 0 < j.val) :
      s i ≠ c j := by
    intro H
    by_cases hz : i.val = 0
    · rw [show i = 0 from Fin.ext hz,hs₀] at H
      have he := congrArg Fin.val (hc H)
      omega
    · exact hsOff i (by omega) hi ⟨j,H.symm⟩
  have hd : Function.Injective d := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases hi' : i.val < l <;> by_cases hj' : j.val < l
    · rw [dS _ hi',dS _ hj'] at he
      exact congrArg Fin.val (hs he)
    · rw [dS _ hi',dC _ (by omega : l ≤ j.val)] at he
      exact (hs_ne_c _ hi' _ (by change 0 < a+(j.val-l); omega) he).elim
    · rw [dC _ (by omega : l ≤ i.val),dS _ hj'] at he
      exact (hs_ne_c _ hj' _ (by change 0 < a+(i.val-l); omega) he.symm).elim
    · rw [dC _ (by omega : l ≤ i.val),dC _ (by omega : l ≤ j.val)] at he
      have he' := congrArg Fin.val (hc he)
      change a+(i.val-l) = a+(j.val-l) at he'
      omega
  let ρ := NicePath.extendPermutation d hd (cycleShift (by omega : 0 < b+l))
  have hρ (i : Fin (b+l)) : ρ (d i) = d (next i) := by
    rw [NicePath.extendPermutation_on,cycleShift_apply]
  have hEdge (i : Fin (b+l)) : adj (d i) (M.val (d (next i))) := by
    have hi := i.isLt
    by_cases h₁ : i.val < l
    · have hlt : i.val+1 < b+l := by omega
      rw [next_mid i hlt,dS i h₁]
      let j : Fin l := ⟨i.val,h₁⟩
      have h := hstep j
      by_cases h₂ : i.val+1 < l
      · rw [dS _ h₂]
        exact h
      · have hl' : i.val+1 = l := by omega
        rw [dC _ (by omega : l ≤ i.val+1)]
        have he : j.succ = Fin.last l := Fin.ext hl'
        rw [he,hs₁] at h
        simpa [hl'] using h
    · have h₀ : l ≤ i.val := by omega
      let j : Fin (a+b) := ⟨a+(i.val-l),by omega⟩
      rw [dC i h₀]
      change adj (c j) (M.val (d (next i)))
      have h := N.property (c j)
      by_cases h₂ : i.val+1 < b+l
      · rw [next_mid i h₂,dC _ (by omega : l ≤ i.val+1)]
        rw [hcyc j,next_mid j (by change a+(i.val-l)+1 < a+b; omega)] at h
        have he : a+(i.val+1-l) = a+(i.val-l)+1 := by omega
        simpa [he] using h
      · have hi' : i.val+1 = b+l := by omega
        rw [next_end i hi',dS _ hl]
        rw [hcyc j,next_end j (by change a+(i.val-l)+1 = a+b; omega)] at h
        simpa [hs₀] using h
  let T : Perfect adj := ⟨ρ.trans M.val,fun x => by
    change adj x (M.val (ρ x))
    by_cases h : x ∈ Set.range d
    · obtain ⟨i,rfl⟩ := h
      rw [hρ]
      exact hEdge i
    · rw [NicePath.extendPermutation_off d hd _ x h]
      exact M.property x⟩
  have htOn (i : Fin (b+l)) : T.val (d i) = M.val (d (next i)) := by
    change M.val (ρ (d i)) = _
    rw [hρ]
  have htOff (x : B) (h : x ∉ Set.range d) : T.val x = M.val x := by
    change M.val (ρ x) = _
    rw [NicePath.extendPermutation_off d hd _ x h]
  refine ⟨T,⟨d,by omega,hd,htOn,htOff⟩,?_⟩
  let u (i : Fin (a+l-1)) :=
    if h : i.val < a then c ⟨i.val,by omega⟩ else s ⟨a+l-1-i.val,by have := i.isLt; omega⟩
  have uC (i : Fin (a+l-1)) (h : i.val < a) : u i = c ⟨i.val,by omega⟩ := dif_pos h
  have uS (i : Fin (a+l-1)) (h : a ≤ i.val) :
      u i = s ⟨a+l-1-i.val,by have := i.isLt; omega⟩ := dif_neg (not_lt_of_ge h)
  have hu : Function.Injective u := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases hi' : i.val < a <;> by_cases hj' : j.val < a
    · rw [uC i hi',uC j hj'] at he
      exact congrArg Fin.val (hc he)
    · rw [uC i hi',uS j (by omega : a ≤ j.val)] at he
      exact (hsOff _ (by change 0 < a+l-1-j.val; omega)
        (by change a+l-1-j.val < l; omega) ⟨_,he⟩).elim
    · rw [uS i (by omega : a ≤ i.val),uC j hj'] at he
      exact (hsOff _ (by change 0 < a+l-1-i.val; omega)
        (by change a+l-1-i.val < l; omega) ⟨_,he.symm⟩).elim
    · rw [uS i (by omega : a ≤ i.val),uS j (by omega : a ≤ j.val)] at he
      have he' := congrArg Fin.val (hs he)
      change a+l-1-i.val = a+l-1-j.val at he'
      omega
  have hOffD (j : Fin (a+b)) (hj₀ : 0 < j.val) (hj₁ : j.val < a) :
      c j ∉ Set.range d := by
    rintro ⟨i,hi⟩
    by_cases h : i.val < l
    · rw [dS i h] at hi
      exact hs_ne_c _ h j hj₀ hi
    · rw [dC i (by omega : l ≤ i.val)] at hi
      have he := congrArg Fin.val (hc hi)
      change a+(i.val-l) = j.val at he
      omega
  have hLate (j : Fin (a+b)) (hj : a ≤ j.val) : T.val (c j) = N.val (c j) := by
    let i : Fin (b+l) := ⟨l+(j.val-a),by have := j.isLt; omega⟩
    have hi : d i = c j := by
      rw [dC i (by dsimp [i]; omega)]
      congr 1
      apply Fin.ext
      change a+(l+(j.val-a)-l)=j.val
      omega
    rw [← hi,htOn,hi,hcyc]
    congr 1
    by_cases H : j.val+1 < a+b
    · have H' : i.val+1 < b+l := by dsimp [i]; omega
      rw [next_mid i H',next_mid j H,dC _ (by dsimp [i]; omega : l ≤ i.val+1)]
      congr 1
      apply Fin.ext
      change a+(l+(j.val-a)+1-l)=j.val+1
      omega
    · have H' : i.val+1 = b+l := by dsimp [i]; have := j.isLt; omega
      rw [next_end i H',next_end j (by have := j.isLt; omega),dS _ hl,hs₀]
  have hS (j : Fin l) : T.val (s j.castSucc) = M.val (s j.succ) := by
    let i : Fin (b+l) := ⟨j.val,by have := j.isLt; omega⟩
    rw [← dS i j.isLt,htOn,next_mid i (by have := j.isLt; dsimp [i]; omega)]
    congr 1
    by_cases H : j.val+1 < l
    · rw [dS _ H]
      rfl
    · rw [dC _ (by have := j.isLt; omega : l ≤ j.val+1)]
      have he : j.succ = Fin.last l := Fin.ext (by have := j.isLt; omega)
      rw [he,hs₁]
      congr 1
      apply Fin.ext
      change a+(j.val+1-l)=a
      omega
  refine ⟨u,by omega,hu,?_,?_⟩
  · intro i
    have hi := i.isLt
    by_cases h₁ : i.val+1 < a
    · have h₂ : i.val+1 < a+l-1 := by omega
      rw [uC i (by omega),next_mid i h₂,uC _ h₁,hcyc,next_mid _ (by change i.val+1<a+b; omega)]
      symm
      exact htOff _ (hOffD _ (by change 0<i.val+1; omega) h₁)
    · by_cases h₂ : i.val < a
      · have hi' : i.val+1 = a := by omega
        rw [uC i h₂,hcyc,next_mid _ (by change i.val+1<a+b; omega)]
        have hLast : (⟨i.val+1,by omega⟩ : Fin (a+b)) = ⟨a,by omega⟩ := Fin.ext hi'
        rw [hLast,← hs₁]
        let j : Fin l := ⟨l-1,by omega⟩
        have hj : j.succ = Fin.last l := Fin.ext (by change l-1+1=l; omega)
        rw [← hj,← hS j]
        congr 1
        by_cases h₃ : 1 < l
        · rw [next_mid i (by omega),uS _ (by change a ≤ i.val+1; omega)]
          congr 1
          apply Fin.ext
          change a+l-1-(i.val+1)=l-1
          omega
        · rw [next_end i (by omega),uC _ ha,← hs₀]
          congr 1
          apply Fin.ext
          change 0=l-1
          omega
      · have h₂' : a ≤ i.val := by omega
        let j : Fin l := ⟨a+l-1-i.val-1,by omega⟩
        have hj : j.succ.val = a+l-1-i.val := by dsimp [j]; omega
        rw [uS i h₂',show (⟨a+l-1-i.val,by omega⟩ : Fin (l+1)) = j.succ from Fin.ext hj.symm,
          hoff _ (hsOff _ (by omega) (by rw [hj]; omega)),← hS j]
        congr 1
        by_cases H : i.val+1 < a+l-1
        · rw [next_mid i H,uS _ (by change a ≤ i.val+1; omega)]
          congr 1
          apply Fin.ext
          change a+l-1-(i.val+1)=a+l-1-i.val-1
          omega
        · rw [next_end i (by omega),uC _ ha,← hs₀]
          congr 1
          apply Fin.ext
          change 0=a+l-1-i.val-1
          omega
  · intro x hout
    by_cases hC : x ∈ Set.range c
    · obtain ⟨j,rfl⟩ := hC
      by_cases hj : j.val < a
      · have hi : j.val < a+l-1 := by have := j.isLt; omega
        exact (hout ⟨⟨j.val,hi⟩,uC _ hj⟩).elim
      · exact (hLate j (by omega)).symm
    · rw [hoff x hC]
      symm
      apply htOff
      rintro ⟨i,hi⟩
      by_cases h : i.val < l
      · rw [dS i h] at hi
        by_cases hz : i.val = 0
        · rw [show (⟨i.val,by omega⟩ : Fin (l+1)) = 0 from Fin.ext hz,hs₀] at hi
          exact hC ⟨_,hi⟩
        · have hidx : a+l-1-i.val < a+l-1 := by omega
          let j : Fin (a+l-1) := ⟨a+l-1-i.val,hidx⟩
          have hj : a ≤ j.val := by dsimp [j]; omega
          have he : u j = s ⟨i.val,by omega⟩ := by
            rw [uS j hj]
            congr 1
            apply Fin.ext
            change a+l-1-(a+l-1-i.val)=i.val
            omega
          exact hout ⟨j,he.trans hi⟩
      · rw [dC i (by omega : l ≤ i.val)] at hi
        exact hC ⟨_,hi⟩

/-- Each off-cycle shortcut between two cycle pairs has length at least
their undirected cycle distance in a critical flip. -/
theorem critical_no_shortcut (M N : Perfect adj) (a b l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (c : Fin (a+b) → B) (hc : Function.Injective c)
    (hcyc : ∀ i, N.val (c i) = M.val (c (next i)))
    (hoff : ∀ x, x ∉ Set.range c → N.val x = M.val x)
    (critical : ¬ Ear.CapRoute Cycle (a+b-1) M N)
    (s : Fin (l+1) → B) (hs : Function.Injective s)
    (hs₀ : s 0 = c ⟨0,by omega⟩) (hs₁ : s (Fin.last l) = c ⟨a,by omega⟩)
    (hsOff : ∀ i : Fin (l+1), 0 < i.val → i.val < l → s i ∉ Set.range c)
    (hstep : ∀ i : Fin l, adj (s i.castSucc) (M.val (s i.succ))) :
    min a b ≤ l := by
  by_contra H
  have hla : l < a := by omega
  have hlb : l < b := by omega
  obtain ⟨T,hf,hg⟩ := split_shortcut M N a b l ha hb hl hla hlb c hc hcyc hoff s hs hs₀ hs₁ hsOff hstep
  exact critical ((Relation.ReflTransGen.single ⟨b+l,by omega,hf⟩).tail ⟨a+l-1,by omega,hg⟩)

end PmrLogGap.RelativeRoute
