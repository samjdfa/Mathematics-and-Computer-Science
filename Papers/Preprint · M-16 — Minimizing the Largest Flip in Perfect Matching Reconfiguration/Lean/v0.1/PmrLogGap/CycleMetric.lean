import PmrLogGap.CriticalShortcut

namespace PmrLogGap.DirectedBall

variable {V : Type*}

def Track (arc : V → V → Prop) (s : Fin (l+1) → V) : Prop :=
  ∀ i : Fin l, arc (s i.castSucc) (s i.succ)

theorem walk_track {arc : V → V → Prop} {x y : V} {l : ℕ} (p : Walk arc x y l) :
    ∃ s : Fin (l+1) → V, s 0 = x ∧ s (Fin.last l) = y ∧ Track arc s := by
  induction p with
  | nil x => exact ⟨fun _ => x,rfl,rfl,fun i => Fin.elim0 i⟩
  | @tail x y z l _ h ih =>
    obtain ⟨s,hx,hy,hs⟩ := ih
    let path (i : Fin (l+1+1)) := if h : i.val < l+1 then s ⟨i.val,h⟩ else z
    refine ⟨path,by simpa [path] using hx,by simp [path],?_⟩
    intro i
    have hi : i.val < l+1 := i.isLt
    change arc (path i.castSucc) (path i.succ)
    by_cases h' : i.val < l
    · simpa [path,hi,show i.val+1 < l+1 by omega] using hs ⟨i.val,h'⟩
    · have he : i.val = l := by omega
      have h' : ¬ i.val+1 < l+1 := by omega
      simpa [path,hi,h',he,hy] using h

def cycleDistance {n : ℕ} (i j : Fin n) : ℕ :=
  min (max i.val j.val-min i.val j.val) (n-(max i.val j.val-min i.val j.val))

theorem cycleDistance_self {n : ℕ} (i : Fin n) : cycleDistance i i = 0 := by simp [cycleDistance]

theorem cycleDistance_pos {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    0 < cycleDistance i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hn : i.val ≠ j.val := fun h' => h (Fin.ext h')
  unfold cycleDistance
  simp only [lt_min_iff]
  rcases lt_or_gt_of_ne hn with h' | h'
  · rw [max_eq_right h'.le,min_eq_left h'.le]
    omega
  · rw [max_eq_left h'.le,min_eq_right h'.le]
    omega

theorem cycleDistance_triangle {n : ℕ} (i j k : Fin n) :
    cycleDistance i k ≤ cycleDistance i j + cycleDistance j k := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  unfold cycleDistance
  omega

private theorem erase_loop {arc : V → V → Prop} {l : ℕ} {s : Fin (l+1) → V}
    (hs : Track arc s) {a b : Fin (l+1)} (hab : a < b) (he : s a = s b) :
    ∃ l' < l, ∃ t : Fin (l'+1) → V,
      t 0 = s 0 ∧ t (Fin.last l') = s (Fin.last l) ∧ Track arc t ∧
      ∀ i : Fin (l'+1), 0 < i.val → i.val < l' → ∃ j : Fin (l+1),
        0 < j.val ∧ j.val < l ∧ t i = s j := by
  have ha := a.isLt
  have hb := b.isLt
  let d := b.val-a.val
  let k := l-d
  have hd : 0 < d := by change 0 < b.val-a.val; omega
  have hdk : k+d = l := by dsimp [k,d]; omega
  let idx (i : Fin (k+1)) : Fin (l+1) :=
    if h : i.val ≤ a.val then ⟨i.val,by have := i.isLt; omega⟩
    else ⟨i.val+d,by have := i.isLt; omega⟩
  let t := s ∘ idx
  have hFirst : t 0 = s 0 := by simp [t,idx]
  have hLast : t (Fin.last k) = s (Fin.last l) := by
    by_cases h : k ≤ a.val
    · have h' : k = a.val := by dsimp [d,k] at *; omega
      have hb' : b.val = l := by dsimp [d,k] at *; omega
      change s (idx (Fin.last k)) = s (Fin.last l)
      rw [show idx (Fin.last k) = a by simp [idx,h,h']]
      simpa [show b = Fin.last l from Fin.ext hb'] using he
    · change s (idx (Fin.last k)) = s (Fin.last l)
      have hi : idx (Fin.last k) = Fin.last l := Fin.ext (by simp [idx,h,hdk])
      rw [hi]
  refine ⟨k,by omega,t,hFirst,hLast,?_,?_⟩
  · intro i
    have hi := i.isLt
    by_cases h₁ : i.val < a.val
    · have h₂ : i.val+1 ≤ a.val := by omega
      let j : Fin l := ⟨i.val,by omega⟩
      simpa [t,idx,h₁.le,h₂] using hs j
    · by_cases h₂ : i.val = a.val
      · have h₃ : ¬ i.val+1 ≤ a.val := by omega
        have hB : b.val < l := by dsimp [d,k] at *; omega
        let j : Fin l := ⟨b.val,hB⟩
        have hI : i.val+1+d = b.val+1 := by dsimp [d]; omega
        have he₁ : idx i.castSucc = a := Fin.ext (by simp [idx,h₂])
        have he₂ : idx i.succ = j.succ := Fin.ext (by simp [idx,h₃,hI,j])
        change arc (s (idx i.castSucc)) (s (idx i.succ))
        rw [he₁,he₂,he]
        exact hs j
      · have hn₁ : ¬ i.val ≤ a.val := by omega
        have hn₂ : ¬ i.val+1 ≤ a.val := by omega
        let j : Fin l := ⟨i.val+d,by omega⟩
        have hh : i.val+1+d=i.val+d+1 := by omega
        simpa [t,idx,hn₁,hn₂,hh,j] using hs j
  · intro i h₀ hi
    refine ⟨idx i,?_,?_,rfl⟩
    · by_cases h : i.val ≤ a.val <;> simp [idx,h] <;> omega
    · by_cases h : i.val ≤ a.val <;> simp [idx,h] <;> omega

/-- The chordless-segment estimate on a critical cycle extends to
arbitrary directed walks by splitting at cycle visits and deleting
loops between them. -/
theorem metric_from_segments {arc : V → V → Prop} {n : ℕ}
    (c : Fin n → V)
    (segment : ∀ (i j : Fin n) (l : ℕ) (s : Fin (l+1) → V),
      s 0 = c i → s (Fin.last l) = c j → Track arc s →
      Function.Injective s →
      (∀ v : Fin (l+1), 0 < v.val → v.val < l → s v ∉ Set.range c) →
      cycleDistance i j ≤ l) :
    ∀ (i j : Fin n) (l : ℕ), Walk arc (c i) (c j) l → cycleDistance i j ≤ l := by
  classical
  have aux (l : ℕ) (i j : Fin n) (s : Fin (l+1) → V)
      (h₀ : s 0 = c i) (h₁ : s (Fin.last l) = c j) (h : Track arc s) :
      cycleDistance i j ≤ l := by
    induction l using Nat.strong_induction_on generalizing i j with
    | h l ih =>
      by_cases hm : ∃ v : Fin (l+1), 0 < v.val ∧ v.val < l ∧ s v ∈ Set.range c
      · obtain ⟨v,hv₀,hvl,k,hk⟩ := hm
        let prefix (a : Fin (v.val+1)) := s ⟨a.val,by have := a.isLt; omega⟩
        let suffix (a : Fin (l-v.val+1)) := s ⟨v.val+a.val,by have := a.isLt; omega⟩
        have hpre : Track arc prefix := fun a => h ⟨a.val,by have := a.isLt; omega⟩
        have hsuf : Track arc suffix := by
          intro a
          let b : Fin l := ⟨v.val+a.val,by have := a.isLt; omega⟩
          exact h b
        have hpreLast : prefix (Fin.last v.val) = c k := hk.symm
        have hsufFirst : suffix 0 = c k := by simpa [suffix] using hk.symm
        have hsufLast : suffix (Fin.last (l-v.val)) = c j := by
          have he : v.val+(l-v.val)=l := Nat.add_sub_of_le hvl.le
          simpa [suffix,he] using h₁
        have hL := ih v.val hvl i k prefix h₀ hpreLast hpre
        have hR := ih (l-v.val) (by omega) k j suffix hsufFirst hsufLast hsuf
        exact (cycleDistance_triangle i k j).trans (by omega)
      · by_cases hs : Function.Injective s
        · exact segment i j l s h₀ h₁ h hs (fun v hv hv' hu => hm ⟨v,hv,hv',hu⟩)
        · push_neg at hs
          obtain ⟨a,b,he,hn⟩ := hs
          rcases lt_or_gt_of_ne hn with hab | hba
          · obtain ⟨l',hlt,t,hL,hR,ht,_⟩ := erase_loop h hab he
            exact (ih l' hlt i j t (hL.trans h₀) (hR.trans h₁) ht).trans hlt.le
          · obtain ⟨l',hlt,t,hL,hR,ht,_⟩ := erase_loop h hba he.symm
            exact (ih l' hlt i j t (hL.trans h₀) (hR.trans h₁) ht).trans hlt.le
  intro i j l P
  obtain ⟨s,h₀,h₁,h⟩ := walk_track P
  exact aux l i j s h₀ h₁ h

theorem cycleDistance_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cycleDistance (⟨0,hn⟩ : Fin n) i = min i.val (n-i.val) := by
  simp [cycleDistance]

end PmrLogGap.DirectedBall
