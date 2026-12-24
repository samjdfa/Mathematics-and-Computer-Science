import MMS.OrderedShares

open scoped BigOperators

namespace MMS

/-- Reassign the two deficient bundles so that the divider keeps one
and the other receives a copy of the prescribed good. -/
theorem repair_two_bundles {A M : Type*} [DecidableEq A] [DecidableEq M]
    (v : A → M → ℤ) (share loss : ℤ)
    (B : A → Finset M) (divider other : A) (hd : divider ≠ other)
    (hdis : Pairwise (fun a b => Disjoint (B a) (B b)))
    (hs : ∀ a, a ≠ divider → a ≠ other → share ≤ ∑ g ∈ B a, v a g)
    (hdiv : ∀ a, a = divider ∨ a = other → share ≤ ∑ g ∈ B a, v divider g)
    (hother : ∀ a, a = divider ∨ a = other → share-loss ≤ ∑ g ∈ B a, v other g)
    (copy : M) (hcopy : loss ≤ v other copy) :
    ∃ C : A → Finset M, ∀ a, share ≤ ∑ g ∈ C a, v a g ∧
      ∃ P : A ≃ A, ∃ recipient : A,
        ∀ b, C b = if b = recipient then insert copy (B (P b)) else B (P b) := by
  have hmake (P : A ≃ A) (hp : P divider = divider ∨ P divider = other)
      (ho : P other = divider ∨ P other = other)
      (hfix : ∀ a, a ≠ divider → a ≠ other → P a = a)
      (havoid : copy ∉ B (P other)) :
      ∃ C : A → Finset M, ∀ a, share ≤ ∑ g ∈ C a, v a g ∧
        ∃ P : A ≃ A, ∃ recipient : A,
          ∀ b, C b = if b = recipient then insert copy (B (P b)) else B (P b) := by
    let C (a : A) := if a = other then insert copy (B (P a)) else B (P a)
    refine ⟨C,fun a => ⟨?_,P,other,fun _ => rfl⟩⟩
    by_cases h : a = other
    · subst a
      have hl := hother (P other) ho
      simp only [C,if_pos rfl,Finset.sum_insert havoid]
      omega
    · simp only [C,if_neg h]
      by_cases hn : a = divider
      · subst a
        exact hdiv _ hp
      · rw [hfix a hn h]
        exact hs a hn h
  by_cases hc : copy ∈ B other
  · apply hmake (Equiv.swap divider other)
    · exact Or.inr (Equiv.swap_apply_left _ _)
    · exact Or.inl (Equiv.swap_apply_right _ _)
    · exact fun a h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
    · simpa only [Equiv.swap_apply_right] using
        (fun h : copy ∈ B divider => Finset.disjoint_left.mp (hdis hd) h hc)
  · exact hmake (Equiv.refl _) (Or.inl rfl) (Or.inr rfl) (fun _ _ _ => rfl) hc

namespace EG

inductive Good (n k : ℕ)
  | P | Q
  | X (j : Fin (2*k)) | Y (j : Fin (2*k)) | Z (j : Fin (2*k))
  | G (j : Fin k) | D (j : Fin (n-2*k-2))
  deriving DecidableEq

abbrev Slot (n k : ℕ) := Bool ⊕ (Fin (2*k) ⊕ Fin (n-2*k-2))

def H (k : ℕ) : ℤ := 17*(k:ℤ)^2
def T (k : ℕ) : ℤ := 4*k*H k
def U (k : ℕ) : ℤ := 7*(k:ℤ)^3-(k^2/2 : ℕ)
def x {k : ℕ} (j : Fin (2*k)) : ℤ := k*(6*(k:ℤ)+j.val)

def value {n k : ℕ} (S : Finset (Fin (2*k))) : Good n k → ℤ
  | .P => 3*(T k-U k)
  | .Q => 3*(T k-k*H k+U k)-k
  | .X j => 3*x j-(if j ∈ S then 0 else 1)
  | .Y j => 3*(H k-x j)+(if j ∈ S then 1 else 0)
  | .Z _ => 3*(T k-H k)+1
  | .G _ => 3*H k-1
  | .D _ => 3*T k

def pBundle {n k : ℕ} (S : Finset (Fin (2*k))) : Finset (Good n k) :=
  insert .P (S.image Good.X)

def qBundle {n k : ℕ} (S : Finset (Fin (2*k))) : Finset (Good n k) :=
  insert .Q (S.image Good.Y)

private theorem matched_indicator {L : Type*} [DecidableEq L] (S R : Finset L) :
    (∑ j ∈ S, if j ∈ R then (1 : ℤ) else 0) = S.card - (S \ R).card ∧
    (∑ j ∈ S, if j ∈ R then (0 : ℤ) else 1) = (S \ R).card := by
  have hfilter : S.filter (fun j => j ∉ R) = S \ R := by
    ext j
    simp
  have h₂ : (∑ j ∈ S, if j ∈ R then (0 : ℤ) else 1) = (S \ R).card := by
    trans ∑ j ∈ S, if j ∉ R then (1 : ℤ) else 0
    · exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp_all)
    · rw [← Finset.sum_filter,hfilter]
      simp
  have h₁ : (∑ j ∈ S, (if j ∈ R then (1 : ℤ) else 0) +
        (if j ∈ R then 0 else 1)) = S.card := by
    trans ∑ _j ∈ S, (1 : ℤ)
    · exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> norm_num)
    · simp
  rw [Finset.sum_add_distrib,h₂] at h₁
  exact ⟨by omega,h₂⟩

theorem special_values {n k : ℕ} (S R : Finset (Fin (2*k)))
    (hcard : S.card = k) (hx : ∑ j ∈ S, x j = U k) :
    (∑ g ∈ (pBundle S : Finset (Good n k)), value R g) = 3*T k-((S \ R).card : ℤ) ∧
    (∑ g ∈ (qBundle S : Finset (Good n k)), value R g) = 3*T k-((S \ R).card : ℤ) := by
  have hinjX : Set.InjOn (Good.X : Fin (2*k) → Good n k) (↑S : Set (Fin (2*k))) := by
    intro a _ b _ h
    exact Good.X.inj h
  have hinjY : Set.InjOn (Good.Y : Fin (2*k) → Good n k) (↑S : Set (Fin (2*k))) := by
    intro a _ b _ h
    exact Good.Y.inj h
  obtain ⟨h₁,h₂⟩ := matched_indicator S R
  have hH : (∑ j ∈ S, (H k-x j)) = k*H k-U k := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard,hx]
  constructor
  · rw [pBundle,Finset.sum_insert (by simp),Finset.sum_image hinjX]
    simp only [value,Finset.sum_sub_distrib,← Finset.mul_sum,hx,h₂]
    ring
  · rw [qBundle,Finset.sum_insert (by simp),Finset.sum_image hinjY]
    simp only [value,Finset.sum_add_distrib,← Finset.mul_sum,hH,h₁,hcard]
    ring

theorem minimum_value {n k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin (2*k))) (g : Good n k) :
    (k : ℤ) < value S g := by
  have hk' : 1 ≤ (k : ℤ) := by exact_mod_cast hk
  have hsq : (k:ℤ) ≤ (k:ℤ)^2 := by nlinarith
  have hcube : (k:ℤ)^2 ≤ (k:ℤ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℤ)) (sub_nonneg.mpr hk')]
  have hdiv : ((k^2/2 : ℕ) : ℤ) ≤ (k:ℤ)^2 := by
    exact_mod_cast (Nat.div_le_self (k^2) 2)
  cases g with
  | P => simp only [value,T,H,U]; nlinarith
  | Q => simp only [value,T,H,U]; nlinarith
  | X j =>
    have hj : (0:ℤ) ≤ j.val := by positivity
    simp only [value,x]
    split <;> nlinarith [mul_nonneg (show (0:ℤ) ≤ k by omega) hj]
  | Y j =>
    have hj : (j.val:ℤ) ≤ 2*k := by exact_mod_cast j.isLt.le
    have hmul := mul_le_mul_of_nonneg_left hj (show (0:ℤ) ≤ k by omega)
    simp only [value,H,x]
    split <;> nlinarith
  | Z j => simp only [value,T,H]; nlinarith
  | G j => simp only [value,H]; nlinarith
  | D j => simp only [value,T,H]; nlinarith

/-- The divider's label set determines the ordinary slots used by the
labelled Z goods, and the two special slots contain the X and Y
goods selected by the divider. -/
def owner {n k : ℕ} {S : Finset (Fin (2*k))}
    (m : {j : Fin (2*k) // j ∈ S} ≃ Fin k) : Good n k → Slot n k
  | .P => .inl false
  | .Q => .inl true
  | .X j => if j ∈ S then .inl false else .inr (.inl j)
  | .Y j => if j ∈ S then .inl true else .inr (.inl j)
  | .Z j => .inr (.inl j)
  | .G i => .inr (.inl (m.symm i).val)
  | .D i => .inr (.inr i)

noncomputable def bundles {n k : ℕ} {S : Finset (Fin (2*k))}
    (m : {j : Fin (2*k) // j ∈ S} ≃ Fin k) (b : Slot n k) : Finset (Good n k) :=
  match b with
  | .inl false => pBundle S
  | .inl true => qBundle S
  | .inr (.inl j) =>
    if h : j ∈ S then {.Z j, .G (m ⟨j,h⟩)} else {.Z j, .X j, .Y j}
  | .inr (.inr i) => {.D i}

theorem mem_bundles {n k : ℕ} {S : Finset (Fin (2*k))}
    (m : {j : Fin (2*k) // j ∈ S} ≃ Fin k) (b : Slot n k) (g : Good n k) :
    g ∈ bundles m b ↔ owner m g = b := by
  obtain b | (j | i) := b
  · cases b <;> cases g <;> simp [bundles,owner,pBundle,qBundle] <;> split <;> simp_all
  · by_cases h : j ∈ S
    · have hm (i : Fin k) : (m.symm i).val = j ↔ i = m ⟨j,h⟩ := by
        constructor
        · intro hi
          have hh : m.symm i = ⟨j,h⟩ := Subtype.ext hi
          simpa using congrArg m hh
        · intro hi
          simp [hi]
      cases g <;> simp [bundles,owner,h,hm] <;> split <;> simp_all [eq_comm]
    · have hm (i : Fin k) : (m.symm i).val ≠ j :=
        fun he => h (he ▸ (m.symm i).property)
      cases g <;> simp [bundles,owner,h,hm] <;> split <;> simp_all [eq_comm]
  · cases g <;> simp [bundles,owner] <;> split <;> simp_all

theorem ordinary_values {n k : ℕ} {S : Finset (Fin (2*k))}
    (m : {j : Fin (2*k) // j ∈ S} ≃ Fin k) (R : Finset (Fin (2*k)))
    (b : Fin (2*k) ⊕ Fin (n-2*k-2)) :
    3*T k ≤ ∑ g ∈ bundles m (.inr b), value R g := by
  cases b with
  | inr i => simp [bundles,value]
  | inl j =>
    by_cases hs : j ∈ S
    · simp [bundles,hs,Finset.sum_insert,value]
      ring_nf
      exact le_rfl
    · simp [bundles,hs,Finset.sum_insert,value]
      split_ifs <;> omega

theorem prescribed_good_full {n k : ℕ} (hk : 1 ≤ k)
    (labels : Slot n k → Finset (Fin (2*k)))
    (hcard : ∀ a, (labels a).card = k)
    (hweight : ∀ a, ∑ j ∈ labels a, x j = U k)
    (g : Good n k) :
    ∃ C : Slot n k → Finset (Good n k),
      (∀ a, 3*T k ≤ ∑ t ∈ C a, value (labels a) t) ∧
      ∃ B : Slot n k → Finset (Good n k),
        Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        (∀ t, ∃ a, t ∈ B a) ∧
        ∃ P : Slot n k ≃ Slot n k, ∃ recipient : Slot n k,
          ∀ a, C a = if a = recipient then insert g (B (P a)) else B (P a) := by
  classical
  let divider : Slot n k := .inl false
  let other : Slot n k := .inl true
  let S := labels divider
  let m : {j : Fin (2*k) // j ∈ S} ≃ Fin k :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe,hcard,S])
  let B := bundles m
  have hdis : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hab
    exact Finset.disjoint_left.mpr (fun _ ha hb =>
      hab (((mem_bundles m _ _).mp ha).symm.trans ((mem_bundles m _ _).mp hb)))
  have hOrd a (ha : a ≠ divider) (hb : a ≠ other) :
      3*T k ≤ ∑ t ∈ B a, value (labels a) t := by
    rcases a with a | a
    · cases a <;> contradiction
    · exact ordinary_values m (labels (.inr a)) a
  have hSpecial a (ha : a = divider ∨ a = other) (R : Finset (Fin (2*k))) :
      (∑ t ∈ B a, value R t) = 3*T k-((S \ R).card : ℤ) := by
    obtain ⟨hp,hq⟩ := special_values (n := n) S R (hcard divider) (hweight divider)
    rcases ha with rfl | rfl
    · exact hp
    · exact hq
  have hDiv a (ha : a = divider ∨ a = other) :
      3*T k ≤ ∑ t ∈ B a, value (labels divider) t := by simp [hSpecial a ha,S]
  have hOther a (ha : a = divider ∨ a = other) :
      3*T k-(k:ℤ) ≤ ∑ t ∈ B a, value (labels other) t := by
    have hc : (S \ labels other).card ≤ k := by
      rw [← hcard divider]
      exact Finset.card_le_card Finset.sdiff_subset
    rw [hSpecial a ha]
    exact sub_le_sub_left (by exact_mod_cast hc) _
  obtain ⟨C,hC⟩ := repair_two_bundles (fun a => value (labels a)) (3*T k) k B
    divider other (by decide) hdis hOrd hDiv hOther g (minimum_value hk _ _).le
  exact ⟨C,fun a => (hC a).1,B,hdis,fun t => ⟨owner m t,(mem_bundles m _ _).mpr rfl⟩,(hC divider).2⟩

theorem prescribed_good {n k : ℕ} (hk : 1 ≤ k)
    (labels : Slot n k → Finset (Fin (2*k)))
    (hcard : ∀ a, (labels a).card = k)
    (hweight : ∀ a, ∑ j ∈ labels a, x j = U k)
    (g : Good n k) :
    ∃ C : Slot n k → Finset (Good n k),
      (∀ a, 3*T k ≤ ∑ t ∈ C a, value (labels a) t) ∧
      ∃ B : Slot n k → Finset (Good n k),
        Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        ∃ P : Slot n k ≃ Slot n k, ∃ recipient : Slot n k,
          ∀ a, C a = if a = recipient then insert g (B (P a)) else B (P a) := by
  obtain ⟨C,hC,B,hDis,_,hFinal⟩ := prescribed_good_full hk labels hcard hweight g
  exact ⟨C,hC,B,hDis,hFinal⟩

end EG
end MMS
