import MMS.Profiles
/-! # Item types, integer scores and local prices -/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

inductive X where
  | small (r : ℕ)
  | large
  | ix (j : ℕ) (plus : Bool)
  deriving DecidableEq
inductive D where
  | zero
  | mid (k : ℕ)
  | best
  deriving DecidableEq
inductive Item where
  | z (s : Bool) (row : Row)
  | y (s : Bool) (j : ℕ)
  | w
  | x (s : Bool) (v : X)
  | p (s pref : Bool)
  | boost (g : D)
  deriving DecidableEq

def X.valid (A : Frame) : X → Prop
  | small r => r ≤ A.M
  | large => True
  | ix j _ => j < A.R

def X.r (A : Frame) (own : Bool) : X → ℕ
  | small r => r
  | large => A.F
  | ix j plus => A.base j + (if plus then (if own then 0 else A.M)
                           else if own then A.M else 5*A.M)

def X.low (A : Frame) : X → ℕ
  | small r => r
  | _ => A.F

def D.valid (A : Frame) : D → Prop
  | mid k => k < A.h
  | _ => True
def D.val (A : Frame) : D → ℕ
  | zero => 0
  | mid k => A.w k
  | best => A.F

def Slot.partner (own : Bool) : Slot → X
  | .leaf u => .small (u+1)
  | .mid _ y => .small y
  | .top _ => .large
  | .index j => .ix j own

def Slot.reduction (own : Bool) : Slot → D
  | .mid k _ => if own then .mid k else .zero
  | .top b => if !own && b then .best else .zero
  | _ => .zero

def Item.valid (A : Frame) : Item → Prop
  | .z _ r => Slot.Valid A r.1 ∧
      ∀ i, Slot.Valid A (Row.src r i) ∧ Slot.need A i (Row.src r i) ≤ Slot.bound A r.1
  | .y _ j => j < A.R
  | .w => True
  | .x _ xx => X.valid A xx
  | .p _ _ => True
  | .boost g => D.valid A g

def Item.lab : Item → ℤ
  | .z s _ => if s then 14 else 11
  | .y s _ => if s then 12 else 10
  | .w => 16
  | .x s _ => if s then 5 else 8
  | .p s _ => if s then 2 else 1
  | .boost _ => 0

def pval (A : Frame) (own pref : Bool) : ℕ :=
  if pref then (if own then A.M else 3*A.M) else 0

def Item.score (A : Frame) (i : Bool) : Item → ℤ
  | .z s r => Slot.need A (decide (s=i)) (Row.src r (decide (s=i)))
  | .y s j => (A.base j:ℤ) + if s = i then 0 else (A.M:ℤ)
  | .w => -3*(A.M:ℤ)
  | .x s xx => -(X.r A (decide (s=i)) xx : ℤ)
  | .p s pref => pval A (decide (s=i)) pref
  | .boost g => D.val A g

def Frame.C (A : Frame) : ℤ := 3*(A.R:ℤ)

-- s is the side with a missed leaf. The other side needs recipients.
def zp (A : Frame) (u : ℕ) (same : Bool) (z : Slot) : ℤ :=
  if same then (if Slot.bound A z ≤ u then 0 else A.C)
  else match z with
    | .leaf _ | .mid _ _ => 0
    | .index j => 3*(j:ℤ)
    | .top _ => A.C

def xp (A : Frame) (u : ℕ) (same : Bool) (x : X) : ℤ :=
  if same then (if X.low A x ≤ u then A.C else 0)
  else match x with
    | .small _ => A.C
    | .large => 0
    | .ix j plus => A.C-3*(j:ℤ)-(if plus then 1 else 3)

def Item.price (A : Frame) (s : Bool) (u : ℕ) : Item → ℤ
  | .z t r => zp A u (decide (t=s)) r.1
  | .y t j => if t=s then A.C else 3*(j:ℤ)+1
  | .w => A.C-1
  | .x t xx => xp A u (decide (t=s)) xx
  | .p t pref => if t ≠ s ∧ pref = true then 1 else 0
  | .boost g => if g = .best then A.C else 0

def Item.coin (k : ℕ) : Item → ℤ
  | .boost (.mid j) => if j = k then 1 else 0
  | _ => 0

variable (A : Frame)
theorem lab_range (x : Item) : 0 ≤ x.lab ∧ x.lab ≤ 16 := by
  cases x <;> simp only [Item.lab] <;> (try split_ifs) <;> decide

theorem partner_ok {z : Slot} (hz : Slot.Valid A z) (i : Bool) :
    X.valid A (z.partner i) ∧ D.valid A (z.reduction i) ∧
    Slot.need A i z + D.val A (z.reduction i) = X.r A i (z.partner i) := by
  cases z <;> cases i <;>
    simp [Slot.Valid,Slot.need,Slot.partner,Slot.reduction,X.valid,D.valid,X.r,D.val] at *
  all_goals try split_ifs <;> simp [D.valid,D.val]
  all_goals omega

theorem b_le {z : Slot} (hz : Slot.Valid A z) : Slot.bound A z ≤ A.F := by
  have := A.cap_min
  cases z with
  | index j => exact (by have := A.base_top (show j < A.R from hz); simp [Slot.bound]; omega)
  | _ => simp [Slot.Valid,Slot.bound] at * <;> omega

theorem score_range (i : Bool) (g : Item) (hg : g.valid A) :
    -(A.F:ℤ) ≤ g.score A i ∧ g.score A i ≤ A.F := by
  have hm := A.cap_min
  cases g with
  | z t r =>
    have hh := (hg.2 (decide (t=i))).2.trans (b_le A hg.1)
    simp only [Item.score]
    omega
  | y t j =>
    have hh := A.base_top (show j < A.R from hg)
    simp only [Item.score]
    split <;> omega
  | w => simp only [Item.score]; omega
  | x t x =>
    simp only [Item.score]
    cases x with
    | small r => change r ≤ A.M at hg; simp only [X.r]; omega
    | large => simp only [X.r]; omega
    | ix j pl =>
      have hh := A.base_top (show j < A.R from hg)
      simp only [X.r]
      split_ifs <;> omega
  | p t pr => simp only [Item.score,pval]; split_ifs <;> omega
  | boost g =>
    cases g with
    | mid k => have := A.wle k; simp only [Item.score,D.val]; omega
    | _ => simp only [Item.score,D.val]; omega

theorem price_nonneg (s : Bool) (u : ℕ) (g : Item) (hg : g.valid A) :
    0 ≤ g.price A s u := by
  have hr := A.rpos
  cases g with
  | z t r =>
    simp only [Item.price,zp]
    split
    · split <;> (try unfold Frame.C) <;> omega
    · cases r.1 <;> simp [Frame.C]
  | x t x =>
    cases x with
    | ix j p =>
      change j < A.R at hg
      simp only [Item.price,xp,Frame.C]
      split_ifs <;> omega
    | _ => simp only [Item.price,xp,Frame.C]; split_ifs <;> omega
  | _ => simp only [Item.price,Frame.C]; (try split_ifs) <;> omega

theorem need_bound (t i : Bool) (r : Row) (hr : (Item.z t r).valid A) :
    (Item.z t r).score A i ≤ (Slot.bound A r.1:ℤ) :=
  Int.ofNat_le.mpr (hr.2 (decide (t=i))).2

theorem priceZ_other (i s t : Bool) (u : ℕ) (ht : t ≠ s) (r : Row)
    (x : X) (g : D) (hr : (Item.z t r).valid A) (hx : X.valid A x) (hgv : D.valid A g)
    (ha : 0 ≤ (Item.z t r).score A i + (Item.x t x).score A i + (Item.boost g).score A i) :
    A.C - cap s i ≤ (Item.z t r).price A s u + (Item.x t x).price A s u +
      (Item.boost g).price A s u := by
  have hz := price_nonneg A s u _ hr
  have hx' := price_nonneg A s u (.x t x) hx
  have hc : 0 ≤ cap s i := by unfold cap; split <;> decide
  by_cases hg : g = .best
  · simp only [Item.price,hg,↓reduceIte] at hz hx' ⊢
    omega
  have hd : D.val A g < A.M := by
    cases g with
    | mid k => change k < A.h at hgv; exact Nat.pow_lt_pow_right A.bpos (show A.h-(k+1) < A.h by omega)
    | zero => exact A.mpos
    | best => contradiction
  have hb := need_bound A t i r hr
  have hv := hr.1
  have hm := A.mpos
  have hf := A.cap_min
  have hcond : X.r A (decide (t=i)) x ≤ Slot.bound A r.1 + A.M := by
    simp only [Item.score] at ha hb
    omega
  simp only [Item.price,hg,↓reduceIte,add_zero,zp,xp,decide_eq_false ht,Bool.false_eq_true] at hz hx' ⊢
  cases he : r.1 with
  | top _ => rw [he] at hz; simp only at *; omega
  | leaf v =>
    rw [he] at hv hcond
    change v < A.M at hv
    cases x with
    | small _ => simp; omega
    | large => simp only [Slot.bound,X.r] at hcond; omega
    | ix j _ =>
      have := A.base_min j
      simp only [Slot.bound,X.r] at hcond
      omega
  | mid k y =>
    rw [he] at hv hcond
    have hy : y ≤ A.M := hv.2.2
    cases x with
    | small _ => simp; omega
    | large => simp only [Slot.bound,X.r] at hcond; omega
    | ix j _ =>
      have := A.base_min j
      simp only [Slot.bound,X.r] at hcond
      omega
  | index j =>
    rw [he] at hv hcond hb
    have hj : j < A.R := hv
    have htop := A.base_top hj
    simp only [Slot.bound] at hcond hb
    cases x with
    | small _ => simp; omega
    | large => simp only [X.r] at hcond; omega
    | ix l pl =>
      have hle : l ≤ j := by
        apply le_of_not_gt
        intro h
        have := A.base_gap h
        simp only [X.r] at hcond
        omega
      by_cases hlj : l = j
      · subst l
        simp only [Item.score,X.r] at ha hb
        have he' : pl = true ∧ t = i := by
          by_cases hti : t = i <;> cases pl <;>
            simp [hti] at ha hb ⊢ <;> omega
        obtain ⟨rfl,rfl⟩ := he'
        simp [cap,Ne.symm ht]
        omega
      · simp only
        split <;> omega

end
end MMS
