import MMS.PrescribedCopy

namespace MMS.FG

inductive Kind
  | A (k : ℕ) | S (k : ℕ) | L (k : ℕ)
  | top | inter (k : ℕ) | bottom (k : ℕ) | single | zero
  deriving DecidableEq

def W (ell : ℕ) : ℤ := 24*(ell:ℤ)+17
def share (ell : ℕ) : ℤ := 4*W ell-3
def parity (τ : Bool) (k : ℕ) : ℤ := if k%2 = τ.toNat then 0 else 1

theorem parity_next (τ : Bool) (k : ℕ) : parity τ (k+1) = 1-parity τ k := by
  cases τ <;> simp only [parity,Bool.toNat] <;> split_ifs <;> omega

theorem parity_other (τ : Bool) (k : ℕ) : parity (!τ) k = 1-parity τ k := by
  cases τ <;> simp only [parity,Bool.toNat,Bool.not_false,Bool.not_true] <;> split_ifs <;> omega

def weight (ell : ℕ) : Kind → ℤ
  | .A k => 8*(k:ℤ)+3
  | .S k => 8*(k:ℤ)+2
  | .L k => 8*(k:ℤ)+5
  | .top => W ell-9
  | .inter k => W ell-9-8*k-16*(k+1)
  | .bottom k => W ell-9-24*k
  | .single => W ell
  | .zero => 0

def deduction (τ : Bool) : Kind → ℤ
  | .A k => parity τ k
  | .S k | .L k => 1-parity τ k
  | .top | .single => 3
  | .inter _ => 2
  | .bottom _ | .zero => 0

def value (ell : ℕ) (τ : Bool) (g : Kind) := 4*weight ell g-deduction τ g
def bundleValue (ell : ℕ) (τ : Bool) (B : List Kind) := (B.map (value ell τ)).sum

def header : List (Bool × List Kind) :=
  [(false,[.top,.A 0,.A 0,.A 0]),
   (false,[.inter 0,.S 0,.S 1,.L 1]),
   (true,[.inter 0,.A 0,.A 1,.A 1]),
   (true,[.inter 0,.L 0,.S 1,.A 1])]

theorem header_values (ell : ℕ) :
    header.map (fun (τ,B) => bundleValue ell τ B) =
      [share ell,share ell,share ell,share ell+4] := by
  simp [header,bundleValue,value,weight,deduction,parity,share]
  constructor <;> try constructor <;> ring

def ap (k : ℕ) : List Kind := [.inter k,.A k,.A (k+1),.A (k+1)]
def sq (k : ℕ) : List Kind := [.inter k,.S k,.S (k+1),.L (k+1)]
def lq (k : ℕ) : List Kind := [.inter k,.L k,.S (k+1),.S (k+1)]
def bp (k : ℕ) : List Kind := [.bottom k,.A k,.A k,.A k]
def bq (k : ℕ) : List Kind := [.bottom k,.S k,.S k,.L k]

theorem ap_value (ell k : ℕ) (τ : Bool) (h : parity τ k = 1) :
    bundleValue ell τ (ap k) = share ell := by
  simp [ap,bundleValue,value,weight,deduction,parity_next,h,share]
  ring

theorem sq_value (ell k : ℕ) (τ : Bool) (h : parity τ k = 0) :
    bundleValue ell τ (sq k) = share ell := by
  simp [sq,bundleValue,value,weight,deduction,parity_next,h,share]
  ring

theorem lq_value (ell k : ℕ) (τ : Bool) (h : parity τ k = 0) :
    bundleValue ell τ (lq k) = share ell := by
  simp [lq,bundleValue,value,weight,deduction,parity_next,h,share]
  ring

theorem bottom_values (ell k : ℕ) (τ : Bool) :
    share ell ≤ bundleValue ell τ (bp k) ∧ share ell ≤ bundleValue ell τ (bq k) := by
  have h : parity τ k = 0 ∨ parity τ k = 1 := by
    unfold parity
    split <;> simp
  rcases h with h | h <;> constructor <;>
    simp [bp,bq,bundleValue,value,weight,deduction,share,h] <;> omega

/-- One level uses p and q parent triples, two child triples per
parent, and exactly three intermediate fillers per parent. -/
def interBundles (k p q : ℕ) : List (List Kind) :=
  List.replicate (3*p) (ap k) ++ List.replicate (2*q) (sq k) ++ List.replicate q (lq k)

def bottomBundles (k p q : ℕ) : List (List Kind) :=
  List.replicate p (bp k) ++ List.replicate q (bq k)

def tally (B : List (List Kind)) (g : Kind) := B.flatten.count g

theorem intermediate_tally (k p q : ℕ) :
    tally (interBundles k p q) (.inter k) = 3*(p+q) ∧
    tally (interBundles k p q) (.A k) = 3*p ∧
    tally (interBundles k p q) (.S k) = 2*q ∧
    tally (interBundles k p q) (.L k) = q ∧
    tally (interBundles k p q) (.A (k+1)) = 3*(2*p) ∧
    tally (interBundles k p q) (.S (k+1)) = 2*(2*q) ∧
    tally (interBundles k p q) (.L (k+1)) = 2*q := by
  have h₁ : k ≠ k+1 := by omega
  have h₂ : k+1 ≠ k := Ne.symm h₁
  simp [tally,interBundles,ap,sq,lq,h₁,h₂,List.count_flatten] <;> omega

theorem bottom_tally (k p q : ℕ) :
    tally (bottomBundles k p q) (.bottom k) = p+q ∧
    tally (bottomBundles k p q) (.A k) = 3*p ∧
    tally (bottomBundles k p q) (.S k) = 2*q ∧
    tally (bottomBundles k p q) (.L k) = q := by
  simp [tally,bottomBundles,bp,bq,List.count_flatten]

theorem interior_carry (c : ℕ) :
    (2*c+2*c)-2*c = 2*c ∧ 3*c+3*c = 3*(2*c) := by omega

/-- The final split consumes exactly the intermediate fillers and
leaves the prescribed number of bottom fillers at both levels. -/
theorem final_carry (c s : ℕ) (hs : s ≤ 2*c) :
    s/2 ≤ c ∧ (s+1)/2 ≤ c ∧
    s/2+(s+1)/2 = s ∧
    3*(s/2)+3*((s+1)/2) = 3*s ∧
    (c-s/2)+(c-(s+1)/2) = 2*c-s ∧
    (2*s-2*(s/2))+(2*s-2*((s+1)/2)) = 2*s ∧
    3*(s/2) ≤ 3*((s+1)/2) ∧ 3*((s+1)/2) ≤ 3*(s/2)+3 := by omega

theorem flexible_recipients (n b Δ a₀ a₁ : ℕ) (hb : 4 ≤ b)
    (ht : a₀+a₁+b+Δ = n) (h₀ : a₀ ≤ a₁+3) (h₁ : a₁ ≤ a₀+3)
    (x₀ x₁ : ℕ) (hx : x₀+x₁ = n) (hx₀ : x₀ ≤ x₁+1) (hx₁ : x₁ ≤ x₀+1) :
    a₀ ≤ x₀ ∧ a₁ ≤ x₁ ∧ (x₀-a₀)+(x₁-a₁) = b+Δ := by omega

/-- The sole smaller positive good is S₀. All other prescribed
positive goods can replace the A₀ in the third row. -/
theorem prescribed_replacement (ell : ℕ) (hell : 1 ≤ ell) (g : Kind)
    (hI : ∀ k, g = .inter k → k < ell) (hB : ∀ k, g = .bottom k → k ≤ ell)
    (hS : g ≠ .S 0) (hp : g ≠ .zero) :
    11 ≤ value ell true g := by
  cases g with
  | A k => simp [value,weight,deduction,parity]; split <;> omega
  | S k =>
    have hk : 0 < k := by
      by_contra H
      have : k = 0 := by omega
      exact hS (this ▸ rfl)
    simp [value,weight,deduction,parity]; split <;> omega
  | L k => simp [value,weight,deduction,parity]; split <;> omega
  | top => simp [value,weight,deduction,W]; omega
  | inter k =>
    have hk := hI k rfl
    simp [value,weight,deduction,W]
    omega
  | bottom k =>
    have hk := hB k rfl
    simp [value,weight,deduction,W]
    omega
  | single => simp [value,weight,deduction,W]; omega
  | zero => exact (hp rfl).elim

theorem prescribed_header_values (ell : ℕ) (g : Kind)
    (h : 11 ≤ value ell true g ∨ g = .S 0) :
    share ell ≤ bundleValue ell true
      (if g = .S 0 then [.inter 0,.S 0,.S 0,.A 1,.A 1] else [.inter 0,g,.A 1,.A 1]) := by
  rcases h with h | rfl
  · by_cases he : g = .S 0
    · subst g
      simp [bundleValue,share,value,weight,deduction,parity] at h ⊢
      omega
    · simp only [he,if_neg, bundleValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have hother : value ell true (.inter 0) + 2*value ell true (.A 1) = share ell-11 := by
        simp [value,weight,deduction,parity,share]
        ring
      omega
  · simp [bundleValue,share,value,weight,deduction,parity]
    omega

end MMS.FG
