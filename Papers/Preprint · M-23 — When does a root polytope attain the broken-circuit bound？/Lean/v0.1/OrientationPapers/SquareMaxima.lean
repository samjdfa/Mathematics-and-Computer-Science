import OrientationPapers.Squares
import OrientationPapers.Poles
import OrientationPapers.Finite

namespace Papers.Squares

def chosen (a b : Shape) :=
  (a=1 ∧ (b=3 ∨ b=4)) ∨ (b=1 ∧ (a=3 ∨ a=4))

theorem sharp_loss (a b : Shape) (r q : Nat) (len : 1 ≤ r+q) (dir : q ≤ r)
    (ok : legal a b q = true) (bad : ¬ (q=0 ∧ chosen a b)) :
    ∃ j, loss (best (large a b) (r+q)) j < loss (exps a b r q) j := by
  let mixed := decide (q ≠ 0)
  let short := decide (r+q=1)
  let r₀ := if short || mixed then 1 else 2
  let q₀ := if mixed then 1 else 0
  have rr : r₀ ≤ r := by unfold r₀ short mixed; simp; split <;> omega
  have qq : q₀ ≤ q := by unfold q₀ mixed; simp; split <;> omega
  have ok₀ : legal a b q₀ = true := by
    by_cases h : q = 0
    · simpa [q₀,mixed,h] using ok
    · simp [q₀,mixed,h,legal]
  have excl : (short && mixed) = false := by simp [short,mixed]; omega
  have small := finite_comparison a b mixed short ok₀ excl
  have alt : mixed=true ∨ ¬ chosen a b := by
    by_cases h : q=0
    · exact .inr (fun u => bad ⟨h,u⟩)
    · exact .inl (by simp [mixed,h])
  obtain ⟨j,hj⟩ : ∃ j : Fin 8, loss (best (large a b) (r₀+q₀)) j.val <
      loss (exps a b r₀ q₀) j.val := by
    apply Classical.byContradiction
    intro no
    apply small.2.2.2 alt
    intro j
    exact Nat.le_antisymm (small.1 j) (Nat.le_of_not_gt (fun e => no ⟨j,e⟩))
  by_cases h : r+q=1
  · have u : r₀=r := by simp [r₀,short,h]; omega
    have v : q₀=q := by have z : q=0 := (by omega); simp [q₀,mixed,z]
    rw [u,v] at hj; exact ⟨_,hj⟩
  have base : r₀+q₀=2 := by
    unfold r₀ q₀; simp [short,h]; cases mixed <;> rfl
  let n := (r-r₀)+(q-q₀)
  have size : r+q=2+n := by unfold n; omega
  refine ⟨j.val+n,?_⟩
  rw [size,best_move,loss_move]
  rw [base] at hj
  have shift := shifted_loss (indices a b) r₀ q₀ (r-r₀) (q-q₀) j.val
  rw [Nat.add_sub_of_le rr,Nat.add_sub_of_le qq] at shift
  exact Nat.lt_of_lt_of_le hj shift

theorem weak_loss (a b : Shape) (r q : Nat) (len : 1 ≤ r+q) (dir : q ≤ r)
    (ok : legal a b q=true) (j : Nat) :
    loss (best (large a b) (r+q)) j ≤ loss (exps a b r q) j := by
  by_cases h : 2 ≤ r+q
  · exact long_path a b r q h dir ok j
  have hr : r=1 := by omega
  have hq : q=0 := by omega
  subst r; subst q
  have m := finite_comparison a b false true ok (by rfl)
  by_cases hj : j<8
  · exact m.1 ⟨j,hj⟩
  have bound : ∀ x ∈ exps a b 1 0, decide (x ≤ j)=true := by
    intro x hx
    have u := List.all_eq_true.mp m.2.2.1 x hx
    simp at u ⊢; omega
  unfold loss
  rw [List.filter_eq_self.mpr bound]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq m.2.1.symm)

/-- Coefficients in the numerator divided by 1-t, before the losses. -/
def initial (big : Bool) (j : Nat) : Nat :=
  if big then (match j with | 0 => 1 | 1 => 3 | 2 => 6 | 3 => 8 | _ => 9)
  else (match j with | 0 => 1 | 1 => 3 | 2 => 5 | _ => 6)

abbrev Profile := Nat → Int
def coeff (a b : Shape) (r q : Nat) : Profile :=
  fun j => (initial (large a b) j : Int) - loss (exps a b r q) j
def peak (big : Bool) (k : Nat) : Profile :=
  fun j => (initial big j : Int) - loss (best big k) j
def leC (p q : Profile) := ∀ j, p j ≤ q j
def maximal (k : Nat) (p : Profile) :=
  ∀ a b r q, r+q=k → q≤r → legal a b q=true → leC p (coeff a b r q) → leC (coeff a b r q) p

theorem dominated (a b : Shape) (r q : Nat) (len : 1 ≤ r+q) (dir : q ≤ r)
    (ok : legal a b q=true) : leC (coeff a b r q) (peak (large a b) (r+q)) := by
  intro j
  have h := weak_loss a b r q len dir ok j
  unfold coeff peak; omega

theorem peak_realized (k : Nat) (g : Bool) :
    coeff 1 (if g then 3 else 4) k 0=peak g k := by
  cases g <;> rfl

theorem chosen_peak (a b : Shape) (k : Nat) (h : chosen a b) :
    coeff a b k 0=peak (large a b) k := by
  have perm : (indices a b).Perm (indices 1 (if large a b then 3 else 4)) := by
    rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> decide
  funext j
  have eq := ((perm.map (expAt k 0)).filter (fun x => decide (x ≤ j))).length_eq
  exact congrArg (fun z : Nat => (initial (large a b) j:Int) - z) eq

theorem cross (k : Nat) (hk : k≥1) :
    peak true k 2=6 ∧ peak false k 2=5 ∧ peak true k (k+4)=0 ∧ peak false k (k+4)=1 := by
  by_cases h : k=1
  · subst k; decide
  let n := k-2
  have eq : k=2+n := by unfold n; omega
  have low (g : Bool) : loss (best g k) 2=0 := by
    rw [eq,best_move]
    have b : ∀ g : Bool, (best g 2).all (fun i => 2<i)=true := by decide
    unfold loss
    rw [List.filter_eq_nil_iff.mpr (by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have u := List.all_eq_true.mp (b g) x hx
      simp at u ⊢; omega)]
    rfl
  have high (g : Bool) : loss (best g k) (k+4)=loss (best g 2) 6 := by
    rw [eq,best_move,show 2+n+4=6+n by omega,loss_move]
  unfold peak
  rw [low,low,high,high]
  have p : initial true (k+4)=9 := rfl
  have q : initial false (k+4)=6 := rfl
  rw [p,q]; decide

theorem peak_maximal (g : Bool) (k : Nat) (hk : k≥1) : maximal k (peak g k) := by
  intro a b r q e dir ok h
  subst k
  have z := dominated a b r q hk dir ok
  have t : leC (peak g (r+q)) (peak (large a b) (r+q)) := fun i => Int.le_trans (h i) (z i)
  by_cases eq : g=large a b
  · rw [eq]; exact z
  have l := t 2; have u := t (r+q+4)
  obtain ⟨a1,a2,a3,a4⟩ := cross (r+q) hk
  cases g <;> cases f : large a b <;> simp [f] at eq l u <;> omega

theorem maximal_iff (a b : Shape) (r q : Nat) (len : 1≤r+q) (dir : q≤r) (ok : legal a b q=true) :
    maximal (r+q) (coeff a b r q) ↔ q=0 ∧ chosen a b := by
  constructor
  · intro mx
    by_cases good : q=0 ∧ chosen a b
    · exact good
    obtain ⟨j,lt⟩ := sharp_loss a b r q len dir ok good
    let g := large a b
    have admissible : legal 1 (if g then 3 else 4) 0=true := by cases g <;> decide
    have back := mx 1 _ (r+q) 0 rfl (Nat.zero_le _) admissible
      (by rw [peak_realized]; exact dominated a b r q len dir ok)
    rw [peak_realized] at back
    have impossible := back j
    unfold peak coeff at impossible
    unfold g at impossible
    omega
  · rintro ⟨rfl,h⟩
    rw [chosen_peak a b r h]
    exact peak_maximal _ _ len

end Papers.Squares
