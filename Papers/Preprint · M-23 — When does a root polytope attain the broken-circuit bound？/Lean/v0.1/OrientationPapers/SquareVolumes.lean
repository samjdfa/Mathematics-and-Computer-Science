import OrientationPapers.SquareMaxima

namespace Papers.Squares

def partialSum : Nat → Profile → Int
  | 0,_ => 0
  | n+1,p => p 0 + partialSum n (fun j => p (j+1))

def volume (k : Nat) (p : Profile) := partialSum (k+6) p

theorem telescope (n : Nat) (p q d : Profile)
    (h : ∀ i, p i + d i = q i + d (i+1)) :
    partialSum n p + d 0 = partialSum n q + d n := by
  induction n generalizing p q d with
  | zero => rfl
  | succ n ih =>
    have u := ih (fun i => p (i+1)) (fun i => q (i+1)) (fun i => d (i+1)) (fun i => h (i+1))
    dsimp only at u
    have v := h 0
    simp only [partialSum]; omega

theorem next_best (g : Bool) (k : Nat) (hk : k≥2) :
    best g (k+1) = (best g k).map (·+1) := by
  obtain ⟨n,rfl⟩ : ∃ n, k=2+n := ⟨k-2,by omega⟩
  rw [Nat.add_assoc,best_move,best_move,List.map_map]
  simp [Function.comp_def,Nat.add_assoc]

theorem cutoff (g : Bool) (k : Nat) (hk : k≥1) (j : Nat) (hj : k+6≤j) : peak g k j=0 := by
  have high : ∀ i ∈ best g k, i≤j := by
    intro i hi
    have base : ∀ g : Bool, ∀ b : Bool, (best g (if b then 2 else 1)).all (· ≤ 7) = true := by decide
    by_cases h : k=1
    · subst k
      have u := List.all_eq_true.mp (base g false) i hi
      simp at u; omega
    · obtain ⟨n,rfl⟩ : ∃ n, k=2+n := ⟨k-2,by omega⟩
      rw [best_move] at hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have u := List.all_eq_true.mp (base g true) x hx
      simp at u; omega
  unfold peak loss
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (high x hx))]
  have e : j=(j-4)+4 := by omega
  rw [e]
  simp only [best,exps,List.length_map]
  cases g <;> rfl

theorem next_volume (g : Bool) (k : Nat) (hk : k≥2) :
    volume (k+1) (peak g (k+1)) = volume k (peak g k) + if g then 9 else 6 := by
  let d : Profile := fun i => initial g i
  have step (i : Nat) : peak g (k+1) (i+1) + d i = peak g k i + d (i+1) := by
    unfold peak d; rw [next_best g k hk,loss_move]; omega
  have s := telescope (k+6) _ _ _ step
  have z : peak g (k+1) 0=d 0 := by
    unfold peak loss d
    rw [next_best g k hk,List.filter_eq_nil_iff.mpr (by
      intro i hi
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      simp)]
    simp
  change peak g (k+1) 0 + partialSum (k+6) (fun i => peak g (k+1) (i+1)) =
    partialSum (k+6) (peak g k) + _
  have u : d (k+6) = if g then 9 else 6 := by cases g <;> rfl
  omega

theorem volumes (k : Nat) (hk : k≥1) :
    volume k (peak true k) = (if k=1 then 17 else 9*(k:Int)+6) ∧
    volume k (peak false k) = 6*(k:Int)+12 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2≤k
    · have a := ih (by omega)
      have ne : k≠1 := by omega
      have ne' : k+1≠1 := by omega
      rw [if_neg ne] at a
      rw [next_volume _ _ h,next_volume _ _ h,if_neg ne']
      simp; omega
    · have e : k=0 ∨ k=1 := by omega
      rcases e with rfl|rfl <;> decide

theorem witnesses (a b : Shape) (r q : Nat) (ok : legal a b q=true)
    (len : 1≤r+q) (dir : q≤r) (bad : ¬ (q=0 ∧ chosen a b)) :
    ∃ j, j<r+q+6 ∧ coeff a b r q j < peak (large a b) (r+q) j := by
  obtain ⟨j,h⟩ := sharp_loss a b r q len dir ok bad
  refine ⟨j,?_,by unfold coeff peak; omega⟩
  have size : (exps a b r q).length = (best (large a b) (r+q)).length := by
    simp only [exps,best,List.length_map]
    exact (by decide : ∀ x y : Shape, (indices x y).length =
      (indices 1 (if large x y then 3 else 4)).length) a b
  have l := List.length_filter_le (fun x : Nat => decide (x ≤ j)) (exps a b r q)
  by_cases hj : j<r+q+6
  · exact hj
  have z := cutoff (large a b) (r+q) len j (by omega)
  have e : initial (large a b) j=(best (large a b) (r+q)).length := by
    have u : j=(j-4)+4 := by omega
    rw [u]; simp only [best,exps,List.length_map]; cases large a b <;> rfl
  unfold peak at z
  unfold loss at h z
  omega

theorem volume_lt (a b : Shape) (r q : Nat) (ok : legal a b q=true)
    (len : 1≤r+q) (dir : q≤r) (bad : ¬ (q=0 ∧ chosen a b)) :
    volume (r+q) (coeff a b r q) < volume (r+q) (peak (large a b) (r+q)) := by
  have le (n : Nat) (f g : Profile) (h : leC f g) : partialSum n f ≤ partialSum n g := by
    induction n generalizing f g with
    | zero => exact Int.le_refl _
    | succ n ih => exact Int.add_le_add (h 0) (ih _ _ (fun j => h (j+1)))
  have aux (n : Nat) (f g : Profile) (h : leC f g) (j : Nat) (hj : j<n) (strict : f j<g j) :
      partialSum n f < partialSum n g := by
    induction n generalizing f g j with
    | zero => omega
    | succ n ih =>
      cases j with
      | zero => exact Int.add_lt_add_of_lt_of_le strict (le n _ _ (fun i => h (i+1)))
      | succ j =>
        have t := ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => h (i+1)) j (by omega) strict
        have u := h 0
        simp only [partialSum]; omega
  obtain ⟨j,hj,h⟩ := witnesses a b r q ok len dir bad
  exact aux _ _ _ (dominated a b r q len dir ok) j hj h

/-- Each square has two ordered arms, each with two edge directions. -/
def squareType (i : Fin 16) :=
  let x := i.val%2 + (i.val/2)%2
  let y := (i.val/4)%2 + (i.val/8)%2
  (min x y,max x y)

def labels (g : Bool) :=
  let t := arms (if g then 3 else 4)
  (List.finRange 16).flatMap fun i => (List.finRange 16).filter fun j =>
    (squareType i == arms 1 && squareType j == t) || (squareType j == arms 1 && squareType i == t)

theorem winning_labels : 2*(labels true).length=64 ∧ 2*(labels false).length=16 := by decide

end Papers.Squares
