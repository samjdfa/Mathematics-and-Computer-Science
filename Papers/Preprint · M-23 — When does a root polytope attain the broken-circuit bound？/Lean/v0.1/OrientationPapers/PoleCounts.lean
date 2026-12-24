import OrientationPapers.ArmFormula
import OrientationPapers.Positions

namespace Papers.Poles
open Layers
inductive Arm
  | straight (dir : Bool)
  | bent (source : Bool)
  deriving DecidableEq, Repr

def arms := [Arm.straight false,.straight true,.bent false,.bent true]
def words : Nat → List (List Arm)
  | 0 => [[]]
  | m+1 => arms.flatMap (fun x => (words m).map (x::·))

theorem all_words (m : Nat) : (words m).Nodup ∧ ∀ w, w ∈ words m ↔ w.length=m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    constructor
    · rw [words]
      apply flat_unique _ _ (by decide)
      · intro x
        exact Graph.nodup_map (by intro a b h; simp_all) _ ih.1
      · intro x y w u v
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
        obtain ⟨b,_,h⟩ := List.mem_map.mp v
        exact (List.cons.inj h).1.symm
    · intro w
      have full (x : Arm) : x ∈ arms := by cases x with
        | straight b | bent b => cases b <;> decide
      cases w <;> simp [words,List.mem_flatMap,ih.2,full]

/-- mode = none allows both path directions. A specified mode requires
all straight arms to point in that direction. j counts bends. -/
def accepts (mode : Option Bool) : Nat → List Arm → Bool
  | j,[] => j==0
  | j,.straight d::w => (mode==none || mode==some d) && accepts mode j w
  | 0,.bent _::_ => false
  | j+1,.bent _::w => accepts mode j w

def ways (m j : Nat) (mode : Option Bool) := (words m).countP (fun x => accepts mode j x)

theorem step_counts (m : Nat) :
    ways (m+1) 0 none = 2 * ways m 0 none ∧
    ways (m+1) 1 none = 2 * ways m 1 none + 2 * ways m 0 none ∧
    ∀ d, ways (m+1) 0 (some d) = ways m 0 (some d) ∧
      ways (m+1) 1 (some d) = ways m 1 (some d) + 2 * ways m 0 (some d) := by
  have z : (words m).countP (fun _ => false) = 0 := List.countP_eq_zero.mpr (by simp)
  have a : words (m+1) =
      (words m).map (Arm.straight false::·) ++ ((words m).map (Arm.straight true::·) ++
      ((words m).map (Arm.bent false::·) ++ ((words m).map (Arm.bent true::·) ++ []))) := rfl
  refine ⟨?_,?_,?_⟩
  · simp [ways,a,List.countP_append,List.countP_map,Function.comp_def,accepts,z]; omega
  · simp [ways,a,List.countP_append,List.countP_map,Function.comp_def,accepts,z]; omega
  · intro d; cases d <;> simp [ways,a,List.countP_append,List.countP_map,
      Function.comp_def,accepts,z] <;> omega

theorem counts (m : Nat) :
    ways m 0 none = 2^m ∧ ways m 1 none = m*2^m ∧
    ∀ d, ways m 0 (some d) = 1 ∧ ways m 1 (some d) = 2*m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨a,b,c⟩ := step_counts m
    rw [a,b,ih.1,ih.2.1,Nat.pow_succ,Nat.add_mul m 1,Nat.one_mul,← Nat.mul_assoc m (2^m)]
    refine ⟨by omega,by omega,?_⟩
    intro d; rw [(c d).1,(c d).2,(ih.2.2 d).1,(ih.2.2 d).2]; omega

theorem subset (w : List Arm) (d : Bool) (j : Nat) :
    accepts (some d) j w=true → accepts none j w=true := by
  induction w generalizing j with
  | nil => simp [accepts]
  | cons x w ih =>
    cases x with
    | straight b => simp [accepts]; intro _ h; exact ih j h
    | bent b => cases j <;> simp [accepts]; exact ih _

theorem both (w : List Arm) (j : Nat) :
    accepts (some false) j w=true → accepts (some true) j w=true → w.length=j := by
  induction w generalizing j with
  | nil => simp [accepts]; omega
  | cons x w ih =>
    cases x with
    | straight b => cases b <;> simp [accepts]
    | bent b =>
      cases j with
      | zero => simp [accepts]
      | succ j => simp [accepts]; exact ih j

def oneWay (j : Nat) (w : List Arm) := accepts (some false) j w || accepts (some true) j w
def twoWay (j : Nat) (w : List Arm) := accepts none j w && !oneWay j w

theorem split_counts (m j : Nat) (lt : j<m) :
    (words m).countP (oneWay j) = ways m j (some false) + ways m j (some true) ∧
    (words m).countP (twoWay j) + (words m).countP (oneWay j) = ways m j none := by
  have valid : ∀ w ∈ words m, w.length=m := fun w h => ((all_words m).2 w).mp h
  unfold ways
  generalize words m = xs at *
  induction xs with
  | nil => simp
  | cons w xs ih =>
    have u := ih (fun v hv => valid v (by simp [hv]))
    have h := valid w (by simp)
    have k := both w j
    have s := subset w true j
    have t := subset w false j
    simp only [List.countP_cons]
    cases a : accepts (some false) j w <;> cases b : accepts (some true) j w <;>
      cases c : accepts none j w <;> simp [a,b,c,oneWay,twoWay] at * <;> omega

theorem winning_counts (m : Nat) (h : 3≤m) :
    (words m).countP (oneWay 1) = 4*m ∧
    (words m).countP (twoWay 1) = 2*m*(2^(m-1)-2) ∧
    (words m).countP (twoWay 0) = 2^m-2 := by
  have a := split_counts m 1 (by omega)
  have b := split_counts m 0 (by omega)
  obtain ⟨c,d,e⟩ := counts m
  have f := e false; have g := e true
  have p : m*2^m = 2*m*2^(m-1) := by
    conv => lhs; rhs; rhs; rw [show m=m-1+1 by omega]
    rw [Nat.pow_succ]; ac_rfl
  rw [Nat.mul_sub]; omega

end Papers.Poles
