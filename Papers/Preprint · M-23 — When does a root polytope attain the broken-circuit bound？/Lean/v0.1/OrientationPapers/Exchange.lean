import OrientationPapers.Finite

/-! Equal B-functions, Sections 2, 3 and 6.
The frame has four roots, three matching vertices, then six X and six Y
vertices in lexicographic pair order. The terminals are kept separately.
All permutations below are checked on the actual directed frame. -/
namespace Papers.Exchange
abbrev V := Fin 19
abbrev Move := Fin 6
def roots : List V := [0,1,2,3]
def centers : List V := [4,5,6]
def leaves : List V := [7,8,9,10,11,12,13,14,15,16,17,18]

def pairArcs (i j k next x y : V) : List (V × V) :=
  [(i,x),(j,x),(k,x),(i,y),(j,y),(k,y),(next,y)]

def frame : List (V × V) :=
  pairArcs 0 1 4 5 7 13 ++ pairArcs 0 2 5 6 8 14 ++
  pairArcs 0 3 6 4 9 15 ++ pairArcs 1 2 6 4 10 16 ++
  pairArcs 1 3 5 6 11 17 ++ pairArcs 2 3 4 5 12 18

/-- Each row gives the old vertex whose color is placed at the new vertex. -/
def row (m : Move) : List V :=
  match m.val with
  | 0 => [2,0,1,3,5,6,4,8,10,12,7,9,11,14,16,18,13,15,17]
  | 1 => [0,2,3,1,5,6,4,8,9,7,12,10,11,14,15,13,18,16,17]
  | 2 => [1,2,0,3,6,4,5,10,7,11,8,12,9,16,13,17,14,18,15]
  | 3 => [0,3,1,2,6,4,5,9,7,8,11,12,10,15,13,14,17,18,16]
  | 4 => [1,0,3,2,4,5,6,7,11,10,9,8,12,13,17,16,15,14,18]
  | _ => [2,3,0,1,4,5,6,12,8,10,9,11,7,18,14,16,15,17,13]

def pull (m : Move) (v : V) : V := (row m).getD v.val 0
def push (m : Move) (v : V) : V := ⟨(row m).idxOf v % 19, Nat.mod_lt _ (by decide)⟩
def act (m : Move) (e : V × V) := (pull m e.1, pull m e.2)

set_option maxHeartbeats 6000000 in
theorem frame_symmetry : ∀ m : Move,
    (frame.map (act m)).Perm frame ∧ (roots.map (pull m)).Perm roots ∧
    (centers.map (pull m)).Perm centers ∧ (leaves.map (pull m)).Perm leaves ∧
    ∀ i, pull m (push m i) = i := by decide

def select (a b c d : Bool) : Move :=
  if a && c then 0 else if b && d then 1 else
  if !a && !b then 2 else if !c && !d then 3 else
  if a && d then 4 else 5

def pick (l : V → Bool) := select (l 0) (l 1) (l 2) (l 3)
def recover (l : V → Bool) : Move :=
  let n := select (l 0) (l 2) (l 1) (l 3)
  if n = 4 then 5 else if n = 5 then 4 else n

/-- The mask on roots alone recovers the choice, even on the two diagonals. -/
def small (a b c d : Bool) (i : V) :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def key (l : V → Bool) (side : Bool) (i : V) : Option V :=
  if l i == side then some i else none

set_option maxHeartbeats 2000000 in
theorem maskTable : ∀ a b c d : Bool,
    let l := small a b c d
    let m := select a b c d
    recover (l ∘ pull m) = m ∧
    ([pull m 2, pull m 3].map (key l true)).Perm ([1,3].map (key l true)) ∧
    ([pull m 1, pull m 3].map (key l false)).Perm ([2,3].map (key l false)) := by
  decide

theorem root_restriction (l : V → Bool) (m : Move) (i : V) (hi : i ∈ roots) :
    small (l 0) (l 1) (l 2) (l 3) (pull m i) = l (pull m i) := by
  have hh := (frame_symmetry m).2.1.mem_iff.mp (List.mem_map_of_mem hi)
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h|h|h|h <;> rw [h] <;> rfl
end Papers.Exchange
