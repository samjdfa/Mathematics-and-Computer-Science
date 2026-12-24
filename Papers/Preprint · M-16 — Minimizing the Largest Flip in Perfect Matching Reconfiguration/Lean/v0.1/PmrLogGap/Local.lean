import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

namespace PmrLogGap.Local

/-- Site codes 0, 1, 2 denote AND, OR, and relay. Labels 0 through 3
are the paper's labels 1 through 4, with label 3 the interior. -/
abbrev Site := Fin 3
abbrev Ports := Fin 8
abbrev Partners := Fin 4 × Fin 4 × Fin 4 × Fin 4

def partner (p : Partners) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

def includes (s : Ports) (i : Fin 4) : Bool := s.val.testBit i.val

def adjMask (site : Site) (i : Fin 4) : ℕ :=
  if site = 0 then
    match i.val with
    | 0 => 11
    | 1 => 10
    | 2 => 7
    | _ => 5
  else
    match i.val with
    | 0 => 11
    | 1 => 14
    | 2 => 13
    | _ => 7

def Incoming (site : Site) (s : Ports) : Prop :=
  if site = 0 then includes s 0 = true ∨ (includes s 1 = true ∧ includes s 2 = true)
  else if site = 1 then s ≠ 0
  else includes s 2 = false ∧ s ≠ 0

def Valid (site : Site) (s : Ports) (p : Partners) : Prop :=
  (site = 2 → includes s 2 = false) ∧
  (∀ i j : Fin 4, partner p i = partner p j → i = j) ∧
  (∀ i : Fin 4, if i = 3 ∨ includes s i = true then
    (adjMask site i).testBit (partner p i).val = true else partner p i = i)

/-- The two current matchings differ by exchanging the partners at i
and j. Both positions must be present because absent positions are
fixed in every valid permutation. -/
def Square (site : Site) (s : Ports) (p q : Partners) : Prop :=
  Valid site s p ∧ Valid site s q ∧
  ∃ i j : Fin 4, i < j ∧ partner p i = partner q j ∧ partner p j = partner q i ∧
    ∀ k : Fin 4, k ≠ i → k ≠ j → partner p k = partner q k

instance (site : Site) (s : Ports) : Decidable (Incoming site s) := by
  unfold Incoming
  split <;> try split <;> infer_instance
instance (site : Site) (s : Ports) (p : Partners) : Decidable (Valid site s p) := by
  unfold Valid
  infer_instance
instance (site : Site) (s : Ports) (p q : Partners) : Decidable (Square site s p q) := by
  unfold Square
  infer_instance

private def fromDigits (a : ℕ) : Partners :=
  (Fin.ofNat 4 (a / 1000 % 10 - 1), Fin.ofNat 4 (a / 100 % 10 - 1),
    Fin.ofNat 4 (a / 10 % 10 - 1), Fin.ofNat 4 (a % 10 - 1))

/-- A walk covering the permutations in each row of Appendix A.
Repeated entries permit backtracking to an earlier square. -/
private def walk (site : Site) (s : Ports) : List Partners :=
  let codes :=
    if site = 0 then
      match s.val with
      | 1 => [4231]
      | 3 => [2431, 4231]
      | 5 => [4213, 4231]
      | 6 => [1423]
      | 7 => [1423, 2413, 2431, 4231, 4213]
      | _ => []
    else if site = 2 ∧ includes s 2 = true then []
    else
      match s.val with
      | 1 => [4231]
      | 2 => [1432]
      | 3 => [1432, 2431, 4231]
      | 4 => [1243]
      | 5 => [1243, 4213, 4231]
      | 6 => [1243, 1342, 1432]
      | 7 => [1243, 1342, 1432, 2431, 2341, 2431, 2413, 4213, 4231, 4213, 4312]
      | _ => []
  codes.map fromDigits

private def WalkOK (site : Site) (s : Ports) : List Partners → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => Square site s x y ∧ WalkOK site s (y :: rest)

private instance (site : Site) (s : Ports) (u : List Partners) :
    Decidable (WalkOK site s u) := by
  induction u with
  | nil => exact isTrue trivial
  | cons x u ih =>
    cases u with
    | nil => exact isTrue trivial
    | cons y rest =>
      letI : Decidable (WalkOK site s (y :: rest)) := ih
      change Decidable (Square site s x y ∧ WalkOK site s (y :: rest))
      infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem coverage : ∀ (site : Site) (s : Ports) (a b c d : Fin 4),
    Valid site s (a,b,c,d) ↔ (a,b,c,d) ∈ walk site s := by
  decide +kernel

private theorem walk_ok : ∀ (site : Site) (s : Ports), WalkOK site s (walk site s) := by
  decide +kernel

private theorem walk_nonempty : ∀ (site : Site) (s : Ports),
    Incoming site s ↔ walk site s ≠ [] := by
  decide +kernel

theorem square_symm {site : Site} {s : Ports} {x y : Partners}
    (h : Square site s x y) : Square site s y x := by
  obtain ⟨hx, hy, i, j, hij, hi, hj, hrest⟩ := h
  exact ⟨hy, hx, i, j, hij, hj.symm, hi.symm, fun k hki hkj => (hrest k hki hkj).symm⟩

private theorem from_head {site : Site} {s : Ports} {y : Partners}
    (xs : List Partners) (x : Partners) (h : WalkOK site s (x :: xs))
    (hy : y ∈ x :: xs) : Relation.ReflTransGen (Square site s) x y := by
  induction xs generalizing x with
  | nil =>
    have hy' : y = x := List.mem_singleton.mp hy
    subst y
    exact .refl
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .refl
    · exact (Relation.ReflTransGen.single h.1).trans (ih z h.2 hy')

private theorem reverse_route {site : Site} {s : Ports} {x y : Partners}
    (h : Relation.ReflTransGen (Square site s) x y) :
    Relation.ReflTransGen (Square site s) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (square_symm hstep)).trans ih

private theorem valid_iff_mem (site : Site) (s : Ports) (p : Partners) :
    Valid site s p ↔ p ∈ walk site s := by
  obtain ⟨a,b,c,d⟩ := p
  exact coverage site s a b c d

/-- Local matching existence and connectivity by square flips for
every port subset of each of the three site types. -/
theorem local_matching (site : Site) (s : Ports) :
    ((∃ p, Valid site s p) ↔ Incoming site s) ∧
    ∀ p q, Valid site s p → Valid site s q →
      Relation.ReflTransGen (Square site s) p q := by
  constructor
  · constructor
    · rintro ⟨p, hp⟩
      apply (walk_nonempty site s).mpr
      intro he
      simpa [he] using (valid_iff_mem site s p).mp hp
    · intro hs
      have hn := (walk_nonempty site s).mp hs
      cases he : walk site s with
      | nil => exact (hn he).elim
      | cons x xs =>
        exact ⟨x, (valid_iff_mem site s x).mpr (by simp [he])⟩
  · intro p q hp hq
    have hp' := (valid_iff_mem site s p).mp hp
    have hq' := (valid_iff_mem site s q).mp hq
    have hw := walk_ok site s
    cases he : walk site s with
    | nil => simp [he] at hp'
    | cons x xs =>
      rw [he] at hp' hq' hw
      exact (reverse_route (from_head xs x hw hp')).trans (from_head xs x hw hq')

end PmrLogGap.Local
