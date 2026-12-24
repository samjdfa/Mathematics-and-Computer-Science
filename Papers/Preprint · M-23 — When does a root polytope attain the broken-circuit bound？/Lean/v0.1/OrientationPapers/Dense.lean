import OrientationPapers.Block
import OrientationPapers.Enumerate

/-! Section 7, comparison statistics by block. A list of observations is
a polynomial in expanded form, one entry per coloring with repetitions. -/
namespace Papers.Exchange
variable {k : Nat}

theorem flatten {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ a, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => simp only [List.flatMap_cons]; exact (h a).append ih

def observe (extra : Nat) (u c l : List (Fin k)) (e : List Nat) : Coeff k :=
  ⟨fun x => u.count x, fun x => c.count x, fun x => l.count x,
   (extra :: e).count 1, (extra :: e).count 2⟩

def localData (fs : Enumeration (V → Fin k)) (s t : Fin k) (v : Nat) :=
  fs.items.map fun f => observe v (roots.map f) (centers.map f)
    (leaves.map f ++ [s,t]) (factors cmp s t f)

theorem local_symm (fs : Enumeration (V → Fin k)) (s t : Fin k) (v : Nat) :
    (localData fs s t v).Perm (localData fs t s v) := by
  have aux (x y : Fin k) (h : x.val < y.val) :
      (localData fs x y v).Perm (localData fs y x v) := by
    apply pinned_distribution (comparisonSplit Fin.val x y h) fs (observe v)
    intro a b d e a' b' d' e' ha hb hd he
    have ep := List.Perm.cons v he
    unfold observe
    simp only [ha.count_eq, hb.count_eq, hd.count_eq, ep.count_eq]
  by_cases h : s.val < t.val
  · exact aux s t h
  by_cases j : t.val < s.val
  · exact (aux t s j).symm
  have : s = t := Fin.ext (by omega)
  subst t
  exact .refl _

noncomputable def blocks (k : Nat) (b : Bool) :=
  (pairEnum (finEnum k) (finEnum k)).items.flatMap fun p =>
    localData (functionEnum (finEnum k) 19) p.1 p.2
      (if b then cmp p.1 p.2 else cmp p.2 p.1)

theorem block_perm (k : Nat) (b c : Bool) : (blocks k b).Perm (blocks k c) := by
  have h : (blocks k true).Perm (blocks k false) := by
    let ps := pairEnum (finEnum k) (finEnum k)
    let fs := functionEnum (finEnum k) 19
    let f := fun p : Fin k × Fin k => localData fs p.1 p.2 (cmp p.2 p.1)
    have p := (ps.reindex Prod.swap Prod.swap (fun _ => rfl)).flatMap_right f
    rw [List.flatMap_map] at p
    exact (flatten ps.items (fun q => localData fs q.1 q.2 (cmp q.1 q.2))
      (f ∘ Prod.swap) (fun q => local_symm fs _ _ _)).trans p
  cases b <;> cases c
  · exact .refl _
  · exact h.symm
  · exact h
  · exact .refl _

noncomputable def products (k : Nat) : List Bool → List (List (Coeff k))
  | [] => [[]]
  | b :: bs => (blocks k b).flatMap fun x => (products k bs).map (x :: ·)

/-- Each block can be reversed independently, even before a boundary
statistic has been chosen. -/
theorem products_perm (k : Nat) (bs cs : List Bool) (h : bs.length = cs.length) :
    (products k bs).Perm (products k cs) := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all [products]
  | cons b bs ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have g := ih cs h
      simp only [products]
      exact (flatten (blocks k b) _ (fun x => (products k cs).map (x :: ·))
        (fun x => g.map (x :: ·))).trans ((block_perm k b c).flatMap_right _)

def total (a : Coeff k) (x : Fin k) := a.u x + a.c x + a.l x

def singleton (x : Fin k) : Coeff k :=
  ⟨fun y => if y = x then 1 else 0, fun _ => 0, fun _ => 0, 0, 0⟩

/-- All forward arcs between two parts, except consecutive C-to-U
pairs. A singleton is represented entirely in U. -/
def cross (colors : List (Fin k)) (a b : Coeff k) (next single : Bool) (v : Nat) :=
  (colors.flatMap fun x => colors.map fun y =>
    if cmp x y = v then
      if next && single then 0
      else total a x * total b y - (if next then a.c x * b.u y else 0)
    else 0).sum

def between (colors : List (Fin k)) (v : Nat) :
    List (Coeff k × Bool) → Nat
  | [] => 0
  | a :: tail =>
    let outgoing := match tail with
      | [] => 0
      | b :: rest => cross colors a.1 b.1 true a.2 v +
          (rest.map fun c => cross colors a.1 c.1 false a.2 v).sum
    outgoing + between colors v tail

structure Monomial (k : Nat) where
  colors : Fin k → Nat
  asc : Nat
  desc : Nat

def denseStat (palette tail : List (Fin k)) (parts : List (Coeff k)) : Monomial k :=
  let allParts := parts.map (·,false) ++ tail.map (fun x => (singleton x,true))
  ⟨fun x => (allParts.map fun p => total p.1 x).sum,
   (parts.map Coeff.up).sum + between palette 1 allParts,
   (parts.map Coeff.down).sum + between palette 2 allParts⟩

noncomputable def denseB (k rest : Nat) (bs : List Bool) :=
  (functionEnum (finEnum k) rest).items.flatMap fun f =>
    (products k bs).map (denseStat (finEnum k).items ((List.finRange rest).map f))

/-- The comparison-series equality for all strings of block choices in
the block-count model. It makes no claim about rigidity or cuts. -/
theorem dense_equality (k rest : Nat) (bs cs : List Bool) (h : bs.length = cs.length) :
    (denseB k rest bs).Perm (denseB k rest cs) := by
  unfold denseB
  apply flatten
  intro f
  exact (products_perm k bs cs h).map _

end Papers.Exchange
