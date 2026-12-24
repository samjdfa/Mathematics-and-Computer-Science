import OrientationPapers.Exchange

namespace Papers.Exchange
variable {Q A : Type}

/-- Turn the finite table into a statement for arbitrary colors. -/
theorem mask_rule (l : V → Bool) :
    let m := pick l
    recover (l ∘ pull m) = m ∧
    ([pull m 2, pull m 3].map (key l true)).Perm ([1,3].map (key l true)) ∧
    ([pull m 1, pull m 3].map (key l false)).Perm ([2,3].map (key l false)) := by
  let m := pick l
  let r := small (l 0) (l 1) (l 2) (l 3)
  have h : recover (r ∘ pull m) = m ∧
      ([pull m 2, pull m 3].map (key r true)).Perm ([1,3].map (key r true)) ∧
      ([pull m 1, pull m 3].map (key r false)).Perm ([2,3].map (key r false)) :=
    maskTable _ _ _ _
  have aux (i : V) (hi : i ∈ roots) : r (pull m i) = l (pull m i) :=
    root_restriction l m i hi
  simp only [recover, Function.comp_apply, List.map_cons, List.map_nil, key,
    aux 0 (by decide), aux 1 (by decide), aux 2 (by decide), aux 3 (by decide),
    show r 1 = l 1 from rfl, show r 2 = l 2 from rfl, show r 3 = l 3 from rfl] at h
  exact h

def change (L : Q → Bool) (f : V → Q) : V → Q := f ∘ pull (pick (L ∘ f))
def undo (L : Q → Bool) (g : V → Q) : V → Q := g ∘ push (recover (L ∘ g))

theorem undo_change (L : Q → Bool) (f : V → Q) : undo L (change L f) = f := by
  let m := pick (L ∘ f)
  have h : recover (L ∘ change L f) = m := (mask_rule (L ∘ f)).1
  unfold undo
  rw [h]
  exact funext fun i => congrArg f ((frame_symmetry m).2.2.2.2 i)

private theorem decode (l : V → Bool) (b : Bool) (w : V → A) (constant : A)
    (hc : ∀ i, l i ≠ b → w i = constant) {xs ys : List V}
    (h : (xs.map (key l b)).Perm (ys.map (key l b))) :
    (xs.map w).Perm (ys.map w) := by
  let read : Option V → A := fun o => o.elim constant w
  have he : read ∘ key l b = w := by
    funext i
    by_cases hr : l i = b
    · simp [read, key, hr]
    · simp [read, key, hr, hc i hr]
  simpa only [List.map_map, he] using h.map read

/-- Constant columns on complementary parts of the palette, as in Section 3. -/
structure Split (M : Q → Q → A) (s t : Q) where
  low : Q → Bool
  highS : A
  lowT : A
  atS : ∀ x, low x = false → M x s = highS
  atT : ∀ x, low x = true → M x t = lowT

def factors (M : Q → Q → A) (s t : Q) (f : V → Q) : List A :=
  frame.map (fun e => M (f e.1) (f e.2)) ++
    ([1,3].map (fun i => M (f i) s) ++ [2,3].map (fun i => M (f i) t))

/-- The bijection preserves each vertex class and every arc-factor multiset. -/
theorem terminal_exchange {M : Q → Q → A} {s t : Q} (c : Split M s t) (f : V → Q) :
    let g := change c.low f
    undo c.low g = f ∧ (roots.map g).Perm (roots.map f) ∧
    (centers.map g).Perm (centers.map f) ∧ (leaves.map g).Perm (leaves.map f) ∧
    (factors M t s g).Perm (factors M s t f) := by
  let l := c.low ∘ f
  let m := pick l
  obtain ⟨ar, ur, cr, lr, _⟩ := frame_symmetry m
  have vert (xs : List V) (h : (xs.map (pull m)).Perm xs) :
      (xs.map (change c.low f)).Perm (xs.map f) := by
    simpa only [List.map_map] using h.map f
  refine ⟨undo_change _ _, vert _ ur, vert _ cr, vert _ lr, ?_⟩
  apply List.Perm.append
  · have h := ar.map (fun e => M (f e.1) (f e.2))
    rw [List.map_map] at h
    exact h
  · have h := mask_rule l
    have a := decode l true (fun i => M (f i) s) c.highS
      (fun i hi => c.atS _ (Bool.eq_false_iff.mpr hi)) h.2.1
    have b := decode l false (fun i => M (f i) t) c.lowT
      (fun i hi => c.atT _ (by simpa only [ne_eq, Bool.not_eq_false] using hi)) h.2.2
    exact (b.append a).trans List.perm_append_comm

/-- Any statistic of the fixed-terminal colorings invariant under these four
permutations has the same distribution after exchanging the two terminals. -/
theorem pinned_distribution {R : Type} {M : Q → Q → A} {s t : Q} (c : Split M s t)
    (colors : Enumeration (V → Q)) (w : List Q → List Q → List Q → List A → R)
    (sym : ∀ a b d e a' b' d' e', a.Perm a' → b.Perm b' → d.Perm d' → e.Perm e' →
      w a b d e = w a' b' d' e') :
    let total := fun x y => colors.items.map (fun f =>
      w (roots.map f) (centers.map f) (leaves.map f ++ [x,y]) (factors M x y f))
    (total s t).Perm (total t s) := by
  apply Enumeration.weights colors (change c.low) (undo c.low) (undo_change _)
  intro f
  obtain ⟨_,u,v,l,p⟩ := terminal_exchange c f
  exact sym _ _ _ _ _ _ _ _ u.symm v.symm (l.symm.append (List.Perm.swap _ _ [])) p.symm

def compareColor (a b : Nat) : Nat := if a < b then 1 else if b < a then 2 else 0

def comparisonSplit (rank : Q → Nat) (s t : Q) (lt : rank s < rank t) :
    Split (fun x y => compareColor (rank x) (rank y)) s t where
  low x := decide (rank x ≤ rank s)
  highS := 2
  lowT := 1
  atS := by intro x h; simp at h; simp [compareColor, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  atT := by intro x h; simp at h; simp [compareColor, Nat.lt_of_le_of_lt h lt]

variable {k : Nat}
/-- A coefficient records one multiplicity vector per vertex class
and two comparison counts. 0 is a tie, 1 an ascent and 2 a descent. -/
structure Coeff (k : Nat) where
  u : Fin k → Nat
  c : Fin k → Nat
  l : Fin k → Nat
  up : Nat
  down : Nat

def indicator (b : Coeff k) (extra : Nat) (u c l : List (Fin k)) (e : List Nat) : Nat :=
  if (∀ x, u.count x = b.u x ∧ c.count x = b.c x ∧ l.count x = b.l x) ∧
     (extra :: e).count 1 = b.up ∧ (extra :: e).count 2 = b.down then 1 else 0

def cmp (x y : Fin k) := compareColor x.val y.val

def pinned (fs : Enumeration (V → Fin k)) (b : Coeff k) (s t : Fin k) (extra : Nat) :=
  (fs.items.map (fun f => indicator b extra (roots.map f) (centers.map f)
    (leaves.map f ++ [s,t]) (factors cmp s t f))).sum

theorem pinned_symmetry (fs : Enumeration (V → Fin k)) (b : Coeff k) (s t : Fin k)
    (extra : Nat) : pinned fs b s t extra = pinned fs b t s extra := by
  have aux (x y : Fin k) (h : x.val < y.val) :
      pinned fs b x y extra = pinned fs b y x extra := by
    apply sum_perm
    apply pinned_distribution (comparisonSplit Fin.val x y h) fs (indicator b extra)
    intro a c l e a' c' l' e' ha hc hl he
    have ep := List.Perm.cons extra he
    unfold indicator
    simp only [ha.count_eq, hc.count_eq, hl.count_eq, ep.count_eq]
  by_cases h : s.val < t.val
  · exact aux s t h
  by_cases j : t.val < s.val
  · exact (aux t s j).symm
  have : s = t := Fin.ext (by omega)
  subst t
  rfl

/-- Count a specified coefficient of D+ or D- by summing over the
two terminal colors and all assignments to the nineteen other vertices. -/
def coefficient (fs : Enumeration (V → Fin k)) (pairs : Enumeration (Fin k × Fin k))
    (b : Coeff k) (forward : Bool) :=
  (pairs.items.map (fun p => pinned fs b p.1 p.2
    (if forward then cmp p.1 p.2 else cmp p.2 p.1))).sum

/-- Section 6, equality part of the one-edge reversal result.
The palette size and all multiplicities are arbitrary. -/
theorem one_edge_reversal (fs : Enumeration (V → Fin k))
    (pairs : Enumeration (Fin k × Fin k)) (b : Coeff k) :
    coefficient fs pairs b true = coefficient fs pairs b false := by
  apply sum_perm
  apply pairs.weights Prod.swap Prod.swap (fun _ => rfl)
  intro p
  exact pinned_symmetry fs b p.1 p.2 (cmp p.1 p.2)

end Papers.Exchange
