import OrientationPapers.Dense

/-! Finite Boolean graphs and elementary cardinality lemmas. Lists used as
sets below have a separately proved Nodup property. -/
namespace Papers.Graph

open Papers
variable {α β : Type}

structure Iso (a : α → α → Bool) (b : β → β → Bool) where
  toFun : α → β
  inv : β → α
  left : ∀ x, inv (toFun x) = x
  right : ∀ y, toFun (inv y) = y
  edges : ∀ x y, b (toFun x) (toFun y) = a x y

def Iso.symm {a : α → α → Bool} {b : β → β → Bool} (p : Iso a b) :
    Iso b a := ⟨p.inv,p.toFun,p.right,p.left,fun x y => by
      simpa only [p.right] using (p.edges (p.inv x) (p.inv y)).symm⟩

theorem Iso.inj {a : α → α → Bool} {b : β → β → Bool} (p : Iso a b)
    {x y : α} (e : p.toFun x = p.toFun y) : x = y := by
  simpa only [p.left] using congrArg p.inv e

def Rigid (a : α → α → Bool) := ∀ p : Iso a a, ∀ x, p.toFun x = x

theorem nodup_map {f : α → β} (inj : ∀ x y, f x = f y → x = y)
    (xs : List α) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih nd⟩
    intro m
    obtain ⟨x,hx,he⟩ := List.mem_map.mp m
    exact no ((inj x a he) ▸ hx)

theorem subset_len [DecidableEq α] (xs ys : List α) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have l := ih (ys.erase a) h (fun x hx =>
      (List.mem_erase_of_ne (by intro eq; exact no (eq ▸ hx))).mpr (sub x (by simp [hx])))
    have p := List.perm_cons_erase mem
    have hl := p.length_eq
    simp only [List.length_cons] at *
    omega

theorem append_nd (xs ys : List α) (nx : xs.Nodup) (ny : ys.Nodup)
    (disj : ∀ x ∈ xs, x ∉ ys) : (xs++ys).Nodup := by
  induction xs with
  | nil => exact ny
  | cons x xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nx
    exact List.nodup_cons.mpr ⟨by
      change x ∉ xs ++ ys
      simp only [List.mem_append, not_or]; exact ⟨no,disj x (by simp)⟩,
      ih h (fun y hy => disj y (by simp [hy]))⟩

theorem fin_mem (n : Nat) (i : Fin n) : i ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ]
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact List.mem_cons.mpr (.inr (List.mem_map_of_mem (ih i)))

theorem fin_nd (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, nodup_map (fun x y h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; exact this)) _ ih⟩
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    have := congrArg Fin.val e
    simp at this

def enum (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n,fin_nd n,fin_mem n⟩

def neighbors (e : Enumeration α) (a : α → α → Bool) (x : α) :=
  e.items.filter (a x)

def degree (e : Enumeration α) (a : α → α → Bool) (x : α) :=
  (neighbors e a x).length

theorem degree_iso (e : Enumeration α) (a : α → α → Bool) (p : Iso a a) (x : α) :
    degree e a (p.toFun x) = degree e a x := by
  have h := (e.reindex p.toFun p.inv p.left).filter (a (p.toFun x))
  simpa only [degree, neighbors, List.filter_map, List.length_map, Function.comp_def, p.edges] using h.length_eq.symm

def score (e : Enumeration α) (a : α → α → Bool) (c : α → Nat) (x : α) :=
  ((neighbors e a x).map (fun y => 64^(c y))).sum

theorem score_iso (e : Enumeration α) (a : α → α → Bool) (p : Iso a a)
    (c : α → Nat) (ic : ∀ x, c (p.toFun x) = c x) (x : α) :
    score e a c (p.toFun x) = score e a c x := by
  have h := ((e.reindex p.toFun p.inv p.left).filter (a (p.toFun x))).map (fun y => 64^(c y))
  simpa only [score, neighbors, List.filter_map, List.map_map, Function.comp_def, p.edges,ic] using (sum_perm h).symm

def refine (e : Enumeration α) (a : α → α → Bool) (c d : α → Nat) :=
  ∀ x y, c x = c y → score e a c x = score e a c y → d x = d y

theorem refine_iso (e : Enumeration α) (a : α → α → Bool) (p : Iso a a)
    (c d : α → Nat) (h : refine e a c d) (ic : ∀ x, c (p.toFun x) = c x) :
    ∀ x, d (p.toFun x) = d x :=
  fun x => h _ _ (ic x) (score_iso e a p c ic x)

/-- A split of retained vertices with no cross edges in the graph.
The graph is k-connected here if no such split omits fewer than k
vertices. We also require the graph to have more than k vertices. -/
def Split (g : α → α → Bool) (A B : List α) :=
  A ≠ [] ∧ B ≠ [] ∧ (A++B).Nodup ∧ ∀ x ∈ A, ∀ y ∈ B, g x y = false

def Connectivity (e : Enumeration α) (g : α → α → Bool) (k : Nat) :=
  k < e.items.length ∧
  (∀ A B, Split g A B → A.length + B.length ≤ e.items.length-k) ∧
  ∃ A B, Split g A B ∧ A.length + B.length = e.items.length-k

theorem nodup_parts {A B : List α} (nd : (A++B).Nodup) :
    A.Nodup ∧ B.Nodup ∧ ∀ x ∈ A, x ∉ B := by
  induction A with
  | nil => simpa
  | cons x xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    obtain ⟨nx,nb,dis⟩ := ih h
    change x ∉ xs ++ B at no
    simp only [List.mem_append, not_or] at no
    refine ⟨List.nodup_cons.mpr ⟨no.1,nx⟩,nb,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with e|m
    · exact e.symm ▸ no.2
    · exact dis a m

theorem Split.swap {g : α → α → Bool} (sy : ∀ x y, g x y = g y x)
    {A B : List α} (s : Split g A B) : Split g B A := by
  obtain ⟨na,nb,d,cut⟩ := s
  exact ⟨nb,na,d.perm List.perm_append_comm,fun x hx y hy => by rw [sy]; exact cut y hy x hx⟩

end Papers.Graph
