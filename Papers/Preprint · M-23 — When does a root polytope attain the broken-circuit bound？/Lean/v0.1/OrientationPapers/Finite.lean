import Std

/-! A finite index can be supplied in any order. The reindexing lemma
needs just a left inverse, so it applies to color-dependent permutations. -/
namespace Papers

structure Enumeration (α : Type) where
  items : List α
  unique : items.Nodup
  full : ∀ a, a ∈ items

variable {α β : Type}

private theorem permOfSubset (xs ys : List α) (nd : xs.Nodup)
    (sub : ∀ x, x ∈ xs → x ∈ ys) (len : xs.length = ys.length) :
    xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    obtain ⟨unused, nd'⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have p := List.perm_cons_erase mem
    apply List.Perm.trans _ p.symm
    apply List.Perm.cons
    apply ih _ nd'
    · intro x hx
      have hm := p.mem_iff.mp (sub x (by simp [hx]))
      rcases List.mem_cons.mp hm with eq | yes
      · exact False.elim (unused (eq ▸ hx))
      · exact yes
    · simpa using len.trans p.length_eq

theorem Enumeration.reindex (e : Enumeration α) (f g : α → α)
    (left : ∀ x, g (f x) = x) : (e.items.map f).Perm e.items := by
  have aux : ∀ l : List α, l.Nodup → (l.map f).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      obtain ⟨no, nd⟩ := List.nodup_cons.mp h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih nd⟩
      intro hx
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hx
      have : y = x := by simpa only [left] using congrArg g eq
      exact no (this ▸ hy)
  exact permOfSubset _ _ (aux _ e.unique) (fun x _ => e.full x) (by simp)

theorem Enumeration.weights (e : Enumeration α) (f g : α → α)
    (left : ∀ x, g (f x) = x) (a b : α → β) (h : ∀ x, a x = b (f x)) :
    (e.items.map a).Perm (e.items.map b) := by
  have p := (e.reindex f g left).map b
  rw [List.map_map, show b ∘ f = a from funext (fun x => (h x).symm)] at p
  exact p

theorem sum_perm {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

end Papers
