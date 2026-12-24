import OrientationPapers.Finite
namespace Papers

/-! Explicit witnesses for the enumeration hypotheses. The proofs use
classical equality only to remove duplicates in lists of functions. -/
variable {α β : Type}

private theorem uniqueCopy (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    obtain ⟨ys, h, hh⟩ := ih
    by_cases ha : a ∈ ys
    · refine ⟨ys, h, ?_⟩
      intro x
      rw [List.mem_cons, ← hh]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ ha) id⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨ha,h⟩, by simp [hh]⟩

noncomputable def cover (xs : List α) (h : ∀ x, x ∈ xs) : Enumeration α :=
  let p := uniqueCopy xs
  ⟨Classical.choose p, (Classical.choose_spec p).1,
   fun x => ((Classical.choose_spec p).2 x).mpr (h x)⟩

noncomputable def finEnum : (n : Nat) → Enumeration (Fin n)
  | 0 => ⟨[], by simp, fun x => Fin.elim0 x⟩
  | n+1 => cover (0 :: (finEnum n).items.map Fin.succ) (by
      intro x
      cases x using Fin.cases with
      | zero => simp
      | succ i => exact List.mem_cons.mpr (.inr (List.mem_map_of_mem ((finEnum n).full i))))

noncomputable def pairEnum (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) :=
  cover (a.items.flatMap fun x => b.items.map (Prod.mk x)) (by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x, a.full x, List.mem_map.mpr ⟨y, b.full y, rfl⟩⟩)

def prepend {n : Nat} (x : α) (f : Fin n → α) : Fin (n+1) → α :=
  Fin.cases x f

noncomputable def functionEnum (a : Enumeration α) : (n : Nat) → Enumeration (Fin n → α)
  | 0 => cover [fun i => Fin.elim0 i] (by
      intro f
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i))
  | n+1 => cover (a.items.flatMap fun x => (functionEnum a n).items.map (prepend x)) (by
      intro f
      let g := fun i : Fin n => f i.succ
      refine List.mem_flatMap.mpr ⟨f 0, a.full _, List.mem_map.mpr ⟨g, (functionEnum a n).full _, ?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp [prepend, g])

end Papers
