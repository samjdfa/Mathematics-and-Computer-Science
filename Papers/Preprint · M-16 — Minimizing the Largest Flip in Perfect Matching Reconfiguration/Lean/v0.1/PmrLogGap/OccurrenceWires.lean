import PmrLogGap.AffineWireTrack

namespace PmrLogGap.Affine

open PmrLogGap.Boundary

/-- Matching data on one occurrence after some marked pairs have
been removed. Each chosen wire edge is an edge of the actual long
path. The equations count coverage at both marks and at the
private left and right vertices. -/
structure WireMatching (r : ℕ) (survive : Bool → Bool) where
  toRight : Bool → Fin (2*r+1) → Bool
  fromLeft : Bool → Fin (2*r+1) → Bool
  paired : Bool → Bool
  coverToRight : ∀ j, PathCover (toRight j)
  coverFromLeft : ∀ j, PathCover (fromLeft j)
  markLeft : ∀ j, (toRight j 0).toNat + (paired j).toNat = (survive j).toNat
  markRight : ∀ j, (fromLeft j (Fin.last (2*r))).toNat + (paired j).toNat = (survive j).toNat
  privateRight : (toRight false (Fin.last (2*r))).toNat+(toRight true (Fin.last (2*r))).toNat = 1
  privateLeft : (fromLeft false 0).toNat+(fromLeft true 0).toNat = 1

private theorem odd_wire_same {r : ℕ} (w : Fin (2*r+1) → Bool) (hw : PathCover w) :
    w (Fin.last (2*r)) = w 0 := by
  have he (i : Fin (2*r+1)) : w i = if i.val%2=0 then w 0 else !(w 0) :=
    path_cover_unique w hw i
  simpa [pathPhase] using he (Fin.last (2*r))

/-- The actual four long wires and the surviving marked pair edges
admit a feasible matching exactly when at least one mark survives. -/
theorem occurrence_wires_matchable (r : ℕ) (survive : Bool → Bool) :
    Nonempty (WireMatching r survive) ↔ ∃ i, survive i=true := by
  constructor
  · rintro ⟨M⟩
    by_contra h
    push_neg at h
    have hf : survive false=false := Bool.eq_false_iff.mpr (h false)
    have ht : survive true=false := Bool.eq_false_iff.mpr (h true)
    have h₀ := M.markLeft false
    have h₁ := M.markLeft true
    have h₂ := M.privateRight
    rw [odd_wire_same _ (M.coverToRight false),odd_wire_same _ (M.coverToRight true)] at h₂
    simp [hf,ht] at h₀ h₁
    omega
  · rintro ⟨j,hj⟩
    let w (i : Bool) (k : Fin (2*r+1)) : Bool :=
      if k.val%2=0 then decide (i=j) else !(decide (i=j))
    let p (i : Bool) : Bool := if i=j then false else survive i
    have hw (i : Bool) : PathCover (w i) := by
      intro k
      have he : (k.val+1)%2=0 ↔ k.val%2≠0 := by omega
      change (if (k.val+1)%2=0 then decide (i=j) else !(decide (i=j))) =
        !(if k.val%2=0 then decide (i=j) else !(decide (i=j)))
      rw [he]
      by_cases h : k.val%2=0 <;> simp [h]
    have h0 (i : Bool) : w i 0 = decide (i=j) := by simp [w]
    have hLast (i : Bool) : w i (Fin.last (2*r)) = decide (i=j) :=
      (odd_wire_same _ (hw i)).trans (h0 i)
    refine ⟨⟨w,w,p,hw,hw,?_,?_,?_,?_⟩⟩
    · intro i
      rw [h0]
      by_cases he : i=j <;> simp [p,he,hj]
    · intro i
      rw [hLast]
      by_cases he : i=j <;> simp [p,he,hj]
    · rw [hLast,hLast]
      cases j <;> decide
    · rw [h0,h0]
      cases j <;> decide

/-- With the occurrence's option choices encoded directly, the mark
survival predicate is equivalent to the literal being true whenever
its option is taken. -/
theorem compatibility_from_survival (assignment positive literalChosen : Bool) :
    (∃ i : Bool, (if i then !literalChosen else decide (assignment=positive))=true) ↔
      (literalChosen=true → assignment=positive) := by
  cases assignment <;> cases positive <;> cases literalChosen <;> decide

end PmrLogGap.Affine
