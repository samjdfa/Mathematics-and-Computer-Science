import PmrLogGap.Numbering

namespace PmrLogGap.Subdivision

open SiteGraph Projection

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private abbrev Match := Matching (graph P)

/-- A flip on a simple alternating cycle is cyclic reassignment of
the old partners along distinct black vertices. The white vertices
are distinct because the old partner map is a bijection. -/
def CycleFlip (M N : Match P) (h : ℕ) : Prop :=
  ∃ cycle : Fin h → Shore (E := E) (V := V) (n := n),
    2 ≤ h ∧ Function.Injective cycle ∧
    (∀ i, N.partner (cycle i) =
      M.partner (cycle ⟨(i.val+1)%h, Nat.mod_lt _ (by have := i.isLt; omega)⟩)) ∧
    (∀ x, x ∉ Set.range cycle → N.partner x = M.partner x)

theorem cycle_partner_cost {M N : Match P} {h : ℕ} (hf : CycleFlip P M N h) :
    partnerCost P M N = h := by
  classical
  obtain ⟨cycle,hh,hi,hcycle,hrest⟩ := hf
  have he : changedBlack P M N = Finset.univ.image cycle := by
    ext x
    simp only [changedBlack,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hn
      by_contra H
      apply hn
      exact (hrest x (fun ⟨i,hi⟩ => H ⟨i,trivial,hi⟩)).symm
    · rintro ⟨i,_,rfl⟩
      rw [hcycle]
      intro hEq
      have h' := congrArg Fin.val (hi (M.partner.injective hEq))
      change i.val = (i.val+1)%h at h'
      have hlt := i.isLt
      by_cases hmid : i.val+1 < h
      · rw [Nat.mod_eq_of_lt hmid] at h'
        omega
      · have heq : i.val+1 = h := by omega
        rw [heq,Nat.mod_self] at h'
        omega
  change (changedBlack P M N).card = h
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem square_is_two_cycle {M N : Match P} (h : SquareFlip P M N) : CycleFlip P M N 2 := by
  obtain ⟨x,y,hxy,hx,hy,hrest⟩ := h
  let cycle (i : Fin 2) := if i = 0 then x else y
  refine ⟨cycle,by decide, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [cycle,hxy,hxy.symm] at h ⊢
  · intro i
    fin_cases i
    · simpa [cycle] using hx
    · simpa [cycle] using hy
  · intro z hz
    apply hrest z
    · intro he
      exact hz ⟨0,by simp [cycle,he]⟩
    · intro he
      exact hz ⟨1,by simp [cycle,he]⟩

def CapFlip (cap : ℕ) (M N : Match P) : Prop := ∃ h, h ≤ cap ∧ CycleFlip P M N h

theorem square_route_at_cap {cap : ℕ} (hc : 2 ≤ cap) {M N : Match P}
    (h : Relation.ReflTransGen (SquareFlip P) M N) :
    Relation.ReflTransGen (CapFlip P cap) M N := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨2,hc,square_is_two_cycle P hs⟩

theorem cap_route_projects {cap : ℕ} (hc : cap < n+3) {M N : Match P}
    (h : Relation.ReflTransGen (CapFlip P cap) M N) :
    Relation.ReflTransGen (fun X Y => partnerCost P X Y < n+3) M N := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨k,hk,hcycle⟩ := hs
    exact ih.tail ((cycle_partner_cost P hcycle).trans_lt (hk.trans_lt hc))

/-- The gap uses the actual cap on alternating cycles, with cost the
number of matched edges replaced, not a per-move relaxation. -/
theorem gap_at_every_cap (N : ReductionNumbering P) (a b : Orientation E)
    (ha : LegalOrientation P a) (hb : LegalOrientation P b)
    (cap : ℕ) (hcap : 2 ≤ cap) (hchain : cap < n+3) :
    Relation.ReflTransGen (CapFlip P cap) (encode P N a ha) (encode P N b hb) ↔
      Relation.ReflTransGen (Step (LegalOrientation P)) a b := by
  have hg := combinatorial_gap P N a b ha hb
  exact ⟨fun h => hg.2 (cap_route_projects P hchain h),
    fun h => square_route_at_cap P hcap (hg.1 h)⟩

end PmrLogGap.Subdivision
