import MMS.RetainedBudget
import MMS.Main

namespace MMS

open Trees

variable {I : Good → Item} {b : Bundle}

def Roles.request (A : Frame) (r : Roles I b) : Request :=
  match r with
  | .z _ _ g s _ x d .. => ask A s x g d
  | .y .. | .w .. => none

theorem Roles.request_funds (A : Frame) (r : Roles I b) : Funds I b (r.request A) := by
  intro t k v id he
  cases r with
  | z z x g s row partner d hp hz hx hd =>
    cases d with
    | zero => simp [Roles.request,ask] at he
    | best => simp [Roles.request,ask] at he
    | mid j =>
      simp only [Roles.request,ask,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,_,rfl⟩ := he
      exact ⟨hp.mem_iff.mpr (by simp),hd⟩
  | y => simp [Roles.request] at he
  | w => simp [Roles.request] at he

def treeZPrefix (A : Frame) (s : Bool) (u : ℕ) : Item → Prop
  | .z t r => t = s ∧ Slot.bound A r.1 ≤ u
  | _ => False

def treeXPrefix (A : Frame) (s : Bool) (u : ℕ) : Item → Prop
  | .x t x => t = s ∧ X.low A x ≤ u
  | _ => False

/-- A retained Z-prefix triple at a missed threshold either uses
a best reduction or uses an original X good in the lower prefix. -/
theorem Roles.missed_tree_choice (A : Frame) (r : Roles I b)
    (s i : Bool) (u : ℕ) (hu : u < A.M)
    (hv : ∀ g ∈ b, (I g).valid A) (hs : 0 ≤ tot (b.map I) (Item.score A i))
    (hZ : treeZPrefix A s u (I r.high)) (hn : ¬ Banned A s u (r.request A)) :
    Uses I (treeXPrefix A s u) r.xPartner ∨
      Uses I (fun z => z = .boost .best) r.dPartner := by
  cases r with
  | z z x g t row partner d hp hz hx hd =>
    rw [Roles.high,hz] at hZ
    obtain ⟨rfl,hbound⟩ := hZ
    by_cases hb : d = .best
    · exact Or.inr ⟨g,rfl,hd.trans (congrArg Item.boost hb)⟩
    · apply Or.inl
      have hvz := hv z (hp.mem_iff.mpr (by simp))
      have hvg := hv g (hp.mem_iff.mpr (by simp))
      rw [hz] at hvz
      rw [hd] at hvg
      have hscore := tperm (hp.map I) (Item.score A i)
      rw [hscore] at hs
      simp only [List.map_cons,List.map_nil,tot_cons,tot_nil,add_zero,hz,hx,hd] at hs
      have hhit : ¬ Hit A u partner d := by
        intro h
        cases d with
        | zero => exact h
        | best => exact h
        | mid k => exact hn ⟨k,X.low A partner,g,rfl,hvg,h⟩
      have hlow := missed_threshold_nonbest A s i u row partner d hu hvz hvg hb hbound hhit
        (by simpa [add_assoc] using hs)
      exact ⟨x,rfl,by simp [hx,treeXPrefix,hlow]⟩
  | y z _ _ _ _ _ _ _ hz _ _ => simp [Roles.high,hz,treeZPrefix] at hZ
  | w z _ _ _ _ _ hz _ _ => simp [Roles.high,hz,treeZPrefix] at hZ

section Allocation

variable (I : Good → Item) (p : Allocation)
  (roles : ∀ i : Fin p.length, Roles I (p.get i)) (group : Fin p.length → Bool)

/-- The requests of the actual retained triples exhaust at most the
intermediate inventory. The missed threshold therefore applies to
the same role assignments used in the index counts. -/
theorem retained_requests_missed {d R m : ℕ} (P : Trees.Pair d) (hR : 0 < R)
    (hv : validAllocation m p = true) (hd : (flatten p).Nodup)
    (hMid : ∀ k < P.h, (inventory I m (fun t => t = .boost (.mid k))).card ≤ P.q k) :
    ∃ s, ∃ x ∈ Leaves P s, ∀ i : Fin p.length,
      ¬ Banned (frame P R hR) s (point P.h (BaseRadix P) x)
        ((roles i).request (frame P R hR)) := by
  classical
  let A := frame P R hR
  let req (b : Bundle) : Request :=
    if h : ∃ i : Fin p.length, p.get i = b then (roles (Classical.choose h)).request A else none
  have hget : Function.Injective p.get := by
    intro i j hij
    have hi := (roles i).high_mem
    exact retained_position_unique p hd hi (hij ▸ hi)
  have he (i : Fin p.length) : req (p.get i) = (roles i).request A := by
    let h : ∃ j : Fin p.length, p.get j = p.get i := ⟨i,rfl⟩
    rw [req,dif_pos h,hget (Classical.choose_spec h)]
  have hb : Budgeted P.q P.h req p (fun k => inventory I m (fun t => t = .boost (.mid k))) := by
    refine ⟨hMid,?_⟩
    intro b hb s k u g hg
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [he] at hg
    obtain ⟨hgb,hType⟩ := (roles i).request_funds A s k u g hg
    have hValid := List.all_eq_true.mp hv _ (List.get_mem p i)
    exact ⟨hgb,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((valid_mem hValid).2 _ hgb),hType⟩⟩
  obtain ⟨s,x,hx,hmiss⟩ := request_missed P req p _ hb hd
  refine ⟨s,x,hx,fun i hi => hmiss _ (List.get_mem p i) ?_⟩
  rw [he]
  exact hi

/-- Lemma split on the retained allocation. The best-use bound is
shared across all indexes of the opposite side. -/
theorem fixed_side_best (A : Frame) (m d : ℕ) (s : Bool) (u : ℕ) (hu : u < A.M)
    (hv : validAllocation m p = true) (hd : (flatten p).Nodup)
    (hItems : ∀ i g, g ∈ p.get i → (I g).valid A)
    (hScore : ∀ i, 0 ≤ tot ((p.get i).map I) (Item.score A (group i)))
    (hmiss : ∀ i, ¬ Banned A s u ((roles i).request A))
    (hBest : (inventory I m (fun t => t = .boost .best)).card = d)
    (hGap : (inventory I m (treeXPrefix A s u)).card+d ≤ (inventory I m (treeZPrefix A s u)).card) :
    (bestUseSide I p roles (!s)).card ≤
      ((missingHigh I p roles m).filter (fun g => HighSide s (I g))).card := by
  classical
  let Z := (Finset.univ : Finset (Fin p.length)).filter
    (fun i => treeZPrefix A s u (I (roles i).high))
  let X := (Finset.univ : Finset (Fin p.length)).filter
    (fun i => Uses I (treeXPrefix A s u) (roles i).xPartner)
  let D := bestUseSide I p roles s
  let D' := bestUseSide I p roles (!s)
  have hs (t : Item) : treeZPrefix A s u t → HighSide s t := by
    cases t <;> simp [treeZPrefix,HighSide]
  have hZ : (originalHigh I m).filter (fun g => treeZPrefix A s u (I g)) =
      inventory I m (treeZPrefix A s u) := by
    ext g
    cases ht : I g <;> simp [originalHigh,inventory,ht,treeZPrefix,High]
  have hLoss := prefix_loss I p roles m (treeZPrefix A s u) s hs hd hv
  rw [hZ] at hLoss
  have hZD : Z ⊆ X ∪ D := by
    intro i hi
    have hzi := (Finset.mem_filter.mp hi).2
    rcases (roles i).missed_tree_choice A s (group i) u hu (hItems i) (hScore i) hzi (hmiss i) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs _ hzi,h⟩)
  have hZX := (Finset.card_le_card hZD).trans (Finset.card_union_le _ _)
  have hV (i : Fin p.length) (g : Good) (hg : g ∈ p.get i) : g < m :=
    (valid_mem (List.all_eq_true.mp hv _ (List.get_mem p i))).2 g hg
  have hX := PrefixCounts.charge_count X (inventory I m (treeXPrefix A s u))
    (fun i => (roles i).xPartner) (by
      intro i hi
      obtain ⟨g,hg,he⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hV i g ((roles i).x_mem hg)),he⟩,hg⟩)
    (retained_role_injections I p hd roles).1
  have hDD' := PrefixCounts.charge_count (D ∪ D') (inventory I m (fun t => t = .boost .best))
    (fun i => (roles i).dPartner) (by
      intro i hi
      obtain ⟨g,hg,he⟩ : Uses I (fun t => t = .boost .best) (roles i).dPartner :=
        (Finset.mem_union.mp hi).elim (fun h => (Finset.mem_filter.mp h).2.2)
          (fun h => (Finset.mem_filter.mp h).2.2)
      exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hV i g ((roles i).d_mem hg)),he⟩,hg⟩)
    (retained_role_injections I p hd roles).2.1
  have hDis : Disjoint D D' := Finset.disjoint_left.mpr (by
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2.1
    have h₂ := (Finset.mem_filter.mp hj).2.1
    cases he : I (roles i).high <;> cases s <;> simp_all [HighSide])
  rw [Finset.card_union_of_disjoint hDis,hBest] at hDD'
  change _ ≤ Z.card + _ at hLoss
  change D'.card ≤ _
  omega

end Allocation
end MMS
