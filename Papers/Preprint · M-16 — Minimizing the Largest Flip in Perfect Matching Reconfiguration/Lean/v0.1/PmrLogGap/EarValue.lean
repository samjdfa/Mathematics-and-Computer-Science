import PmrLogGap.RelativeRoute

namespace PmrLogGap.PrivateEar

variable {B W : Type*} {r : ℕ} {adj : Option B → Option W → Prop}
variable [Fintype B]

abbrev Actual (adj : Option B → Option W → Prop) (r : ℕ) :=
  RelativeRoute.Perfect (Edge adj r)

def Matching.actual (M : Matching adj r) : Actual adj r := ⟨M.partner,M.edge⟩
def fromActual (p : Actual adj r) : Matching adj r := ⟨p.val,p.property⟩

private theorem unused_core_forward (M : Matching adj r) (h : ¬ UsesEnds M) (b : Option B) :
    ∃ w : Option W, M.partner (.inl b) = .inl w := by
  cases he : M.partner (.inl b) with
  | inl w => exact ⟨w,rfl⟩
  | inr j =>
    cases b with
    | none => exact (h ⟨j,he⟩).elim
    | some b =>
      have ha := M.edge (.inl (some b))
      rw [he] at ha
      contradiction

noncomputable def restrictFull (M : Matching adj r) (h : ¬ UsesEnds M) :
    NicePath.FullMatching adj where
  partner := Equiv.ofBijective (fun b => (unused_core_forward M h b).choose) (by
    constructor
    · intro b c he
      apply Sum.inl.inj
      apply M.partner.injective
      rw [(unused_core_forward M h b).choose_spec,(unused_core_forward M h c).choose_spec,he]
    · intro w
      obtain ⟨b,hb⟩ := M.partner.surjective (.inl w)
      cases b with
      | inl b => exact ⟨b,Sum.inl.inj ((unused_core_forward M h b).choose_spec.symm.trans hb)⟩
      | inr i =>
        rw [internal_pairs M h] at hb
        contradiction)
  edge b := by
    have he := M.edge (.inl b)
    rw [(unused_core_forward M h b).choose_spec] at he
    cases b <;> exact he

theorem restrictFull_spec (M : Matching adj r) (h : ¬ UsesEnds M) (b : Option B) :
    M.partner (.inl b) = .inl ((restrictFull M h).partner b) :=
  (unused_core_forward M h b).choose_spec

private theorem used_core_forward (N : Matching adj r) (h : UsesEnds N) (b : B) :
    ∃ w : W, N.partner (.inl (some b)) = .inl (some w) := by
  have hr : 0 < r := by obtain ⟨j,_⟩ := h; exact Nat.zero_lt_of_lt j.isLt
  cases he : N.partner (.inl (some b)) with
  | inr j =>
    have he' := N.edge (.inl (some b))
    rw [he] at he'
    contradiction
  | inl w =>
    cases w with
    | some w => exact ⟨w,rfl⟩
    | none =>
      let i : Fin r := ⟨r-1,by omega⟩
      have hf := follows_successor N h i
      have ht : successor (W := W) i = .inl none := by
        apply dif_neg
        change ¬ r-1+1 < r
        omega
      rw [ht] at hf
      have hEq := N.partner.injective (he.trans hf.symm)
      contradiction

noncomputable def restrictInterior (N : Matching adj r) (h : UsesEnds N) :
    NicePath.InteriorMatching adj where
  partner := Equiv.ofBijective (fun b => (used_core_forward N h b).choose) (by
    constructor
    · intro b c he
      apply Option.some.inj
      apply Sum.inl.inj
      apply N.partner.injective
      rw [(used_core_forward N h b).choose_spec,(used_core_forward N h c).choose_spec,he]
    · intro w
      obtain ⟨b,hb⟩ := N.partner.surjective (.inl (some w))
      cases b with
      | inl b =>
        cases b with
        | some b => exact ⟨b,Option.some.inj
            (Sum.inl.inj ((used_core_forward N h b).choose_spec.symm.trans hb))⟩
        | none =>
          obtain ⟨j,hj⟩ := h
          rw [hj] at hb
          contradiction
      | inr i =>
        rw [follows_successor N h] at hb
        unfold successor at hb
        split at hb <;> contradiction)
  edge b := by
    have he := N.edge (.inl (some b))
    rw [(used_core_forward N h b).choose_spec] at he
    exact he

theorem restrictInterior_spec (N : Matching adj r) (h : UsesEnds N) (b : B) :
    N.partner (.inl (some b)) = .inl (some ((restrictInterior N h).partner b)) :=
  (used_core_forward N h b).choose_spec

private theorem successor_ne_pair (i : Fin r) : successor (W := W) i ≠ .inr i := by
  unfold successor
  split
  · intro h
    have he := congrArg Fin.val (Sum.inr.inj h)
    simp at he
  · intro h
    contradiction

/-- The private ear charges one change for each of its internal black
vertices and one at the black terminal. Every other change is exactly
a core boundary mismatch. -/
theorem crossing_mismatch
    (M N : Matching adj r) (hm : ¬ UsesEnds M) (hn : UsesEnds N) :
    (RelativeRoute.mismatches M.actual N.actual).card =
      r+1+NicePath.difference (restrictFull M hm) (restrictInterior N hn) := by
  classical
  let A := Finset.univ.filter (fun b : B =>
    (restrictFull M hm).partner (some b) ≠ some ((restrictInterior N hn).partner b))
  let F : Finset (Shore B r) := A.map (⟨fun b => .inl (some b),fun _ _ h =>
    Option.some.inj (Sum.inl.inj h)⟩ : B ↪ Shore B r)
  let E : Finset (Shore B r) := Finset.univ.map (⟨Sum.inr,Sum.inr_injective⟩ : Fin r ↪ Shore B r)
  have hSet : RelativeRoute.mismatches M.actual N.actual = insert (.inl none) (F ∪ E) := by
    ext b
    change (b ∈ Finset.univ.filter (fun b => M.partner b ≠ N.partner b)) ↔ _
    rcases b with (_ | b) | i
    · obtain ⟨j,hj⟩ := hn
      simp [F,E,Finset.mem_map,restrictFull_spec M hm none,hj]
    · rw [Finset.mem_filter,restrictFull_spec M hm,restrictInterior_spec N hn]
      simp [F,E,A,Finset.mem_map]
    · rw [Finset.mem_filter,internal_pairs M hm,follows_successor N hn]
      simp [F,E,Finset.mem_map,ne_comm,successor_ne_pair]
  have hDis : Disjoint F E := Finset.disjoint_left.mpr (by
    intro a ha he
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
    cases hi)
  have hNe : (Sum.inl none : Shore B r) ∉ F ∪ E := by simp [F,E,Finset.mem_map]
  rw [hSet,Finset.card_insert_of_notMem hNe,Finset.card_union_of_disjoint hDis]
  simp only [F,E,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  change A.card+r+1 = r+1+A.card
  omega

theorem lifted_mismatch (hr : 0 < r) (M : NicePath.FullMatching adj) (N : NicePath.InteriorMatching adj) :
    (RelativeRoute.mismatches (liftFull (r := r) M).actual (liftInterior hr N).actual).card =
      r+1+NicePath.difference M N := by
  classical
  rw [crossing_mismatch _ _ (liftFull_pattern M) (liftInterior_pattern hr N)]
  congr 1
  unfold NicePath.difference
  congr 1
  ext b
  have hm := restrictFull_spec (liftFull (r := r) M) (liftFull_pattern M) (some b)
  have hn := restrictInterior_spec (liftInterior hr N) (liftInterior_pattern hr N) b
  have h'm : (restrictFull (liftFull (r := r) M) (liftFull_pattern M)).partner (some b) =
      M.partner (some b) := (Sum.inl.inj hm).symm
  have h'n : (restrictInterior (liftInterior hr N) (liftInterior_pattern hr N)).partner b =
      N.partner b := (Option.some.inj (Sum.inl.inj hn)).symm
  simp [h'm,h'n]

/-- The sharp cap in the long-ear construction. A shortest nice path of
length 2k+1 and an ear of length 2r+1 give crossing cost r+k+1. -/
theorem ear_value (hr : 0 < r) (k : ℕ) (P : NicePath.Path adj k)
    (minimal : ∀ l, Nonempty (NicePath.Path adj l) → k ≤ l)
    (large : Fintype.card (Option B) ≤ r+1+k) :
    (∀ p q : Actual adj r, Ear.CapRoute RelativeRoute.Cycle (r+1+k) p q) ∧
    ∀ p q : Actual adj r, (UsesEnds (fromActual p) ↔ ¬ UsesEnds (fromActual q)) →
      ∀ cap, Ear.CapRoute RelativeRoute.Cycle cap p q ↔ r+1+k ≤ cap := by
  classical
  let pattern (p : Actual adj r) := decide (UsesEnds (fromActual p))
  have hs (p q : Actual adj r) (he : pattern p = pattern q) :
      Ear.CapRoute RelativeRoute.Cycle (Fintype.card (Option B)) p q := by
    have h : UsesEnds (fromActual p) ↔ UsesEnds (fromActual q) := decide_eq_decide.mp he
    exact Ear.cap_mono (matching_pattern_difference (fromActual p) (fromActual q) h)
      (RelativeRoute.route p q)
  have lower (p q : Actual adj r) (c : ℕ) (hf : RelativeRoute.Cycle p q c)
      (hd : pattern p ≠ pattern q) : r+1+k ≤ c := by
    have one (u v : Actual adj r) (f : RelativeRoute.Cycle u v c)
        (hu : ¬ UsesEnds (fromActual u)) (hv : UsesEnds (fromActual v)) : r+1+k ≤ c := by
      have hc := RelativeRoute.cycle_count f
      have he := crossing_mismatch (fromActual u) (fromActual v) hu hv
      change (RelativeRoute.mismatches u v).card =
        r+1+NicePath.difference _ _ at he
      obtain ⟨l,hl,Q⟩ := NicePath.path_of_matchings (restrictFull (fromActual u) hu)
        (restrictInterior (fromActual v) hv)
      have hk := minimal l Q
      omega
    by_cases hp : UsesEnds (fromActual p)
    · have hq : ¬ UsesEnds (fromActual q) := by
        intro h
        exact hd (by simp [pattern,hp,h])
      exact one q p (RelativeRoute.undirected_flip hf) hq hp
    · have hq : UsesEnds (fromActual q) := by
        by_contra h
        exact hd (by simp [pattern,hp,h])
      exact one p q hf hp hq
  have cross : ∃ p q : Actual adj r, pattern p ≠ pattern q ∧ RelativeRoute.Cycle p q (r+1+k) := by
    obtain ⟨N,hN⟩ := NicePath.matchings_of_path P
    let p := (liftFull (r := r) P.completed).actual
    let q := (liftInterior hr N).actual
    have hp : pattern p = false := by simp [pattern,p,fromActual,Matching.actual,liftFull_pattern]
    have hq : pattern q = true := by simp [pattern,q,fromActual,Matching.actual,liftInterior_pattern hr]
    have hdist := lifted_mismatch (r := r) hr P.completed N
    rw [hN] at hdist
    have route : Ear.CapRoute RelativeRoute.Cycle (r+1+k) p q := by
      rw [← hdist]
      exact RelativeRoute.route p q
    by_contra H
    have aux {u v : Actual adj r} (route : Ear.CapRoute RelativeRoute.Cycle (r+1+k) u v) :
        pattern u = pattern v := by
      induction route with
      | refl => rfl
      | tail _ hf ih =>
        obtain ⟨c,hc,hf⟩ := hf
        apply ih.trans
        by_contra hd
        have he : c = r+1+k := le_antisymm hc (lower _ _ c hf hd)
        exact H ⟨_,_,hd,he ▸ hf⟩
    have he := aux route
    simp [hp,hq] at he
  obtain ⟨all,exactCap⟩ := Ear.pattern_bottlenecks RelativeRoute.Cycle pattern
    (Fintype.card (Option B)) (r+1+k) large (fun _ _ _ => RelativeRoute.undirected_flip) hs lower cross
  refine ⟨all,fun p q hp => exactCap p q ?_⟩
  intro he
  have h := decide_eq_decide.mp he
  by_cases hx : UsesEnds (fromActual p)
  · exact (hp.mp hx) (h.mp hx)
  · exact hx (hp.mpr (hx ∘ h.mpr))

end PmrLogGap.PrivateEar
