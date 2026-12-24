import MMS.IntegralRequests
import MMS.OrderedShares

open scoped BigOperators

namespace MMS.Rounding

variable {n : ℕ}

private theorem nodup_map_on {X Y : Type*} {l : List X} (f : X → Y) (h : l.Nodup)
    (hu : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hxs (fun a ha b hb => hu a
      (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact hx (hu y (List.mem_cons_of_mem _ hy) x (by simp) he ▸ hy)

private theorem projection_unique {X Y : Type*} {l : List X} {f : X → Y}
    (h : (l.map f).Nodup) {x y : X} (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨hz,hzs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact (hz (List.mem_map.mpr ⟨y,hy,he.symm⟩)).elim
    · exact (hz (List.mem_map.mpr ⟨x,hx,he⟩)).elim
    · exact ih hzs hx hy

private theorem sum_toFinset_list {X : Type*} [DecidableEq X] (f : X → ℚ)
    (l : List X) (h : l.Nodup) : (∑ x ∈ l.toFinset, f x) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx), ih hxs]
    rfl

private def toRank (m : ℕ) (hm : 0 < m) (r : ℕ) : Fin m :=
  ⟨(r-1)%m,Nat.mod_lt _ hm⟩

private theorem toRank_val {m : ℕ} {hm : 0 < m} {r : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    (toRank m hm r).val = r-1 := by
  apply Nat.mod_eq_of_lt
  omega

private theorem rank_delivery_injective {m : ℕ} {hm : 0 < m} {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hrm : r ≤ m) (hsm : s ≤ m)
    (he : toRank m hm r = toRank m hm s) : r = s := by
  have hv := congrArg Fin.val he
  rw [toRank_val hr hrm,toRank_val hs hsm] at hv
  omega

/-- Package the two rank supplies as additive bundles. This is the
large-n allocation branch of Proposition 2. -/
theorem rounded_rank_allocation (P : RankedPartitions n) (hn : 0 < n)
    (hroom : 18*roundBudget n ≤ n) (v : Fin n → Fin (3*n) → ℚ) (target : Fin n → ℚ)
    (hv : ∀ a, Antitone (v a))
    (hgood : ∀ a j, target a ≤ ∑ s : Fin 3, v a (P.rank a (j,s))) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a ≤ ∑ g ∈ b a, v a g) ∧
      MMS.Ordered.copies b ≤ 18*roundBudget n ∧
      ∀ g, (MMS.Ordered.recipients b g).card ≤ 2 := by
  classical
  obtain ⟨pick,cut,served,separate,hcut,hreq,hnd,hrange,hsep,hpartition,hdis⟩ :=
    two_rank_supplies P hn hroom
  let rank := toRank (3*n) (by omega)
  let delivers (z : ℕ × (Fin n × ℕ)) := rank z.1
  let promises (z : ℕ × (Fin n × ℕ)) := rank z.2.2
  let mine (a : Fin n) := served.filter (fun z => decide (z.2.1 = a))
  let p : MMS.Ordered.Allocation (Fin n) (Fin (3*n)) := fun a => ((mine a).map delivers).toFinset
  have injDelivered (x : ℕ × (Fin n × ℕ)) (hx : x ∈ served)
      (y : ℕ × (Fin n × ℕ)) (hy : y ∈ served) (he : delivers x = delivers y) : x = y := by
    obtain ⟨hx₁,_,hx₂⟩ := hrange x hx
    obtain ⟨hy₁,_,hy₂⟩ := hrange y hy
    exact projection_unique hnd hx hy (rank_delivery_injective hx₁ hy₁ hx₂ hy₂ he)
  have hpd (a : Fin n) : ((mine a).map delivers).Nodup := by
    have h₀ : served.Nodup := by
      induction served with
      | nil => exact .nil
      | cons x xs ih =>
        obtain ⟨hx,ht⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_map.mpr ⟨x,hm,rfl⟩),ih ht⟩
    exact nodup_map_on delivers (h₀.sublist List.filter_sublist) (fun x hx y hy =>
      injDelivered x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
  have hpMem (a : Fin n) (g : Fin (3*n)) :
      g ∈ p a ↔ ∃ z ∈ served, z.2.1 = a ∧ delivers z = g := by
    simp only [p,mine,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨z,⟨hz,ha⟩,he⟩
      exact ⟨z,hz,ha,he⟩
    · rintro ⟨z,hz,ha,he⟩
      exact ⟨z,⟨hz,ha⟩,he⟩
  have hpUnique (g : Fin (3*n)) : (MMS.Ordered.recipients p g).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,hx,hxa,hxg⟩ := (hpMem a g).mp ((Finset.mem_filter.mp ha).2)
    obtain ⟨y,hy,hyb,hyg⟩ := (hpMem b g).mp ((Finset.mem_filter.mp hb).2)
    exact hxa.symm.trans ((congrArg (fun z => z.2.1) (injDelivered x hx y hy (hxg.trans hyg.symm))).trans hyb)
  have anySep (a : Fin n) (ha : a ∈ cut) : ∃ b, (a,b) ∈ separate := by
    have hm : a ∈ separate.map Prod.fst := by rw [hsep]; simpa using ha
    obtain ⟨⟨c,b⟩,hc,he⟩ := List.mem_map.mp hm
    exact ⟨b,he ▸ hc⟩
  let q : MMS.Ordered.Allocation (Fin n) (Fin (3*n)) := fun a =>
    if h : a ∈ cut then Classical.choose (anySep a h) else ∅
  have hqMem (a : Fin n) (ha : a ∈ cut) : (a,q a) ∈ separate := by
    simpa only [q,dif_pos ha] using Classical.choose_spec (anySep a ha)
  have hqOutside (a : Fin n) (ha : a ∉ cut) : q a = ∅ := dif_neg ha
  have hqSize (a : Fin n) (ha : a ∈ cut) : (q a).card = 3 :=
    partitionTriples_size P a _ (hpartition _ (hqMem a ha))
  have sepUnique {a b : Fin n × Finset (Fin (3*n))} (ha : a ∈ separate) (hb : b ∈ separate)
      (hne : a ≠ b) : Disjoint a.2 b.2 := by
    induction separate with
    | nil => simp at ha
    | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hdis
      rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
      · contradiction
      · exact hx b hb
      · exact (hx a ha).symm
      · exact ih hxs ha hb
  have hqUnique (g : Fin (3*n)) : (MMS.Ordered.recipients q g).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have hga : g ∈ q a := (Finset.mem_filter.mp ha).2
    have hgb : g ∈ q b := (Finset.mem_filter.mp hb).2
    have ha' : a ∈ cut := by by_contra H; rw [hqOutside _ H] at hga; simp at hga
    have hb' : b ∈ cut := by by_contra H; rw [hqOutside _ H] at hgb; simp at hgb
    by_contra hne
    exact Finset.disjoint_left.mp
      (sepUnique (hqMem a ha') (hqMem b hb') (fun h => hne (congrArg Prod.fst h))) hga hgb
  let b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)) := fun a => p a ∪ q a
  have hbudget := MMS.Ordered.combine_triple_supplies p q cut hpUnique hqUnique hqOutside hqSize
  refine ⟨b,?_,hbudget.1.trans (by omega),hbudget.2⟩
  intro a
  by_cases ha : a ∈ cut
  · have hp₀ : p a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨z,hz,hza,_⟩ := (hpMem a g).mp hg
      have hmem := hreq.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hmem
      have hn : r.1 ∉ cut := of_decide_eq_true (List.mem_filter.mp hr).2
      exact hn ((congrArg Prod.fst he).trans hza ▸ ha)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hpartition (a,q a) (hqMem a ha))
    have hjInj : Function.Injective (fun s => P.rank a (j,s)) :=
      fun _ _ h => congrArg Prod.snd ((P.bijective a).injective h)
    simpa [b,hp₀,← hj,Finset.sum_image hjInj.injOn] using hgood a j
  · have hl (z : ℕ × (Fin n × ℕ)) (hz : z ∈ mine a) :
        v a (promises z) ≤ v a (delivers z) := by
      have hzs := (List.mem_filter.mp hz).1
      obtain ⟨hpos,hservice,hmax⟩ := hrange z hzs
      obtain ⟨r,hr,he⟩ := List.mem_map.mp
        (hreq.mem_iff.mp (List.mem_map.mpr ⟨z,hzs,rfl⟩))
      have hpr : z.2.2 = (P.rank r.1 (pick r.1,r.2)).val+1 := by rw [← he]; rfl
      have ht := (P.rank r.1 (pick r.1,r.2)).isLt
      apply hv a
      change (rank z.1).val ≤ (rank z.2.2).val
      rw [toRank_val hpos hmax, toRank_val (by omega) (by omega)]
      omega
    have hsum : ((mine a).map (fun z => v a (promises z))).sum ≤
        ((mine a).map (fun z => v a (delivers z))).sum :=
      List.sum_le_sum (fun z hz => hl z hz)
    let test (r : Fin n × ℕ) := decide (r.1 = a)
    have hs : ((mine a).map Prod.snd).Perm
        (((Finset.univ : Finset (Fin n × Fin 3)).toList.filter
          (fun r => decide (r.1 ∉ cut))).filter (fun r => decide (r.1 = a)) |>.map
            (fun r => (r.1,P.request ((r.1,pick r.1),r.2)))) := by
      simpa [mine,test,List.filter_map,Function.comp_def] using hreq.filter test
    have hprom :
        ((mine a).map (fun z => v a (promises z))).sum = ∑ s : Fin 3, v a (P.rank a (pick a,s)) := by
      let l := (((Finset.univ : Finset (Fin n × Fin 3)).toList.filter
          (fun r => decide (r.1 ∉ cut))).filter (fun r => decide (r.1 = a)))
      let val (r : Fin n × Fin 3) := v a (P.rank a (pick a,r.2))
      have hl₁ : l.Nodup := (Finset.nodup_toList _).sublist (List.filter_sublist.trans List.filter_sublist)
      have hl₂ : l.toFinset = (Finset.univ : Finset (Fin 3)).image (fun s => (a,s)) := by
        ext r
        simp [l,ha,Finset.mem_image,Prod.ext_iff]
      have hval (r : Fin n × Fin 3) (hr : r ∈ l) :
          v a (rank (P.request ((r.1,pick r.1),r.2))) = val r := by
        have he : r.1 = a := of_decide_eq_true (List.mem_filter.mp hr).2
        subst a
        congr
        apply Fin.ext
        have hs := (P.rank r.1 (pick r.1,r.2)).isLt
        unfold RankedPartitions.request
        rw [toRank_val (by omega) (by omega)]
        omega
      calc
        _ = (l.map (fun r => v a (rank (P.request ((r.1,pick r.1),r.2))))).sum := by
          simpa [List.map_map,Function.comp_def,promises] using (hs.map (fun r => v a (rank r.2))).sum_eq
        _ = (l.map val).sum := by rw [List.map_congr_left hval]
        _ = _ := by
          rw [← sum_toFinset_list val l hl₁, hl₂, Finset.sum_image]
          · rfl
          · intro x _ y _ he
            exact congrArg Prod.snd he
    have htotal : (∑ g ∈ p a, v a g) = ((mine a).map (fun z => v a (delivers z))).sum := by
      rw [p, sum_toFinset_list _ _ (hpd a), List.map_map]
      rfl
    rw [hprom, ← htotal] at hsum
    simpa [b,hqOutside a ha] using (hgood a (pick a)).trans hsum

/-- The high-population branch of Proposition 2 after undoing the
comparisons, including the bound on the number of recipients. -/
theorem rounded_original_allocation (P : RankedPartitions n) (hn : 0 < n)
    (hroom : 18*roundBudget n ≤ n)
    (v : Fin n → Fin (3*n) → ℚ) (s : List (Fin (3*n) × Fin (3*n)))
    (hs : ∀ p ∈ s, p.1 ≠ p.2) (target : Fin n → ℚ)
    (hsorted : ∀ a, Antitone (MMS.Ordered.run v s a))
    (hgood : ∀ a j, target a ≤ ∑ k : Fin 3, MMS.Ordered.run v s a (P.rank a (j,k))) :
    ∃ b : MMS.Ordered.Allocation (Fin n) (Fin (3*n)),
      (∀ a, target a ≤ ∑ g ∈ b a, v a g) ∧ MMS.Ordered.copies b ≤ 18*roundBudget n ∧
      ∀ g, (MMS.Ordered.recipients b g).card ≤ 2 := by
  obtain ⟨p,hp,hcost,hcap⟩ := rounded_rank_allocation P hn hroom (MMS.Ordered.run v s)
    target hsorted hgood
  obtain ⟨b,⟨lift⟩⟩ := MMS.Ordered.undo_schedule v s hs p
  exact ⟨b,fun a => (hp a).trans (lift.sum_le a),lift.cost.trans hcost,lift.cap 2 hcap⟩

end MMS.Rounding
