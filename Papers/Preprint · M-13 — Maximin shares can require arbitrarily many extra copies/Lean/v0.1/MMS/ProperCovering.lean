import MMS.AnyPriceCap
import MMS.Service
import Mathlib.Data.Rat.BigOperators

open scoped BigOperators

namespace MMS.Paper

theorem sum_list_finset {R : Type*} [AddCommMonoid R] (f : Good → R)
    (B : Bundle) (h : B.Nodup) :
    (B.map f).sum = ∑ g ∈ B.toFinset, f g := by
  induction B with
  | nil => simp
  | cons g B ih =>
    obtain ⟨hg,hB⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih hB,List.toFinset_cons,Finset.sum_insert]
    simpa using hg

private theorem price_range_sum (m : ℕ) (f : Good → ℝ) :
    priceTotal f (List.range m) = ∑ g : Fin m, f g := by
  have hmap : Finset.univ.map (⟨Fin.val,Fin.val_injective⟩ : Fin m ↪ ℕ) =
      (List.range m).toFinset := by
    ext g
    simp only [Finset.mem_map,Finset.mem_univ,true_and,List.mem_toFinset,List.mem_range]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt,fun h => ⟨⟨g,h⟩,rfl⟩⟩
  rw [priceTotal,sum_list_finset _ _ (List.nodup_range),← hmap,Finset.sum_map]
  rfl

/-- The finite maximum over proper bundles has only finitely many
possible heights. Its minimum over all prices is attained even
though prices range over a real simplex. -/
theorem exists_anyPrice (m : ℕ) (hm : 0 < m) (v : Utility) (budget : ℝ)
    (hb : 0 ≤ budget) : ∃ s, IsAnyPrice m v budget s := by
  classical
  let all := (Finset.range m).powerset
  let value (B : Finset Good) := (∑ g ∈ B, (v g : ℝ))
  let affordable (p : Prices m) := all.filter (fun B => (∑ g ∈ B, p.price g) ≤ budget)
  let values (p : Prices m) := (affordable p).image value
  have hEmpty (p : Prices m) : (∅ : Finset Good) ∈ affordable p := by simp [affordable,all,hb]
  have hNon (p : Prices m) : (values p).Nonempty :=
    ⟨value ∅,Finset.mem_image.mpr ⟨_,hEmpty p,rfl⟩⟩
  let best (p : Prices m) := (values p).max' (hNon p)
  let attained := (all.image value).filter (fun s => ∃ p : Prices m, best p = s)
  have hx (p : Prices m) : best p ∈ attained := by
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp (Finset.max'_mem (values p) (hNon p))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨B,(Finset.mem_filter.mp hB).1,he⟩,p,rfl⟩
  let p₀ : Prices m :=
    ⟨fun _ => 1/(m:ℝ),fun _ _ => by positivity,by
      rw [price_range_sum]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_div_cancel₀ 1 (by positivity)⟩
  have hA : attained.Nonempty := ⟨best p₀,hx p₀⟩
  let s := attained.min' hA
  obtain ⟨pmin,hpmin⟩ := (Finset.mem_filter.mp (Finset.min'_mem attained hA)).2
  refine ⟨s,?_,?_⟩
  · intro p
    obtain ⟨B,hB,hVB⟩ := Finset.mem_image.mp (Finset.max'_mem (values p) (hNon p))
    obtain ⟨hM,hP⟩ := Finset.mem_filter.mp hB
    refine ⟨B.toList,valid_of_nodup m _ B.nodup_toList (fun g hg =>
      Finset.mem_range.mp ((Finset.mem_powerset.mp hM) (Finset.mem_toList.mp hg))),?_,?_⟩
    · simpa [priceTotal,sum_list_finset _ _ B.nodup_toList] using hP
    · have hmin : s ≤ best p := Finset.min'_le _ _ (hx p)
      have hvalue : (total v B.toList : ℝ) = value B := by
        unfold total value
        rw [sum_list_finset _ _ B.nodup_toList,Finset.toList_toFinset]
        exact Rat.cast_sum B v
      exact hmin.trans_eq (hVB.symm.trans hvalue.symm)
  · intro y hy H
    obtain ⟨B,hV,hP,hY⟩ := H pmin
    obtain ⟨hnd,hR⟩ := valid_mem hV
    have ht : B.toFinset ∈ all := Finset.mem_powerset.mpr (fun g hg =>
      Finset.mem_range.mpr (hR g (List.mem_toFinset.mp hg)))
    have hav : B.toFinset ∈ affordable pmin := by
      exact Finset.mem_filter.mpr ⟨ht,by simpa [priceTotal,sum_list_finset _ _ hnd] using hP⟩
    have hb' : value B.toFinset ≤ best pmin :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_,hav,rfl⟩)
    have hEq : (total v B : ℝ) = value B.toFinset := by
      unfold total value
      rw [sum_list_finset _ _ hnd]
      exact Rat.cast_sum B.toFinset v
    have hYs : y ≤ s := calc
      y ≤ (total v B : ℝ) := hY
      _ = value B.toFinset := hEq
      _ ≤ best pmin := hb'
      _ = s := hpmin
    exact (not_le_of_gt hy) hYs

theorem fractional_proper_at_least (m r : ℕ) (hr : 0 < r) (v : Utility)
    (patterns : Finset (Finset (Fin m))) (x : Finset (Fin m) → ℝ)
    (hx : ∀ B ∈ patterns, 0 ≤ x B) (hmass : (∑ B ∈ patterns, x B) = r)
    (hload : ∀ g : Fin m, (∑ B ∈ patterns with g ∈ B, x B) ≤ 1)
    (hvalue : ∀ B ∈ patterns, 1 ≤ ∑ g ∈ B, (v g : ℝ)) :
    AnyPriceAtLeast m v (1/(r:ℝ)) 1 := by
  intro p
  have hp (g : Fin m) : 0 ≤ p.price g := p.nonneg g g.isLt
  have ht : (∑ g : Fin m, p.price g) = 1 := (price_range_sum m p.price).symm.trans p.total_one
  obtain ⟨B,hB,_,hAffordable⟩ :=
    fractional_affordability patterns x r (by positivity) hx hmass hload (fun g => p.price g) hp ht
  let emb : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let C := (B.map emb).toList
  have hn : C.Nodup := (B.map emb).nodup_toList
  have hv : validBundle m C = true := valid_of_nodup m C hn (by
    intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp hg)
    exact i.isLt)
  refine ⟨C,hv,?_,?_⟩
  · rw [priceTotal,sum_list_finset _ _ hn, show C.toFinset = B.map emb from Finset.toList_toFinset (B.map emb),
      Finset.sum_map]
    exact hAffordable
  · unfold total
    rw [sum_list_finset _ _ hn,show C.toFinset = B.map emb from Finset.toList_toFinset (B.map emb),
      Finset.sum_map]
    rw [Rat.cast_sum]
    exact hvalue B hB

def ProperCoverBound (m : ℕ) (v : Utility) (K : ℕ) : Prop :=
  ∀ B : Allocation, validAllocation m B = true → (flatten B).Nodup →
    (∀ b ∈ B, 1 ≤ (total v b : ℝ)) → B.length ≤ K

/-- The finite-instance cap implication for Proposition 6. The
proper covering dual is used even if the exact APS exceeds one. -/
theorem proper_covering_bounds_cap (δ : ℝ) (m r n K : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hKn : K < n) (hbudget : (n:ℝ)/r < 1-δ) (v : Utility)
    (hv : ∀ g < m, 0 ≤ v g) (hCover : ProperCoverBound m v K)
    (hAPS : AnyPriceAtLeast m v (1/(r:ℝ)) 1) :
    cStar δ ≤ 1/(r:ℝ) := by
  classical
  have hz : SafeCap δ 0 := by
    refine ⟨le_rfl,by norm_num,?_⟩
    intro A _ as hn ha m hm v b s hv hB ht hs
    have no (a : A) : False := (not_lt_of_ge (hB a).2) (hB a).1
    have hnil : as = [] := by cases as with
      | nil => rfl
      | cons a as => exact (no a).elim
    exact ⟨fun _ => [],by simp [hnil,validAllocation],by simp [hnil,flatten],fun a => (no a).elim⟩
  obtain ⟨s,hs⟩ := exists_anyPrice m hm v (1/(r:ℝ)) (by positivity)
  have hS : 1 ≤ s := by by_contra H; exact hs.2 _ (lt_of_not_ge H) hAPS
  apply csSup_le ⟨0,hz⟩
  intro κ hκ
  by_contra H
  let agents : List (Fin n) := List.ofFn id
  have hn : agents.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have ha (a : Fin n) : a ∈ agents := List.mem_ofFn.mpr ⟨a,rfl⟩
  obtain ⟨give,hV,hnd,hmet⟩ := hκ.2.2 (Fin n) agents hn ha m hm (fun _ => v)
    (fun _ => 1/(r:ℝ)) (fun _ => s) (fun _ => hv)
    (fun _ => ⟨by positivity,(lt_of_not_ge H).le⟩)
    (by simpa [mul_one_div] using hbudget) (fun _ => hs)
  have h := hCover (agents.map give) hV hnd (by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact hS.trans (hmet a))
  exact (not_le_of_gt hKn) (by simpa [agents] using h)

theorem proper_covering_copies (m r K : ℕ) (v : Utility)
    (hCover : ProperCoverBound m v K) (B : Allocation) (hB : B.length = r)
    (hv : validAllocation m B = true) (hs : ∀ b ∈ B, 1 ≤ (total v b : ℝ)) :
    r-K ≤ copyCost m B := by
  let p := B.map (fun b => ((),b))
  have hp : p.map Prod.snd = B := by simp [p,List.map_map,Function.comp_def]
  obtain ⟨q,hq,hnd,hgap⟩ := serve_without_copies m p (hp.symm ▸ hv)
  have hV : validAllocation m (q.map Prod.snd) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mp hv
    rw [← hp]
    exact (hq.map Prod.snd).subset hb
  have hBound := hCover (q.map Prod.snd) hV hnd (fun b hb => hs b
    (hp ▸ (hq.map Prod.snd).subset hb))
  rw [List.length_map] at hBound
  rw [hp,show p.length = r by simp [p,hB]] at hgap
  omega

end MMS.Paper
