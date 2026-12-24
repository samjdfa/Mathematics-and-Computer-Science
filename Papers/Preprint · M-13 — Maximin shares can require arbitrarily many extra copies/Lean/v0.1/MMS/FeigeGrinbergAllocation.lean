import MMS.FeigeGrinbergRecipients

namespace MMS.FG

abbrev SlotFor (B : List Planned) (i : Fin B.length) := Fin (B.get i).2.length
abbrev Requests (B : List Planned) := Σ i : Fin B.length, SlotFor B i

def requestedKind (B : List Planned) (r : Requests B) : Kind :=
  (B.get r.1).2.get r.2

/-- Index every position within its bundle in the flattened request
list, retaining the exact kind at that position. -/
theorem flatten_embedding (B : List Planned) :
    ∃ f : Requests B ↪ Fin (B.map Prod.snd).flatten.length,
      ∀ r, (B.map Prod.snd).flatten.get (f r) = requestedKind B r := by
  induction B with
  | nil =>
    exact ⟨⟨fun r => Fin.elim0 r.1,fun x => Fin.elim0 x.1⟩,fun r => Fin.elim0 r.1⟩
  | cons row rows ih =>
    obtain ⟨f,hf⟩ := ih
    let rank (r : Requests (row::rows)) : ℕ :=
      if hi : r.1.val = 0 then r.2.val else
        row.2.length+(f ⟨⟨r.1.val-1,by have := r.1.isLt; omega⟩,
          ⟨r.2.val,by
            have h := r.2.isLt
            have he : r.1 = (⟨r.1.val-1,by have := r.1.isLt; omega⟩ : Fin rows.length).succ :=
              Fin.ext (by change r.1.val=r.1.val-1+1; omega)
            rw [he] at h
            exact h⟩⟩).val
    have hr (r : Requests (row::rows)) :
        rank r < ((row::rows).map Prod.snd).flatten.length := by
      change rank r < (row.2 ++ (rows.map Prod.snd).flatten).length
      rw [List.length_append]
      unfold rank
      split
      · rename_i hz
        have he : r.1 = 0 := Fin.ext hz
        have h := r.2.isLt
        rw [he] at h
        change r.2.val < row.2.length at h
        omega
      · rename_i hz
        have h := (f ⟨⟨r.1.val-1,by have := r.1.isLt; omega⟩,
          ⟨r.2.val,by
            have h := r.2.isLt
            have he : r.1 = (⟨r.1.val-1,by have := r.1.isLt; omega⟩ : Fin rows.length).succ :=
              Fin.ext (by change r.1.val=r.1.val-1+1; omega)
            rw [he] at h
            exact h⟩⟩).isLt
        omega
    let f' (r : Requests (row::rows)) : Fin ((row::rows).map Prod.snd).flatten.length :=
      ⟨rank r,hr r⟩
    have head_rank (i : Fin row.2.length) : (f' ⟨0,i⟩).val = i.val := by
      simp [f',rank]
    have tail_rank (r : Requests rows) : (f' ⟨r.1.succ,r.2⟩).val = row.2.length+(f r).val := by
      obtain ⟨i,j⟩ := r
      simp [f',rank]
    have hcases (r : Requests (row::rows)) :
        (∃ i : Fin row.2.length, r = ⟨0,i⟩) ∨ (∃ r' : Requests rows, r = ⟨r'.1.succ,r'.2⟩) := by
      obtain ⟨i,j⟩ := r
      refine Fin.cases ?_ (fun i => ?_) i j
      · exact fun j => Or.inl ⟨j,rfl⟩
      · exact fun j => Or.inr ⟨⟨i,j⟩,rfl⟩
    refine ⟨⟨f',?_⟩,?_⟩
    · intro x y h
      rcases hcases x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
        rcases hcases y with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · have he := congrArg Fin.val h
        rw [head_rank,head_rank] at he
        exact congrArg (Sigma.mk 0) (Fin.ext he)
      · have he := congrArg Fin.val h
        rw [head_rank,tail_rank] at he
        have := i.isLt
        omega
      · have he := congrArg Fin.val h
        rw [tail_rank,head_rank] at he
        have := j.isLt
        omega
      · have he := congrArg Fin.val h
        rw [tail_rank,tail_rank] at he
        have hi := f.injective (Fin.ext (Nat.add_left_cancel he))
        subst j
        rfl
    · intro x
      rcases hcases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · change (row.2 ++ (rows.map Prod.snd).flatten).get _ = row.2.get i
        rw [List.get_append_left]
        · congr 1
          apply Fin.ext
          exact head_rank i
        · rw [head_rank]
          exact i.isLt
      · change (row.2 ++ (rows.map Prod.snd).flatten).get _ = requestedKind rows i
        rw [List.get_append_right]
        · have he : ((f' ⟨i.1.succ,i.2⟩).val-row.2.length) = (f i).val := by rw [tail_rank]; omega
          simpa only [he] using hf i
        · rw [tail_rank]
          omega

theorem labelled_plan (ell b Δ : ℕ) (g : Kind)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    ∃ f : Requests (originalsPlan ell b Δ g) ↪ Original ell b Δ,
      ∀ r, (f r).1 = requestedKind (originalsPlan ell b Δ g) r := by
  obtain ⟨f,hf⟩ := per_kind_encoding ell b Δ g he hb₁ hb₂
  obtain ⟨e,he⟩ := flatten_embedding (originalsPlan ell b Δ g)
  exact ⟨e.trans f,fun r => (hf (e r)).trans (he r)⟩

/-- Assign all the original instances, with the prescribed original
kept out of the third row, where its copy will be used. -/
theorem keep_copy_outside_row (ell b Δ : ℕ) (copy : Original ell b Δ)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    let B := originalsPlan ell b Δ copy.1
    let third : Fin B.length := ⟨2,by simp [B,originalsPlan,originalHeader]⟩
    ∃ f : Requests B ↪ Original ell b Δ,
      (∀ r, (f r).1 = requestedKind B r) ∧ ∀ r, r.1 = third → f r ≠ copy := by
  classical
  let B := originalsPlan ell b Δ copy.1
  let third : Fin B.length := ⟨2,by simp [B,originalsPlan,originalHeader]⟩
  obtain ⟨f,hf⟩ := labelled_plan ell b Δ copy.1 he hb₁ hb₂
  by_cases H : ∃ r : Requests B, r.1 = third ∧ f r = copy
  · obtain ⟨r,hr,hcopy⟩ := H
    have hK : copy.1 = requestedKind B r := (congrArg Sigma.fst hcopy).symm.trans (hf r)
    have hg : copy.1 = .inter 0 ∨ copy.1 = .A 1 ∨ copy.1 = .S 0 := by
      have hm : requestedKind B r ∈ (B.get third).2 := by
        obtain ⟨r,j⟩ := r
        subst r
        exact List.get_mem _ _
      by_cases hc : copy.1 = .S 0
      · exact Or.inr (Or.inr hc)
      · rw [← hK] at hm
        have ht : (B.get third).2 = [.inter 0,.A 1,.A 1] := by
          simp [B,third,originalsPlan,originalHeader,hc]
        rw [ht] at hm
        simpa using hm
    have hOther : ∃ t : Requests B, t.1 ≠ third ∧ requestedKind B t = copy.1 := by
      rcases hg with h | h | h
      · let i : Fin B.length := ⟨1,by simp [B,originalsPlan,originalHeader]⟩
        let t : Requests B := ⟨i,⟨0,by simp [B,i,originalsPlan,originalHeader]⟩⟩
        exact ⟨t,by simp [t,i,third,Fin.ext_iff],by simpa [t,i,B,requestedKind,originalsPlan,originalHeader] using h.symm⟩
      · let i : Fin B.length := ⟨3,by simp [B,originalsPlan,originalHeader]⟩
        let t : Requests B := ⟨i,⟨3,by simp [B,i,originalsPlan,originalHeader]⟩⟩
        exact ⟨t,by simp [t,i,third,Fin.ext_iff],by simpa [t,i,B,requestedKind,originalsPlan,originalHeader] using h.symm⟩
      · let i : Fin B.length := ⟨1,by simp [B,originalsPlan,originalHeader]⟩
        let t : Requests B := ⟨i,⟨1,by simp [B,i,originalsPlan,originalHeader]⟩⟩
        exact ⟨t,by simp [t,i,third,Fin.ext_iff],by simpa [t,i,B,requestedKind,originalsPlan,originalHeader] using h.symm⟩
    obtain ⟨t,ht,hKind⟩ := hOther
    let swap := Equiv.swap (f t) copy
    let e := f.trans swap.toEmbedding
    have heKind (x : Original ell b Δ) : (swap x).1 = x.1 := by
      have hsame : (f t).1 = copy.1 := (hf t).trans hKind
      by_cases h : x=f t
      · subst x
        exact (congrArg Sigma.fst (Equiv.swap_apply_left _ _)).trans hsame.symm
      · by_cases h' : x=copy
        · subst x
          exact (congrArg Sigma.fst (Equiv.swap_apply_right _ _)).trans hsame
        · simp [swap,Equiv.swap_apply_of_ne_of_ne h h']
    refine ⟨e,fun x => (heKind (f x)).trans (hf x),?_⟩
    intro x hx Hx
    have ht' : e t = copy := Equiv.swap_apply_left _ _
    exact ht ((congrArg Sigma.fst (e.injective (ht'.trans Hx.symm))).trans hx)
  · exact ⟨f,hf,fun r hr he => H ⟨r,hr,he⟩⟩

end MMS.FG

namespace MMS.FG

open scoped BigOperators

theorem filtered_positions {T : Type*} (B : List T) (p : T → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin B.length => p (B.get i))).card =
      (B.filter (fun t => decide (p t))).length := by
  induction B with
  | nil => simp
  | cons e es ih =>
    let S := (Finset.univ : Finset (Fin es.length)).filter (fun i => p (es.get i))
    let M := S.map (Fin.succEmb es.length)
    have he : Finset.univ.filter (fun i : Fin (e::es).length => p ((e::es).get i)) =
        if p e then insert 0 M else M := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · by_cases h : p e <;> simp [h,M,Finset.mem_map]
      · by_cases h : p e <;> simp [h,M,S,Finset.mem_map]
    rw [he]
    have hn : (0 : Fin (e::es).length) ∉ M := by simp [M,Finset.mem_map]
    by_cases h : p e
    · simp [h,Finset.card_insert_of_notMem hn,M,S,ih,Nat.add_comm]
    · simp [h,M,S,ih]

private theorem same_header_row (ell b Δ : ℕ) (g : Kind) :
    let B := originalsPlan ell b Δ g
    let P := prescribedPlan ell b Δ g
    B.length = P.length ∧
      ∀ (i : Fin B.length), (B.get i).1 = (P.get ⟨i.val,by
          have h : B.length = P.length := by
            simp [B,P,originalsPlan,prescribedPlan,originalHeader]
          rw [← h]
          exact i.isLt⟩).1 := by
  dsimp only
  refine ⟨by simp [originalsPlan,prescribedPlan,originalHeader],?_⟩
  intro i
  have hPrefix : (originalHeader g).length = 4 := by simp [originalHeader]
  by_cases hi : i.val < 4
  · have h₀ : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h₀ with h | h | h | h <;>
      simp [originalsPlan,prescribedPlan,originalHeader,h,List.get_eq_getElem]
  · have hi' : 4 ≤ i.val := by omega
    simp [originalsPlan,prescribedPlan,originalHeader,List.get_append_right,hi',List.get_eq_getElem]

private theorem final_row_perm (ell b Δ : ℕ) (g : Kind)
    (i : Fin (originalsPlan ell b Δ g).length) :
    let P := prescribedPlan ell b Δ g
    let j : Fin P.length := Fin.cast (same_header_row ell b Δ g).1 i
    ((if i.val = 2 then g :: ((originalsPlan ell b Δ g).get i).2
      else ((originalsPlan ell b Δ g).get i).2).Perm (P.get j).2) := by
  dsimp only
  have hi : Fin.val (Fin.cast (same_header_row ell b Δ g).1 i) = i.val := rfl
  by_cases h : i.val < 4
  · have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases he with h | h | h | h
    · simp [originalsPlan,prescribedPlan,originalHeader,h,List.get_eq_getElem]
    · simp [originalsPlan,prescribedPlan,originalHeader,h,List.get_eq_getElem]
    · by_cases hS : g = .S 0
      · subst g
        simpa [originalsPlan,prescribedPlan,originalHeader,alteredRow,h,List.get_eq_getElem]
          using (List.Perm.swap (.inter 0) (.S 0) [.S 0,.A 1,.A 1])
      · simpa [originalsPlan,prescribedPlan,originalHeader,alteredRow,h,hS,List.get_eq_getElem]
          using (List.Perm.swap (.inter 0) g [.A 1,.A 1])
    · simp [originalsPlan,prescribedPlan,originalHeader,h,List.get_eq_getElem]
  · have h' : 4 ≤ i.val := by omega
    have h₂ : i.val ≠ 2 := by omega
    simp [originalsPlan,prescribedPlan,originalHeader,h',h₂,List.get_append_right,List.get_eq_getElem]

/-- The two balanced FG groups can receive their entire shares with a
single copy of any specified positive-valued original, on the exact
inventory of both manuscript families. -/
theorem prescribed_group_allocation (ell b Δ x₀ x₁ : ℕ)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell)
    (hfamily : ell = 1 ∨ 4 ≤ b)
    (hx : x₀+x₁ = 4*b-2+Δ) (hx₀ : x₀ ≤ x₁+1) (hx₁ : x₁ ≤ x₀+1)
    (copy : Original ell b Δ)
    (hI : ∀ k, copy.1 = .inter k → k < ell)
    (hB : ∀ k, copy.1 = .bottom k → k ≤ ell)
    (hpositive : copy.1 ≠ .zero) :
    let n := 4*b-2+Δ
    ∃ (g : Fin n → Bool) (A B : Fin n → Finset (Original ell b Δ)) (j : Fin n),
      (Finset.univ.filter (fun i => g i = false)).card = x₀ ∧
      (Finset.univ.filter (fun i => g i = true)).card = x₁ ∧
      (∀ i, share ell ≤ ∑ x ∈ A i, value ell (g i) x.1) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ copy ∉ B j ∧
      ∀ i, A i = if i=j then insert copy (B i) else B i := by
  classical
  let B := originalsPlan ell b Δ copy.1
  let P := prescribedPlan ell b Δ copy.1
  let n := 4*b-2+Δ
  have hnP : P.length = n := prescribedPlan_length ell b Δ copy.1 he hb₁ hb₂
  have hnB : B.length = n := (same_header_row ell b Δ copy.1).1.trans hnP
  have hg : 11 ≤ value ell true copy.1 ∨ copy.1 = .S 0 := by
    by_cases h : copy.1 = .S 0
    · exact Or.inr h
    · exact Or.inl (prescribed_replacement ell he copy.1 hI hB h hpositive)
  let force (i : Fin n) := (P.get (Fin.cast hnP.symm i)).1
  have hFilter (a : Bool) :
      (Finset.univ.filter (fun i => force i = some a)).card = fixedCount P a := by
    let e : Fin n ≃ Fin P.length := (Fin.castOrderIso hnP.symm).toEquiv
    let S := Finset.univ.filter (fun i => force i = some a)
    let T := Finset.univ.filter (fun i : Fin P.length => (P.get i).1 = some a)
    have hST : S.map e.toEmbedding = T := by
      ext i
      constructor
      · rintro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
      · intro hi
        refine Finset.mem_map.mpr ⟨e.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply _⟩
        change (P.get (e (e.symm i))).1 = some a
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.mp hi).2
    change S.card = _
    rw [← Finset.card_map e.toEmbedding,hST]
    simpa [T,fixedCount] using filtered_positions P (fun i => i.1 = some a)
  have hPart := plan_count_partition P
  have hFlex := plan_flexible ell b Δ copy.1 he hb₁ hb₂
  have hbal := plan_fixed_balance ell b Δ copy.1 he hb₂
  have hcap : fixedCount P false ≤ x₀ ∧ fixedCount P true ≤ x₁ := by
    rcases hfamily with he₁ | hb₄
    · subst ell
      have hc : b = 2 := by norm_num at hb₁ hb₂; omega
      have hf (a : Bool) : fixedCount P a = 2 := by
        rw [plan_fixed_sum,Finset.sum_range_one,level_fixed_count]
        have hp : takeP 1 b 1 = 0 := by simp [takeP]
        have hq : takeQ 1 b 1 = 0 := by simp [takeQ]
        simp [hp,hq]
      have hx' : x₀+x₁ = 6+Δ := by omega
      rw [hf,hf]
      omega
    · have hl : fixedCount P false + fixedCount P true + b + Δ = n := by omega
      obtain ⟨u,v,_⟩ := flexible_recipients n b Δ (fixedCount P false) (fixedCount P true) hb₄ hl
        hbal.1 hbal.2 x₀ x₁ hx hx₀ hx₁
      exact ⟨u,v⟩
  obtain ⟨groups,hgroups,hg₀,hg₁⟩ := fill_group_slots force x₀ x₁ (by simpa using hx)
    (by rw [hFilter]; exact hcap.1) (by rw [hFilter]; exact hcap.2)
  let thirdB : Fin B.length := ⟨2,by simp [B,originalsPlan,originalHeader]⟩
  let third : Fin n := Fin.cast hnB thirdB
  obtain ⟨f,hf,hfCopy⟩ := keep_copy_outside_row ell b Δ copy he hb₁ hb₂
  let old (i : Fin n) : Finset (Original ell b Δ) :=
    Finset.univ.image (fun a : SlotFor B (Fin.cast hnB.symm i) =>
      f ⟨Fin.cast hnB.symm i,a⟩)
  let new (i : Fin n) := if i=third then insert copy (old i) else old i
  have hfresh : copy ∉ old third := by
    rintro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    exact hfCopy ⟨Fin.cast hnB.symm third,a⟩ (by simp [third]) ha
  have hdis : Pairwise (fun i j => Disjoint (old i) (old j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    have he := congrArg Sigma.fst (f.injective (ha.trans hb.symm))
    exact hij (Fin.ext (congrArg Fin.val he))
  refine ⟨groups,new,old,third,hg₀,hg₁,?_,hdis,hfresh,fun _ => rfl⟩
  intro i
  let k := Fin.cast hnB.symm i
  let j := Fin.cast hnP.symm i
  have htotal : (∑ x ∈ old i, value ell (groups i) x.1) = bundleValue ell (groups i) (B.get k).2 := by
    unfold old bundleValue
    rw [Finset.sum_image (fun a _ b _ h => by
      have he := f.injective h
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2)]
    simp_rw [hf,requestedKind]
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by simp)
  have hperm := final_row_perm ell b Δ copy.1 k
  have hrow :
      (∑ x ∈ new i, value ell (groups i) x.1) = bundleValue ell (groups i) (P.get j).2 := by
    rw [show j = Fin.cast (same_header_row ell b Δ copy.1).1 k from Fin.ext rfl]
    have eq := (hperm.map (value ell (groups i))).sum_eq
    by_cases h : i=third
    · subst i
      have hk : k.val = 2 := rfl
      rw [if_pos hk] at eq
      rw [show new third = insert copy (old third) from if_pos rfl,Finset.sum_insert hfresh,htotal]
      exact eq
    · have hk : k.val ≠ 2 := fun hn => h (Fin.ext hn)
      rw [if_neg hk] at eq
      rw [show new i = old i from if_neg h,htotal]
      exact eq
  rw [hrow]
  apply prescribedPlan_suitable ell b Δ copy.1 hg _ (List.get_mem _ _)
  exact hgroups i

end MMS.FG
