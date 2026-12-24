import MMS.TripleWeights
import MMS.Rounding

open scoped BigOperators

namespace MMS.Rounding

variable {n : ℕ}

private theorem integral_choice (y : Choice n → ℚ)
    (hy : ∀ i, y i = 0 ∨ y i = 1)
    (hunit : ∀ a, (∑ i ∈ Finset.univ.filter (fun i : Choice n => i.1 = a), y i) = 1) :
    ∃ pick : Fin n → Fin n, ∀ a j, y (a,j) = if j = pick a then 1 else 0 := by
  classical
  have hsum (a : Fin n) : ∑ j : Fin n, y (a,j) = 1 := by
    have h := hunit a
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h
    have he : (∑ i : Fin n, ∑ j : Fin n, if i = a then y (i,j) else 0) =
        ∑ j : Fin n, y (a,j) := by
      rw [Finset.sum_comm]
      simp
    rwa [he] at h
  have hex (a : Fin n) : ∃ j, y (a,j) = 1 := by
    by_contra H
    have hz (j : Fin n) : y (a,j) = 0 := (hy (a,j)).resolve_right (fun h => H ⟨j,h⟩)
    have h := hsum a
    simp [hz] at h
  choose pick hp using hex
  refine ⟨pick,?_⟩
  intro a j
  by_cases hj : j = pick a
  · subst j
    simpa using hp a
  · simp only [if_neg hj]
    rcases hy (a,j) with hz | hone
    · exact hz
    · have hs : (∑ b ∈ ({j,pick a} : Finset (Fin n)), y (a,b)) ≤ ∑ b : Fin n, y (a,b) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by rcases hy (a,i) with h | h <;> simp [h])
      rw [hsum a] at hs
      simp [hj,hone,hp a] at hs

private theorem request_count (P : RankedPartitions n) (y : Choice n → ℚ)
    (pick : Fin n → Fin n) (hy : ∀ a j, y (a,j) = if j = pick a then 1 else 0) (k : ℕ) :
    prefixMass P.request y k =
      (((Finset.univ : Finset (Fin n × Fin 3)).filter
        (fun r => P.request ((r.1,pick r.1),r.2) ≤ k)).card : ℚ) := by
  classical
  let test (a : Fin n) (j : Fin n) (s : Fin 3) :=
    P.request ((a,j),s) ≤ k
  have h₁ : prefixMass P.request y k =
      ∑ a : Fin n, ∑ s : Fin 3, if test a (pick a) s then (1 : ℚ) else 0 := by
    unfold prefixMass
    rw [Fintype.sum_prod_type]
    change (∑ i : Choice n, ∑ s : Fin 3, if test i.1 i.2 s then y i else 0) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single (pick a)]
    · simp [hy]
    · intro j _ hj
      simp [hy,hj]
    · simp
  rw [h₁, ← Fintype.sum_prod_type, ← Finset.sum_filter]
  simp [test]

/-- The rounded weights select one actual partition triple per agent
with the claimed rank-prefix excess. -/
theorem selected_triples (P : RankedPartitions n) (hn : 0 < n) :
    ∃ pick : Fin n → Fin n, ∀ k,
      ((Finset.univ : Finset (Fin n × Fin 3)).filter
        (fun r => P.request ((r.1,pick r.1),r.2) ≤ k)).card ≤ k+6*roundBudget n := by
  obtain ⟨y,hy,hu,hprefix⟩ := rounded_triple_weights hn P
  obtain ⟨pick,hpick⟩ := integral_choice y hy hu
  exact ⟨pick,fun k => by
    have h := hprefix k
    rw [request_count P y pick hpick] at h
    exact_mod_cast h⟩

def partitionTriples (P : RankedPartitions n) (a : Fin n) : Finset (Finset (Fin (3*n))) :=
  Finset.univ.image (fun j => Finset.univ.image (fun s => P.rank a (j,s)))

theorem partitionTriples_card (P : RankedPartitions n) (a : Fin n) :
    (partitionTriples P a).card = n := by
  unfold partitionTriples
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j l h
  have hm : P.rank a (j,0) ∈ (Finset.univ : Finset (Fin 3)).image (fun s => P.rank a (l,s)) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  obtain ⟨s,_,he⟩ := Finset.mem_image.mp hm
  exact congrArg Prod.fst ((P.bijective a).injective he.symm)

theorem partitionTriples_size (P : RankedPartitions n) (a : Fin n) :
    ∀ b ∈ partitionTriples P a, (b : Finset (Fin (3*n))).card = 3 := by
  intro b hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun s t h => congrArg Prod.snd ((P.bijective a).injective h)

theorem partitionTriples_disjoint (P : RankedPartitions n) (a : Fin n) :
    ∀ b ∈ partitionTriples P a, ∀ c ∈ partitionTriples P a, b ≠ c → Disjoint b c := by
  intro b hb c hc hbc
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hr
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hs
  have h := congrArg Prod.fst ((P.bijective a).injective (hu.trans hv.symm))
  exact hbc (by subst k; rfl)

/-- Build the two supplies of ranks in the large-n branch. For each
request surviving the cutoff the delivered rank is at least as good
as promised. The other agents get disjoint triples of their own. -/
theorem two_rank_supplies (P : RankedPartitions n) (hn : 0 < n) (hroom : 18*roundBudget n ≤ n) :
    ∃ (pick : Fin n → Fin n) (cut : Finset (Fin n))
      (served : List (ℕ × (Fin n × ℕ))) (separate : List (Fin n × Finset (Fin (3*n)))),
      cut.card ≤ 6*roundBudget n ∧
      (served.map Prod.snd).Perm
        (((Finset.univ : Finset (Fin n × Fin 3)).toList.filter (fun r => decide (r.1 ∉ cut))).map
          (fun r => (r.1,P.request ((r.1,pick r.1),r.2)))) ∧
      (served.map Prod.fst).Nodup ∧
      (∀ x ∈ served, 0 < x.1 ∧ x.1 ≤ x.2.2 ∧ x.1 ≤ 3*n) ∧
      separate.map Prod.fst = cut.toList ∧
      (∀ z ∈ separate, z.2 ∈ partitionTriples P z.1) ∧
      separate.Pairwise (fun a b => Disjoint a.2 b.2) := by
  classical
  obtain ⟨pick,hpick⟩ := selected_triples P hn
  let all : Finset (Fin n × Fin 3) := Finset.univ
  let encode (r : Fin n × Fin 3) := (r.1,P.request ((r.1,pick r.1),r.2))
  let raw := all.toList.map encode
  let l := MMS.orderByNat raw Prod.snd
  obtain ⟨hperm,hsort⟩ := MMS.sort_ok raw Prod.snd
  have hprefix (k : ℕ) : (l.filter (atMost k)).length ≤ k+6*roundBudget n := by
    have h := (hperm.filter (atMost k)).length_eq
    rw [h, show raw.filter (atMost k) = (all.toList.filter (atMost k ∘ encode)).map encode by
      simp [raw, List.filter_map]]
    simpa [all, atMost, encode, Function.comp_def, Finset.filter_toList] using hpick k
  obtain ⟨cut,hcut,htrim⟩ := remove_prefix l (6*roundBudget n) hsort hprefix
  let keep (r : Fin n × ℕ) : Bool := decide (r.1 ∉ cut)
  let remain := l.filter keep
  let served := fill 0 remain
  have hkeep : remain.Pairwise (fun a b => a.2 ≤ b.2) :=
    hsort.sublist List.filter_sublist
  have hpromise := fill_promises remain 0 hkeep (fun k _ => by simpa using htrim k)
  have hdeliver : served.map Prod.snd = remain := by
    have hh (l : List (Fin n × ℕ)) (a : ℕ) : (fill a l).map Prod.snd = l := by
      induction l generalizing a with
      | nil => rfl
      | cons r rs ih => simp [fill,ih]
    exact hh remain 0
  obtain ⟨separate,hsep,hgood,hnodup⟩ := select_disjoint_triples cut.toList n
    (partitionTriples P) (fun a _ => partitionTriples_card P a)
    (fun a _ => partitionTriples_size P a) (fun a _ => partitionTriples_disjoint P a)
    ∅ (by simp; omega)
  refine ⟨pick,cut,served,separate,hcut,?_,?_,?_,hsep,fun z hz => (hgood z hz).1,hnodup⟩
  · rw [hdeliver]
    simpa [remain,raw,List.filter_map,keep,encode,Function.comp_def,all] using hperm.filter keep
  · change ((fill 0 remain).map Prod.fst).Nodup
    rw [fill_ranks]
    exact List.nodup_range'
  · intro x hx
    have hp := hpromise x hx
    have hfirst : x.1 ∈ List.range' 1 remain.length := by
      rw [← fill_ranks remain 0]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    have hpos := (List.mem_range'.mp hfirst).1
    have hr : x.2 ∈ remain := by
      rw [← hdeliver]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    have hr' := hperm.mem_iff.mp (List.mem_filter.mp hr).1
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr'
    have hs := (P.rank r.1 (pick r.1,r.2)).isLt
    have hval : x.2.2 = (P.rank r.1 (pick r.1,r.2)).val+1 := by
      rw [← he]
      rfl
    omega

end MMS.Rounding
