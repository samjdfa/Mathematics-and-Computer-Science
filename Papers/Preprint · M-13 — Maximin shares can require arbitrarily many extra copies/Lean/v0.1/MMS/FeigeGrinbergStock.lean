import MMS.FeigeGrinbergPure

open scoped BigOperators

namespace MMS.FG
namespace FillerTriple

def mainUse (qKind : Bool) (k : ℕ) (B : List Kind) : ℕ :=
  if qKind then B.count (.S k)+B.count (.L k) else B.count (.A k)

theorem mainUse_perm (qKind : Bool) (k : ℕ) {B C : List Kind} (h : B.Perm C) :
    mainUse qKind k B = mainUse qKind k C := by
  have hC := List.perm_iff_count.mp h
  simp [mainUse,hC]

theorem top_mainUse (qKind : Bool) {B : List Kind}
    (h : B.Perm (topEntry qKind).items) :
    mainUse qKind 0 B = 3 := by
  rw [mainUse_perm _ _ h]
  cases qKind <;> decide

theorem intermediate_mainUse (qKind : Bool) (k : ℕ) {B : List Kind}
    (h : if qKind then B.Perm (sq k) ∨ B.Perm (lq k) else B.Perm (ap k)) :
    mainUse qKind k B = 1 ∧ mainUse qKind (k+1) B = 2 := by
  cases qKind
  · have hp : B.Perm (ap k) := h
    rw [mainUse_perm false k hp,mainUse_perm false (k+1) hp]
    simp [mainUse,ap,List.count_cons,show k≠k+1 by omega,show k+1≠k by omega]
  · have hq : B.Perm (sq k) ∨ B.Perm (lq k) := h
    rcases hq with hq | hq
    · rw [mainUse_perm true k hq,mainUse_perm true (k+1) hq]
      simp [mainUse,sq,List.count_cons,show k≠k+1 by omega,show k+1≠k by omega]
    · rw [mainUse_perm true k hq,mainUse_perm true (k+1) hq]
      simp [mainUse,lq,List.count_cons,show k≠k+1 by omega,show k+1≠k by omega]

private theorem count_filler_head (a : FillerTriple) (f : Kind) (hf : filler f=true)
    (h₁ : mainResidue a.first ≠ 0) (h₂ : mainResidue a.second ≠ 0)
    (h₃ : mainResidue a.third ≠ 0) :
    a.items.count f = if a.head=f then 1 else 0 := by
  have hz : mainResidue f=0 := by cases f <;> simp_all [filler,mainResidue]
  have ha : a.first ≠ f := fun he => h₁ (he ▸ hz)
  have hb : a.second ≠ f := fun he => h₂ (he ▸ hz)
  have hc : a.third ≠ f := fun he => h₃ (he ▸ hz)
  simp [items,List.count_cons,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc,eq_comm]

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem disjoint_weight_lower_bound (S T U : Finset A) (w : A → ℕ) (x y : ℕ)
    (hS : S ⊆ U) (hT : T ⊆ U) (hD : Disjoint S T)
    (hx : ∀ i ∈ S, x≤w i) (hy : ∀ i ∈ T, y≤w i) :
    x*S.card+y*T.card ≤ ∑ i ∈ U, w i := by
  have h₁ : x*S.card ≤ ∑ i ∈ S, w i := by
    simpa [mul_comm] using Finset.sum_le_sum hx
  have h₂ : y*T.card ≤ ∑ i ∈ T, w i := by
    simpa [mul_comm] using Finset.sum_le_sum hy
  have h₃ : (∑ i ∈ S, w i)+(∑ i ∈ T, w i) ≤ ∑ i ∈ U, w i := by
    rw [← Finset.sum_union hD]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hS hT)
  omega

/-- The actual per-level stocks force all intermediate recipients
into the same group as the top recipient. The index sets are
formed from the unique filler in each ordinary bundle. -/
theorem qualifying_classified_population (ell b Δ : ℕ) (hEll : 1≤ell)
    (hb : 2^(ell-1)<b) (regular : Finset A) (B : A → FillerTriple) (group : A → Bool)
    (hInventory : ∀ g, (∑ i ∈ regular, (B i).items.count g)=supply ell b Δ g)
    (hValid : ∀ i ∈ regular, filler (B i).head=true ∧ mainResidue (B i).first ≠ 0 ∧
      mainResidue (B i).second ≠ 0 ∧ mainResidue (B i).third ≠ 0 ∧
      bundleWeight ell (B i).items=W ell ∧ (B i).ExactLevels ∧
      share ell ≤ bundleValue ell (group i) (B i).items) :
    ∃ τ : Bool, 3*b-2 ≤ ((Finset.univ : Finset A).filter (fun i => group i=τ)).card := by
  classical
  let carries (k : ℕ) := regular.filter (fun i => (B i).head=.inter k)
  let tops := regular.filter (fun i => (B i).head=.top)
  have hHeads (f : Kind) (hf : filler f=true) :
      (regular.filter (fun i => (B i).head=f)).card=supply ell b Δ f := by
    rw [← hInventory f,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i hi => by
      obtain ⟨_,h₁,h₂,h₃,_⟩ := hValid i hi
      rw [count_filler_head (B i) f hf h₁ h₂ h₃])
  have hTopCard : tops.card=1 := hHeads .top rfl
  obtain ⟨top,hTop⟩ := Finset.card_pos.mp (show 0<tops.card by omega)
  obtain ⟨htMem,htHead⟩ := Finset.mem_filter.mp hTop
  obtain ⟨_,ht₁,ht₂,ht₃,htW,htLevels,htVal⟩ := hValid top htMem
  have hTopType := top_permutation ell (B top) htHead ht₁ ht₂ ht₃ htW htLevels
  have hTopPerm : (B top).items.Perm (topEntry (group top)).items := by
    rcases hTopType with hp | hq
    · have h := top_group_of_permutation (topQ := false) hp htVal
      simpa [h] using hp
    · have h := top_group_of_permutation (topQ := true) hq htVal
      simpa [h] using hq
  let parentQ (i : A) : Bool :=
    match (B i).head with
    | .inter k => if (B i).items.Perm (ap k) then false else true
    | _ => false
  have hClass (k : ℕ) (i : A) (hi : i ∈ carries k) :
      if parentQ i then (B i).items.Perm (sq k) ∨ (B i).items.Perm (lq k)
      else (B i).items.Perm (ap k) := by
    obtain ⟨hMem,hHead⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,h₁,h₂,h₃,hW,hLevels,_⟩ := hValid i hMem
    have hc := intermediate_permutation ell k (B i) hHead h₁ h₂ h₃ hW hLevels
    by_cases hp : (B i).items.Perm (ap k)
    · simpa [parentQ,hHead,hp] using hp
    · simpa [parentQ,hHead,hp] using hc.resolve_left hp
  have hMainStock (qq : Bool) (k : ℕ) (hk : k+1≤ell) :
      ∑ i ∈ regular, mainUse qq (k+1) (B i).items = 6*carryCount ell b k := by
    cases qq <;>
      simp [mainUse,Finset.sum_add_distrib,hInventory,supply,hk] <;> omega
  have hLevelZeroStock (qq : Bool) : ∑ i ∈ regular, mainUse qq 0 (B i).items = 3 := by
    cases qq <;> simp [mainUse,Finset.sum_add_distrib,hInventory,supply]
  have hCarryDis : (↑(Finset.range ell) : Set ℕ).PairwiseDisjoint carries := by
    intro k hk j hj hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    exact hne (Kind.inter.inj (h₁.symm.trans h₂))
  have hStock (qq : Bool) (k : ℕ) (hk : k+1<ell) :
      2*((carries k).filter (fun i => parentQ i=qq)).card +
        ((carries (k+1)).filter (fun i => parentQ i=qq)).card ≤ 6*carryCount ell b k := by
    let S := (carries k).filter (fun i => parentQ i=qq)
    let T := (carries (k+1)).filter (fun i => parentQ i=qq)
    have hS : S ⊆ regular := fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    have hT : T ⊆ regular := fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    have hDis : Disjoint S T := (hCarryDis (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr hk) (by omega : k≠k+1)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hChild : ∀ i ∈ S, 2 ≤ mainUse qq (k+1) (B i).items := by
      intro i hi
      obtain ⟨hMem,hQ⟩ := Finset.mem_filter.mp hi
      have hc := hClass k i hMem
      rw [hQ] at hc
      exact (intermediate_mainUse qq k hc).2.ge
    have hParent : ∀ i ∈ T, 1 ≤ mainUse qq (k+1) (B i).items := by
      intro i hi
      obtain ⟨hMem,hQ⟩ := Finset.mem_filter.mp hi
      have hc := hClass (k+1) i hMem
      rw [hQ] at hc
      exact (intermediate_mainUse qq (k+1) hc).1.ge
    have h := disjoint_weight_lower_bound S T regular _ 2 1 hS hT hDis hChild hParent
    rwa [one_mul,hMainStock qq k (by omega)] at h
  have hNe (k : ℕ) : top ∉ carries k := by
    intro hi
    have he := htHead.symm.trans (Finset.mem_filter.mp hi).2
    nomatch he
  have hTopStock (i : A) (hi : i ∈ carries 0) : parentQ i ≠ group top := by
    intro he
    have hClass' := hClass 0 i hi
    rw [he] at hClass'
    have ha := (intermediate_mainUse (group top) 0 hClass').1
    have ht := top_mainUse (group top) hTopPerm
    have hNe' : top≠i := fun e => hNe 0 (e.symm ▸ hi)
    have hUsed := disjoint_weight_lower_bound ({top} : Finset A) {i} regular
      (fun a => mainUse (group top) 0 (B a).items) 3 1
      (by simpa using htMem)
      (by simpa using (Finset.mem_filter.mp hi).1)
      (by simp [hNe']) (by simpa using ht.ge) (by simpa using ha.ge)
    rw [hLevelZeroStock] at hUsed
    simp at hUsed
  refine ⟨group top,refined_depletion_recipient_bound ell b hEll hb (group top) group
    top carries parentQ (hStock false) (hStock true) hTopStock
    (fun k _ => hHeads (.inter k) rfl) rfl ?_ hCarryDis (fun k _ => hNe k)⟩
  intro k hk i hi
  exact intermediate_group_of_permutation (hClass k i hi)
    (hValid i (Finset.mem_filter.mp hi).1).2.2.2.2.2.2

end FillerTriple
end MMS.FG
