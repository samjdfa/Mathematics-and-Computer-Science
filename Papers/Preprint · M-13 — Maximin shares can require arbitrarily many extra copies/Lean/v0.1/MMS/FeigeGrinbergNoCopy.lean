import MMS.FeigeGrinbergCoreDivision

open scoped BigOperators

namespace MMS.FG

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem original_weight_positive (ell b Δ : ℕ) (x : Original ell b Δ) (hx : x.1≠Kind.zero) :
    0<weight ell x.1 := by
  obtain ⟨g,t⟩ := x
  have hStock := t.isLt
  cases g with
  | zero => exact (hx rfl).elim
  | A k | S k | L k | top | single =>
    simp [weight,W]
    omega
  | inter k =>
    have hk : k<ell := by
      by_contra hn
      simp [supply,carry_outside ell b k (by omega)] at hStock
    simp [weight,W]
    omega
  | bottom k =>
    have hk : k≤ell := by
      cases k with
      | zero => omega
      | succ k =>
        by_contra hn
        simp [supply,hn] at hStock
    simp [weight,W]
    omega

theorem original_value_nonnegative (ell b Δ : ℕ) (τ : Bool) (x : Original ell b Δ) :
    0≤value ell τ x.1 := by
  by_cases hx : x.1=Kind.zero
  · simp [hx,value,weight,deduction]
  · have h := original_weight_positive ell b Δ x hx
    have hd : deduction τ x.1≤3 := by
      cases x.1 <;> simp [deduction,parity] <;> split_ifs <;> omega
    simp only [value]
    omega

private theorem remove_zeros_sum (f : Kind → ℤ) (hf : f Kind.zero=0) (xs : List Kind) :
    ((xs.filter (fun g => decide (g ≠ Kind.zero))).map f).sum=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a=Kind.zero <;> simp [ha,hf,ih]

private theorem count_map_remove_zeros (B : List (Original ell b Δ)) (g : Kind) (hg : g ≠ .zero) :
    ((B.filter (fun x => decide (x.1≠Kind.zero))).map Sigma.fst).count g = (B.map Sigma.fst).count g := by
  induction B with
  | nil => simp
  | cons a B ih =>
    by_cases h : a.1=Kind.zero <;>
      simp [h,ih,List.count_cons,hg,Ne.symm hg]

private theorem single_exhausts_mass (ell b Δ : ℕ) (B : List (Original ell b Δ))
    (hPos : ∀ x ∈ B, x.1≠Kind.zero)
    (hW : bundleWeight ell (B.map Sigma.fst)=W ell)
    (h : Kind.single ∈ B.map Sigma.fst) :
    B.map Sigma.fst=[.single] := by
  obtain ⟨s,hs,hsKind⟩ := List.mem_map.mp h
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp hs
  have hSum (L : List (Original ell b Δ)) (hL : ∀ x ∈ L, x.1≠.zero) :
      (L.length:ℤ) ≤ (L.map (fun x => weight ell x.1)).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := original_weight_positive ell b Δ a (hL a (by simp))
      have ht := ih (fun g hg => hL g (List.mem_cons_of_mem a hg))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_succ]
      omega
  have hP := hSum P (fun x hx => hPos x (List.mem_append.mpr (Or.inl hx)))
  have hQ := hSum Q (fun x hx => hPos x (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem s hx))))
  simp [bundleWeight,List.map_append,List.map_map,Function.comp_def,List.sum_append,hsKind,weight] at hW
  have hPE : P=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hQE : Q=[] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hPE,hQE,hsKind]

/-- Exact inventory implies the full-share singleton recipients
can be removed together with all zero goods. The remaining
ordinary recipients still force the 3b−2 group bound. -/
theorem qualifying_original_population (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell)
    (hPop : Fintype.card A=4*b-2+Δ) (B : A → List (Original ell b Δ))
    (group : A → Bool)
    (hInventory : ∀ g, (∑ i : A, ((B i).map Sigma.fst).count g)=supply ell b Δ g)
    (hVal : ∀ i, share ell ≤ bundleValue ell (group i) ((B i).map Sigma.fst)) :
    ∃ τ : Bool, 3*b-2 ≤ ((Finset.univ : Finset A).filter (fun i => group i=τ)).card := by
  classical
  let P := (Finset.univ : Finset A).toList.map (fun i => (group i,(B i).map Sigma.fst))
  have hLen : P.length=4*b-2+Δ := by simp [P,hPop]
  have hPV : ∀ z ∈ P, share ell ≤ bundleValue ell z.1 z.2 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact hVal i
  have hFlat : (P.map Prod.snd).flatten =
      (Finset.univ : Finset A).toList.flatMap (fun i => (B i).map Sigma.fst) := by
    simp [P,List.map_map,Function.comp_def,List.flatMap_eq_flatten_map]
  have hInv : (P.map Prod.snd).flatten.Perm (completeSolo ell b Δ false).flatten := by
    apply List.perm_iff_count.mpr
    intro g
    rw [hFlat,flat_count_toList,hInventory]
    exact (completeSolo_inventory ell b Δ false he hb₁ hb₂ g).symm
  have hMass := all_qualifying_weights_exact ell b Δ he hb₁ hb₂ P hLen hInv hPV
  let B' (i : A) := (B i).filter (fun g => decide (g.1 ≠ Kind.zero))
  let K (i : A) := (B' i).map Sigma.fst
  have hK (i : A) : K i = ((B i).map Sigma.fst).filter (fun g => decide (g ≠ Kind.zero)) := by
    simp [K,B',List.filter_map]
  have hNZ (i : A) (x : Original ell b Δ) (hx : x ∈ B' i) : x.1≠.zero :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hMass' (i : A) : bundleWeight ell (K i)=W ell := by
    have h := hMass (group i,(B i).map Sigma.fst) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    rw [hK,bundleWeight,remove_zeros_sum (weight ell) rfl]
    exact h.1
  have hVal' (i : A) : share ell ≤ bundleValue ell (group i) (K i) := by
    rw [hK,bundleValue,remove_zeros_sum (value ell (group i)) rfl]
    exact hVal i
  let full := (Finset.univ : Finset A).filter (fun i => Kind.single ∈ K i)
  let regular := (Finset.univ : Finset A).filter (fun i => Kind.single ∉ K i)
  have hSingle (i : A) (hi : i ∈ full) : K i=[.single] :=
    single_exhausts_mass ell b Δ (B' i) (hNZ i) (hMass' i) (Finset.mem_filter.mp hi).2
  have hSplit : Disjoint full regular ∧ full ∪ regular = Finset.univ := by
    constructor
    · exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
    · ext i
      by_cases hi : Kind.single ∈ K i <;> simp [full,regular,hi]
  have hCount (g : Kind) (hg : g≠.zero) : (∑ i : A, (K i).count g)=supply ell b Δ g := by
    simp only [K,B',count_map_remove_zeros (g := g) (hg := hg)]
    exact hInventory g
  have hFullCard : full.card=Δ := by
    have hp := hCount .single (by decide)
    rw [← hSplit.2,Finset.sum_union hSplit.1] at hp
    have hs : (∑ i ∈ full, (K i).count Kind.single)=full.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun i hi => by simp [hSingle i hi])
    have hz : (∑ i ∈ regular, (K i).count Kind.single)=0 :=
      Finset.sum_eq_zero (fun i hi => List.count_eq_zero.mpr ((Finset.mem_filter.mp hi).2))
    rwa [hs,hz,add_zero] at hp
  have hRegCard : regular.card=4*b-2 := by
    have h := Finset.card_union_of_disjoint hSplit.1
    rw [hSplit.2,Finset.card_univ,hPop,hFullCard] at h
    omega
  have hOrd (g : Kind) (h₀ : g≠.zero) (h₁ : g≠.single) :
      (∑ i ∈ regular, (K i).count g)=supply ell b Δ g := by
    have hh : ∑ i ∈ full, (K i).count g = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [hSingle i hi,h₁,Ne.symm h₁])
    have hp := hCount g h₀
    rwa [← hSplit.2,Finset.sum_union hSplit.1,hh,zero_add] at hp
  have hRegInv (g : Kind) : (∑ i ∈ regular, (K i).count g)=supply ell b 0 g := by
    cases g with
    | zero =>
      apply Finset.sum_eq_zero
      intro i hi
      apply List.count_eq_zero.mpr
      intro hz
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hz
      exact hNZ i a ha he
    | single =>
      exact Finset.sum_eq_zero (fun i hi => List.count_eq_zero.mpr ((Finset.mem_filter.mp hi).2))
    | A k => cases k <;> exact hOrd _ (by decide) (by decide)
    | S k => cases k <;> exact hOrd _ (by decide) (by decide)
    | L k => cases k <;> exact hOrd _ (by decide) (by decide)
    | top => exact hOrd _ (by decide) (by decide)
    | inter k => exact hOrd _ (by decide) (by decide)
    | bottom k => cases k <;> exact hOrd _ (by decide) (by decide)
  exact qualifying_core_division ell b Δ he hb₁ hb₂ regular hRegCard B' group hRegInv
    (fun i hi x hx => ⟨hNZ i x hx,fun he =>
      (Finset.mem_filter.mp hi).2 (List.mem_map.mpr ⟨x,hx,he⟩)⟩)
    (fun i _ => hMass' i) (fun i _ => hVal' i)

end MMS.FG
