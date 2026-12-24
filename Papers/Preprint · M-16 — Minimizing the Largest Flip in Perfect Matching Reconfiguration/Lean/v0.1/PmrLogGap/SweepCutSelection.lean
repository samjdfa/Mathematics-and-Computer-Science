import PmrLogGap.SweepLevelSeed
import PmrLogGap.SweepGuarantee

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {V : Type*} [Fintype V] [DecidableEq V]

def levelSize (W : Finset V) (level : V → ℤ) (i : ℤ) : ℕ :=
  (W.filter (fun v => level v=i)).card

def selectLevels (W : Finset V) (level : V → ℤ) (u t : ℕ) : Finset ℤ :=
  (W.image level).filter (fun i => 0<levelSize W level i ∧ levelSize W level i≤u*t)

def selectedCharge (W : Finset V) (level : V → ℤ) (u t : ℕ) : Finset V :=
  W.filter (fun x => level x∈selectLevels W level u t)

theorem selectedCharge_card (W : Finset V) (level : V → ℤ) (u t : ℕ) :
    (selectedCharge W level u t).card=∑ i∈selectLevels W level u t, levelSize W level i := by
  exact (sum_level_sizes W level (selectLevels W level u t)).symm

theorem levelSize_total (W : Finset V) (level : V → ℤ) :
    (∑ i∈W.image level, levelSize W level i)=W.card := by
  rw [show (∑ i∈W.image level, levelSize W level i)=
    (W.filter (fun x => level x∈W.image level)).card from sum_level_sizes W level (W.image level)]
  rw [Finset.filter_eq_self.mpr (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩)]

def cutDensity (W : Finset V) (level : V → ℤ) (u t : ℕ) : ℚ :=
  ((selectedCharge W level u t).card:ℚ)/t

def chooseScale (W : Finset V) (level : V → ℤ) (u T : ℕ) (hT : 0<T) : ℕ := by
  let S := (Finset.range (T+1)).erase 0
  have hS : S.Nonempty :=
    ⟨1,Finset.mem_erase.mpr ⟨by decide,Finset.mem_range.mpr (by omega)⟩⟩
  let vals := S.image (cutDensity W level u)
  let best := vals.max' (hS.image _)
  let choices := S.filter (fun t => cutDensity W level u t=best)
  have hc : choices.Nonempty := by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hS.image _))
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩⟩
  exact choices.min' hc

theorem chooseScale_maximizes (W : Finset V) (level : V → ℤ) (u T : ℕ) (hT : 0<T) :
    let t := chooseScale W level u T hT
    1≤t ∧ t≤T ∧ ∀ a, 1≤a → a≤T → cutDensity W level u a≤cutDensity W level u t := by
  let S := (Finset.range (T+1)).erase 0
  have hS : S.Nonempty := ⟨1,Finset.mem_erase.mpr ⟨by decide,Finset.mem_range.mpr (by omega)⟩⟩
  let vals := S.image (cutDensity W level u)
  let best := vals.max' (hS.image _)
  let choices := S.filter (fun t => cutDensity W level u t=best)
  have hc : choices.Nonempty := by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hS.image _))
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩⟩
  change 1≤choices.min' hc ∧ choices.min' hc≤T ∧ _
  have ⟨ht,hMax⟩ := Finset.mem_filter.mp (Finset.min'_mem choices hc)
  have ⟨hn,hr⟩ := Finset.mem_erase.mp ht
  have hLt := Finset.mem_range.mp hr
  refine ⟨by omega,by omega,fun a ha ha' => ?_⟩
  change cutDensity W level u a≤cutDensity W level u (choices.min' hc)
  rw [hMax]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨a,Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩,rfl⟩)

theorem maximizing_charge_bound (W : Finset V) (level : V → ℤ) (Δ : ℤ → ℕ)
    (u T : ℕ) (z : ℚ) (hu : 0<u) (hT : 0<T) (hz : 0<z) (hZT : 2*z≤T)
    (hΔ : ∀ i∈W.image level, Δ i≤u ∧ Δ i≤levelSize W level i)
    (hMore : (W.card:ℚ)/z<∑ i∈W.image level, (Δ i:ℚ)) :
    cutDensity W level u (chooseScale W level u T hT)>(W.card:ℚ)/(4*z*harmonic T) := by
  have hMass : (∑ i∈W.image level, (levelSize W level i:ℚ))=W.card := by
    exact_mod_cast levelSize_total W level
  obtain ⟨t,ht,hT',hDensity⟩ := sweep_charge_bound (W.image level) (levelSize W level) Δ
    (fun i => (levelSize W level i-1)/u) u T z hu hT hz hZT hΔ
      (fun i _ hi => charge_bin_bounds _ _ hi hu) (by simpa only [hMass] using hMore)
  have he : cutDensity W level u t =
      (∑ i∈selectLevels W level u t, (levelSize W level i:ℚ))/(t:ℚ) := by
    rw [cutDensity,selectedCharge_card,Nat.cast_sum]
  rw [← he,hMass] at hDensity
  exact hDensity.trans_le ((chooseScale_maximizes W level u T hT).2.2 t ht hT')

/-- Number cuts by the count of selected levels strictly above
the vertex. Vertices deleted in the second matching are placed
in the initial block, regardless of their numerical labels. -/
def sweepBlock (cuts : Finset ℤ) (level : V → ℤ) (first : V → Prop) [DecidablePred first]
    (v : V) : ℕ :=
  if first v then 0 else (cuts.filter (fun t => level v<t)).card

def cutIndex (cuts : Finset ℤ) (i : ℤ) : ℕ :=
  (cuts.filter (fun t => i<t)).card

theorem cutIndex_reverse {cuts : Finset ℤ} {a b : ℤ} (hb : b∈cuts) :
    cutIndex cuts a≤cutIndex cuts b ↔ b≤a := by
  constructor
  · intro h
    by_contra hn
    have hlt : a<b := lt_of_not_ge hn
    have hSub : cuts.filter (fun t => b<t)⊆cuts.filter (fun t => a<t) := by
      intro t ht
      obtain ⟨ht,hbt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht,hlt.trans hbt⟩
    have hNe : cuts.filter (fun t => b<t)≠cuts.filter (fun t => a<t) := by
      intro he
      have hm : b∈cuts.filter (fun t => a<t) := Finset.mem_filter.mpr ⟨hb,hlt⟩
      rw [← he] at hm
      exact (lt_irrefl _ (Finset.mem_filter.mp hm).2).elim
    exact (not_lt_of_ge h) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,hNe⟩))
  · intro h
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ht,hat⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht,h.trans_lt hat⟩

theorem selected_cut_prefix (cuts : Finset ℤ) (level : V → ℤ)
    (first : V → Prop) [DecidablePred first] {i : ℤ} (hi : i∈cuts) (x : V) :
    sweepBlock cuts level first x≤cutIndex cuts i ↔ first x ∨ i≤level x := by
  by_cases h : first x
  · simp [sweepBlock,h]
  · simp [sweepBlock,h,cutIndex_reverse hi]

theorem cutIndex_injective_on (cuts : Finset ℤ) :
    Set.InjOn (cutIndex cuts) (↑cuts : Set ℤ) := by
  intro i hi j hj he
  exact le_antisymm ((cutIndex_reverse hi).mp he.ge) ((cutIndex_reverse hj).mp he.le)

def blockCharges (W : Finset V) (cuts : Finset ℤ) (level : V → ℤ)
    (first : V → Prop) [DecidablePred first] (i : ℕ) : Finset V :=
  (W.filter (fun x => level x∉cuts)).filter (fun x => sweepBlock cuts level first x=i)

theorem blockCharges_total (W : Finset V) (cuts : Finset ℤ) (level : V → ℤ)
    (first : V → Prop) [DecidablePred first] :
    (∑ i∈Finset.range (cuts.card+1), (blockCharges W cuts level first i).card) =
      W.card-(W.filter (fun x => level x∈cuts)).card := by
  let W' := W.filter (fun x => level x∉cuts)
  let f := sweepBlock cuts level first
  have hF (x : V) : f x≤cuts.card := by
    unfold f sweepBlock
    split
    · exact Nat.zero_le _
    · exact Finset.card_filter_le _ _
  have he : (W'.filter (fun x => f x∈Finset.range (cuts.card+1)))=W' :=
    Finset.filter_eq_self.mpr fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hF x))
  have hSum : (∑ i∈Finset.range (cuts.card+1), (blockCharges W cuts level first i).card)=W'.card := by
    rw [← he]
    exact sum_level_sizes W' f _
  have hDiff : W'=W \ W.filter (fun x => level x∈cuts) := by ext x; simp [W']; tauto
  rw [hSum,hDiff,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]

end PmrLogGap.Boundary
