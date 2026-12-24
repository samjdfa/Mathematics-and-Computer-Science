import MMS.EzraGarbuzStructure
import MMS.FeigeGrinbergObstruction

open scoped BigOperators

namespace MMS.EG

variable {n k : ℕ}

def heavyGood : Slot n k → Good n k
  | .inl false => .P
  | .inl true => .Q
  | .inr (.inl j) => .Z j
  | .inr (.inr j) => .D j

theorem heavyGood_injective : Function.Injective (heavyGood (n := n) (k := k)) := by
  rintro (a | (a | a)) (b | (b | b)) h <;> try cases a <;> try cases b <;>
    simp_all [heavyGood]

theorem heavyGood_weight (hk : 1≤k) (a : Slot n k) : T k<2*weight (heavyGood a) := by
  rcases a with (a | (a | a))
  · cases a
    · exact (heavy_goods hk).1
    · exact (heavy_goods hk).2.1
  · exact (heavy_goods hk).2.2.1 a
  · exact (heavy_goods hk).2.2.2 a

/-- The number of heavy goods is exactly the number of recipient
slots. Their owners form a permutation because no weight-T
bundle can hold two of them. -/
theorem heavy_recipient_equiv (hk : 1≤k) (B : Slot n k → Finset (Good n k))
    (hB : FullDivision B) (hW : ∀ i, ∑ g ∈ B i, weight g=T k) :
    ∃ owner : Slot n k ≃ Slot n k, ∀ i, heavyGood i ∈ B (owner i) := by
  classical
  let f (i : Slot n k) := Classical.choose (hB.2 (heavyGood i))
  have hf (i : Slot n k) : heavyGood i ∈ B (f i) := Classical.choose_spec (hB.2 (heavyGood i))
  have hInj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hij : heavyGood i ≠ heavyGood j := fun h => hn (heavyGood_injective h)
    exact distinct_heavy_split hk (B (f i)) (hW _) (hf i) (he.symm ▸ hf j) hij
      (heavyGood_weight hk i) (heavyGood_weight hk j)
  let owner := Equiv.ofBijective f ⟨hInj,Finite.injective_iff_surjective.mp hInj⟩
  exact ⟨owner,hf⟩

/-- Shared original stock, the Y labels forced by Q, and the
matched X/Y pairs forced by the Z goods require the P and Q
recipients to have the same valuation. -/
theorem qualifying_pair_same_labels (hk : 1≤k) (he : 2∣k)
    (labels : Slot n k → Finset (Fin (2*k))) (hS : ∀ a, (labels a).card=k)
    (hU : ∀ a, ∑ j ∈ labels a, x j=U k)
    (B : Slot n k → Finset (Good n k)) (hB : FullDivision B)
    (hv : ∀ a, 3*T k≤∑ g ∈ B a, value (labels a) g) :
    ∃ a b, a≠b ∧ labels a=labels b := by
  classical
  have hW := qualifying_full_division_weight hk he B hB labels hS hU hv
  obtain ⟨owner,hOwner⟩ := heavy_recipient_equiv hk B hB hW
  let p := owner (.inl false)
  let q := owner (.inl true)
  have hpq : p≠q := fun h => Sum.inl.inj (owner.injective h) |> Bool.noConfusion
  have hp : Good.P ∈ B p := hOwner (.inl false)
  have hq : Good.Q ∈ B q := hOwner (.inl true)
  have hQ := q_bundle_forced hk (labels q) (hS q) (hU q) (B q) hq (hW q) (hv q)
  have hX (j : Fin (2*k)) (hj : j ∈ labels q) : Good.X j ∈ B p := by
    obtain ⟨a,ha⟩ := hB.2 (Good.X j)
    obtain ⟨s,rfl⟩ := owner.surjective a
    rcases s with (b | (z | d))
    · cases b
      · exact ha
      · change Good.X j ∈ B q at ha
        simp [hQ,qBundle] at ha
    · have hy := z_bundle_forces_partner hk (B (owner (.inr (.inl z)))) z j
        (hOwner (.inr (.inl z))) ha (hW _)
      have hyQ : Good.Y j ∈ B q := by simp [hQ,qBundle,hj]
      have hn : owner (.inr (.inl z)) ≠ q := fun h => Sum.noConfusion (owner.injective h)
      exact (Finset.disjoint_left.mp (hB.1 hn) hy hyQ).elim
    · let a := owner (.inr (.inr d))
      have hD : Good.D d ∈ B a := hOwner (.inr (.inr d))
      have hEqual : ({Good.D d} : Finset (Good n k))=B a :=
        equal_weight_of_subset hk (Finset.singleton_subset_iff.mpr hD) (by simp [weight,hW a])
      have hc : Good.X j ∈ ({Good.D d} : Finset (Good n k)) := hEqual.symm ▸ ha
      simp at hc
  have hSubset : pBundle (labels q) ⊆ B p := by
    unfold pBundle
    refine Finset.insert_subset_iff.mpr ⟨hp,?_⟩
    intro g hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
    exact hX j hj
  have hMass : (∑ g ∈ (pBundle (labels q) : Finset (Good n k)), weight g)=T k := by
    rw [pBundle,Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Good.X.inj h)]
    simp [weight,hU]
  have hP : B p=pBundle (labels q) :=
    (equal_weight_of_subset hk hSubset (hMass.trans (hW p).symm)).symm
  have hPV := (special_values (n := n) (labels q) (labels p) (hS q) (hU q)).1
  have hPVal := hv p
  rw [hP,hPV] at hPVal
  have hd : (labels q \ labels p).card=0 := by omega
  have hSub : labels q ⊆ labels p := by
    intro j hj
    by_contra hn
    have hMem : j ∈ labels q \ labels p := Finset.mem_sdiff.mpr ⟨hj,hn⟩
    have hc := Finset.card_pos.mpr ⟨j,hMem⟩
    omega
  exact ⟨p,q,hpq,(Finset.eq_of_subset_of_card_le hSub (by rw [hS,hS])).symm⟩

/-- With the distinct label sets in the Ezra–Garbuz construction,
the original goods cannot serve every recipient at the common
MMS. Unused goods can be assigned freely by positivity. -/
theorem no_copy_for_distinct_labels (hk : 1≤k) (he : 2∣k)
    (labels : Slot n k → Finset (Fin (2*k))) (hDistinct : Function.Injective labels)
    (hS : ∀ i, (labels i).card=k) (hU : ∀ i, ∑ j ∈ labels i, x j=U k) :
    ¬ ∃ B : Slot n k → Finset (Good n k),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, 3*T k≤∑ g ∈ B i, value (labels i) g := by
  classical
  letI := goodFintype n k
  rintro ⟨B,hD,hV⟩
  obtain ⟨C,hBC,hCD,hCover⟩ := MMS.FG.complete_disjoint_family
    (show Nonempty (Slot n k) from ⟨Sum.inl false⟩) B hD
  have hc (i : Slot n k) : 3*T k≤∑ g ∈ C i, value (labels i) g :=
    (hV i).trans (Finset.sum_le_sum_of_subset_of_nonneg (hBC i)
      (fun g _ _ => by
        have h := minimum_value hk (labels i) g
        omega))
  obtain ⟨a,b,hab,h⟩ := qualifying_pair_same_labels hk he labels hS hU C ⟨hCD,hCover⟩ hc
  exact hab (hDistinct h)

end MMS.EG
