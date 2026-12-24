import PmrLogGap.FlipCost

namespace PmrLogGap.Subdivision

open SiteGraph

private def iter {X : Type*} (σ : X ≃ X) (x : X) : ℕ → X
  | 0 => x
  | k+1 => σ (iter σ x k)

private theorem iter_add {X : Type*} (σ : X ≃ X) (x : X) (i j : ℕ) :
    iter σ x (i+j) = iter σ (iter σ x j) i := by
  induction i with
  | zero => simp [iter]
  | succ i ih => simp [Nat.succ_add,iter,ih]

private theorem iter_injective {X : Type*} (σ : X ≃ X) (i : ℕ) :
    Function.Injective (fun x => iter σ x i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact σ.injective.comp ih

private theorem cancel_iter {X : Type*} (σ : X ≃ X) (x : X)
    {i j : ℕ} (hij : i ≤ j) (h : iter σ x i = iter σ x j) :
    iter σ x (j-i) = x := by
  apply iter_injective σ i
  rw [← iter_add,Nat.add_sub_of_le hij]
  exact h.symm

/-- An orbit of a moved point of a finite permutation is a simple
cycle of length at least two. -/
theorem permutation_cycle {X : Type*} [Fintype X] (σ : X ≃ X) (x : X) (hm : σ x ≠ x) :
    ∃ (p : ℕ) (cyc : Fin p → X), 2 ≤ p ∧ p ≤ Fintype.card X ∧
      Function.Injective cyc ∧ (∃ i, cyc i = x) ∧
      ∀ i, σ (cyc i) = cyc ⟨(i.val+1)%p,Nat.mod_lt _ (by have := i.isLt; omega)⟩ := by
  classical
  have hex : ∃ p, 0 < p ∧ iter σ x p = x := by
    by_contra H
    have hinj : Function.Injective (fun i : Fin (Fintype.card X+1) => iter σ x i.val) := by
      intro i j he
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hij | hij
      · exact H ⟨j.val-i.val,by omega,cancel_iter σ x hij.le he⟩
      · exact H ⟨i.val-j.val,by omega,cancel_iter σ x hij.le he.symm⟩
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  let p := Nat.find hex
  obtain ⟨hp,hperiod⟩ := Nat.find_spec hex
  have hp2 : 2 ≤ p := by
    by_contra H
    have he : p = 1 := by omega
    exact hm (by simpa [he,iter] using hperiod)
  let cyc (i : Fin p) := iter σ x i.val
  have hi : Function.Injective cyc := by
    intro a b he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hab
    · have he' := cancel_iter σ x hab.le he
      have hmin := Nat.find_min' hex ⟨by omega,he'⟩
      have hb := b.isLt
      omega
    · have he' := cancel_iter σ x hab.le he.symm
      have hmin := Nat.find_min' hex ⟨by omega,he'⟩
      have ha := a.isLt
      omega
  refine ⟨p,cyc,hp2,by simpa using Fintype.card_le_of_injective cyc hi,
    hi,⟨⟨0,hp⟩,rfl⟩,?_⟩
  intro i
  change iter σ x (i.val+1) = iter σ x ((i.val+1)%p)
  by_cases h : i.val+1 < p
  · rw [Nat.mod_eq_of_lt h]
  · have he : i.val+1 = p := by have := i.isLt; omega
    rw [he,Nat.mod_self]
    exact hperiod

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private abbrev Match := Matching (graph P)

/-- Flip the cycle of the relative permutation through a moved point.
On that cycle the new matching agrees with the destination. -/
private theorem improve_matching (M N : Match P)
    (x : Shore (E := E) (V := V) (n := n)) (hx : x ∈ changedBlack P M N) :
    ∃ M' : Match P, CapFlip P (partnerCost P M N) M M' ∧
      partnerCost P M' N < partnerCost P M N := by
  classical
  let σ := N.partner.trans M.partner.symm
  have hp (a : Shore (E := E) (V := V) (n := n)) : M.partner (σ a) = N.partner a :=
    M.partner.apply_symm_apply _
  have hx' : σ x ≠ x := by
    intro h
    have he : M.partner x = N.partner x := by simpa only [h] using hp x
    exact (Finset.mem_filter.mp hx).2 he
  obtain ⟨p,cyc,hp2,hpcard,hinj,⟨i,hi⟩,hcycle⟩ := permutation_cycle σ x hx'
  let orbit := Finset.univ.image cyc
  have hsub : orbit.image σ ⊆ orbit := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    rw [hcycle]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have heq : orbit.image σ = orbit := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ σ.injective])
  let f (a : Shore (E := E) (V := V) (n := n)) := if a ∈ orbit then σ a else a
  have hpres (a : Shore (E := E) (V := V) (n := n)) (ha : a ∈ orbit) : σ a ∈ orbit :=
    hsub (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have hfi : Function.Injective f := by
    intro a b h
    by_cases ha : a ∈ orbit <;> by_cases hb : b ∈ orbit
    · exact σ.injective (by simpa [f,ha,hb] using h)
    · have he : σ a = b := by simpa [f,ha,hb] using h
      exact (hb (he ▸ hpres a ha)).elim
    · have he : a = σ b := by simpa [f,ha,hb] using h
      exact (ha (he.symm ▸ hpres b hb)).elim
    · simpa [f,ha,hb] using h
  have hfs : Function.Surjective f := by
    intro a
    by_cases ha : a ∈ orbit
    · have ha' : a ∈ orbit.image σ := heq.symm ▸ ha
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ha'
      exact ⟨b,by simpa [f,hb] using he⟩
    · exact ⟨a,by simp [f,ha]⟩
  let ρ := Equiv.ofBijective f ⟨hfi,hfs⟩
  let M' : Match P :=
    { partner := ρ.trans M.partner
      edge := fun a => by
        change Edge (graph P) a (M.partner (f a))
        by_cases ha : a ∈ orbit
        · simpa only [f,if_pos ha,hp] using N.edge a
        · simpa only [f,if_neg ha] using M.edge a }
  have hflip : CycleFlip P M M' p := by
    refine ⟨cyc,hp2,hinj,?_,?_⟩
    · intro j
      have hj : cyc j ∈ orbit := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      change M.partner (f (cyc j)) = _
      rw [show f (cyc j) = σ (cyc j) from if_pos hj,hcycle]
    · intro a ha
      have ha' : a ∉ orbit := by simpa only [orbit,Finset.mem_image,Finset.mem_univ,
        true_and,Set.mem_range] using ha
      change M.partner (f a) = M.partner a
      rw [show f a = a from if_neg ha']
  have hsub' : changedBlack P M' N ⊆ changedBlack P M N := by
    intro a ha
    have hne := (Finset.mem_filter.mp ha).2
    have hnot : a ∉ orbit := by
      intro hc
      apply hne
      change M.partner (f a) = N.partner a
      rw [show f a = σ a from if_pos hc,hp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [M',ρ,f,hnot] using hne⟩
  have hproper : changedBlack P M' N ⊂ changedBlack P M N := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub',?_⟩
    intro H
    have hx' : x ∈ changedBlack P M' N := H.symm ▸ hx
    have hxo : x ∈ orbit := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    apply (Finset.mem_filter.mp hx').2
    change M.partner (f x) = N.partner x
    rw [show f x = σ x from if_pos hxo,hp]
  have hchanged : orbit ⊆ changedBlack P M N := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro he
    have hf : σ (cyc j) = cyc j := by
      apply M.partner.injective
      rw [hp,he]
    rw [hcycle] at hf
    have hj := congrArg Fin.val (hinj hf)
    change (j.val+1)%p = j.val at hj
    have hlt := j.isLt
    by_cases h : j.val+1 < p
    · rw [Nat.mod_eq_of_lt h] at hj
      omega
    · rw [show j.val+1 = p by omega, Nat.mod_self] at hj
      omega
  have hcard : p ≤ partnerCost P M N := by
    have h := Finset.card_le_card hchanged
    simpa [orbit,partnerCost,Finset.card_image_of_injective _ hinj] using h
  exact ⟨M',⟨p,hcard,hflip⟩,Finset.card_lt_card hproper⟩

theorem capFlip_mono {a b : ℕ} (h : a ≤ b) {M N : Match P}
    (r : Relation.ReflTransGen (CapFlip P a) M N) :
    Relation.ReflTransGen (CapFlip P b) M N := by
  induction r with
  | refl => exact .refl
  | tail _ hr ih =>
    obtain ⟨k,hk,hcycle⟩ := hr
    exact ih.tail ⟨k,hk.trans h,hcycle⟩

/-- Successive disjoint cycles give a route at a cap no larger than
the original number of changed partners. -/
theorem direct_route_difference (M N : Match P) :
    Relation.ReflTransGen (CapFlip P (partnerCost P M N)) M N := by
  classical
  have Haux (k : ℕ) (M : Match P) (h : partnerCost P M N = k) :
      Relation.ReflTransGen (CapFlip P (partnerCost P M N)) M N := by
    induction k using Nat.strong_induction_on generalizing M with
    | h k ih =>
      by_cases he : changedBlack P M N = ∅
      · have hM : M = N := matching_ext P (Equiv.ext (fun a => by
          by_contra hne
          have hmem : a ∈ changedBlack P M N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
          simpa [he] using hmem))
        subst M
        exact .refl
      · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨M',hflip,hlt⟩ := improve_matching P M N x hx
        exact (Relation.ReflTransGen.single hflip).trans (capFlip_mono P hlt.le (ih _ (by omega) M' rfl))
  exact Haux _ M rfl

theorem direct_route (M N : Match P) :
    Relation.ReflTransGen (CapFlip P (Fintype.card (Shore (E := E) (V := V) (n := n)))) M N := by
  classical
  apply capFlip_mono P (a := partnerCost P M N)
  · exact Finset.card_le_univ _
  · exact direct_route_difference P M N

noncomputable def bottleneck (M N : Match P) : ℕ := by
  classical
  exact Nat.find (show ∃ k, Relation.ReflTransGen (CapFlip P k) M N from
    ⟨_,direct_route P M N⟩)

theorem bottleneck_le_shore (M N : Match P) :
    bottleneck P M N ≤ Fintype.card (Shore (E := E) (V := V) (n := n)) := by
  classical
  unfold bottleneck
  exact Nat.find_min' _ (direct_route P M N)

end PmrLogGap.Subdivision
