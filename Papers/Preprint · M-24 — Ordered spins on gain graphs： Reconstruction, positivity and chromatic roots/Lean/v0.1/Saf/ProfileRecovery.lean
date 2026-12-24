import Saf.Dijoins

open scoped BigOperators

namespace Saf

universe u

variable {G : Type*} [Group G]

def Free {P : Type*} [PartialOrder P] (A : RightAction G P) : Prop :=
  ∀ x g, A.act x g = x → g = 1

structure SpinIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (A : RightAction G P) (B : RightAction G Q) where
  equiv : P ≃ Q
  order : ∀ x y, equiv x ≤ equiv y ↔ x ≤ y
  action : ∀ x g, equiv (A.act x g) = B.act (equiv x) g

variable {P Q T : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder T]

def SpinIso.symm {A : RightAction G P} {B : RightAction G Q} (e : SpinIso A B) :
    SpinIso B A where
  equiv := e.equiv.symm
  order x y := by simpa only [Equiv.apply_symm_apply] using (e.order (e.equiv.symm x) (e.equiv.symm y)).symm
  action x g := by
    apply e.equiv.injective
    rw [Equiv.apply_symm_apply,e.action,Equiv.apply_symm_apply]

def SpinHom.push {A : RightAction G P} {B : RightAction G Q} {C : RightAction G T}
    (e : SpinIso B C) (f : SpinHom A B) : SpinHom A C where
  map x := e.equiv (f.map x)
  mono _ _ h := (e.order _ _).mpr (f.mono h)
  equivariant x g := by rw [f.equivariant,e.action]

def SpinIso.surjEquiv (A : RightAction G P) {B : RightAction G Q} {C : RightAction G T}
    (e : SpinIso B C) : SurjHom A B ≃ SurjHom A C where
  toFun f := ⟨f.val.push e, e.equiv.surjective.comp f.property⟩
  invFun f := ⟨f.val.push e.symm, e.equiv.symm.surjective.comp f.property⟩
  left_inv f := Subtype.ext (SpinHom.ext (funext (fun x => e.equiv.symm_apply_apply (f.val.map x))))
  right_inv f := Subtype.ext (SpinHom.ext (funext (fun x => e.equiv.apply_symm_apply (f.val.map x))))

theorem induced_free {B : RightAction G Q} (h : Free B) (s : InvSubset B) :
    Free (inducedAction B s) :=
  fun x g hg => h x.val g (congrArg Subtype.val hg)

private def wholeSubset [Fintype Q] (B : RightAction G Q) : InvSubset B :=
  ⟨Finset.univ,fun _ _ _ => Finset.mem_univ _⟩

private def wholeIso [Fintype Q] (B : RightAction G Q) :
    SpinIso (inducedAction B (wholeSubset B)) B where
  equiv := ⟨Subtype.val,fun q => ⟨q,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  order _ _ := Iff.rfl
  action _ _ := rfl

section Recovery

variable {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Type u) [∀ i, PartialOrder (P i)] [∀ i, Fintype (P i)]
    (A : ∀ i, RightAction G (P i))

noncomputable def weightedSurj {T : Type u} [PartialOrder T] [Fintype T]
    (B : RightAction G T) (a : I → ℚ) : ℚ :=
  ∑ i : I, a i * (Fintype.card (SurjHom (A i) B) : ℚ)

noncomputable def weightedHom {T : Type u} [PartialOrder T] [Fintype T]
    (B : RightAction G T) (a : I → ℚ) : ℚ :=
  ∑ i : I, a i * (Fintype.card (SpinHom (A i) B) : ℚ)

private theorem weighted_image_count {T : Type u} [PartialOrder T] [Fintype T]
    (B : RightAction G T) (a : I → ℚ) :
    weightedHom P A B a = ∑ s : InvSubset B, weightedSurj P A (inducedAction B s) a := by
  classical
  simp only [weightedHom, weightedSurj, hom_count_by_images, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Eliminate proper invariant images by strong induction on the
number of target points. No choice of ordered representatives is
needed for this triangular step. -/
private theorem surj_vanishing (a : I → ℚ) (N : ℕ)
    (htest : ∀ (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T ≤ N → weightedHom P A B a = 0) :
    ∀ (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T ≤ N → weightedSurj P A B a = 0 := by
  classical
  have H (n : ℕ) : ∀ (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T = n → n ≤ N → weightedSurj P A B a = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T _ _ B hf hT hN
      have he := htest T B hf (hT ▸ hN)
      rw [weighted_image_count] at he
      have hsingle : (∑ s : InvSubset B, weightedSurj P A (inducedAction B s) a) =
          weightedSurj P A (inducedAction B (wholeSubset B)) a := by
        apply Finset.sum_eq_single (wholeSubset B)
        · intro s _ hs
          have hn : s.val ≠ Finset.univ := fun h => hs (Subtype.ext h)
          have hlt : s.val.card < Fintype.card T := by
            rw [← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hn⟩)
          have hcard : Fintype.card s.val = s.val.card := Fintype.card_coe _
          exact ih s.val.card (by rw [← hT]; exact hlt) s.val (inducedAction B s)
            (induced_free hf s) hcard (hlt.le.trans (hT ▸ hN))
        · simp
      rw [hsingle] at he
      have hwhole : weightedSurj P A (inducedAction B (wholeSubset B)) a =
          weightedSurj P A B a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.card_congr ((wholeIso B).surjEquiv (A i))]
      rwa [hwhole] at he
  intro T _ _ B hf hn
  exact H _ T B hf rfl hn

/-- Right-profile inversion for any finite family of distinct free
equivariant poset types. After exact-image elimination, choose a
largest remaining source and among those a sparsest order. -/
theorem finite_free_profile_injective (a : I → ℚ) (N : ℕ)
    (hfree : ∀ i, Free (A i)) (hsize : ∀ i, Fintype.card (P i) ≤ N)
    (hiso : ∀ i j, Nonempty (SpinIso (A i) (A j)) → i = j)
    (htest : ∀ (T : Type u) [PartialOrder T] [Fintype T] (B : RightAction G T),
      Free B → Fintype.card T ≤ N → weightedHom P A B a = 0) :
    ∀ i, a i = 0 := by
  classical
  by_contra H
  push_neg at H
  let active := Finset.univ.filter (fun i => a i ≠ 0)
  have hactive : active.Nonempty := by obtain ⟨i,hi⟩ := H; exact ⟨i,by simp [active,hi]⟩
  let size (i : I) := Fintype.card (P i)
  let pairs (i : I) := (strictPairs (P i)).card
  let biggest := (active.image size).max' (hactive.image _)
  obtain ⟨j,hja,hjb⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hactive.image size))
  let top := active.filter (fun i => size i = biggest)
  have htop : top.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hja,hjb⟩⟩
  let fewest := (top.image pairs).min' (htop.image _)
  obtain ⟨k,hkt,hkp⟩ := Finset.mem_image.mp (Finset.min'_mem _ (htop.image pairs))
  obtain ⟨hka,hks⟩ := Finset.mem_filter.mp hkt
  have hk : a k ≠ 0 := (Finset.mem_filter.mp hka).2
  have hsum := surj_vanishing P A a N htest (P k) (A k) (hfree k) (hsize k)
  unfold weightedSurj at hsum
  have hsingle : (∑ i : I, a i * (Fintype.card (SurjHom (A i) (A k)) : ℚ)) =
      a k * (Fintype.card (SurjHom (A k) (A k)) : ℚ) := by
    apply Finset.sum_eq_single k
    · intro i _ hik
      by_cases hai : a i = 0
      · simp [hai]
      · have hn : IsEmpty (SurjHom (A i) (A k)) := by
          refine ⟨fun f => ?_⟩
          have hle : size k ≤ size i := Fintype.card_le_of_surjective f.val.map f.property
          have hia : i ∈ active := by simp [active,hai]
          have hil : size i ≤ biggest := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,hia,rfl⟩)
          have hsize' : size i = size k := by omega
          have hit : i ∈ top := Finset.mem_filter.mpr ⟨hia,hsize'.trans hks⟩
          have hpairs : fewest ≤ pairs i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,hit,rfl⟩)
          have hs := surjection_pair_count f hsize'
          have heq : pairs i = pairs k := by omega
          have hinj : Function.Injective f.val.map :=
            ((Fintype.bijective_iff_surjective_and_card f.val.map).mpr ⟨f.property,hsize'⟩).injective
          exact hik (hiso i k ⟨⟨Equiv.ofBijective f.val.map ⟨hinj,f.property⟩,
            hs.2 heq, f.val.equivariant⟩⟩)
        letI := hn
        simp
    · simp
  rw [hsingle] at hsum
  have hid : Nonempty (SurjHom (A k) (A k)) :=
    ⟨⟨⟨id,fun _ _ h => h,fun _ _ => rfl⟩,fun x => ⟨x,rfl⟩⟩⟩
  letI := hid
  have hc : (Fintype.card (SurjHom (A k) (A k)) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (SurjHom (A k) (A k)) ≠ 0)
  exact (mul_ne_zero hk hc) hsum

end Recovery

end Saf
