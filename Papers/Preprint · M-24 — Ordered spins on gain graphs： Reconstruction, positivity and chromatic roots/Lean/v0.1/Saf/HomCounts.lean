import Saf.Factors

open scoped BigOperators

namespace Saf

variable {G P Q : Type*} [Group G] [PartialOrder P] [PartialOrder Q]

structure SpinHom (A : RightAction G P) (B : RightAction G Q) where
  map : P → Q
  mono : Monotone map
  equivariant : ∀ x g, map (A.act x g) = B.act (map x) g

@[ext] theorem SpinHom.ext {A : RightAction G P} {B : RightAction G Q}
    {f g : SpinHom A B} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance [Finite P] [Finite Q] (A : RightAction G P) (B : RightAction G Q) :
    Finite (SpinHom A B) := Finite.of_injective SpinHom.map (fun _ _ => SpinHom.ext)

noncomputable instance [Finite P] [Finite Q] (A : RightAction G P) (B : RightAction G Q) :
    Fintype (SpinHom A B) := Fintype.ofFinite _

def Invariant (B : RightAction G Q) (s : Finset Q) : Prop :=
  ∀ x ∈ s, ∀ g, B.act x g ∈ s

abbrev InvSubset (B : RightAction G Q) := {s : Finset Q // Invariant B s}

def inducedAction (B : RightAction G Q) (s : InvSubset B) : RightAction G s.val where
  act x g := ⟨B.act x.val g, s.property x.val x.property g⟩
  act_one x := Subtype.ext (B.act_one x.val)
  act_mul x g h := Subtype.ext (B.act_mul x.val g h)
  act_le_iff x y g := B.act_le_iff x.val y.val g

abbrev SurjHom (A : RightAction G P) (B : RightAction G Q) :=
  {f : SpinHom A B // Function.Surjective f.map}

noncomputable def homImage [Fintype P] [DecidableEq Q]
    {A : RightAction G P} {B : RightAction G Q} (f : SpinHom A B) : InvSubset B :=
  ⟨Finset.univ.image f.map, by
    intro y hy g
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨A.act x g, Finset.mem_univ _, f.equivariant x g⟩⟩

/-- Factor each order-preserving equivariant map through its exact
invariant image. The restricted map is surjective. -/
noncomputable def exactImageEquiv [Fintype P] [DecidableEq Q]
    (A : RightAction G P) (B : RightAction G Q) :
    SpinHom A B ≃ Σ s : InvSubset B, SurjHom A (inducedAction B s) where
  toFun f :=
    ⟨homImage f,
      ⟨{map := fun x => ⟨f.map x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
        mono := fun _ _ h => f.mono h
        equivariant := fun x g => Subtype.ext (f.equivariant x g)},
      by
        intro y
        obtain ⟨x,_,h⟩ := Finset.mem_image.mp y.property
        exact ⟨x, Subtype.ext h⟩⟩⟩
  invFun p :=
    { map := fun x => (p.2.val.map x).val
      mono := fun _ _ h => p.2.val.mono h
      equivariant := fun x g => congrArg Subtype.val (p.2.val.equivariant x g) }
  left_inv f := SpinHom.ext rfl
  right_inv p := by
    obtain ⟨s, f⟩ := p
    have he : homImage (B := B) (A := A)
        { map := fun x => (f.val.map x).val
          mono := fun _ _ h => f.val.mono h
          equivariant := fun x g => congrArg Subtype.val (f.val.equivariant x g) } = s := by
      apply Subtype.ext
      apply Finset.ext
      intro y
      constructor
      · intro hy
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
        exact (f.val.map x).property
      · intro hy
        obtain ⟨x,hx⟩ := f.property ⟨y,hy⟩
        exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,congrArg Subtype.val hx⟩
    apply Sigma.ext he
    apply heq_of_eq
    apply Subtype.ext
    apply SpinHom.ext
    funext x
    apply Subtype.ext
    rfl

theorem hom_count_by_images [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : RightAction G P) (B : RightAction G Q) :
    Fintype.card (SpinHom A B) =
      ∑ s : InvSubset B, Fintype.card (SurjHom A (inducedAction B s)) := by
  classical
  rw [Fintype.card_congr (exactImageEquiv A B), Fintype.card_sigma]

def strictPairs (Q : Type*) [Fintype Q] [PartialOrder Q] [DecidableLT Q] : Finset (Q × Q) :=
  Finset.univ.filter (fun xy => xy.1 < xy.2)

/-- On equal-size posets a surjective homomorphism cannot decrease the
number of strict comparable pairs. Equality forces its inverse to
preserve the order. -/
theorem surjection_pair_count [Fintype P] [Fintype Q] [DecidableLT P] [DecidableLT Q]
    {A : RightAction G P} {B : RightAction G Q} (f : SurjHom A B)
    (hsize : Fintype.card P = Fintype.card Q) :
    (strictPairs P).card ≤ (strictPairs Q).card ∧
    ((strictPairs P).card = (strictPairs Q).card →
      ∀ x y, f.val.map x ≤ f.val.map y ↔ x ≤ y) := by
  classical
  have hinj : Function.Injective f.val.map := by
    have h := (Fintype.bijective_iff_surjective_and_card f.val.map).mpr ⟨f.property,hsize⟩
    exact h.injective
  let e : P ≃ Q := Equiv.ofBijective f.val.map ⟨hinj,f.property⟩
  let em := (e.prodCongr e).toEmbedding
  have hsub : (strictPairs P).map em ⊆ strictPairs Q := by
    rintro xy hxy
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := Finset.mem_map.mp hxy
    have hp : x < y := by simpa [strictPairs] using hx
    have hlt : f.val.map x < f.val.map y :=
      lt_of_le_of_ne (f.val.mono hp.le) (fun he => hp.ne (hinj he))
    simpa [strictPairs, em, e] using hlt
  refine ⟨by simpa only [Finset.card_map] using Finset.card_le_card hsub, ?_⟩
  intro he x y
  have heq := Finset.eq_of_subset_of_card_le hsub (by rwa [Finset.card_map])
  refine ⟨?_, f.val.mono⟩
  intro h
  by_cases hxy : f.val.map x = f.val.map y
  · exact (hinj hxy).le
  · have hmem : (f.val.map x,f.val.map y) ∈ strictPairs Q := by
      simpa [strictPairs] using lt_of_le_of_ne h hxy
    rw [← heq] at hmem
    obtain ⟨⟨a,b⟩,hab,hmatch⟩ := Finset.mem_map.mp hmem
    have ha : a = x := hinj (congrArg Prod.fst hmatch)
    have hb : b = y := hinj (congrArg Prod.snd hmatch)
    have hlt : a < b := by simpa [strictPairs] using hab
    simpa [ha,hb] using hlt.le

section Triangular

variable {N : ℕ}

/-- The numerical part of the finite-profile argument. Subtract the
contributions of proper invariant images in target order, then use
the nonzero diagonal of the surjective profile in reverse order. -/
theorem profile_injective (hom surj lower : Fin N → Fin N → ℚ)
    (himage : ∀ i j, hom i j =
      surj i j + ∑ k ∈ (Finset.univ.filter fun k => k < j), lower j k * surj i k)
    (hzero : ∀ i j, i < j → surj i j = 0)
    (hdiag : ∀ j, surj j j ≠ 0)
    (a : Fin N → ℚ) (h : ∀ j, ∑ i : Fin N, a i * hom i j = 0) :
    ∀ i, a i = 0 := by
  classical
  have hs (j : Fin N) : ∑ i : Fin N, a i * surj i j = 0 := by
    induction j using WellFounded.induction (WellFoundedRelation.wf (α := Fin N)) with
    | h j ih =>
      have hval := h j
      simp only [himage, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hval
      rw [Finset.sum_comm (s := Finset.univ)] at hval
      have hlow : (∑ k ∈ (Finset.univ.filter fun k : Fin N => k < j),
          ∑ i : Fin N, a i * (lower j k * surj i k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkj := (Finset.mem_filter.mp hk).2
        calc
          _ = lower j k * (∑ i : Fin N, a i * surj i k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = 0 := by rw [ih k hkj, mul_zero]
      rw [hlow, add_zero] at hval
      exact hval
  by_contra H
  push_neg at H
  let support := Finset.univ.filter (fun i => a i ≠ 0)
  have hn : support.Nonempty := by obtain ⟨i,hi⟩ := H; exact ⟨i,by simp [support,hi]⟩
  let j := support.max' hn
  have hj : a j ≠ 0 := (Finset.mem_filter.mp (support.max'_mem hn)).2
  have hsum := hs j
  have hsingle : (∑ i : Fin N, a i * surj i j) = a j * surj j j := by
    apply Finset.sum_eq_single j
    · intro i _ hij
      by_cases hlt : i < j
      · simp [hzero i j hlt]
      · have hai : a i = 0 := by
          by_contra hai
          have hle := support.le_max' i (by simp [support,hai])
          exact hij (le_antisymm hle (le_of_not_gt hlt))
        simp [hai]
    · simp
  rw [hsingle] at hsum
  exact (mul_ne_zero hj (hdiag j)) hsum

end Triangular

end Saf
