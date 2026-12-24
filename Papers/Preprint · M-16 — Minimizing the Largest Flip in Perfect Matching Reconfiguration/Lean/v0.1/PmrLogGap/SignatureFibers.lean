import PmrLogGap.Partition

namespace PmrLogGap.RelativeRoute

variable {B W : Type*} [Fintype B] {adj : B → W → Prop}

def paired (M : Perfect adj) (S : Finset B) (T : Finset W) : Prop :=
  ∀ b, b ∈ S ↔ M.val b ∈ T

/-- Restrict an actual perfect matching to two sets of endpoints
that it pairs with one another. -/
def restrictMatching (M : Perfect adj) (S : Finset B) (T : Finset W) (h : paired M S T) :
    Perfect (fun (b : S) (w : T) => adj b.val w.val) :=
  ⟨{ toFun := fun b => ⟨M.val b.val,(h b.val).mp b.property⟩
     invFun := fun w => ⟨M.val.symm w.val,(h (M.val.symm w.val)).mpr (by
       simpa only [Equiv.apply_symm_apply] using w.property)⟩
     left_inv := fun b => Subtype.ext (M.val.symm_apply_apply _)
     right_inv := fun w => Subtype.ext (M.val.apply_symm_apply _) },
   fun b => M.property b.val⟩

/-- Replace the internal matching on a pair of shores, retaining
the exterior edges. Both resulting shores stay covered exactly once. -/
noncomputable def patch (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) (N : Perfect (fun (b : S) (w : T) => adj b.val w.val)) :
    Perfect adj := by
  classical
  let f (b : B) := if hb : b ∈ S then (N.val ⟨b,hb⟩).val else M.val b
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,?_⟩
  · intro a b he
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have he' : (N.val ⟨a,ha⟩).val = (N.val ⟨b,hb⟩).val := by simpa [f,ha,hb] using he
      exact congrArg Subtype.val (N.val.injective (Subtype.ext he'))
    · have he' : (N.val ⟨a,ha⟩).val = M.val b := by simpa [f,ha,hb] using he
      exact (hb ((h b).mpr (he' ▸ (N.val ⟨a,ha⟩).property))).elim
    · have he' : M.val a = (N.val ⟨b,hb⟩).val := by simpa [f,ha,hb] using he
      exact (ha ((h a).mpr (he'.symm ▸ (N.val ⟨b,hb⟩).property))).elim
    · exact M.val.injective (by simpa [f,ha,hb] using he)
  · intro w
    by_cases hw : w ∈ T
    · let b := N.val.symm ⟨w,hw⟩
      exact ⟨b.val,by simpa [f,b.property,b] using
        (congrArg Subtype.val (N.val.apply_symm_apply ⟨w,hw⟩))⟩
    · let b := M.val.symm w
      have hb : b ∉ S := fun h' => hw (by simpa [b] using (h b).mp h')
      exact ⟨b,by simp [f,hb,b]⟩
  · intro b
    change adj b (f b)
    by_cases hb : b ∈ S
    · simpa [f,hb] using N.property ⟨b,hb⟩
    · simpa [f,hb] using M.property b

theorem patch_inside (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) (N : Perfect (fun (b : S) (w : T) => adj b.val w.val))
    (b : S) : (patch M S T h N).val b.val = (N.val b).val := by
  classical
  exact dif_pos b.property

theorem patch_outside (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) (N : Perfect (fun (b : S) (w : T) => adj b.val w.val))
    {b : B} (hb : b ∉ S) : (patch M S T h N).val b = M.val b := by
  classical
  exact dif_neg hb

theorem patch_restrict (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) : patch M S T h (restrictMatching M S T h) = M := by
  apply Subtype.ext
  apply Equiv.ext
  intro b
  by_cases hb : b ∈ S
  · exact patch_inside M S T h (restrictMatching M S T h) ⟨b,hb⟩
  · exact patch_outside M S T h (restrictMatching M S T h) hb

/-- A cycle in a residual part is the same alternating cycle of the
full graph, with exactly the same cost. -/
theorem lift_patch_cycle [DecidableEq B] (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) {P Q : Perfect (fun (b : S) (w : T) => adj b.val w.val)}
    {k : ℕ} (hcycle : Cycle P Q k) :
    Cycle (patch M S T h P) (patch M S T h Q) k := by
  obtain ⟨c,hk,hci,hstep,hout⟩ := hcycle
  refine ⟨fun i => (c i).val,hk,Subtype.val_injective.comp hci,?_,?_⟩
  · intro i
    rw [patch_inside,patch_inside,hstep]
  · intro b hb
    by_cases hB : b ∈ S
    · have hn : (⟨b,hB⟩ : S) ∉ Set.range c := fun ⟨i,hi⟩ => hb ⟨i,congrArg Subtype.val hi⟩
      rw [patch_inside M S T h Q ⟨b,hB⟩,patch_inside M S T h P ⟨b,hB⟩,hout _ hn]
    · rw [patch_outside M S T h Q hB,patch_outside M S T h P hB]

theorem lift_patch_route [DecidableEq B] (M : Perfect adj) (S : Finset B) (T : Finset W)
    (h : paired M S T) {P Q : Perfect (fun (b : S) (w : T) => adj b.val w.val)}
    {k : ℕ} (route : Ear.CapRoute Cycle k P Q) :
    Ear.CapRoute Cycle k (patch M S T h P) (patch M S T h Q) := by
  induction route with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨j,hj,hf⟩ := hs
    exact ih.tail ⟨j,hj,lift_patch_cycle M S T h hf⟩

noncomputable def crossSignature {C : Type*} (colorB : B → C) (colorW : W → C)
    [DecidableEq B] [DecidableEq W] (M : Perfect adj) : Finset (B × W) := by
  classical
  exact (Finset.univ.filter (fun b : B => colorB b ≠ colorW (M.val b))).image (fun b => (b,M.val b))

theorem same_signature_cross {C : Type*} [DecidableEq B] [DecidableEq W]
    (colorB : B → C) (colorW : W → C) (M N : Perfect adj)
    (hS : crossSignature colorB colorW M = crossSignature colorB colorW N) :
    ∀ x, colorB x ≠ colorW (M.val x) → M.val x = N.val x := by
  classical
  intro x hx
  have hm : (x,M.val x) ∈ crossSignature colorB colorW M :=
    Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  rw [hS] at hm
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hm
  have he : y=x := congrArg Prod.fst hy
  subst y
  exact (congrArg Prod.snd hy).symm

/-- A shared signature determines the same remaining pair of shores
for each part, independently of the internal edges chosen. -/
theorem signature_residual_pair {C : Type*} [DecidableEq B] [DecidableEq W]
    (colorB : B → C) (colorW : W → C) (M N : Perfect adj)
    (hS : crossSignature colorB colorW M = crossSignature colorB colorW N)
    (i : C) :
    let S := Finset.univ.filter (fun b : B => colorB b = i ∧ colorW (M.val b) = i)
    let T := Finset.univ.filter (fun w : W => colorW w = i ∧ colorB (M.val.symm w) = i)
    paired M S T ∧ paired N S T := by
  classical
  let S := Finset.univ.filter (fun b : B => colorB b = i ∧ colorW (M.val b) = i)
  let T := Finset.univ.filter (fun w : W => colorW w = i ∧ colorB (M.val.symm w) = i)
  have hs := same_signature_cross colorB colorW M N hS
  have hs' := same_signature_cross colorB colorW N M hS.symm
  have hF (b : B) : colorB b = colorW (M.val b) ↔ colorB b = colorW (N.val b) := by
    constructor
    · intro h
      by_contra hn
      exact hn ((hs' b hn).symm ▸ h)
    · intro h
      by_contra hn
      exact hn ((hs b hn).symm ▸ h)
  have hr (w : W) : colorW w = colorB (M.val.symm w) ↔ colorW w = colorB (N.val.symm w) := by
    have hcross (w : W) (h : colorW w ≠ colorB (M.val.symm w)) :
        M.val.symm w = N.val.symm w := by
      have hn : colorB (M.val.symm w) ≠ colorW (M.val (M.val.symm w)) := by
        simpa using h.symm
      apply N.val.injective
      rw [← hs _ hn,M.val.apply_symm_apply,N.val.apply_symm_apply]
    have hcross' (w : W) (h : colorW w ≠ colorB (N.val.symm w)) :
        N.val.symm w = M.val.symm w := by
      have hn : colorB (N.val.symm w) ≠ colorW (N.val (N.val.symm w)) := by
        simpa using h.symm
      apply M.val.injective
      rw [← hs' _ hn,N.val.apply_symm_apply,M.val.apply_symm_apply]
    constructor
    · intro h
      by_contra hn
      exact hn ((hcross' w hn).symm ▸ h)
    · intro h
      by_contra hn
      exact hn ((hcross w hn).symm ▸ h)
  have hS' : S = Finset.univ.filter (fun b : B => colorB b = i ∧ colorW (N.val b) = i) := by
    ext x
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> rintro ⟨h₁,h₂⟩
    · exact ⟨h₁,((hF x).mp (h₁.trans h₂.symm)).symm.trans h₁⟩
    · exact ⟨h₁,((hF x).mpr (h₁.trans h₂.symm)).symm.trans h₁⟩
  have hT' : T = Finset.univ.filter (fun w : W => colorW w = i ∧ colorB (N.val.symm w) = i) := by
    ext x
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> rintro ⟨h₁,h₂⟩
    · exact ⟨h₁,((hr x).mp (h₁.trans h₂.symm)).symm.trans h₁⟩
    · exact ⟨h₁,((hr x).mpr (h₁.trans h₂.symm)).symm.trans h₁⟩
  exact ⟨fun x => by simp [S,T,and_comm],
    fun x => by rw [hS',hT']; simp [and_comm]⟩

end PmrLogGap.RelativeRoute

namespace PmrLogGap.RelativeRoute

variable {B W C : Type*} [Fintype B] [Fintype W] [Fintype C]
  [DecidableEq B] [DecidableEq W] [DecidableEq C] {adj : B → W → Prop}

noncomputable def residualLeft (colorB : B → C) (colorW : W → C) (M : Perfect adj)
    (i : C) : Finset B :=
  Finset.univ.filter (fun b => colorB b = i ∧ colorW (M.val b) = i)

noncomputable def residualRight (colorB : B → C) (colorW : W → C) (M : Perfect adj)
    (i : C) : Finset W :=
  Finset.univ.filter (fun w => colorW w = i ∧ colorB (M.val.symm w) = i)

private theorem patch_preserves_signature (colorB : B → C) (colorW : W → C)
    (M : Perfect adj) (S : Finset B) (T : Finset W) (hP : paired M S T)
    (P : Perfect (fun (b : S) (w : T) => adj b.val w.val))
    (i : C) (hS : ∀ b ∈ S, colorB b = i) (hT : ∀ w ∈ T, colorW w = i) :
    crossSignature colorB colorW (patch M S T hP P) = crossSignature colorB colorW M := by
  classical
  ext pair
  simp only [crossSignature,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨b,hb,rfl⟩
    by_cases h : b ∈ S
    · rw [patch_inside M S T hP P ⟨b,h⟩,hS b h,hT _ (P.val ⟨b,h⟩).property] at hb
      exact (hb rfl).elim
    · rw [patch_outside M S T hP P h] at hb ⊢
      exact ⟨b,hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    by_cases h : b ∈ S
    · exact (hb ((hS b h).trans (hT _ ((hP b).mp h)).symm)).elim
    · rw [show (patch M S T hP P).val b = M.val b from patch_outside M S T hP P h]
      refine ⟨b,?_,patch_outside M S T hP P h ▸ rfl⟩
      simpa [patch_outside M S T hP P h] using hb

theorem globalCap_spec (adj : B → W → Prop) :
    ∀ M N : Perfect adj, Ear.CapRoute Cycle (globalCap adj) M N :=
  Nat.find_spec _

/-- Process the parts one at a time, retaining the common crossing
edges. The route stays at the largest residual cap. -/
theorem same_signature_route (colorB : B → C) (colorW : W → C)
    (M N : Perfect adj) (hs : crossSignature colorB colorW M = crossSignature colorB colorW N)
    (h : ℕ)
    (hcap : ∀ i : C, globalCap (fun (b : residualLeft colorB colorW M i)
        (w : residualRight colorB colorW M i) => adj b.val w.val) ≤ h) :
    Ear.CapRoute Cycle h M N := by
  classical
  let diff (P : Perfect adj) : Finset C :=
    (mismatches P N).image colorB
  have aux (P : Perfect adj) (hS : crossSignature colorB colorW P = crossSignature colorB colorW M) :
      Ear.CapRoute Cycle h P N := by
    induction hn : (diff P).card using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases hEmpty : (diff P).Nonempty
      · obtain ⟨i,hi⟩ := hEmpty
        let S := residualLeft colorB colorW M i
        let T := residualRight colorB colorW M i
        have hP : paired P S T := (signature_residual_pair colorB colorW M P hS.symm i).2
        have hN : paired N S T := (signature_residual_pair colorB colorW M N hs i).2
        let P₀ := restrictMatching P S T hP
        let N₀ := restrictMatching N S T hN
        let P' := patch P S T hP N₀
        have hP' : crossSignature colorB colorW P' = crossSignature colorB colorW M :=
          (patch_preserves_signature colorB colorW P S T hP N₀ i
            (fun b hb => (Finset.mem_filter.mp hb).2.1)
            (fun w hw => (Finset.mem_filter.mp hw).2.1)).trans hS
        have hh : Ear.CapRoute Cycle h P₀ N₀ :=
          Ear.cap_mono (hcap i) (globalCap_spec _ P₀ N₀)
        have hFirst : Ear.CapRoute Cycle h P P' := by
          have H := lift_patch_route P S T hP hh
          rw [patch_restrict] at H
          exact H
        have hOn (b : B) (hb : b ∈ S) : P'.val b = N.val b :=
          patch_inside P S T hP N₀ ⟨b,hb⟩
        have hOff (b : B) (hb : b ∉ S) : P'.val b = P.val b :=
          patch_outside P S T hP N₀ hb
        have hsub : diff P' ⊆ (diff P).erase i := by
          intro j hj
          obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
          have hn : P'.val b ≠ N.val b := (Finset.mem_filter.mp hb).2
          have hbs : b ∉ S := fun h => hn (hOn b h)
          have hn' : P.val b ≠ N.val b := by simpa only [hOff b hbs] using hn
          have hColor : colorB b ≠ i := by
            intro hColor
            have hInside : colorB b = colorW (M.val b) := by
              by_contra H
              have hN' := same_signature_cross colorB colorW M N hs b H
              have hP'' := same_signature_cross colorB colorW M P hS.symm b H
              exact hn' (hP''.symm.trans hN')
            exact hbs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hColor,hInside.symm.trans hColor⟩)
          exact Finset.mem_erase.mpr ⟨hColor,Finset.mem_image.mpr
            ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩,rfl⟩⟩
        have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hi)
        exact hFirst.trans (ih _ (by omega) P' hP' rfl)
      · have hEq : P = N := by
          apply Subtype.ext
          apply Equiv.ext
          intro b
          by_contra h
          exact hEmpty ⟨colorB b,Finset.mem_image.mpr
            ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
        subst P
        exact .refl
  exact aux M rfl

end PmrLogGap.RelativeRoute
