import PmrLogGap.PrivateEar

namespace PmrLogGap.RelativeRoute

variable {B W : Type*} [Fintype B] {adj : B → W → Prop}

def Perfect (adj : B → W → Prop) := {p : B ≃ W // ∀ b, adj b (p b)}

noncomputable def mismatches (p q : Perfect adj) : Finset B := by
  classical
  exact Finset.univ.filter (fun b => p.val b ≠ q.val b)

def Cycle (p q : Perfect adj) (h : ℕ) : Prop :=
  ∃ (c : Fin h → B), 2 ≤ h ∧ Function.Injective c ∧
    (∀ i, q.val (c i) = p.val (c ⟨(i.val+1)%h,Nat.mod_lt _ (by have := i.isLt; omega)⟩)) ∧
    (∀ b, b ∉ Set.range c → q.val b = p.val b)

theorem cycle_count {p q : Perfect adj} {h : ℕ} (hf : Cycle p q h) :
    (mismatches p q).card = h := by
  classical
  obtain ⟨c,hh,hi,hn,hout⟩ := hf
  have he : mismatches p q = Finset.univ.image c := by
    ext b
    simp only [mismatches,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_contra he
      exact h ((hout b he).symm)
    · rintro ⟨i,rfl⟩ he
      have hindex := congrArg Fin.val (hi (p.val.injective (he.trans (hn i))))
      change i.val = (i.val+1)%h at hindex
      have hb := i.isLt
      by_cases hm : i.val+1 < h
      · rw [Nat.mod_eq_of_lt hm] at hindex
        omega
      · have he' : i.val+1 = h := by omega
        rw [he',Nat.mod_self] at hindex
        omega
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

private theorem improve (p q : Perfect adj) (b : B) (hb : b ∈ mismatches p q) :
    ∃ s : Perfect adj, (∃ k ≤ (mismatches p q).card, Cycle p s k) ∧
      (mismatches s q).card < (mismatches p q).card := by
  classical
  let π := q.val.trans p.val.symm
  have hπ (x : B) : p.val (π x) = q.val x := p.val.apply_symm_apply _
  have hb' : π b ≠ b :=
    fun he => (Finset.mem_filter.mp hb).2 (by simpa only [he] using hπ b)
  obtain ⟨h,c,hh,_,hc,⟨i,hi⟩,hn⟩ := Subdivision.permutation_cycle π b hb'
  let F := Finset.univ.image c
  have hF : F.image π = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      rw [hn]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · exact (Finset.card_image_of_injective _ π.injective).ge
  let f (x : B) := if x ∈ F then π x else x
  have hstep (x : B) (hx : x ∈ F) : π x ∈ F := by
    rw [← hF]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
    · exact π.injective (by simpa [f,hx,hy] using hxy)
    · have he : π x = y := by simpa [f,hx,hy] using hxy
      exact (hy (he ▸ hstep x hx)).elim
    · have he : x = π y := by simpa [f,hx,hy] using hxy
      exact (hx (he.symm ▸ hstep y hy)).elim
    · simpa [f,hx,hy] using hxy
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ F
    · have hx' : x ∈ F.image π := hF.symm ▸ hx
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx'
      exact ⟨y,by simpa [f,hy] using he⟩
    · exact ⟨x,if_neg hx⟩
  let s : Perfect adj :=
    ⟨(Equiv.ofBijective f ⟨hinj,hsurj⟩).trans p.val,fun x => by
      change adj x (p.val (f x))
      by_cases hx : x ∈ F
      · simpa [f,hx,hπ] using q.property x
      · simpa [f,hx] using p.property x⟩
  have hs (x : B) : s.val x = if x ∈ F then q.val x else p.val x := by
    change p.val (f x) = _
    by_cases hx : x ∈ F <;> simp [f,hx,hπ]
  have hflip : Cycle p s h := by
    refine ⟨c,hh,hc,?_,?_⟩
    · intro j
      have hj : c j ∈ F := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      rw [hs,if_pos hj,← hπ,hn]
    · intro x hx
      have hx' : x ∉ F := by simpa [F] using hx
      rw [hs,if_neg hx']
  have hnew : mismatches s q = mismatches p q \ F := by
    ext x
    by_cases hx : x ∈ F <;> simp [mismatches,hs,hx]
  have hsize : h ≤ (mismatches p q).card := by
    rw [← cycle_count hflip]
    apply Finset.card_le_card
    intro x hx
    have hne : p.val x ≠ s.val x := (Finset.mem_filter.mp hx).2
    by_cases hx' : x ∈ F
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hs,if_pos hx'] using hne⟩
    · exact (hne (by rw [hs,if_neg hx'])).elim
  refine ⟨s,⟨h,hsize,hflip⟩,?_⟩
  rw [hnew]
  have hFmem : b ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  exact ⟨Finset.sdiff_subset,fun he => (Finset.mem_sdiff.mp (he.symm ▸ hb)).2 hFmem⟩

theorem route (p q : Perfect adj) : Ear.CapRoute Cycle (mismatches p q).card p q := by
  classical
  induction hk : (mismatches p q).card using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hm : (mismatches p q).Nonempty
    · obtain ⟨b,hb⟩ := hm
      obtain ⟨s,hflip,hs⟩ := improve p q b hb
      have htail := ih (mismatches s q).card (by omega) s rfl
      exact (Relation.ReflTransGen.single hflip).trans (Ear.cap_mono hs.le htail)
    · have he : p = q := by
        apply Subtype.ext
        apply Equiv.ext
        intro b
        by_contra H
        exact hm ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
      subst p
      exact .refl

theorem undirected_flip {p q : Perfect adj} {h : ℕ} (hf : Cycle p q h) : Cycle q p h := by
  obtain ⟨c,hh,hc,hn,hout⟩ := hf
  let idx (i : Fin h) : Fin h := ⟨h-1-i.val,by have := i.isLt; omega⟩
  let d := c ∘ idx
  have hi : Function.Injective idx := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have he' := congrArg Fin.val he
    apply Fin.ext
    change h-1-i.val = h-1-j.val at he'
    omega
  refine ⟨d,hh,hc.comp hi,?_,?_⟩
  · intro i
    let j : Fin h := ⟨(i.val+1)%h,Nat.mod_lt _ (by omega)⟩
    change p.val (c (idx i)) = q.val (c (idx j))
    rw [hn]
    congr 2
    apply Fin.ext
    have ht := i.isLt
    change h-1-i.val = (h-1-(i.val+1)%h+1)%h
    by_cases hm : i.val+1 < h
    · rw [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt (by omega : h-1-(i.val+1)+1 < h)]
      omega
    · have he : i.val+1 = h := by omega
      rw [he,Nat.mod_self,show h-1-0+1=h by omega,Nat.mod_self]
      omega
  · intro b hb
    apply Eq.symm
    apply hout
    rintro ⟨i,he⟩
    have hix : idx (idx i) = i := Fin.ext (by change h-1-(h-1-i.val) = i.val; have := i.isLt; omega)
    exact hb ⟨idx i,by change c (idx (idx i)) = b; rw [hix,he]⟩

end PmrLogGap.RelativeRoute
