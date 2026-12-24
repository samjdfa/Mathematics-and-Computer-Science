import MMS.FeigeGrinbergMass

namespace MMS.FG

def filler (g : Kind) : Bool :=
  match g with
  | .top | .inter _ | .bottom _ => true
  | _ => false

private theorem nonzero_residue_iff_not_filler (g : Kind) (hz : g ≠ .zero) (hs : g ≠ .single) :
    mainResidue g ≠ 0 ↔ filler g = false := by
  cases g <;> simp_all [mainResidue,filler]

private theorem residue_sum (ell : ℕ) (B : List Kind) (h : ∀ g ∈ B, g ≠ .single) :
    (bundleWeight ell B)%8 = ((B.map mainResidue).sum)%8 := by
  induction B with
  | nil => rfl
  | cons x xs ih =>
    have he := weight_mod ell x (h x (by simp))
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [bundleWeight,List.map_cons,List.sum_cons] at *
    rw [Int.add_emod (weight ell x),he,hxs,← Int.add_emod]

private theorem small_nonzero_residues (rs : List ℤ)
    (hs : ∀ x ∈ rs, x=2 ∨ x=3 ∨ x=5) (hLen : rs.length ≤ 2) :
    rs.sum%8 ≠ 1 := by
  cases rs with
  | nil => decide
  | cons a rs =>
    have ha := hs a (by simp)
    cases rs with
    | nil => rcases ha with rfl|rfl|rfl <;> decide
    | cons b rs =>
      have hb := hs b (by simp)
      cases rs with
      | nil => rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide
      | cons c rs => simp at hLen

/-- A four-good weight-W bundle composed of positive goods other
than the full-share singletons contains at most one filler. -/
theorem one_filler_at_most (ell : ℕ) (B : List Kind) (hLen : B.length = 4)
    (hz : ∀ x ∈ B, x ≠ .zero) (hs : ∀ x ∈ B, x ≠ .single)
    (hWeight : bundleWeight ell B = W ell) :
    (B.filter filler).length ≤ 1 := by
  classical
  let P := B.filter (fun g => !(filler g))
  let rs := P.map mainResidue
  have hLength (xs : List Kind) :
      (xs.filter filler).length+(xs.filter (fun g => !(filler g))).length = xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases h : filler x <;> simp [h,ih] <;> omega
  have hsum : (B.map mainResidue).sum = rs.sum := by
    have hh (xs : List Kind) (hZ : ∀ g ∈ xs, g ≠ .zero) (hS : ∀ g ∈ xs, g ≠ .single) :
        (xs.map mainResidue).sum = ((xs.filter (fun x => !(filler x))).map mainResidue).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hTail := ih (fun g hg => hZ g (List.mem_cons_of_mem _ hg))
          (fun g hg => hS g (List.mem_cons_of_mem _ hg))
        cases he : filler x
        · simp [he,hTail]
        · have hR : mainResidue x=0 := by
            by_contra hR
            have := (nonzero_residue_iff_not_filler x (hZ x (by simp)) (hS x (by simp))).mp hR
            simp_all
          simp [he,hR,hTail]
    exact hh B hz hs
  by_contra hn
  have hPlen : rs.length ≤ 2 := by
    have h := hLength B
    change (B.filter filler).length+P.length = B.length at h
    simpa [rs] using (show P.length ≤ 2 by omega)
  have hR (x : ℤ) (hx : x ∈ rs) : x=2 ∨ x=3 ∨ x=5 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hB,hF⟩ := List.mem_filter.mp hg
    have hf : filler g=false := by simpa using hF
    exact (residue_choices g).resolve_left
      ((nonzero_residue_iff_not_filler g (hz g hB) (hs g hB)).mpr hf)
  have hMod := residue_sum ell B hs
  rw [hWeight,hsum] at hMod
  have hW : W ell%8=1 := by unfold W; omega
  exact small_nonzero_residues rs hR hPlen (hW.symm.trans hMod)

/-- Filler counting over the original inventory forces one filler
in every four-good non-singleton bundle. -/
theorem one_filler_each (B : List (List Kind))
    (hAtMost : ∀ a ∈ B, (a.filter filler).length ≤ 1)
    (hTotal : (B.flatten.filter filler).length = B.length) :
    ∀ a ∈ B, (a.filter filler).length = 1 := by
  induction B with
  | nil => simp
  | cons a B ih =>
    have ha := hAtMost a (by simp)
    have hTail : (B.flatten.filter filler).length ≤ B.length := by
      clear hTotal
      induction B with
      | nil => simp
      | cons b B ih =>
        have hB := hAtMost b (by simp)
        have hR := ih (fun c hc => hAtMost c (List.mem_cons_of_mem _ hc))
        simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
        omega
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons] at hTotal
    have hA : (a.filter filler).length = 1 := by omega
    have hTail' : (B.flatten.filter filler).length = B.length := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hA
    · exact ih (fun c hc => hAtMost c (List.mem_cons_of_mem _ hc)) hTail' x hx

/-- With one filler the exact weight equation leaves the two
manuscript triple kinds and fixes the total of their levels. -/
theorem filler_triple_levels (ell : ℕ) (f a b c : Kind)
    (hf : filler f=true) (ha : mainResidue a ≠ 0) (hb : mainResidue b ≠ 0) (hc : mainResidue c ≠ 0)
    (h : bundleWeight ell [f,a,b,c] = W ell) :
    ((mainResidue a=3 ∧ mainResidue b=3 ∧ mainResidue c=3) ∨
      [mainResidue a,mainResidue b,mainResidue c].Perm [2,2,5]) ∧
    ((levelOf a:ℤ)+(levelOf b:ℤ)+(levelOf c:ℤ)) =
      match f with
      | .inter k => 3*(k:ℤ)+2
      | .bottom k => 3*(k:ℤ)
      | _ => 0 := by
  have hm : mainResidue f = 0 := by cases f <;> simp_all [filler,mainResidue]
  have hs : ∀ x ∈ [f,a,b,c], x ≠ .single := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> cases x <;> simp_all [filler,mainResidue]
  have hM := residue_sum ell _ hs
  rw [h] at hM
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hm,add_zero,zero_add] at hM
  have hw : W ell%8=1 := by unfold W; omega
  have hTriple := triple_residues (residue_choices a) (residue_choices b) (residue_choices c)
    (by simpa [add_assoc,hw] using hM.symm)
  refine ⟨hTriple,?_⟩
  have hW (g : Kind) (hg : mainResidue g ≠ 0) :
      weight ell g = 8*(levelOf g:ℤ)+mainResidue g := by cases g <;> simp_all [weight,levelOf,mainResidue]
  have hR : mainResidue a+mainResidue b+mainResidue c=9 := by
    rcases hTriple with h | h
    · omega
    · simpa [add_assoc] using h.sum_eq
  simp only [bundleWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  rw [hW a ha,hW b hb,hW c hc] at h
  cases f <;> simp_all [filler,weight] <;> omega

end MMS.FG
