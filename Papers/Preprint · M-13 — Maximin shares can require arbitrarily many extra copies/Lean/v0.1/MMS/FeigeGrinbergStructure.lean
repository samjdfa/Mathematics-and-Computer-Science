import MMS.FeigeGrinbergShare

namespace MMS.FG

def mainResidue : Kind → ℤ
  | .A _ => 3
  | .S _ => 2
  | .L _ => 5
  | _ => 0

def levelOf : Kind → ℕ
  | .A k | .S k | .L k => k
  | _ => 0

theorem residue_choices (g : Kind) :
    mainResidue g = 0 ∨ mainResidue g = 2 ∨ mainResidue g = 3 ∨ mainResidue g = 5 := by
  cases g <;> simp [mainResidue]

theorem weight_mod (ell : ℕ) (g : Kind) (h : g ≠ .single) :
    weight ell g % 8 = mainResidue g := by
  cases g <;> simp [weight,mainResidue,W] at * <;> omega

theorem triple_residues {a b c : ℤ}
    (ha : a=0 ∨ a=2 ∨ a=3 ∨ a=5)
    (hb : b=0 ∨ b=2 ∨ b=3 ∨ b=5)
    (hc : c=0 ∨ c=2 ∨ c=3 ∨ c=5)
    (hm : (a+b+c)%8=1) :
    (a=3 ∧ b=3 ∧ c=3) ∨ [a,b,c].Perm [2,2,5] := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num at hm ⊢ <;> decide

private theorem support_level (ell b Δ : ℕ) (g : Original ell b Δ)
    (h : mainResidue g.1 ≠ 0) :
    levelOf g.1 ≤ ell := by
  obtain ⟨g,t⟩ := g
  have ht := t.isLt
  cases g with
  | A k | S k | L k =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      by_contra h
      have hn : ¬ k+1 ≤ ell := h
      simp [supply,hn] at ht
  | _ => simp [mainResidue] at h

private theorem supported_main_le (ell b Δ : ℕ) (g : Original ell b Δ)
    (h : mainResidue g.1 ≠ 0) : weight ell g.1 ≤ 8*(ell:ℤ)+5 := by
  have hLevel := support_level ell b Δ g h
  cases he : g.1 <;> simp_all [levelOf,weight,mainResidue] <;> omega

/-- A bundle with weight W and no full-share singleton has at least
four original goods. A triple with the correct residue must consist
solely of main goods, whose weights are strictly too small. -/
theorem minimum_weight_bundle_size (ell b Δ : ℕ) (B : List (Original ell b Δ))
    (hSingle : ∀ g ∈ B, g.1 ≠ .single)
    (hMass : (B.map (fun g => weight ell g.1)).sum = W ell) : 4 ≤ B.length := by
  cases B with
  | nil => simp [W] at hMass; omega
  | cons a B =>
    cases B with
    | nil =>
      have ha := weight_mod ell a.1 (hSingle a (by simp))
      have hr := residue_choices a.1
      simp at hMass
      rw [hMass] at ha
      have hw : W ell % 8 = 1 := by unfold W; omega
      omega
    | cons b B =>
      cases B with
      | nil =>
        have ha := weight_mod ell a.1 (hSingle a (by simp))
        have hb := weight_mod ell b.1 (hSingle b (by simp))
        have hr : (mainResidue a.1+mainResidue b.1+0)%8=1 := by
          rw [← ha,← hb,add_zero,← Int.add_emod,show weight ell a.1+weight ell b.1 = W ell by simpa using hMass]
          unfold W
          omega
        rcases triple_residues (residue_choices a.1) (residue_choices b.1) (Or.inl rfl) hr with h | h
        · omega
        · have hmem := h.mem_iff.mp (show (0:ℤ) ∈ [mainResidue a.1,mainResidue b.1,0] by simp)
          simp at hmem
      | cons c B =>
        cases B with
        | nil =>
          have ha := weight_mod ell a.1 (hSingle a (by simp))
          have hb := weight_mod ell b.1 (hSingle b (by simp))
          have hc := weight_mod ell c.1 (hSingle c (by simp))
          have hr : (mainResidue a.1+mainResidue b.1+mainResidue c.1)%8=1 := by
            rw [← ha,← hb,← hc,← Int.add_emod,← Int.add_emod]
            rw [show weight ell a.1+weight ell b.1+weight ell c.1 = W ell by
              simpa [add_assoc] using hMass]
            unfold W
            omega
          have hn : mainResidue a.1 ≠ 0 ∧ mainResidue b.1 ≠ 0 ∧ mainResidue c.1 ≠ 0 := by
            rcases triple_residues (residue_choices a.1) (residue_choices b.1) (residue_choices c.1) hr with h | h
            · omega
            · refine ⟨?_,?_,?_⟩ <;> intro he
              · have h' := h.mem_iff.mp (show mainResidue a.1 ∈ [mainResidue a.1,mainResidue b.1,mainResidue c.1] by simp)
                rw [he] at h'
                simp at h'
              · have h' := h.mem_iff.mp (show mainResidue b.1 ∈ [mainResidue a.1,mainResidue b.1,mainResidue c.1] by simp)
                rw [he] at h'
                simp at h'
              · have h' := h.mem_iff.mp (show mainResidue c.1 ∈ [mainResidue a.1,mainResidue b.1,mainResidue c.1] by simp)
                rw [he] at h'
                simp at h'
          have hA := supported_main_le _ _ _ a hn.1
          have hB := supported_main_le _ _ _ b hn.2.1
          have hC := supported_main_le _ _ _ c hn.2.2
          simp [W] at hMass
          omega
        | cons e rest => simp

/-- The exact integral convexity certificate for the levels of a
main triple. Equality forces each level to be k or k+1. -/
theorem level_square_certificate (k a b c : ℤ) :
    (2*k+1)*(a+b+c)-3*k*(k+1) ≤ a^2+b^2+c^2 ∧
      (a^2+b^2+c^2 = (2*k+1)*(a+b+c)-3*k*(k+1) ↔
        (a=k ∨ a=k+1) ∧ (b=k ∨ b=k+1) ∧ (c=k ∨ c=k+1)) := by
  have h (x : ℤ) : 0 ≤ (x-k)*(x-k-1) := by
    by_cases hx : x ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hA := h a
  have hB := h b
  have hC := h c
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro hEq
    have he : (a-k)*(a-k-1) + (b-k)*(b-k-1) + (c-k)*(c-k-1) = 0 := by nlinarith
    have h₁ : (a-k)*(a-k-1)=0 := by omega
    have h₂ : (b-k)*(b-k-1)=0 := by omega
    have h₃ : (c-k)*(c-k-1)=0 := by omega
    exact ⟨by rcases mul_eq_zero.mp h₁ with ha|ha <;> omega,
      by rcases mul_eq_zero.mp h₂ with hb|hb <;> omega,
      by rcases mul_eq_zero.mp h₃ with hc|hc <;> omega⟩
  · rintro ⟨rfl | rfl,rfl | rfl,rfl | rfl⟩ <;> ring

theorem bottom_square_equality (k a b c : ℤ) (hs : a+b+c=3*k)
    (h : a^2+b^2+c^2 = 3*k^2) : a=k ∧ b=k ∧ c=k := by
  obtain ⟨ha,hb,hc⟩ := (level_square_certificate k a b c).2.mp (by rw [hs,h]; ring)
  omega

theorem intermediate_square_equality (k a b c : ℤ) (hs : a+b+c=3*k+2)
    (h : a^2+b^2+c^2 = k^2+2*(k+1)^2) :
    [a,b,c].Perm [k,k+1,k+1] := by
  obtain ⟨ha,hb,hc⟩ := (level_square_certificate k a b c).2.mp (by rw [hs,h]; ring)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    try omega
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)

end MMS.FG
