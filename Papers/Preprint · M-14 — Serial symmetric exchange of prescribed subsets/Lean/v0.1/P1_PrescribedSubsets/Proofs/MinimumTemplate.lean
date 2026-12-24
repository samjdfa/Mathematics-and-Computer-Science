import P1_PrescribedSubsets.Proofs.AppendixConsequences

/-! A spanning template support needs at least eight distinct types.
This lower bound uses the identity directly rather than subset counts. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule
open scoped Classical

private def p₃ : Type4 := (e 2,v12)
private def p₄ : Type4 := (e 3,v12)
private def g₄ : Type4 := (u123,e 3)

private def inside (p : Type4) : Prop :=
  (p.1 = u34 ∨ p.1 = u124 ∨ p.1 = u123) ∧
    (p.2 = v12 ∨ p.2 = v134 ∨ p.2 = v234)

private def takeLeft134 : Entries →ₗ[F] F :=
  LinearMap.proj (0,0) + LinearMap.proj (2,0) + LinearMap.proj (3,0)

private def takeRight34 : Entries →ₗ[F] F :=
  LinearMap.proj (2,2) + LinearMap.proj (2,3)

private def cutColumn : Entries →ₗ[F] Coord4 :=
  LinearMap.pi (fun i => LinearMap.proj (i,2)) -
    (LinearMap.proj (0,1) + LinearMap.proj (1,1)).smulRight (e 0) -
    (LinearMap.proj (0,0) + LinearMap.proj (1,0)).smulRight (e 1) -
    (LinearMap.proj (3,2) + LinearMap.proj (3,3)).smulRight u124

private theorem cutColumn_identity : cutColumn identity = u34 := by
  funext i
  fin_cases i <;> rfl

private theorem find_in_span {H : Set Type4} (hI : identity ∈ span F (entry '' H))
    (φ : Entries →ₗ[F] F) (hφ : φ identity ≠ 0) :
    ∃ p ∈ H, φ (entry p) ≠ 0 := by
  by_contra! h
  have hle : span F (entry '' H) ≤ LinearMap.ker φ := by
    apply span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  exact hφ (hle hI)

private theorem template_extra_tests {p : Type4} (hp : p ∈ template) :
    (takeLeft134 (entry p) ≠ 0 → p = p₃ ∨ p = p₄) ∧
    (takeRight34 (entry p) ≠ 0 → p = g₄) ∧
    ∀ j : Fin 4, cutColumn (entry p) j ≠ 0 → inside p ∧ p.1 j ≠ 0 := by
  simp only [template,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;> constructor
  all_goals
    try
      first
      | decide
      | simp [takeLeft134,entry,p₁,p₂,p₃,p₄,f₁,f₂,g₃,g₄,e,u34,u124,u123,v12,v134,v234,
          show (1 : F)+1=0 by decide]
    try constructor
  all_goals
    try
      first
      | decide
      | simp [takeRight34,entry,p₁,p₂,p₃,p₄,f₁,f₂,g₃,g₄,e,u34,u124,u123,v12,v134,v234,
          show (1 : F)+1=0 by decide]
  all_goals
    intro j
    fin_cases j <;> decide

private theorem some_other_inside {H : Set Type4} (ht : ∀ p ∈ H, p ∈ template)
    (hI : identity ∈ span F (entry '' H))
    {d : Type4} (hu : d.1 = u123 ∨ d.1 = u124) :
    ∃ w ∈ H, inside w ∧ w ≠ d := by
  obtain ⟨j,hj,hz⟩ : ∃ j : Fin 4, u34 j ≠ 0 ∧ d.1 j = 0 := by
    rcases hu with hu | hu
    · exact ⟨3,by decide,by rw [hu]; rfl⟩
    · exact ⟨2,by decide,by rw [hu]; rfl⟩
  let φ := (LinearMap.proj j).comp cutColumn
  have hφ : φ identity ≠ 0 := by
    change cutColumn identity j ≠ 0
    rwa [cutColumn_identity]
  obtain ⟨w,hw,hww⟩ := find_in_span hI φ hφ
  have htest := (template_extra_tests (ht w hw)).2.2 j hww
  exact ⟨w,hw,htest.1,fun he => htest.2 (he.symm ▸ hz)⟩

/-- The template condition forces the rank-eight lower bound even
before the finer enumeration by cardinality. -/
theorem template_support_card_ge_eight {H : Set Type4}
    (ht : ∀ p ∈ H, p ∈ template) (hI : identity ∈ span F (entry '' H)) :
    8 ≤ H.ncard := by
  obtain ⟨h₁,h₂,hf,h₃,d,hd,hdu,hdv⟩ := forced_types ht hI
  obtain ⟨v,hv,hv'⟩ := find_in_span hI takeLeft134 (by decide)
  have hv'' := (template_extra_tests (ht v hv)).1 hv'
  obtain ⟨g,hg,hg'⟩ := find_in_span hI takeRight34 (by decide)
  rw [(template_extra_tests (ht g hg)).2.1 hg'] at hg
  obtain ⟨w,hw,hwinside,hwd⟩ := some_other_inside ht hI hdu
  have hdinside : inside d := ⟨hdu.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h)),
    hdv.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  have hfin : H.Finite := (template.toFinset.finite_toSet).subset (by simpa using ht)
  have conclude {O : Finset Type4} (hO : O.card = 6) (hOH : (↑O : Set Type4) ⊆ H)
      (hOutside : ∀ q ∈ O, ¬ inside q) : 8 ≤ H.ncard := by
    have hdn : d ∉ O := fun hm => hOutside d hm hdinside
    have hwn : w ∉ insert d O := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwd h
      · exact hOutside w h hwinside
    have hbig : (↑(insert w (insert d O)) : Set Type4) ⊆ H := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hw
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hd
        · exact hOH hx
    have hcard := ncard_le_ncard hbig hfin
    simpa [Finset.card_insert_of_notMem, hwn, hdn, hO] using hcard
  rcases hv'' with rfl | rfl <;> rcases hf with hf | hf
  · apply conclude (O := {p₁,p₂,p₃,f₁,g₃,g₄}) (by decide)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · apply conclude (O := {p₁,p₂,p₃,f₂,g₃,g₄}) (by decide)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · apply conclude (O := {p₁,p₂,p₄,f₁,g₃,g₄}) (by decide)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · apply conclude (O := {p₁,p₂,p₄,f₂,g₃,g₄}) (by decide)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end BasisExchange.P1.BinaryTypes.FiveTrades
