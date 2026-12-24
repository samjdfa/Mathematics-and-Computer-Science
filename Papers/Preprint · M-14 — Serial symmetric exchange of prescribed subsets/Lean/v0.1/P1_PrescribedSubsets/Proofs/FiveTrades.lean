import P1_PrescribedSubsets.Proofs.Deletion
import P1_PrescribedSubsets.Proofs.Walk

/-! The forced types and the returned-partner step in Appendix A's five trades. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule
open scoped Classical

abbrev Coord4 := Fin 4 → F
abbrev Type4 := Coord4 × Coord4
abbrev Entries := (Fin 4 × Fin 4) → F

def u34 : Coord4 := ![0, 0, 1, 1]
def u124 : Coord4 := ![1, 1, 0, 1]
def u123 : Coord4 := ![1, 1, 1, 0]
def v12 : Coord4 := ![1, 1, 0, 0]
def v134 : Coord4 := ![1, 0, 1, 1]
def v234 : Coord4 := ![0, 1, 1, 1]
def e (i : Fin 4) : Coord4 := fun j => if j = i then 1 else 0

def p₁ : Type4 := (e 0, v234)
def p₂ : Type4 := (e 1, v134)
def f₁ : Type4 := (u34, e 0)
def f₂ : Type4 := (u34, e 1)
def g₃ : Type4 := (u124, e 2)

def template : List Type4 :=
  ([u34, u124, u123].flatMap fun u => [v12, v134, v234].map fun v => (u, v)) ++
    [p₁, p₂, (e 2, v12), (e 3, v12), f₁, f₂, g₃, (u123, e 3)]

def entry (p : Type4) : Entries := fun ij => p.1 ij.1 * p.2 ij.2
def identity : Entries := fun ij => if ij.1 = ij.2 then 1 else 0

private def left12 (j : Fin 4) : Entries →ₗ[F] F :=
  LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (0, j) + LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (1, j)

private def right34 (i : Fin 4) : Entries →ₗ[F] F :=
  LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (i, 2) + LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (i, 3)

private def right124 (i : Fin 4) : Entries →ₗ[F] F :=
  LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (i, 0) + LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (i, 1) + LinearMap.proj (R := F) (φ := fun _ : Fin 4 × Fin 4 => F) (i, 3)

private def diagonalOne (p : Type4) : Prop :=
  (p.1 = u123 ∨ p.1 = u124) ∧ (p.2 = v12 ∨ p.2 = v134)

-- The contractions are evaluated on the seventeen entries in the template.
private theorem template_tests :
    ∀ p ∈ template,
      (left12 1 (entry p) ≠ 0 → p = p₁) ∧
      (left12 0 (entry p) ≠ 0 → p = p₂) ∧
      (right34 3 (entry p) ≠ 0 → p = g₃) ∧
      (right124 3 (entry p) ≠ 0 → p = f₁ ∨ p = f₂) ∧
      (entry p (0, 0) ≠ 0 → diagonalOne p) := by
  intro p hp
  simp only [template, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;>
    simp [left12, right34, right124, entry, diagonalOne, p₁, p₂, f₁, f₂, g₃,
      u34, u124, u123, v12, v134, v234, e, show (1 : F) + 1 = 0 by decide]

private theorem exists_detected {H : Set Type4} (hI : identity ∈ span F (entry '' H))
    (φ : Entries →ₗ[F] F) (hφ : φ identity ≠ 0) :
    ∃ p ∈ H, φ (entry p) ≠ 0 := by
  by_contra! h
  have hspan : span F (entry '' H) ≤ LinearMap.ker φ := by
    refine span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    exact LinearMap.mem_ker.mpr (h p hp)
  exact hφ (LinearMap.mem_ker.mp (hspan hI))

/-- The diagonal test gives a first partner, while the other four tests
give the types that will survive at the endpoint. -/
theorem forced_types {H : Set Type4} (ht : ∀ p ∈ H, p ∈ template)
    (hI : identity ∈ span F (entry '' H)) :
    p₁ ∈ H ∧ p₂ ∈ H ∧ (f₁ ∈ H ∨ f₂ ∈ H) ∧ g₃ ∈ H ∧
      ∃ d ∈ H, (d.1 = u123 ∨ d.1 = u124) ∧ (d.2 = v12 ∨ d.2 = v134) := by
  obtain ⟨a, ha, h₁⟩ := exists_detected hI (left12 1) (by decide)
  obtain ⟨b, hb, h₂⟩ := exists_detected hI (left12 0) (by decide)
  obtain ⟨c, hc, h₃⟩ := exists_detected hI (right34 3) (by decide)
  obtain ⟨f, hf, h₄⟩ := exists_detected hI (right124 3) (by decide)
  obtain ⟨d, hd, h₅⟩ := exists_detected hI (LinearMap.proj (0, 0)) (by decide)
  rw [(template_tests a (ht a ha)).1 h₁] at ha
  rw [(template_tests b (ht b hb)).2.1 h₂] at hb
  rw [(template_tests c (ht c hc)).2.2.1 h₃] at hc
  refine ⟨ha, hb, ?_, hc, d, hd, (template_tests d (ht d hd)).2.2.2.2 h₅⟩
  rcases (template_tests f (ht f hf)).2.2.2.1 h₄ with h | h
  · exact Or.inl (h ▸ hf)
  · exact Or.inr (h ▸ hf)

end BasisExchange.P1.BinaryTypes.FiveTrades

namespace BasisExchange.P1.Serial

open Set Matroid

/-- Replace a currently held partner while keeping the transferred set fixed. -/
theorem Walk.replace_partner {E : Type} {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    {d b : E} (hP : P ⊆ A \ B) (hQ : Q ⊆ B \ A)
    (hd : d ∈ Q) (hb : b ∈ B \ A) (hfresh : b ∉ Q)
    (w : Walk M A B n ((A \ P) ∪ Q) ((B \ Q) ∪ P))
    (hg : Good M A B P (insert b (Q \ {d}))) :
    Walk M A B (n + 1) ((A \ P) ∪ insert b (Q \ {d}))
      ((B \ insert b (Q \ {d})) ∪ P) := by
  have hdB := hQ hd
  have hdP : d ∉ P := fun h => hdB.2 (hP h).1
  have hbP : b ∉ P := fun h => hb.2 (hP h).1
  have hbd : b ≠ d := fun h => hfresh (h.symm ▸ hd)
  refine Walk.step (a := d) (b := b) w ?_ ?_ ?_ ?_ hg.1 hg.2
  · exact ⟨Or.inr hd, fun h => h.elim (fun h => h.2 hd) hdP⟩
  · exact ⟨Or.inl ⟨hb.1, hfresh⟩, fun h => h.elim (fun h => hb.2 h.1) hfresh⟩
  · ext i
    simp only [mem_union, mem_diff, mem_insert_iff, mem_singleton_iff]
    by_cases h : i = d
    · subst i
      simp [hdB.2, hbd.symm]
    · simp [h]
      tauto
  · ext i
    simp only [mem_union, mem_diff, mem_insert_iff, mem_singleton_iff]
    by_cases h : i = d
    · subst i
      simp [hdB.1, hbd.symm]
    · by_cases j : i = b
      · subst i
        simp [hbd, hbP]
      · simp [h, j]

end BasisExchange.P1.Serial
