import P1_PrescribedSubsets.Proofs.Triples

/-! §3: the direct rank-two analysis for an excluded first partner in rank three.
This file proves the combinatorial covering step independently of
Edmonds' general matroid intersection theorem. -/
namespace BasisExchange.P1.Triples.Geometry
open Set
variable {E : Type} (D : Geometry E)

def PairNonloop (s : Bool) (d x : E) : Prop := ∃ a, D.T s d x a

theorem excluded_pair_cover {B : Set E} {d b : E}
    (hb : b ∈ B) (hd : ¬ D.Final B d) (hdB : d ∈ B)
    (h₁ : D.PairNonloop false d b) (h₂ : D.PairNonloop true d b) :
    (∀ u ∈ B, ¬ D.PairNonloop false d u ∨ ¬ D.T true d b u) ∨
    (∀ u ∈ B, ¬ D.PairNonloop true d u ∨ ¬ D.T false d b u) := by
  classical
  by_cases h : ∀ u ∈ B, ¬ D.PairNonloop false d u ∨ ¬ D.T true d b u
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨u,hu,⟨a,ha⟩,hbu⟩ := h
    have nbu : ¬ D.T false d b u := fun h => hd ⟨hdB,b,u,hb,hu,h,hbu⟩
    obtain ⟨a₁,ha₁⟩ := h₁
    obtain ⟨a₂,ha₂⟩ := h₂
    have p := D.parallel_of_dependent ha₁ ha nbu
    intro v hv
    by_cases hnv : D.PairNonloop true d v
    · right
      intro hbv
      obtain ⟨a₃,ha₃⟩ := hnv
      have nbv : ¬ D.T true d b v := fun h => hd ⟨hdB,b,v,hb,hv,hbv,h⟩
      have q := D.parallel_of_dependent ha₂ ha₃ nbv
      have huv₁ := (p v).1 hbv
      have huv₂ := (D.flip true d v u).1 ((q u).1 hbu)
      exact hd ⟨hdB,u,v,hu,hv,huv₁,huv₂⟩
    · exact Or.inl hnv

/-- Two bases of size two on a common three-label endpoint must share a
label. This supplies a common nonloop after contraction by the excluded
label, given the two individual extension properties. -/
theorem common_nonloop {B : Set E} {d u v w : E}
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (h₁ : D.T false d u v ∨ D.T false d u w ∨ D.T false d v w)
    (h₂ : D.T true d u v ∨ D.T true d u w ∨ D.T true d v w) :
    ∃ b ∈ B, D.PairNonloop false d b ∧ D.PairNonloop true d b := by
  rcases h₁ with f | f | f <;> rcases h₂ with t | t | t
  all_goals first
    | exact ⟨u,hu,⟨_,f⟩,⟨_,t⟩⟩
    | exact ⟨v,hv,⟨_,(D.flip false _ _ _).1 f⟩,⟨_,t⟩⟩
    | exact ⟨v,hv,⟨_,f⟩,⟨_,(D.flip true _ _ _).1 t⟩⟩
    | exact ⟨v,hv,⟨_,f⟩,⟨_,t⟩⟩
    | exact ⟨w,hw,⟨_,(D.flip false _ _ _).1 f⟩,⟨_,(D.flip true _ _ _).1 t⟩⟩

end BasisExchange.P1.Triples.Geometry
