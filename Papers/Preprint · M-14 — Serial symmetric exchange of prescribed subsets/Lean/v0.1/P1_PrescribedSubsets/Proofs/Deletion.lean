import P1_PrescribedSubsets.Proofs.Types
import P1_PrescribedSubsets.Proofs.Extensions
/-! Mathematical soundness of the deletion rule in Appendix A.2.
The two finite certificate obligations are visible arguments, never
asserted as facts. -/
namespace BasisExchange.P1.BinaryTypes
open Set Matroid Submodule Represented Cut Serial Coordinates Minors Appendix
noncomputable section
open scoped Classical
variable {E V : Type} [AddCommGroup V] [Module F V] [Fintype E]
  [FiniteDimensional F V] {v : E → V} {A B X : Set E} {f g : E → V →ₗ[F] F}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

abbrev Family (X : Set E) := Set (Set (Pair X))
def initialFamily (X : Set E) : Family X :=
  {S | S ⊆ nonzero X ∧ S.Nonempty ∧ S.ncard ≤ 3}
def survives (R : Family X) (H : Set (Pair X)) : Prop :=
  ∀ S ⊆ H, S.Nonempty → S.ncard ≤ 3 → S ∈ R
def pool (R : Family X) (S : Set (Pair X)) : Set (Pair X) :=
  {d | d ∈ nonzero X ∧ survives R (insert d S) ∧ ¬ Chain X 4 X (insert d S)}
def bad (R : Family X) (S : Set (Pair X)) : Prop :=
  delta X ∉ span F (outer '' pool R S)
def candidate (H : Set (Pair X)) : Prop :=
  H ⊆ nonzero X ∧ delta X ∈ span F (outer '' H) ∧ ∀ D ⊆ H, ¬ Chain X 4 X D

/-- A batch may discard a set if it contains a nonempty failed test.
Singleton batches cover the asynchronous version. -/
inductive Run (X : Set E) : Family X → Prop
  | start : Run X (initialFamily X)
  | prune {R R' : Family X} : Run X R → R' ⊆ R →
      (∀ S ∈ R, S ∉ R' → ∃ T ⊆ S, T.Nonempty ∧ bad R T) → Run X R'

theorem pool_contains {R : Family X} {H S : Set (Pair X)} (h : candidate H)
    (hr : survives R H) (hs : S ⊆ H) : H ⊆ pool R S := by
  intro d hd
  have he := insert_subset hd hs
  exact ⟨h.1 hd,fun T ht => hr T (ht.trans he),h.2.2 _ he⟩

theorem deletion_sound {R : Family X} {H : Set (Pair X)} (h : candidate H)
    (run : Run X R) : survives R H := by
  induction run with
  | start => exact fun S hs hne hn => ⟨hs.trans h.1,hne,hn⟩
  | @prune R R' _ _ hstep ih =>
    intro S hs hne hn
    by_contra hn'
    obtain ⟨T,ht,_,hb⟩ := hstep S (ih S hs hne hn) hn'
    exact hb (span_mono (image_mono (pool_contains h ih (ht.trans hs))) h.2.1)

def clique (R : Family X) (H : Set (Pair X)) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ({a,b} : Set (Pair X)) ∈ R

theorem clique_of_run {R : Family X} {H : Set (Pair X)} (h : candidate H)
    (run : Run X R) : clique R H := by
  intro a ha b hb
  apply deletion_sound h run _ (insert_subset ha (singleton_subset_iff.mpr hb)) (insert_nonempty _ _)
  have he := ncard_insert_le a ({b} : Set (Pair X))
  rw [ncard_singleton] at he
  omega

theorem failure_candidate (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B)
    (h4 : X.ncard = 4) (no : ¬ OrderedExchange (VM F v) A B X) :
    candidate (support v f g A B X) :=
  ⟨inter_subset_right,support_spans hb hf hg hx,no_type_chain ha hb hf hg hx h4 no⟩

/-- A plane condition sufficient for separation. In the paper the two
planes are a permuted P0 and its orthogonal complement. Here either
plane can be specified by its submodule. -/
def fits (H : Set (Pair X)) (P Q : Submodule F (X → F)) : Prop :=
  ∀ t ∈ H, (t.1 ∈ P ∨ t.2 ∈ Q) ∧
    ∀ j : X, t.1 j ≠ 0 → t.2 j ≠ 0 → t.1 ∈ P ∧ t.2 ∈ Q

def cover (R : Family X) : Prop :=
  ∀ H ⊆ nonzero X, clique R H → delta X ∈ span F (outer '' H) →
    ∃ P Q : Submodule F (X → F), Module.finrank F P = 2 ∧ Module.finrank F Q = 2 ∧ fits H P Q

theorem fits_separates (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g) (hx : X ⊆ A \ B) (h4 : X.ncard = 4)
    {P Q : Submodule F (X → F)} (hp : Module.finrank F P = 2) (hq : Module.finrank F Q = 2)
    (ht : fits (support v f g A B X) P Q) :
    Separated (VM F v) A B X ∧ ¬ OrderedExchange (VM F v) A B X := by
  apply template_failure ha hb hf hg hx h4 P Q hp hq
  intro i hi hu hv
  exact ht (pairOf v f g X i) ⟨⟨i,hi,rfl⟩,⟨mem_univ _,hu⟩,⟨mem_univ _,hv⟩⟩

/-- Conditional only on the finite deletion and covering certificates. -/
theorem separation_of_run (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (cert : ∀ X ⊆ A \ B, X.ncard = 4 → ∃ R : Family X, Run X R ∧ cover R) :
    FailureSeparates (VM F v) A B := by
  intro X hx h4 no
  obtain ⟨f,hf⟩ := coords ha
  obtain ⟨g,hg⟩ := coords hb
  obtain ⟨R,hr,hc⟩ := cert X hx h4
  have hh := failure_candidate ha hb hf hg hx h4 no
  obtain ⟨P,Q,hp,hq,ht⟩ := hc _ hh.1 (clique_of_run hh hr) hh.2.1
  exact (fits_separates ha hb hf hg hx h4 hp hq ht).1

end
end BasisExchange.P1.BinaryTypes
