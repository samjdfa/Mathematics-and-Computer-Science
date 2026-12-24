import P1_PrescribedSubsets.Proofs.Serial
import Mathlib.Data.Matroid.Sum
import Mathlib.Data.Matroid.IndepAxioms

/-! A serial exchange written as a sequence of prefixes of exchanged labels.
The length and distinctness conditions are consequences of the constructors. -/
namespace BasisExchange.P1.Serial
open Set Matroid
variable {E : Type}
set_option maxHeartbeats 1500000

def Good (M : Matroid E) (A B P Q : Set E) : Prop :=
  M.IsBase ((A \ P) ∪ Q) ∧ M.IsBase ((B \ Q) ∪ P)

inductive Path (M : Matroid E) (A B : Set E) : ℕ → Set E → Set E → Prop
  | start : Path M A B 0 ∅ ∅
  | step {n P Q a b} : Path M A B n P Q →
      a ∈ A \ B → a ∉ P → b ∈ B \ A → b ∉ Q →
      Good M A B (insert a P) (insert b Q) →
      Path M A B (n+1) (insert a P) (insert b Q)

/-- Definition 1.1: every prefix is a pair of bases, each outgoing label
and each incoming label is fresh, and the prescribed set is exhausted. -/
def SerialExchange (M : Matroid E) (A B X : Set E) : Prop :=
  ∃ Y, Path M A B X.ncard X Y

theorem path_subsets {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    (h : Path M A B n P Q) : P ⊆ A \ B ∧ Q ⊆ B \ A := by
  induction h with
  | start => simp
  | step _ ha _ hb _ _ ih => exact ⟨insert_subset ha ih.1,insert_subset hb ih.2⟩

theorem path_cards {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    (h : Path M A B n P Q) : P.Finite ∧ Q.Finite ∧ P.ncard = n ∧ Q.ncard = n := by
  induction h with
  | start => simp
  | step _ _ ha _ hb _ ih =>
    exact ⟨ih.1.insert _,ih.2.1.insert _,
      by rw [ncard_insert_of_not_mem ha ih.1,ih.2.2.1],
      by rw [ncard_insert_of_not_mem hb ih.2.1,ih.2.2.2]⟩

theorem path_good {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    (hA : M.IsBase A) (hB : M.IsBase B) (h : Path M A B n P Q) :
    Good M A B P Q := by
  cases h with
  | start => simpa [Good] using And.intro hA hB
  | step _ _ _ _ _ hg => exact hg

theorem serial_triple {M : Matroid E} {A B X : Set E}
    (hX : X ⊆ A \ B) (h3 : X.ncard = 3)
    (h : Triples.SerialTriple M A B X) : SerialExchange M A B X := by
  obtain ⟨x,y,z,i,d,e,⟨hXeq,hxy,hxz,hyz⟩,hi,hd,he,hid,hie,hde,h1,h2,h3a,h3b,h4a,h4b⟩ := h
  have hx : x ∈ A \ B := hX (by rw [hXeq]; simp)
  have hy : y ∈ A \ B := hX (by rw [hXeq]; simp)
  have hz : z ∈ A \ B := hX (by rw [hXeq]; simp)
  have p1 : Path M A B 1 {x} {i} :=
    by
      have hg : Good M A B (insert x ∅) (insert i ∅) := by simpa [Good] using And.intro h1 h2
      simpa using Path.step Path.start hx (by simp) hi (by simp) hg
  have p2 : Path M A B 2 {x,y} {i,d} := by
    have hg : Good M A B {x,y} {i,d} := ⟨h3a,h3b⟩
    have eq1 : insert y ({x} : Set E) = {x,y} := by ext t; simp; tauto
    have eq2 : insert d ({i} : Set E) = {i,d} := by ext t; simp; tauto
    rw [← eq1,← eq2] at hg ⊢
    exact Path.step p1 hy (by simpa using hxy.symm) hd (by simpa using hid.symm) hg
  have p3 : Path M A B 3 {x,y,z} {i,d,e} := by
    have eq1 : insert z ({x,y} : Set E) = {x,y,z} := by ext t; simp; tauto
    have eq2 : insert e ({i,d} : Set E) = {i,d,e} := by ext t; simp; tauto
    rw [← eq1,← eq2]
    apply Path.step p2 hz (by simp [hxz.symm,hyz.symm]) he (by simp [hie.symm,hde.symm])
    rw [eq1,eq2]
    exact ⟨h4a,h4b⟩
  exact ⟨{i,d,e},by rw [h3,hXeq]; exact p3⟩

theorem serial_empty {M : Matroid E} {A B : Set E} : SerialExchange M A B ∅ :=
  ⟨∅,by simpa using (Path.start : Path M A B 0 ∅ ∅)⟩

theorem serial_single {M : Matroid E} {A B : Set E} {a : E}
    (hA : M.IsBase A) (hB : M.IsBase B) (ha : a ∈ A \ B) :
    SerialExchange M A B {a} := by
  obtain ⟨b,hb,h1,h2⟩ := Triples.symmetric_exchange hA hB ha
  refine ⟨{b},?_⟩
  rw [ncard_singleton]
  have hg : Good M A B (insert a ∅) (insert b ∅) := by
    simpa [Good,union_singleton] using And.intro h1 h2
  simpa using Path.step Path.start ha (by simp) hb (by simp) hg

/-- Project a legal prefix of exchanges in a direct sum onto its first summand. -/
theorem sum_good_left {D : Type} {M : Matroid E} {N : Matroid D}
    {A B P Q : Set (E ⊕ D)}
    (h : Good (M.sum N) A B P Q) :
    Good M (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' B) (Sum.inl ⁻¹' P) (Sum.inl ⁻¹' Q) := by
  exact ⟨(sum_isBase_iff.mp h.1).1,(sum_isBase_iff.mp h.2).1⟩

theorem preimage_insert_left {D : Type} (P : Set (E ⊕ D)) (a : E) :
    Sum.inl ⁻¹' insert (Sum.inl a) P = insert a (Sum.inl ⁻¹' P) := by
  ext t; simp

theorem preimage_insert_right {D : Type} (P : Set (E ⊕ D)) (b : D) :
    Sum.inl ⁻¹' insert (Sum.inr b) P = Sum.inl ⁻¹' P := by
  ext t; simp

/-- A fresh outgoing label and a fresh incoming label must belong to the
same summand: otherwise one projected base would strictly contain another. -/
theorem sum_path_project {D : Type} {M : Matroid E} {N : Matroid D}
    {A B P Q : Set (E ⊕ D)} {n : ℕ}
    (hA : (M.sum N).IsBase A) (hB : (M.sum N).IsBase B)
    (h : Path (M.sum N) A B n P Q) :
    ∃ m, Path M (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' B) m
      (Sum.inl ⁻¹' P) (Sum.inl ⁻¹' Q) := by
  induction h with
  | start => exact ⟨0,Path.start⟩
  | @step n P Q a b hp ha haf hb hbf hg ih =>
    obtain ⟨m,hm⟩ := ih
    have old := sum_good_left (path_good hA hB hp)
    have new := sum_good_left hg
    have hsub := path_subsets hp
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        rw [preimage_insert_left,preimage_insert_left] at new ⊢
        exact ⟨m+1,Path.step hm ha haf hb hbf new⟩
      | inr b =>
        rw [preimage_insert_left,preimage_insert_right] at new ⊢
        exfalso
        have hle : ((Sum.inl ⁻¹' A) \ insert a (Sum.inl ⁻¹' P)) ∪ (Sum.inl ⁻¹' Q) ⊆
            ((Sum.inl ⁻¹' A) \ (Sum.inl ⁻¹' P)) ∪ (Sum.inl ⁻¹' Q) := by
          intro t ht; exact ht.elim (fun h => Or.inl ⟨h.1,fun k => h.2 (mem_insert_of_mem _ k)⟩) Or.inr
        have heq := new.1.eq_of_subset_isBase old.1 hle
        have hx : a ∈ ((Sum.inl ⁻¹' A) \ (Sum.inl ⁻¹' P)) ∪ (Sum.inl ⁻¹' Q) :=
          Or.inl ⟨ha.1,haf⟩
        rw [← heq] at hx
        rcases hx with hx | hx
        · exact hx.2 (by simp)
        · exact ha.2 ((hsub.2 hx).1)
    | inr a =>
      cases b with
      | inl b =>
        rw [preimage_insert_right,preimage_insert_left] at new ⊢
        exfalso
        have hle : ((Sum.inl ⁻¹' B) \ insert b (Sum.inl ⁻¹' Q)) ∪ (Sum.inl ⁻¹' P) ⊆
            ((Sum.inl ⁻¹' B) \ (Sum.inl ⁻¹' Q)) ∪ (Sum.inl ⁻¹' P) := by
          intro t ht; exact ht.elim (fun h => Or.inl ⟨h.1,fun k => h.2 (mem_insert_of_mem _ k)⟩) Or.inr
        have heq := new.2.eq_of_subset_isBase old.2 hle
        have hx : b ∈ ((Sum.inl ⁻¹' B) \ (Sum.inl ⁻¹' Q)) ∪ (Sum.inl ⁻¹' P) :=
          Or.inl ⟨hb.1,hbf⟩
        rw [← heq] at hx
        rcases hx with hx | hx
        · exact hx.2 (by simp)
        · exact hb.2 ((hsub.1 hx).1)
      | inr b =>
        rw [preimage_insert_right,preimage_insert_right]
        exact ⟨m,hm⟩

theorem sum_serial_project {D : Type} {M : Matroid E} {N : Matroid D}
    {A B X : Set (E ⊕ D)}
    (hA : (M.sum N).IsBase A) (hB : (M.sum N).IsBase B)
    (h : SerialExchange (M.sum N) A B X) :
    SerialExchange M (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' B) (Sum.inl ⁻¹' X) := by
  obtain ⟨Y,hY⟩ := h
  obtain ⟨m,hm⟩ := sum_path_project hA hB hY
  exact ⟨_,(path_cards hm).2.2.1.symm ▸ hm⟩

end BasisExchange.P1.Serial
