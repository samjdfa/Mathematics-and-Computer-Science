import SmoothEntropyRelease.RankCDFExtrema

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I]

def prefixHits {M : ℕ} (draw : I → Fin M) (j : ℕ) : ℕ :=
  ((univ : Finset I).filter fun i => (draw i).val < j).card

def rankBridgeCount (I : Type*) [Fintype I] (M : ℕ) (allow : ℕ → ℕ → Prop) : ℕ :=
  Fintype.card {draw : I → Fin M // ∀ j ≤ M, allow j (prefixHits draw j)}

def largestBucket {M : ℕ} (draw : I → Fin (M+1)) : Finset I :=
  univ.filter fun i => draw i = Fin.last M

def adjoinLargest {M : ℕ} (A : Finset I) (f : {i : I // i ∉ A} → Fin M) : I → Fin (M+1) :=
  fun i => if h : i ∈ A then Fin.last M else (f ⟨i,h⟩).castSucc

theorem largestBucket_adjoin {M : ℕ} (A : Finset I) (f : {i : I // i ∉ A} → Fin M) :
    largestBucket (adjoinLargest A f) = A := by
  ext i
  by_cases hi : i ∈ A
  · simp [largestBucket,adjoinLargest,hi]
  · have hn : (f ⟨i,hi⟩).castSucc ≠ Fin.last M := by
      intro h
      have hh := congrArg Fin.val h
      have hf := (f ⟨i,hi⟩).isLt
      exact (ne_of_lt hf) hh
    simp [largestBucket,adjoinLargest,hi,hn]

def withoutLargest {M : ℕ} (draw : I → Fin (M+1)) (A : Finset I)
    (hA : largestBucket draw = A) : {i : I // i ∉ A} → Fin M :=
  fun i => ⟨(draw i.val).val,by
    have hi := (draw i.val).isLt
    by_contra! hh
    have he : draw i.val = Fin.last M := Fin.ext (by omega)
    exact i.property (hA ▸ mem_filter.mpr ⟨mem_univ _,he⟩)⟩

theorem restoreLargest {M : ℕ} (draw : I → Fin (M+1)) (A : Finset I)
    (hA : largestBucket draw = A) :
    adjoinLargest A (withoutLargest draw A hA) = draw := by
  funext i
  by_cases hi : i ∈ A
  · exact (if_pos hi).trans (mem_filter.mp (hA.symm ▸ hi)).2.symm
  · exact if_neg hi

theorem prefixHits_adjoin {M : ℕ} (A : Finset I) (f : {i : I // i ∉ A} → Fin M)
    {j : ℕ} (hj : j ≤ M) : prefixHits (adjoinLargest A f) j = prefixHits f j := by
  let e : {i : I // i ∉ A} ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have h :
      (univ.filter fun i : {i : I // i ∉ A} => (f i).val < j).map e =
      (univ : Finset I).filter fun i => (adjoinLargest A f i).val < j := by
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and,e,Function.Embedding.coeFn_mk]
    by_cases hi : i ∈ A
    · refine ⟨fun ⟨a,ha,he⟩ => (a.property (he.symm ▸ hi)).elim,?_⟩
      simp [adjoinLargest,hi,not_lt_of_ge hj]
    · simp only [adjoinLargest,dif_neg hi,Fin.val_castSucc]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ha
      · intro h
        exact ⟨⟨i,hi⟩,h,rfl⟩
  unfold prefixHits
  rw [← h,card_map]

theorem prefixHits_end {M : ℕ} (f : I → Fin M) : prefixHits f M = Fintype.card I := by
  simp [prefixHits,Fin.isLt]

/-- Exact finite counting recurrence for the rank-band event. The
largest bucket can be any subset of sample positions. Conditional
on its positions, the shorter bridge is evaluated on precisely the
remaining sample indices. -/
theorem rankBridgeCount_succ (I : Type*) [Fintype I] (M : ℕ) (allow : ℕ → ℕ → Prop) :
    rankBridgeCount I (M+1) allow =
      if allow (M+1) (Fintype.card I) then
        ∑ A : Finset I, rankBridgeCount {i : I // i ∉ A} M allow
      else 0 := by
  classical
  by_cases hEnd : allow (M+1) (Fintype.card I)
  · rw [if_pos hEnd]
    let e :
        {draw : I → Fin (M+1) // ∀ j ≤ M+1, allow j (prefixHits draw j)} ≃
          Σ A : Finset I,
            {f : {i : I // i ∉ A} → Fin M // ∀ j ≤ M, allow j (prefixHits f j)} :=
      { toFun := fun draw =>
          let A := largestBucket draw.val
          let f := withoutLargest draw.val A rfl
          ⟨A,⟨f,fun j hj => by
            rw [← prefixHits_adjoin A f hj,restoreLargest _ _ rfl]
            exact draw.property j (by omega)⟩⟩
        invFun := fun p =>
          ⟨adjoinLargest p.1 p.2.val,fun j hj => by
            by_cases he : j = M+1
            · subst j
              rwa [prefixHits_end]
            · have hj' : j ≤ M := by omega
              rw [prefixHits_adjoin _ _ hj']
              exact p.2.property j hj'⟩
        left_inv := by
          intro draw
          exact Subtype.ext (restoreLargest draw.val (largestBucket draw.val) rfl)
        right_inv := by
          rintro ⟨A,f⟩
          have hA := largestBucket_adjoin A f.val
          refine Sigma.ext hA ?_
          apply heq_of_eq
          apply Subtype.ext
          funext i
          apply Fin.ext
          simp [withoutLargest,adjoinLargest,i.property] }
    rw [rankBridgeCount,Fintype.card_congr e,Fintype.card_sigma]
    rfl
  · rw [if_neg hEnd,rankBridgeCount]
    apply Fintype.card_eq_zero
    refine ⟨fun f => hEnd ?_⟩
    simpa only [prefixHits_end] using f.property (M+1) le_rfl

end
end SmoothEntropyRelease
