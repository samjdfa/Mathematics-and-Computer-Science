import RB_RandomBases.Proofs.MatrixExposure

/-! Reverse ordering of the columns of the common bottom block, with its
rows indexed from the bottom upwards. -/
namespace BasisExchange.RB

open Set Submodule
open scoped BigOperators Classical

noncomputable section

variable {K J : Type} [Field K] [Fintype J]

def prefixIndex {n k : ℕ} (h : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, i.isLt.trans_le h⟩

def prefixColumn {n k : ℕ} (M : J → Rows (Fin n) K) (h : k ≤ n) (j : J) : Rows (Fin k) K :=
  M j ∘ prefixIndex h

def OrderedPrefix {n k : ℕ} (M : J → Rows (Fin n) K) (h : k ≤ n) (order : Fin k → J) : Prop :=
  Function.Injective order ∧
    ∀ i (hi : i ≤ k), Function.Bijective
      (synthRows (fun j : Fin i => prefixColumn M (hi.trans h) (order (prefixIndex hi j))))

private def restrictLast (k : ℕ) : Rows (Fin (k+1)) K ≃ₗ[K] Rows (Fin k) K × K where
  toFun f := (fun i => f i.castSucc, f (Fin.last k))
  invFun z := Fin.lastCases z.2 z.1
  left_inv f := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv z := by apply Prod.ext; · funext i; simp; · simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prefixRows {n k : ℕ} (h : k ≤ n) : Rows (Fin n) K →ₗ[K] Rows (Fin k) K :=
  LinearMap.pi fun i => LinearMap.proj (prefixIndex h i)

private theorem prefixRows_surjective {n k : ℕ} (h : k ≤ n) :
    Function.Surjective (prefixRows (K := K) h) := by
  intro w
  refine ⟨fun i => if hi : i.val < k then w ⟨i.val,hi⟩ else 0,?_⟩
  funext i
  change (if hi : i.val < k then w ⟨i.val,hi⟩ else 0) = w i
  rw [dif_pos i.isLt]
  exact congrArg w (Fin.ext rfl)

private theorem synth_mem_span {V : Type} [AddCommGroup V] [Module K V]
    (col : J → V) (u : Rows J K) : synthRows col u ∈ span K (range col) := by
  rw [synthRows_apply]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self j))

/-- Append one column to the ordered prefix. The new row index is the
next row up from the bottom. -/
theorem orderedPrefix_extend {n k : ℕ} (M : J → Rows (Fin n) K)
    (hFull : Function.Surjective (synthRows M)) (hk : k+1 ≤ n)
    (order : Fin k → J) (horder : OrderedPrefix M (Nat.le_succ k |>.trans hk) order) :
    ∃ j ∉ range order, OrderedPrefix M hk (Fin.lastCases j order) := by
  let hkn := (Nat.le_succ k).trans hk
  let top : Rows (Fin k) K →ₗ[K] Rows (Fin k) K :=
    synthRows (prefixColumn M hkn ∘ order)
  have htop : Function.Bijective top := by
    simpa only [top,Function.comp_apply,prefixIndex] using horder.2 k le_rfl
  let L := LinearEquiv.ofBijective top htop
  let col (j : J) := restrictLast (K := K) k (prefixColumn M hk j)
  let bottom : Rows (Fin k) K →ₗ[K] K :=
    (LinearMap.proj (Fin.last k)).comp (synthRows (prefixColumn M hk ∘ order))
  have hspan : span K (range col) = ⊤ := by
    apply top_unique
    intro y _
    let A := (restrictLast (K := K) k).toLinearMap.comp (prefixRows hk)
    obtain ⟨u,hu⟩ := ((restrictLast (K := K) k).surjective.comp
      (prefixRows_surjective hk)).comp hFull y
    have hx : synthRows col u = y := by
      change A (synthRows M u) = y at hu
      rw [synthRows_apply,map_sum] at hu
      simpa only [synthRows_apply,map_smul,A,col,LinearMap.comp_apply,prefixRows,
        LinearMap.pi_apply,LinearMap.proj_apply,LinearEquiv.coe_coe] using hu
    exact hx ▸ synth_mem_span col u
  have hchosen (j : J) (hj : j ∈ range order) : ∃ u, col j = (L u,bottom u) := by
    obtain ⟨i,rfl⟩ := hj
    let w : Rows (Fin k) K := fun q => if q = i then 1 else 0
    refine ⟨w,?_⟩
    have hsingle {V : Type} [AddCommGroup V] [Module K V] (f : Fin k → V) :
        synthRows f w = f i := by
      simp [synthRows_apply,w,ite_smul]
    apply Prod.ext
    · change (fun j => M (order i) (prefixIndex hk j.castSucc)) = top w
      rw [show top w = prefixColumn M hkn (order i) from hsingle _]
      rfl
    · change M (order i) (prefixIndex hk (Fin.last k)) = bottom w
      simp only [bottom,LinearMap.comp_apply,LinearMap.proj_apply,hsingle]
      rfl
  obtain ⟨j,hj,hpivot⟩ := exists_next_column L bottom col (range order) hchosen hspan
  refine ⟨j,hj,?_⟩
  refine ⟨?_,?_⟩
  · intro a b he
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      refine Fin.lastCases ?_ (fun b => ?_) b
    · rfl
    · simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
      exact (hj ⟨b,he.symm⟩).elim
    · simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at he
      exact (hj ⟨a,he⟩).elim
    · simp only [Fin.lastCases_castSucc] at he
      exact congrArg Fin.castSucc (horder.1 he)
  · intro i hi
    by_cases he : i = k+1
    · subst i
      let S := synthRows (fun j' : Fin (k+1) =>
        prefixColumn M hk (Fin.lastCases j order j'))
      let E := restrictLast (K := K) k
      have hE : E.toLinearMap.comp S =
          (enlarge L (col j).1 bottom (col j).2).comp E.toLinearMap := by
        ext u
        change E (S u) = enlarge L (col j).1 bottom (col j).2 (E u)
        rw [show S u =
            (∑ i : Fin k, u i.castSucc • prefixColumn M hk (order i)) +
              u (Fin.last k) • prefixColumn M hk j from by
          simp [S,synthRows_apply,Fin.sum_univ_castSucc]]
        rw [map_add,map_smul,enlarge_apply]
        apply Prod.ext
        · change (fun i =>
            (∑ j' : Fin k, u j'.castSucc • prefixColumn M hk (order j')) i.castSucc) +
            u (Fin.last k) • (col j).1 = top (fun i => u i.castSucc) + u (Fin.last k) • (col j).1
          rw [top,synthRows_apply]
          funext i
          simp [Finset.sum_apply,prefixColumn,prefixIndex,Pi.smul_apply]
        · change
            (∑ i : Fin k, u i.castSucc • prefixColumn M hk (order i)) (Fin.last k) +
              u (Fin.last k) * (col j).2 = bottom (fun i => u i.castSucc) + u (Fin.last k) * (col j).2
          rfl
      have hb : Function.Bijective (E.toLinearMap.comp S) := by
        rw [hE]
        exact hpivot.comp E.bijective
      have hs : Function.Bijective S := by
        refine ⟨fun u v h => hb.1 (congrArg E h), ?_⟩
        intro w
        obtain ⟨u,hu⟩ := hb.2 (E w)
        exact ⟨u,E.injective hu⟩
      simpa [S,prefixIndex] using hs
    · have hik : i ≤ k := by omega
      have hp := horder.2 i hik
      have heq (q : Fin i) : prefixIndex hi q = (prefixIndex hik q).castSucc := Fin.ext rfl
      simpa only [heq,Fin.lastCases_castSucc] using hp

/-- If all columns span the common bottom block, the backwards
selection supplies a column order with all trailing minors invertible
in their original row order. -/
theorem orderedBottomMinors {n : ℕ} (M : J → Rows (Fin n) K)
    (hFull : Function.Surjective (synthRows M)) :
    ∃ order : Fin n → J, OrderedPrefix M le_rfl order := by
  have step (k : ℕ) (hk : k ≤ n) : ∃ order : Fin k → J, OrderedPrefix M hk order := by
    induction k with
    | zero =>
      refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
      intro i hi
      have he : i = 0 := by omega
      subst i
      refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun v => ⟨0,Subsingleton.elim _ _⟩⟩
    | succ k ih =>
      obtain ⟨o,ho⟩ := ih ((Nat.le_succ k).trans hk)
      obtain ⟨j,_,hj⟩ := orderedPrefix_extend M hFull hk o ho
      exact ⟨_,hj⟩
  exact step n le_rfl

end
end BasisExchange.RB
