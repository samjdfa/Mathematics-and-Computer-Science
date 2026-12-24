import SmoothEntropyRelease.RankBridgeCount
import SmoothEntropyRelease.SeparatedSampleBudget

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

universe u

/-- Enumerate the seed space itself, retaining a distinct rank for each seed
even when several outputs have the same probability. -/
theorem sorted_seed_equiv (n : ℕ) (S : Type u) [Fintype S]
    (hn : Fintype.card S = n) (v : S → ℝ) :
    ∃ e : Fin n ≃ S, Monotone (v ∘ e) := by
  classical
  induction n generalizing S with
  | zero =>
    let e := (Fintype.equivFinOfCardEq hn).symm
    exact ⟨e, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hS : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset S) v (by
      obtain ⟨s⟩ := hS
      exact ⟨s,mem_univ s⟩)
    let T := {s : S // s ≠ a}
    have hcard : Fintype.card T = n := by
      change Fintype.card {s : S // s ≠ a} = n
      rw [Fintype.card_subtype_compl]
      simp [hn]
    obtain ⟨f,hf⟩ := ih T hcard (fun s => v s.val)
    let g : Fin (n+1) → S := Fin.cases a (fun i => (f i).val)
    have hinj : Function.Injective g := by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa [g,eq_comm] using (f j).property
      · simpa [g] using (f i).property
      · intro h
        exact congrArg Fin.succ (f.injective (Subtype.ext (by simpa [g] using h)))
    have hsurj : Function.Surjective g := by
      intro s
      by_cases h : s = a
      · exact ⟨0,h.symm⟩
      · refine ⟨(f.symm ⟨s,h⟩).succ,?_⟩
        simp [g]
    refine ⟨Equiv.ofBijective g ⟨hinj,hsurj⟩,?_⟩
    change Monotone (v ∘ g)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => le_rfl
    · exact fun _ => ha _ (mem_univ _)
    · intro h
      exact False.elim (by have := Fin.succ_pos i; omega)
    · intro h
      exact hf (Fin.succ_le_succ_iff.mp h)

def upperRankCrossing {M k : ℕ} (ε : ℝ) (s : Fin k → Fin M) : Prop :=
  ∃ j ≤ M, ε < rankCDF s j - (j : ℝ)/M

def reverseRanks {M k : ℕ} (s : Fin k → Fin M) : Fin k → Fin M :=
  fun i => (s i).rev

theorem rankCDF_reverse {M k j : ℕ} (hk : 0 < k) (hj : j ≤ M)
    (s : Fin k → Fin M) :
    rankCDF (reverseRanks s) (M-j) = 1 - rankCDF s j := by
  have hterm (i : Fin k) :
      (if ((reverseRanks s) i).val < M-j then (1:ℝ) else 0) +
        (if (s i).val < j then 1 else 0) = 1 := by
    have hi := (s i).isLt
    have hrev : ((reverseRanks s) i).val < M-j ↔ ¬ (s i).val < j := by
      simp only [reverseRanks,Fin.val_rev]
      omega
    by_cases h : (s i).val < j <;> simp [hrev,h]
  have ht := sum_congr (s := (univ : Finset (Fin k))) rfl (fun i _ => hterm i)
  rw [sum_add_distrib] at ht
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  unfold rankCDF
  field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne']
  linarith

theorem rank_two_sided_crossing {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (ε : ℝ) (s : Fin k → Fin M) :
    (∃ j ≤ M, ε < rankCDFError s j) ↔
      upperRankCrossing ε s ∨ upperRankCrossing ε (reverseRanks s) := by
  have hmirror (j : ℕ) (hj : j ≤ M) :
      rankCDF (reverseRanks s) (M-j) - ((M-j : ℕ) : ℝ)/M =
        - (rankCDF s j - (j : ℝ)/M) := by
    rw [rankCDF_reverse hk hj,Nat.cast_sub hj,sub_div,div_self (by exact_mod_cast hM.ne')]
    ring
  constructor
  · rintro ⟨j,hj,h⟩
    change ε < |rankCDF s j - (j:ℝ)/M| at h
    rcases (lt_abs.mp h) with hp | hm
    · exact Or.inl ⟨j,hj,hp⟩
    · exact Or.inr ⟨M-j,Nat.sub_le _ _,by rw [hmirror j hj]; linarith⟩
  · rintro (⟨j,hj,h⟩ | ⟨j,hj,h⟩)
    · exact ⟨j,hj,h.trans_le (le_abs_self _)⟩
    · refine ⟨M-j,Nat.sub_le _ _,?_⟩
      have hh := hmirror (M-j) (Nat.sub_le _ _)
      rw [show M-(M-j) = j by omega] at hh
      exact (hh ▸ h).trans_le (neg_le_abs _)

theorem uniform_tape_transport {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (k : ℕ) (E : (Fin k → B) → Prop) :
    finiteEventMass (tensorLaw (uniformLaw A)) (fun s => E (e ∘ s)) =
      finiteEventMass (tensorLaw (uniformLaw B)) E := by
  classical
  let f : (Fin k → A) ≃ (Fin k → B) :=
    { toFun := fun s => e ∘ s
      invFun := fun t => e.symm ∘ t
      left_inv := fun s => funext fun i => e.symm_apply_apply (s i)
      right_inv := fun t => funext fun i => e.apply_symm_apply (t i) }
  unfold finiteEventMass
  rw [← Equiv.sum_comp f]
  simp [f,tensorLaw,uniformLaw,uniformHeight,Fintype.card_congr e]

/-- The CDF failure in the decision theorem costs at most twice the
positive crossing probability of a single uniform rank bridge. -/
theorem massCDFBad_le_twice_upper {N m k : ℕ} (C : BitStrings N → BitStrings m)
    (hk : 0 < k) (δ : ℝ) :
    let M := Fintype.card (BitStrings N)
    finiteEventMass (tensorLaw (uniformLaw (BitStrings N))) (massCDFBad (k := k) C δ) ≤
      2 * finiteEventMass (tensorLaw (n := k) (uniformLaw (Fin M))) (upperRankCrossing (δ/4)) := by
  classical
  intro M
  have hM : 0 < M := Fintype.card_pos
  have hmass : seedMass C = circuitLaw C := fiberCount_law C
  obtain ⟨e,he⟩ := sorted_seed_equiv M (BitStrings N) rfl (fun s => seedMass C (C s))
  rw [← uniform_tape_transport e k (massCDFBad C δ)]
  let U := tensorLaw (n := k) (uniformLaw (Fin M))
  let E := upperRankCrossing (M := M) (k := k) (δ/4)
  have sub (s : Fin k → Fin M) (h : massCDFBad C δ (e ∘ s)) :
      E s ∨ E (reverseRanks s) := by
    apply (rank_two_sided_crossing hM hk _ s).mp
    by_contra! hn
    obtain ⟨v,hv⟩ := h
    have hgood := empirical_mass_cdf_of_rank e C s he hn v
    rw [hmass] at hgood
    exact (not_lt_of_ge hgood) hv
  have hpt (s : Fin k → Fin M) :
      (if massCDFBad C δ (e ∘ s) then U s else 0) ≤
        (if E s then U s else 0) + (if E (reverseRanks s) then U s else 0) := by
    have hnon := (tensor_probability (uniformLaw_probability (Fin M)) k).1 s
    change 0 ≤ U s at hnon
    by_cases hb : massCDFBad C δ (e ∘ s)
    · rcases sub s hb with h | h <;> simp [hb,h] <;> split <;> linarith
    · by_cases h : E s <;> by_cases h' : E (reverseRanks s) <;> simp [hb,h,h',hnon]
  let r : Fin M ≃ Fin M := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have hr : finiteEventMass U (fun s => E (reverseRanks s)) = finiteEventMass U E :=
    uniform_tape_transport r k E
  calc
    _ ≤ finiteEventMass U E + finiteEventMass U (fun s => E (reverseRanks s)) := by
      unfold finiteEventMass
      rw [← sum_add_distrib]
      exact sum_le_sum fun s _ => hpt s
    _ = _ := by rw [hr,two_mul]

end
end SmoothEntropyRelease
