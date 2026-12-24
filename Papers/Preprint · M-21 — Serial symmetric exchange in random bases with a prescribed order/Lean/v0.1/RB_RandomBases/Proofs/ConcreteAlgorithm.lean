import RB_RandomBases.Proofs.CoordinateSetup

namespace BasisExchange.RB

open Set Fintype
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n k d m : ℕ}

def directSystematicWord (V : Fin k → Rows (Fin d) K) (j : Fin (k+d)) : ColumnWord k K :=
  let t := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)).symm j
  let col : Rows (Fin k) K := match t with
    | .inl i => unitRow i
    | .inr i => fun z => V z i
  (col,col)

theorem directSystematicWord_eq (V : Fin k → Rows (Fin d) K) :
    directSystematicWord V = systematicTarget V := by
  funext j
  obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)).surjective j
  rcases a with i | i <;> apply Prod.ext <;> funext z <;>
    simp [directSystematicWord,systematicTarget,reserveCheck_apply,unitRow,rowEval_apply,mul_ite]

def directGroupWord {T : Type} (hk : k ≤ n) (P : Sample n K)
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2)) (i : Fin (k+d)) (j : Fin m) :
    ColumnWord k K :=
  let col := leadingOriginal n (group (.inl (i,j)))
  (fun z => P.val.1 (lastRows hk z) col,fun z => P.val.2 (lastRows hk z) col)

theorem directGroupWord_eq {T : Type} [Fintype T] (hk : k ≤ n) (P : Sample n K)
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2)) :
    directGroupWord hk P group = actualGroups group (bottomForSearch hk P) := by
  funext i j
  apply Prod.ext
  · funext z
    exact (leading_actual_pair hk P (group (.inl (i,j))) z).1.symm
  · funext z
    exact (leading_actual_pair hk P (group (.inl (i,j))) z).2.symm

def groupCandidates (T : Fin (k+d) → ColumnWord k K) (U : Fin (k+d) → Fin m → ColumnWord k K)
    (i : Fin (k+d)) : Finset (Fin m) :=
  Finset.univ.filter fun j => U i j = T i

def groupFound (T : Fin (k+d) → ColumnWord k K) (U : Fin (k+d) → Fin m → ColumnWord k K) : Bool :=
  (List.finRange (k+d)).all fun i => !(groupCandidates T U i).isEmpty

theorem groupFound_iff (T : Fin (k+d) → ColumnWord k K) (U : Fin (k+d) → Fin m → ColumnWord k K) :
    groupFound T U = true ↔ goodGroupCopy T U := by
  simp [groupFound,groupCandidates,goodGroupCopy,List.all_eq_true,Finset.nonempty_iff_ne_empty]

def directHitLabels {T : Type} (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2))
    (V : Fin (k+d) → ColumnWord k K) (U : Fin (k+d) → Fin m → ColumnWord k K)
    (h : groupFound V U = true) : Fin (k+d) ↪ Fin (n/2) := by
  have hS (i : Fin (k+d)) : (groupCandidates V U i).Nonempty := by
    obtain ⟨j,hj⟩ := (groupFound_iff V U).mp h i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  exact ⟨fun i => group (.inl (i,(groupCandidates V U i).min' (hS i))),
    fun _ _ he => congrArg Prod.fst (Sum.inl.inj (group.injective he))⟩

theorem directHitLabels_eq {T : Type}
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2))
    (V : Fin (k+d) → ColumnWord k K) (U : Fin (k+d) → Fin m → ColumnWord k K)
    (h : groupFound V U = true) :
    directHitLabels group V U h = firstHitLabels group V U ((groupFound_iff V U).mp h) := by
  apply Function.Embedding.ext
  intro i
  unfold directHitLabels firstHitLabels groupCandidates
  congr 2
  ext j
  simp

def directReserve {T : Type} (hk : k ≤ n) (P : Sample n K)
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2)) (V : Fin k → Rows (Fin d) K)
    (h : groupFound (directSystematicWord V) (directGroupWord hk P group) = true) :
    Fin k ⊕ Fin d ↪ Fin n :=
  finSumFinEquiv.toEmbedding.trans
    ((directHitLabels group (directSystematicWord V) (directGroupWord hk P group) h).trans (leadingOriginal n))

theorem directReserve_exact {T : Type} [Fintype T] (hk : k ≤ n) (P : Sample n K)
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2)) (V : Fin k → Rows (Fin d) K)
    (h : groupFound (directSystematicWord V) (directGroupWord hk P group) = true) :
    ∃ h' : goodGroupCopy (systematicTarget V) (actualGroups group (bottomForSearch hk P)),
      directReserve hk P group V h = finSumFinEquiv.toEmbedding.trans
        ((firstHitLabels group (systematicTarget V) _ h').trans (leadingOriginal n)) := by
  have h₀ := (groupFound_iff _ _).mp h
  have h' : goodGroupCopy (systematicTarget V) (actualGroups group (bottomForSearch hk P)) := by
    simpa only [directSystematicWord_eq,directGroupWord_eq] using h₀
  refine ⟨h',?_⟩
  unfold directReserve
  simp only [directHitLabels_eq,directSystematicWord_eq,directGroupWord_eq]

theorem directReserve_has_copy {T : Type} [Fintype T] (hk : k ≤ n) (P : Sample n K)
    (group : ((Fin (k+d) × Fin m) ⊕ T) ≃ Fin (n/2)) (V : Fin k → Rows (Fin d) K)
    (hV : Intersecting (reserveCheck V))
    (h : groupFound (directSystematicWord V) (directGroupWord hk P group) = true) :
    let L := reserveLayoutOfCopy (directReserve hk P group V h)
    ∃ copy : ActualReserve P hk (Fin k ⊕ Fin d),
      ∀ j ∈ L.spare ∪ Finset.univ.map L.protected, j ∈ range copy.labels := by
  obtain ⟨h',he⟩ := directReserve_exact hk P group V h
  let j := directReserve hk P group V h
  have hh (a : Fin k ⊕ Fin d) (z : Fin k) :
      P.val.1 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z ∧
      P.val.2 (lastRows hk z) (j a) = reserveCheck V (unitRow a) z := by
    let i := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)) a
    let l := firstHitLabels group (systematicTarget V) _ h' i
    have hp := firstHitLabels_hit group (systematicTarget V) (bottomForSearch hk P) h' i
    have hL : j a = leadingOriginal n l := by rw [j,he]; rfl
    rw [hL]
    obtain ⟨ha,hb⟩ := leading_actual_pair hk P l z
    exact ⟨ha.symm.trans (by simpa [l,i,pairedColumns,systematicTarget] using congrFun (congrArg Prod.fst hp) z),
      hb.symm.trans (by simpa [l,i,pairedColumns,systematicTarget] using congrFun (congrArg Prod.snd hp) z)⟩
  exact actualReserve_of_systematic hk P V hV j (fun a z => (hh a z).1) (fun a z => (hh a z).2)

/-- The runtime gate compares the leading bottom column pairs. The
trailing full-rank event is used in the probability argument. -/
def searchedSerial (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    Option (Equiv.Perm (Fin n) × ℕ) :=
  let q := card K
  let d := chosenReserve q n
  let V := computedReserve A d
  let group := reserveGroupLayout (n/2) (4*d+d)
  have hq : 2 ≤ q := one_lt_card
  have hk : 4*d ≤ n := (show 4*d ≤ 10*d by omega).trans
    (reserve_length_bound hq (chosenReserve_bounds hq hn).1)
  if h : groupFound (directSystematicWord V) (directGroupWord hk P group) = true then
    (costedThreePhases P (reserveLayoutOfCopy (directReserve hk P group V h))).map fun x =>
      (x.1,x.2+(concreteReserve A d).work)
  else none

theorem searchedSerial_of_good (A : FieldEnumeration K) (hn : 0 < n) (P : Sample n K) :
    let q := card K
    let d := chosenReserve q n
    let V := computedReserve A d
    have hq : 2 ≤ q := one_lt_card
    let S := makeReserveScheme q d hq (chosenReserve_bounds hq hn).1 V (computedReserve_intersecting A d)
    P ∈ S.good → searchedSerial A hn P = computedSerial A hn P := by
  dsimp only
  intro hg
  unfold searchedSerial computedSerial costedReserveScheme
  rw [dif_pos hg]
  split_ifs with h
  · obtain ⟨h',he⟩ := directReserve_exact _ P _ _ h
    rw [he]
    rfl
  · apply False.elim
    apply h
    rw [groupFound_iff,directSystematicWord_eq,directGroupWord_eq]
    exact (Finset.mem_filter.mp hg).2.2

theorem searchedSerial_valid_and_probable (A : FieldEnumeration K) (hn : 0 < n) :
    (∀ (P : Sample n K) o work, searchedSerial A hn P = some (o,work) →
      FullSerialCuts P o ∧ work ≤ 17*n^3) ∧
    uniformProbability (Sample n K) (fun P => searchedSerial A hn P = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  let q := card K
  let d := chosenReserve q n
  have hq : 2 ≤ q := one_lt_card
  have hscale := (chosenReserve_bounds hq hn).1
  have hk : 4*d ≤ n := (show 4*d ≤ 10*d by omega).trans (reserve_length_bound hq hscale)
  let V := computedReserve A d
  let S := makeReserveScheme q d hq hscale V (computedReserve_intersecting A d)
  refine ⟨?_,?_⟩
  · intro P o w hr
    let groups := reserveGroupLayout (n/2) (4*d+d)
    by_cases h : groupFound (directSystematicWord V) (directGroupWord hk P groups) = true
    · let L := reserveLayoutOfCopy (directReserve hk P groups V h)
      obtain ⟨copy,hcopy⟩ := directReserve_has_copy hk P groups V
        (computedReserve_intersecting A d) h
      have hRun : (costedThreePhases P L).map (fun r => (r.1,r.2+(concreteReserve A d).work)) =
          some (o,w) := by simpa [searchedSerial,q,d,V,groups,L,h] using hr
      cases hOut : costedThreePhases P L with
      | none => simp [hOut] at hRun
      | some out =>
        have he : (out.1,out.2+(concreteReserve A d).work) = (o,w) := by simpa [hOut] using hRun
        obtain ⟨hcuts,hfield⟩ := (costedThreePhases_computes P L hk copy hcopy).2 _ _ hOut
        refine ⟨(congrArg Prod.fst he) ▸ hcuts,?_⟩
        have hd : d ≤ n := by omega
        have hpow : q^(3*d) ≤ n :=
          (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 3*d ≤ 10*d)).trans hscale
        have hR : (concreteReserve A d).work ≤ 8*n^3 := by
          calc
            _ ≤ 8*(4*d)*d*q^(3*d) := concreteReserve_cost A d
            _ ≤ 8*n*n*n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk) hd) hpow
            _ = _ := by ring
        have hB := Nat.add_le_add (Nat.pow_le_pow_left hk 2)
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 3))
        have hS : n^2 ≤ n^3 := by
          simpa [pow_succ,mul_comm] using Nat.mul_le_mul_left (n^2) (Nat.succ_le_of_lt hn)
        have hw := congrArg Prod.snd he
        dsimp only at hw
        omega
    · simp [searchedSerial,q,d,V,groups,h] at hr
  · have hsubset (P : Sample n K) (h : searchedSerial A hn P = none) : computedSerial A hn P = none := by
      by_cases hg : P ∈ S.good
      · exact (searchedSerial_of_good A hn P hg).symm.trans h
      · simp [computedSerial,costedReserveScheme,q,d,V,S,hg]
    have hmono : uniformProbability (Sample n K) (fun P => searchedSerial A hn P = none) ≤
        uniformProbability (Sample n K) (fun P => computedSerial A hn P = none) := by
      classical
      rw [uniformProbability_filter,uniformProbability_filter]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (fun p hp => by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
        exact hsubset p hp)
    exact hmono.trans (computedSerial_valid_and_probable A hn).2

end
end BasisExchange.RB
