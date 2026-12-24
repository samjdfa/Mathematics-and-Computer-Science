import SmoothEntropyRelease.UniformFiberBudget

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def fiberAnswer (bits : List Bool) : Bool :=
  match getQuery bits with
  | some (q,[]) => decide q.yes
  | _ => false

theorem fiberAnswer_put (q : FiberQuery) :
    fiberAnswer (putQuery q.clipped)=true ↔ q.yes := by
  have h : getQuery (putQuery q.clipped)=some (q.clipped,[]) := by simpa using getQuery_put q.clipped []
  simp [fiberAnswer,h,q.clipped_yes]

def thresholdQuery {N m i : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (A : AffineSeed N i) (j : ℕ) : FiberQuery := ⟨N,m,i,j,C,x,A⟩

def capWithOracle {N m i : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (A : AffineSeed N i) (cap fuel : ℕ) : ℕ × List (List Bool) :=
  let query (j : ℕ) := putQuery (thresholdQuery C x A j).clipped
  let reject (j : ℕ) := decide (cap<j) || !(oracle (query j))
  let trace := tracedThresholdSearch reject fuel 0 (cap+1)
  (trace.1.1,trace.2.map query)

theorem capWithOracle_spec {N m i : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (A : AffineSeed N i) (cap fuel : ℕ) (hf : cap+1≤2^fuel) :
    (capWithOracle fiberAnswer C x A cap fuel).1=min cap (hashFiberCount (labeledFiber C.result x) A) := by
  let set := (labeledFiber C.result x).filter fun s => affineHash A s=0
  have he : (fun j => decide (cap<j) || !(fiberAnswer (putQuery (thresholdQuery C x A j).clipped)))=
      cappedThreshold set cap := by
    funext j
    apply Bool.eq_iff_iff.mpr
    have h := fiberAnswer_put (thresholdQuery C x A j)
    change _ ↔ j≤set.card at h
    cases hz : fiberAnswer (putQuery (thresholdQuery C x A j).clipped) <;>
      simp [hz,cappedThreshold] at h ⊢ <;> omega
  unfold capWithOracle
  rw [he,tracedThresholdSearch_endpoints]
  exact capped_count_search set hf

theorem capWithOracle_trace {N m i : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (A : AffineSeed N i) (cap fuel : ℕ) :
    let trace := (capWithOracle oracle C x A cap fuel).2
    trace.length≤fuel ∧ ∀ s∈trace, ∃ j, 0<j ∧ j≤cap ∧
      s=putQuery (thresholdQuery C x A j).clipped := by
  let query := fun j => putQuery (thresholdQuery C x A j).clipped
  let reject := fun j => decide (cap<j) || !(oracle (query j))
  have h := tracedThresholdSearch_cost reject fuel 0 (cap+1) (by omega)
  refine ⟨by simpa [capWithOracle,query,reject] using h.1,?_⟩
  intro s hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  exact ⟨j,(h.2 j hj).1,Nat.le_of_lt_succ (h.2 j hj).2,rfl⟩

def boundedMedian {n : ℕ} (cap fuel : ℕ) (f : Fin n → ℕ) :=
  let P (j : ℕ) := decide (0<j ∧ n/2<((List.finRange n).filter fun i => decide (f i≤j-1)).length)
  (firstTrueSearch P fuel 0 (cap+1)).1

theorem boundedMedian_spec {n : ℕ} (hn : 0<n) (cap fuel : ℕ) (hfuel : cap+1≤2^fuel)
    (f : Fin n → ℕ) (hf : ∀ i, f i≤cap) : boundedMedian cap fuel f=fiberMedian hn f := by
  have cnt (j : ℕ) : ((List.finRange n).filter fun i => decide (f i≤j)).length=(votesAtMost f j).card := by
    let l := (List.finRange n).filter fun i => decide (f i≤j)
    have he : l.toFinset=votesAtMost f j := by ext i; simp [l,votesAtMost]
    rw [←he,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  let P (j : ℕ) := decide (0<j ∧ n/2<((List.finRange n).filter fun i => decide (f i≤j-1)).length)
  have hp (j : ℕ) : P j=true ↔ fiberMedian hn f<j := by
    simp only [P,decide_eq_true_eq,cnt,←median_le_iff hn f]
    omega
  have hv : votesAtMost f cap=univ := by ext i; simp [votesAtMost,hf]
  have hm : fiberMedian hn f≤cap := (median_le_iff hn f cap).mpr (by simp [hv]; omega)
  let z := firstTrueSearch P fuel 0 (cap+1)
  obtain ⟨_,_,ha,hb,hc⟩ := firstTrueSearch_spec P fuel 0 (cap+1)
    (by simp [P]) ((hp _).mpr (by omega)) (by omega) (by simpa using hfuel)
  change z.2=z.1+1 at ha
  change P z.1=false at hb
  change P z.2=true at hc
  have h₁ := (hp _).mp hc
  have h₂ : ¬fiberMedian hn f<z.1 := fun h => by simpa [hb] using (hp _).mpr h
  change z.1=fiberMedian hn f
  omega

def firstIndex : (n : ℕ) → (Fin n → Bool) → Option (Fin n)
  | 0,_ => none
  | n+1,P => if P 0 then some 0 else (firstIndex n (fun j => P j.succ)).map Fin.succ

theorem firstIndex_none (n : ℕ) (P : Fin n → Bool) :
    firstIndex n P=none ↔ ∀ i, P i=false := by
  induction n with
  | zero => simp [firstIndex]
  | succ n ih => cases h : P 0 <;> simp [firstIndex,h,ih,Fin.forall_fin_succ]

theorem firstIndex_some (n : ℕ) (P : Fin n → Bool) (i : Fin n) (h : firstIndex n P=some i) :
    P i=true ∧ ∀ j<i, P j=false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases hp : P 0
    · cases ht : firstIndex n (fun k => P k.succ) with
      | none => simp [firstIndex,hp,ht] at h
      | some k =>
        have he : k.succ=i := by simpa [firstIndex,hp,ht] using h
        subst i
        obtain ⟨hk,hl⟩ := ih _ k ht
        refine ⟨hk,?_⟩
        intro j
        refine Fin.cases (fun _ => hp) (fun l h => hl l (by simpa using h)) j
    · have hi : (0 : Fin (n+1))=i := by simpa [firstIndex,hp] using h
      subst i; exact ⟨hp,by simp⟩

def noHash (N : ℕ) : AffineSeed N 0 := (fun i => Fin.elim0 i,fun i => Fin.elim0 i)

theorem noHash_count {N : ℕ} (A : Finset (BitStrings N)) :
    hashFiberCount A (noHash N)=A.card := by
  have h (s : BitStrings N) : affineHash (noHash N) s=0 := Subsingleton.elim _ _
  simp [hashFiberCount,h]

def runFiberEstimator {N m n : ℕ} (oracle : List Bool → Bool) (C : GateSampler N m)
    (x : BitStrings m) (B fuel : ℕ) (tape : FiberTapes N n) :=
  let cap := 8*B
  let direct := (capWithOracle oracle C x (noHash N) cap fuel).1
  if direct<cap then direct else
    let levels (i : Fin N) := boundedMedian cap fuel fun j =>
      (capWithOracle oracle C x (tape i j) cap fuel).1
    match firstIndex N (fun i => decide (B≤levels i ∧ levels i≤6*B)) with
    | none => 0
    | some i => levels i*2^(i.val+1)

theorem runFiberEstimator_spec {N m n : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (B fuel : ℕ) (hn : 0<n) (hf : 8*B+1≤2^fuel) (tape : FiberTapes N n) :
    runFiberEstimator fiberAnswer C x B fuel tape =
      truncatedFiberEstimate (B := B) (labeledFiber C.result x) hn tape := by
  let A := labeledFiber C.result x
  let cap := 8*B
  let level (i : Fin N) := min cap (levelMedian A hn tape i)
  let P (i : Fin N) := decide (B≤level i ∧ level i≤6*B)
  let cand := univ.filter fun i => B≤level i ∧ level i≤6*B
  have hl (i : Fin N) : boundedMedian cap fuel (fun j => (capWithOracle fiberAnswer C x (tape i j) cap fuel).1)=level i := by
    simp_rw [capWithOracle_spec _ _ _ _ _ hf]
    rw [boundedMedian_spec hn cap fuel hf _ (fun _ => min_le_left _ _)]
    simpa [level,levelMedian,min_comm,A] using median_truncate hn (fun j => hashFiberCount A (tape i j)) cap
  unfold runFiberEstimator truncatedFiberEstimate
  rw [capWithOracle_spec _ _ _ _ _ hf,noHash_count]
  by_cases h : A.card<cap
  · simp [A,cap] at h
    simp [h,min_eq_right h.le]
  · have hh : cap≤A.card := le_of_not_gt h
    change (if min cap A.card<cap then _ else _)=if A.card<cap then _ else _
    rw [min_eq_left hh,if_neg (lt_irrefl _),if_neg h]
    simp_rw [hl]
    change (match firstIndex N P with | none => 0 | some j => level j*2^(j.val+1))=
      if he : cand.Nonempty then level (cand.min' he)*2^((cand.min' he).val+1) else 0
    cases ht : firstIndex N P with
    | none =>
      have he : ¬cand.Nonempty := by
        rintro ⟨j,hj⟩
        have hf' := (firstIndex_none N P).mp ht j
        simp [P,(mem_filter.mp hj).2] at hf'
      simp [he]
    | some i =>
      have hi := firstIndex_some N P i ht
      have hm : i∈cand := mem_filter.mpr ⟨mem_univ _,of_decide_eq_true hi.1⟩
      have he : cand.Nonempty := ⟨i,hm⟩
      have hj := cand.min'_mem he
      have hmin : cand.min' he=i := le_antisymm (cand.min'_le _ hm) (le_of_not_gt fun hlt => by
        have hz := hi.2 _ hlt
        simp [P,(mem_filter.mp hj).2] at hz)
      simp [he,hmin]

end
end SmoothEntropyRelease
