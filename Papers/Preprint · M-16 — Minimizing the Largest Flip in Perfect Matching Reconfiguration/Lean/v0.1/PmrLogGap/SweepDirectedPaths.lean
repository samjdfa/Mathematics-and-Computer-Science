import PmrLogGap.SweepGuarantee

namespace PmrLogGap.Boundary

variable {V : Type*}

def followPartial (next : V → Option V) (source : V) : ℕ → Option V
  | 0 => some source
  | n+1 => (followPartial next source n).bind next

private theorem follow_previous (next : V → Option V) (x : V) (n : ℕ) {v : V}
    (h : followPartial next x (n+1)=some v) :
    ∃ u, followPartial next x n=some u ∧ next u=some v := by
  cases hU : followPartial next x n with
  | none => simp [followPartial,hU] at h
  | some u => exact ⟨u,rfl,by simpa [followPartial,hU] using h⟩

private theorem follow_no_repeat (next : V → Option V) (x : V)
    (hInj : ∀ a b c, next a=some c → next b=some c → a=b)
    (hSource : ∀ a, next a≠some x) (i j : ℕ) (v : V)
    (hi : followPartial next x i=some v) (hj : followPartial next x j=some v) : i=j := by
  induction i generalizing j v with
  | zero =>
    have he : x=v := Option.some.inj hi
    subst v
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨u,_,hu⟩ := follow_previous next x j hj
      exact (hSource u hu).elim
  | succ i ih =>
    obtain ⟨a,ha,hav⟩ := follow_previous next x i hi
    cases j with
    | zero =>
      have he : x=v := Option.some.inj hj
      subst v
      exact (hSource a hav).elim
    | succ j =>
      obtain ⟨b,hb,hbv⟩ := follow_previous next x j hj
      obtain rfl := hInj a b v hav hbv
      exact congrArg Nat.succ (ih j a ha hb)

private theorem follow_first_stops [Fintype V] (next : V → Option V) (x : V)
    (hInj : ∀ a b c, next a=some c → next b=some c → a=b)
    (hSource : ∀ a, next a≠some x) :
    ∃ n, 0<n ∧ n≤Fintype.card V ∧ followPartial next x n=none ∧
      ∀ i<n, ∃ v, followPartial next x i=some v := by
  classical
  have h : ∃ n≤Fintype.card V, followPartial next x n=none := by
    by_contra hn
    have hKnown (i : Fin (Fintype.card V+1)) : ∃ v, followPartial next x i.val=some v := by
      cases he : followPartial next x i.val with
      | none => exact (hn ⟨i.val,by have := i.isLt; omega,he⟩).elim
      | some v => exact ⟨v,rfl⟩
    let track (i : Fin (Fintype.card V+1)) := Classical.choose (hKnown i)
    have hf : Function.Injective track := by
      intro i j he
      apply Fin.ext
      exact follow_no_repeat next x hInj hSource i.val j.val (track i)
        (Classical.choose_spec (hKnown i)) (he.symm ▸ Classical.choose_spec (hKnown j))
    have hBad := Fintype.card_le_of_injective track hf
    rw [Fintype.card_fin] at hBad
    omega
  have h' : ∃ n, followPartial next x n=none := by
    obtain ⟨n,_,hn⟩ := h
    exact ⟨n,hn⟩
  let n := Nat.find h'
  have hStop : followPartial next x n=none := Nat.find_spec h'
  have hPos : 0<n := by
    by_contra hn
    have hz : n=0 := by omega
    rw [hz,followPartial] at hStop
    contradiction
  have hBound : n≤Fintype.card V := by
    obtain ⟨k,hk,hNone⟩ := h
    exact (Nat.find_min' h' hNone).trans hk
  refine ⟨n,hPos,hBound,hStop,fun i hi => ?_⟩
  cases he : followPartial next x i with
  | none => exact (Nat.not_le_of_lt hi (Nat.find_min' h' he)).elim
  | some v => exact ⟨v,rfl⟩

/-- A finite directed relation of in- and out-degree track most one
has an actual simple path starting at each source. The path ends
at a sink, and every interior vertex has its two uniquely
determined path neighbors. -/
theorem finite_partial_source_path [Fintype V] (next : V → Option V) (x : V)
    (hInj : ∀ a b c, next a=some c → next b=some c → a=b)
    (hSource : ∀ a, next a≠some x) :
    ∃ n : ℕ, ∃ track : Fin (n+1) → V, n+1≤Fintype.card V ∧
      track 0=x ∧ Function.Injective track ∧ next (track (Fin.last n))=none ∧
      (∀ i : Fin n, next (track i.castSucc)=some (track i.succ)) ∧
      ∀ a b, next a=some b →
        (a∈Set.range track ↔ b∈Set.range track) := by
  classical
  obtain ⟨k,hk,hBound,hStop,hKnown⟩ := follow_first_stops next x hInj hSource
  let n := k-1
  have hN : n+1=k := by dsimp [n]; omega
  let track (i : Fin (n+1)) := Classical.choose (hKnown i.val (hN ▸ i.isLt))
  have hAt (i : Fin (n+1)) : followPartial next x i.val=some (track i) :=
    Classical.choose_spec (hKnown i.val (hN ▸ i.isLt))
  have h0 : track 0=x := (Option.some.inj (hAt 0)).symm
  have hStep (i : Fin n) : next (track i.castSucc)=some (track i.succ) := by
    have h := hAt i.succ
    change (followPartial next x i.val).bind next=some (track i.succ) track h
    rw [show followPartial next x i.val=some (track i.castSucc) from hAt i.castSucc] at h
    exact h
  have hEnd : next (track (Fin.last n))=none := by
    rw [← hN,followPartial,show followPartial next x n=some (track (Fin.last n)) from hAt _] at hStop
    exact hStop
  refine ⟨n,track,hN.symm ▸ hBound,h0,?_ ,hEnd,hStep,?_⟩
  · intro i j he
    exact Fin.ext (follow_no_repeat next x hInj hSource i.val j.val (track i)
      (hAt i) (he.symm ▸ hAt j))
  · intro a b he
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i.val<n
      · let j : Fin n := ⟨i.val,hi⟩
        have hj : j.castSucc=i := Fin.ext rfl
        exact ⟨j.succ,Option.some.inj ((hj ▸ hStep j).symm.trans he)⟩
      · have hi' : i=Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        rw [hi',hEnd] at he
        contradiction
    · rintro ⟨i,rfl⟩
      induction i using Fin.induction with
      | zero =>
        exact (hSource a (h0 ▸ he)).elim
      | succ i _ =>
        exact ⟨i.castSucc,hInj _ _ _ (hStep i) he⟩

/-- Source paths from distinct sources have disjoint vertices.
This permits their exact lifts to be glued without conflict. -/
theorem source_paths_disjoint (next : V → Option V)
    (hInj : ∀ a b c, next a=some c → next b=some c → a=b)
    {x y : V} (hx : ∀ a, next a≠some x) (hy : ∀ a, next a≠some y) (hne : x≠y)
    {i j : ℕ} {a : V}
    (hi : followPartial next x i=some a) (hj : followPartial next y j=some a) : False := by
  induction i generalizing j a with
  | zero =>
    have he : x=a := Option.some.inj hi
    subst a
    cases j with
    | zero => exact hne (Option.some.inj hj).symm
    | succ j =>
      obtain ⟨b,_,hb⟩ := follow_previous next y j hj
      exact hx b hb
  | succ i ih =>
    obtain ⟨b,hb,hba⟩ := follow_previous next x i hi
    cases j with
    | zero =>
      have he : y=a := Option.some.inj hj
      subst a
      exact hy b hba
    | succ j =>
      obtain ⟨c,hc,hca⟩ := follow_previous next y j hj
      obtain rfl := hInj b c a hba hca
      exact ih hb hc

end PmrLogGap.Boundary
