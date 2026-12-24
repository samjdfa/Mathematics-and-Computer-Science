import PmrLogGap.DirectRoute

namespace PmrLogGap

variable {X : Type*}

/-- A route records each subsequent state, starting at x and ending
at y. Its length is the number of moves. -/
def WalkList (r : X → X → Prop) (x : X) : List X → X → Prop
  | [],y => x=y
  | z::zs,y => r x z ∧ WalkList r z zs y

private theorem WalkList.snoc {r : X → X → Prop} {a b c : X} {l : List X}
    (h : WalkList r a l b) (he : r b c) : WalkList r a (l ++ [c]) c := by
  induction l generalizing a with
  | nil => exact ⟨h ▸ he,rfl⟩
  | cons d l ih => exact ⟨h.1,ih h.2⟩

theorem exists_walkList_iff {r : X → X → Prop} {x y : X} :
    (∃ l, WalkList r x l y) ↔ Relation.ReflTransGen r x y := by
  constructor
  · rintro ⟨l,h⟩
    induction l generalizing x with
    | nil => exact h ▸ .refl
    | cons d l ih => exact (Relation.ReflTransGen.single h.1).trans (ih h.2)
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | tail _ he ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨l ++ [_],hl.snoc he⟩

private theorem walk_suffix {r : X → X → Prop} {x y z : X} {l : List X}
    (h : WalkList r x l y) (hz : z ∈ l) :
    ∃ t, WalkList r z t y ∧ t.length < l.length := by
  induction l generalizing x with
  | nil => simp at hz
  | cons d l ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨l,h.2,by simp⟩
    · obtain ⟨t,ht,hlen⟩ := ih h.2 hz
      exact ⟨t,ht,by simp; omega⟩

private theorem remove_repeated_states {r : X → X → Prop} {x y : X} {l : List X}
    (h : WalkList r x l y) (hn : ¬ (x :: l).Nodup) :
    ∃ t, WalkList r x t y ∧ t.length < l.length := by
  classical
  induction l generalizing x with
  | nil => simp at hn
  | cons d l ih =>
    by_cases hx : x ∈ d::l
    · exact walk_suffix h hx
    · have hn' : ¬ (d::l).Nodup := fun he => hn (List.nodup_cons.mpr ⟨hx,he⟩)
      obtain ⟨t,ht,hlen⟩ := ih h.2 hn'
      exact ⟨d::t,⟨h.1,ht⟩,by simpa using hlen⟩

/-- A shortest route on a finite state space has no repeated state.
This is the finite witness bound used in the space analysis. -/
theorem finite_route_bound [Fintype X] {r : X → X → Prop} {x y : X}
    (h : Relation.ReflTransGen r x y) :
    ∃ l, WalkList r x l y ∧ (x::l).Nodup ∧ l.length+1 ≤ Fintype.card X := by
  classical
  have hex : ∃ k, ∃ l, WalkList r x l y ∧ l.length = k := by
    obtain ⟨l,hl⟩ := exists_walkList_iff.mpr h
    exact ⟨l.length,l,hl,rfl⟩
  obtain ⟨l,hl,hlen⟩ := Nat.find_spec hex
  have hn : (x::l).Nodup := by
    by_contra H
    obtain ⟨t,ht,htlen⟩ := remove_repeated_states hl H
    have hm := Nat.find_min' hex ⟨t,ht,rfl⟩
    omega
  refine ⟨l,hl,hn,?_⟩
  have hc : (x::l).toFinset.card = l.length+1 := by
    rw [List.toFinset_card_of_nodup hn, List.length_cons]
  rw [← hc]
  exact Finset.card_le_univ _

namespace Subdivision

open SiteGraph Projection

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

private abbrev Match := Matching (graph P)

abbrev EdgeLabel :=
  {e : Shore (E := E) (V := V) (n := n) × Shore (E := E) (V := V) (n := n) //
    Edge (graph P) e.1 e.2}

noncomputable def matchingEdges (M : Match P) : Finset (EdgeLabel P) := by
  classical
  exact Finset.univ.map
    ⟨fun a => ⟨(a,M.partner a),M.edge a⟩,fun _ _ h => congrArg (fun e => e.val.1) h⟩

theorem matchingEdges_injective : Function.Injective (matchingEdges P) := by
  classical
  intro M N h
  apply matching_ext P
  apply Equiv.ext
  intro x
  have hx : (⟨(x,M.partner x),M.edge x⟩ : EdgeLabel P) ∈ matchingEdges P N := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hx
  have hh : (y,N.partner y) = (x,M.partner x) := congrArg Subtype.val hy
  have he : y = x := congrArg Prod.fst hh
  subst y
  exact (congrArg Prod.snd hh).symm

/-- Capped reachability has a witness shorter than the number of edge
subsets, since every matching is encoded by its distinct edge set. -/
theorem cap_witness_bound (cap : ℕ) (M N : Match P)
    (h : Relation.ReflTransGen (CapFlip P cap) M N) :
    ∃ l, WalkList (CapFlip P cap) M l N ∧ l.length <
      2^Nat.card (EdgeLabel P) := by
  classical
  letI : Finite (Match P) := Finite.of_injective (matchingEdges P) (matchingEdges_injective P)
  letI : Fintype (Match P) := Fintype.ofFinite _
  letI : Fintype (EdgeLabel P) := Fintype.ofFinite _
  obtain ⟨l,hl,_,hlen⟩ := finite_route_bound h
  have hb := Fintype.card_le_of_injective (matchingEdges P) (matchingEdges_injective P)
  rw [Fintype.card_finset,← Nat.card_eq_fintype_card] at hb
  exact ⟨l,hl,lt_of_lt_of_le (by omega) hb⟩

theorem route_iff_bottleneck_le (cap : ℕ) (M N : Match P) :
    Relation.ReflTransGen (CapFlip P cap) M N ↔ bottleneck P M N ≤ cap := by
  classical
  constructor
  · intro h
    unfold bottleneck
    exact Nat.find_min' _ h
  · intro h
    have hs : Relation.ReflTransGen (CapFlip P (bottleneck P M N)) M N := by
      unfold bottleneck
      exact Nat.find_spec _
    induction hs with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨k,hk,hf⟩ := hstep
      exact ih.tail ⟨k,hk.trans h,hf⟩

theorem numerical_gap (R : ReductionNumbering P) (a b : Orientation E)
    (ha : LegalOrientation P a) (hb : LegalOrientation P b) :
    (Relation.ReflTransGen (Step (LegalOrientation P)) a b →
      bottleneck P (encode P R a ha) (encode P R b hb) ≤ 2) ∧
    (¬ Relation.ReflTransGen (Step (LegalOrientation P)) a b →
      n+3 ≤ bottleneck P (encode P R a ha) (encode P R b hb)) := by
  constructor
  · intro h
    exact (route_iff_bottleneck_le P 2 _ _).mp
      ((gap_at_every_cap P R a b ha hb 2 (by decide) (by omega)).mpr h)
  · intro h
    by_contra H
    let c := bottleneck P (encode P R a ha) (encode P R b hb)
    have hc : max 2 c < n+3 := max_lt (by omega) (lt_of_not_ge H)
    have hr := (route_iff_bottleneck_le P (max 2 c) _ _).mpr (le_max_right _ _)
    exact h ((gap_at_every_cap P R a b ha hb _ (le_max_left _ _) hc).mp hr)

end Subdivision

end PmrLogGap
