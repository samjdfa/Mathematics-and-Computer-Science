import EqualBOrientations.FiniteContraction
import EqualBOrientations.AlternatingMain

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

def outDegree {V : Type*} [Fintype V] (arc : V → V → Bool) (x : V) : ℕ :=
  ∑ y, if arc x y then 1 else 0

theorem outDegree_lt_order {V : Type*} [Fintype V] (arc : V → V → Bool)
    (hloop : ∀ x, arc x x = false) (v : V) : outDegree arc v < Fintype.card V := by
  have he : outDegree arc v = ((univ : Finset V).filter fun x => arc v x).card := by
    simp [outDegree,card_eq_sum_ones,sum_filter]
  rw [he,← card_univ]
  apply card_lt_card
  refine ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  intro h
  have hv : v ∈ (univ : Finset V).filter fun x => arc v x := h.symm ▸ mem_univ v
  simpa [hloop] using (mem_filter.mp hv).2

theorem completeJoin_outDegree {V W : Type*} [Fintype V] [Fintype W]
    (a : V → V → Bool) (b : W → W → Bool) :
    (∀ x, outDegree (completeJoin a b) (.inl x) = outDegree a x + Fintype.card W) ∧
    (∀ y, outDegree (completeJoin a b) (.inr y) = outDegree b y) := by
  constructor <;> intro x <;> simp [outDegree,Fintype.sum_sum_type,completeJoin]

/-- Equal factor orders make the first half invariant under
isomorphism of complete joins, as its outdegrees are at least
the common order. -/
theorem completeJoin_first_factor {V W : Type*} [Fintype V] [Fintype W]
    (a a' : V → V → Bool) (b b' : W → W → Bool)
    (hV : ∀ v, a' v v = false) (hW : ∀ w, b w w = false)
    (hc : Fintype.card V = Fintype.card W)
    (e : V ⊕ W ≃ W ⊕ V)
    (he : ∀ x y, completeJoin a b x y = completeJoin b' a' (e x) (e y)) :
    ∃ f : V ≃ W, ∀ x y, a x y = b' (f x) (f y) := by
  have hd (x : V ⊕ W) : outDegree (completeJoin a b) x =
      outDegree (completeJoin b' a') (e x) := by
    unfold outDegree
    apply Fintype.sum_equiv e
    intro y
    rw [he]
  have hleft (x : V) : ∃ y, e (.inl x) = Sum.inl y := by
    rcases hx : e (.inl x) with y | y
    · exact ⟨y,rfl⟩
    · have h := hd (.inl x)
      rw [(completeJoin_outDegree a b).1,hx,(completeJoin_outDegree b' a').2] at h
      have hy := outDegree_lt_order a' hV y
      omega
  have hright (x : W) : ∃ y, e (.inr x) = Sum.inr y := by
    rcases hx : e (.inr x) with y | y
    · have h := hd (.inr x)
      rw [(completeJoin_outDegree a b).2,hx,(completeJoin_outDegree b' a').1] at h
      have hy := outDegree_lt_order b hW x
      omega
    · exact ⟨y,rfl⟩
  choose f hf using hleft
  have hfi : Function.Injective f := by
    intro x y h
    exact Sum.inl.inj (e.injective ((hf x).trans (h ▸ (hf y).symm)))
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := e.surjective (.inl y)
    cases x with
    | inl x => exact ⟨x, Sum.inl.inj ((hf x).symm.trans hx)⟩
    | inr x =>
        obtain ⟨z,hz⟩ := hright x
        rw [hz] at hx
        cases hx
  refine ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,fun x y => ?_⟩
  simpa only [hf,completeJoin] using he (.inl x) (.inl y)

private theorem reverse_completeJoin_swap {V W : Type*}
    (a : V → V → Bool) (b : W → W → Bool) (x y : V ⊕ W) :
    completeJoin a b y x =
      completeJoin (fun x y => b y x) (fun x y => a y x)
        ((Equiv.sumComm V W) x) ((Equiv.sumComm V W) y) := by
  cases x <;> cases y <;> rfl

theorem completeJoin_separates_reverse {V W : Type*} [Fintype V] [Fintype W]
    (a : V → V → Bool) (b : W → W → Bool)
    (ha : ∀ x, a x x = false) (hb : ∀ y, b y y = false)
    (hc : Fintype.card V = Fintype.card W)
    (hn : ¬ ∃ e : V ≃ W, ∀ x y, a x y = b (e x) (e y)) :
    ¬ ∃ e : Equiv.Perm (V ⊕ W), ∀ x y,
      completeJoin a (fun u v => b v u) x y = completeJoin a (fun u v => b v u) (e y) (e x) := by
  rintro ⟨e,he⟩
  apply hn
  exact completeJoin_first_factor a (fun x y => a y x) (fun x y => b y x) b ha hb hc
    (e.trans (Equiv.sumComm V W))
    (fun x y => (he x y).trans (reverse_completeJoin_swap a (fun x y => b y x) (e x) (e y)))

/-- Alternating orientations contain no directed path of length two,
so reachability recovers their entire directed adjacency relation. -/
theorem alternating_reachability {V : Type*} (arc : V → V → Bool) (source : V → Bool)
    (ha : ∀ x y, arc x y = true → source x = true ∧ source y = false)
    (x y : V) : Relation.TransGen (fun a b => arc a b = true) x y ↔ arc x y = true := by
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih =>
        have hz := (ha _ _ ih).2
        have ht := (ha _ _ h).1
        rw [hz] at ht
        contradiction
  · exact Relation.TransGen.single

theorem joined_reachability_not_isomorphic_reverse (e : Equiv.Perm JoinedVertex) :
    ¬ ∀ x y, Relation.TransGen (fun a b => joinedArc a b = true) (e x) (e y) ↔
      Relation.TransGen (fun a b => joinedArc b a = true) x y := by
  intro h
  apply alternating_joined_main.2.2.2.2.2.1 e
  have hrev (x y : JoinedVertex) (h : joinedArc y x = true) :
      !joinedSource x = true ∧ !joinedSource y = false := by
    obtain ⟨hy,hx⟩ := joined_alternating y x h
    simp [hx,hy]
  intro x y
  have hs := h x y
  rw [alternating_reachability joinedArc joinedSource joined_alternating,
    alternating_reachability (fun a b => joinedArc b a) (fun a => !joinedSource a) hrev] at hs
  exact Bool.eq_iff_iff.mpr hs

theorem profileWeight_transpose {V Q A : Type*} [Fintype V] [Fintype Q] [CommSemiring A]
    (a : V → V → Bool) (M : Q → Q → A) (α : ColorProfile V Q) :
    profileWeight (fun x y => a y x) M α = profileWeight a (fun x y => M y x) α := by
  unfold profileWeight
  apply sum_congr rfl
  intro f _
  have ht :
      (∏ x, ∏ y, if a y x then M (f x) (f y) else 1) =
        ∏ x, ∏ y, if a x y then M (f y) (f x) else 1 := prod_comm
  rw [ht]

/-- A factor's comparison profile equality is inherited by its
reverse. Applying both replacements and swapping the sum labels
proves the complete join's equality with its reverse. -/
theorem comparison_join_self_reverse_series {V Q A : Type*}
    [Fintype V] [Fintype Q] [LinearOrder Q] [CommSemiring A]
    (a b : V → V → Bool) (y z : A) (x : Q → A)
    (h : ∀ (y z : A) (α : ColorProfile V Q),
      profileWeight a (comparisonWeight y z) α = profileWeight b (comparisonWeight y z) α) :
    colorPartition (completeJoin a (fun x y => b y x)) (comparisonWeight y z) (fun _ => x) =
      colorPartition (fun x y => completeJoin a (fun x y => b y x) y x)
        (comparisonWeight y z) (fun _ => x) := by
  have hrep := completeJoin_profile_congr a b (fun x y => b y x) (fun x y => a y x)
    (comparisonWeight y z) x (h y z) (by
      intro α
      rw [profileWeight_transpose,profileWeight_transpose]
      simp_rw [comparisonWeight_transpose]
      exact (h z y α).symm)
  rw [hrep]
  symmetry
  exact partition_equiv (Equiv.sumComm V V) _ _
    (reverse_completeJoin_swap a (fun x y => b y x)) (comparisonWeight y z) x

end
end EqualBOrientations
