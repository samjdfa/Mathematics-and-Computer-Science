import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! Random bases, §2.3. We count pairs directly by translation along
one chosen solution of the affine equation for each first row. -/
namespace BasisExchange.RB
open Fintype
open scoped Classical
variable {I K : Type} [Fintype I] [Field K] [Fintype K]

abbrev Rows (I K : Type) := I → K
abbrev Form (I K : Type) [Field K] := Rows I K → Rows I K →ₗ[K] K

/-- All solutions of the affine constraint with no simultaneous pivot in S. -/
abbrev Miss (L : Form I K) (S : Finset I) :=
  {p : Rows I K × Rows I K // L p.1 p.2 = 1 ∧ ∀ i ∈ S, p.1 i = 0 ∨ p.2 i = 0}

private abbrev Avoid (S : Finset I) (K : Type) [Field K] :=
  {p : Rows I K × Rows I K // ∀ i ∈ S, p.1 i = 0 ∨ p.2 i = 0}

private theorem nonzero_card : card {a : K // a ≠ 0} = card K - 1 := by
  rw [card_subtype_compl (fun a : K => a = 0)]
  simp

private theorem capacity (S : Finset I) :
    card (Avoid S K) ≤ (2 * card K - 1) ^ S.card * (card K ^ 2) ^ (card I - S.card) := by
  let cell := {p : K × K // p.1 = 0 ∨ p.2 = 0}
  let f : cell → K ⊕ {a : K // a ≠ 0} := fun p =>
    if h : p.val.1 = 0 then Sum.inl p.val.2 else Sum.inr ⟨p.val.1,h⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩,hp⟩ ⟨⟨c,d⟩,hq⟩
    change a = 0 ∨ b = 0 at hp
    change c = 0 ∨ d = 0 at hq
    by_cases h : a = 0 <;> by_cases k : c = 0 <;> simp [f,h,k]
    · intro he; exact Subtype.ext (Prod.ext rfl he)
    · intro he
      exact Subtype.ext (Prod.ext he ((hp.resolve_left h).trans (hq.resolve_left k).symm))
  have hc : card cell ≤ 2 * card K - 1 := by
    have := card_le_of_injective f hf
    rw [card_sum, nonzero_card] at this
    have : 0 < card K := card_pos
    omega
  let enc : Avoid S K → (↥S → cell) × (↥(Sᶜ) → K × K) := fun p =>
    (fun i => ⟨(p.val.1 i,p.val.2 i),p.property i i.property⟩,
     fun i => (p.val.1 i,p.val.2 i))
  have hi : Function.Injective enc := by
    intro p r h
    have e (i : I) : (p.val.1 i, p.val.2 i) = (r.val.1 i, r.val.2 i) := by
      by_cases hi : i ∈ S
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨i,hi⟩)
      · exact congrFun (congrArg Prod.snd h) ⟨i,Finset.mem_compl.mpr hi⟩
    exact Subtype.ext (Prod.ext (funext fun i => congrArg Prod.fst (e i))
      (funext fun i => congrArg Prod.snd (e i)))
  have hb := card_le_of_injective enc hi
  rw [card_prod, card_fun, card_fun, card_prod, card_coe, card_coe, Finset.card_compl,
      ← pow_two] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))

/-- Capacity of all coordinatewise-disjoint pairs, before requiring
either row to be nonzero. -/
theorem disjoint_pairs_card :
    card {p : Rows I K × Rows I K // ∀ i, p.1 i = 0 ∨ p.2 i = 0} ≤
      (2 * card K - 1) ^ card I := by
  let e : {p : Rows I K × Rows I K // ∀ i, p.1 i = 0 ∨ p.2 i = 0} →
      Avoid (Finset.univ : Finset I) K :=
    fun p => ⟨p.val, fun i _ => p.property i⟩
  have he : Function.Injective e := by
    intro p r h
    apply Subtype.ext
    exact congrArg (fun q : Avoid (Finset.univ : Finset I) K => q.val) h
  exact (card_le_of_injective e he).trans (by simpa using capacity (K := K) (Finset.univ : Finset I))

/-- The extra type E indexes rows that have no solution with disjoint supports. -/
private theorem count_aux (L : Form I K) (h0 : L 0 = 0) (S : Finset I)
    {E : Type} [Fintype E] (e : E → Rows I K) (he : Function.Injective e)
    (nz : ∀ t, e t ≠ 0) (exc : ∀ t (p : Miss L S), p.val.1 ≠ e t) :
    card (Miss L S) * card K + (card K ^ card I + card E) ≤
      (2 * card K - 1) ^ S.card * (card K ^ 2) ^ (card I - S.card) := by
  let A (a b : Rows I K) := L a b = 1 ∧ ∀ i ∈ S, a i = 0 ∨ b i = 0
  let w (a : Rows I K) := if h : ∃ b, A a b then h.choose else 0
  have hw (p : Miss L S) : A p.val.1 (w p.val.1) := by
    have h : ∃ b, A p.val.1 b := ⟨p.val.2,p.property⟩
    unfold w
    rw [dif_pos h]
    exact h.choose_spec
  let shift (p : Miss L S) (c : K) := p.val.2 + (c - 1) • w p.val.1
  have recover (p : Miss L S) (c : K) : L p.val.1 (shift p c) = c := by
    simp [shift,p.property.1,(hw p).1,add_comm]
  let f : Miss L S × K → Avoid S K := fun ⟨p,c⟩ => ⟨(p.val.1,shift p c),by
    intro i hi
    by_cases z : p.val.1 i = 0
    · exact Or.inl z
    · exact Or.inr (by simp [shift,(p.property.2 i hi).resolve_left z,((hw p).2 i hi).resolve_left z])⟩
  have hf : Function.Injective f := by
    rintro ⟨p,c⟩ ⟨r,d⟩ eq
    have a : p.val.1 = r.val.1 := congrArg (fun z => z.val.1) eq
    have b : shift p c = shift r d := congrArg (fun z => z.val.2) eq
    have k : c = d := by rw [← recover p c, a, b, recover]
    unfold shift at b
    rw [a,k] at b
    exact Prod.ext (Subtype.ext (Prod.ext a (add_right_cancel b))) k
  let g : Rows I K → Avoid S K := fun b => ⟨(0,b),fun _ _ => Or.inl rfl⟩
  let j : E → Avoid S K := fun t => ⟨(e t,0),fun _ _ => Or.inr rfl⟩
  have hg : Function.Injective g := fun _ _ h => congrArg (fun z => z.val.2) h
  have hj : Function.Injective j := fun _ _ h => he (congrArg (fun z => z.val.1) h)
  have gj := hg.sumElim hj (fun _ t h => nz t (congrArg (fun z => z.val.1) h.symm))
  have all := hf.sumElim gj (by
    rintro ⟨p,c⟩ (b|t) h
    · have a : p.val.1 = 0 := congrArg (fun z => z.val.1) h
      have hh := p.property.1
      rw [a,h0] at hh
      exact zero_ne_one hh
    · exact exc t p (congrArg (fun z => z.val.1) h))
  have bound := (card_le_of_injective _ all).trans (capacity S)
  rwa [card_sum,card_sum,card_prod,show card (Rows I K) = card K ^ card I from card_fun] at bound


/-- Lemma 2.2, arbitrary S. Here m = card I, q = card K, s = S.card.
The count N of misses satisfies qN + q^m ≤ (2q-1)^s q^(2(m-s)). -/
theorem subset_miss (L : Form I K) (h0 : L 0 = 0) (S : Finset I) :
    card (Miss L S) * card K + card K ^ card I ≤
      (2 * card K - 1) ^ S.card * (card K ^ 2) ^ (card I - S.card) := by
  simpa using count_aux L h0 S (E := Empty) Empty.elim (by intro a; cases a)
    (by intro a; cases a) (by intro a; cases a)

/-- Lemma 2.2, sharper numerator for the full set of free labels. -/
theorem full_miss [Nonempty I] (L : Form I K) (h0 : L 0 = 0) :
    card (Miss L Finset.univ) * card K + (card K ^ card I + (card K - 1) ^ card I) ≤
      (2 * card K - 1) ^ card I := by
  let e (x : I → {c : K // c ≠ 0}) (i : I) := (x i).val
  have he : Function.Injective e := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have hn : ∀ t, e t ≠ 0 := by
    intro t h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (t i).property (congrFun h i)
  have exc (t) (p : Miss L Finset.univ) (eq : p.val.1 = e t) : False := by
    have hz : p.val.2 = 0 := by
      funext i
      exact (p.property.2 i (Finset.mem_univ _)).resolve_left
        (by rw [eq]; exact (t i).property)
    have h := p.property.1
    rw [hz,map_zero] at h
    exact zero_ne_one h
  have h := count_aux L h0 Finset.univ e he hn exc
  rw [card_fun, nonzero_card] at h
  simpa using h


abbrev Solutions (L : Form I K) :=
  {p : Rows I K × Rows I K // L p.1 p.2 = 1}

/-- Each nonzero first row gives a nonempty affine hyperplane. This is the
normalizing count; keeping a factor q avoids division and truncated exponents. -/
theorem total (L : Form I K) (h0 : L 0 = 0)
    (onto : ∀ a, a ≠ 0 → ∃ b, L a b = 1) :
    card (Solutions L) * card K = (card K ^ card I - 1) * card K ^ card I := by
  let A := {a : Rows I K // a ≠ 0}
  let w (a : A) := (onto a.val a.property).choose
  have hw (a : A) : L a.val (w a) = 1 := (onto a.val a.property).choose_spec
  let row (p : Solutions L) : A := ⟨p.val.1,by
    intro e
    have h := p.property
    rw [e,h0] at h
    exact zero_ne_one h⟩
  let f : Solutions L × K → A × Rows I K :=
    fun ⟨p,c⟩ => (row p, p.val.2 + (c - 1) • w (row p))
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p,c⟩ ⟨r,d⟩ eq
      have a : row p = row r := congrArg Prod.fst eq
      have b : p.val.2 + (c - 1) • w (row p) = r.val.2 + (d - 1) • w (row r) :=
        congrArg Prod.snd eq
      have val (u : Solutions L) (v : K) :
          L (row u).val (u.val.2 + (v - 1) • w (row u)) = v := by
        have h : L (row u).val u.val.2 = 1 := u.property
        simp [h,hw,add_comm]
      have k : c = d := by rw [← val p c, b, a, val]
      rw [a,k] at b
      exact Prod.ext (Subtype.ext (Prod.ext (congrArg Subtype.val a) (add_right_cancel b))) k
    · rintro ⟨a,b⟩
      let c := L a.val b
      let p : Solutions L := ⟨(a.val,b - (c - 1) • w a),by
        change L a.val (b - (c - 1) • w a) = 1
        rw [map_sub,map_smul,hw,smul_eq_mul,mul_one,sub_sub_cancel]⟩
      refine ⟨(p,c),Prod.ext rfl ?_⟩
      exact sub_add_cancel b ((c - 1) • w a)
  have hc : card A = card K ^ card I - 1 := by
    change card {a : I → K // ¬ a = 0} = _
    rw [card_subtype_compl (fun a : I → K => a = 0)]
    simp [card_fun]
  have h := card_congr (Equiv.ofBijective f bij)
  rwa [card_prod,card_prod,hc,show card (Rows I K) = card K ^ card I from card_fun] at h
end BasisExchange.RB

