import PmrLogGap.EarValue

namespace PmrLogGap.Pendant

open RelativeRoute

variable {B W : Type*} [Fintype B] [Fintype W] {adj : B → W → Prop}

def Adj (adj : B → W → Prop) (a : B) (r : ℕ) :
    B ⊕ Fin r → W ⊕ Fin r → Prop
  | .inl x,.inl y => adj x y
  | .inl x,.inr i => x = a ∧ i.val = 0
  | .inr _,.inl _ => False
  | .inr i,.inr j => j = i ∨ j.val = i.val+1

def lift (a : B) (r : ℕ) (M : Perfect adj) : Perfect (Adj adj a r) :=
  ⟨Equiv.sumCongr M.val (Equiv.refl _),fun x => by
    cases x with
    | inl x => exact M.property x
    | inr i => exact Or.inl rfl⟩

/-- The leaf forces every new pair, including the pair adjacent to
the old attachment vertex. No matching can use the attachment edge. -/
theorem padding_forced {a : B} {r : ℕ} (M : Perfect (Adj adj a r)) (i : Fin r) :
    M.val (.inr i) = .inr i := by
  induction he : r-1-i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have hE := M.property (.inr i)
    cases h : M.val (.inr i) with
    | inl w => exact (by rw [h] at hE; exact hE)
    | inr j =>
      rw [h] at hE
      rcases hE with rfl | hnext
      · rfl
      · have hj := j.isLt
        have hl : r-1-j.val < k := by omega
        have hIt := ih _ hl j rfl
        have hEq := Sum.inr.inj (M.val.injective (h.trans hIt.symm))
        have hi' := congrArg Fin.val hEq
        omega

noncomputable def restrict {a : B} {r : ℕ} (M : Perfect (Adj adj a r)) : Perfect adj := by
  classical
  have h (x : B) : ∃ y : W, M.val (.inl x) = .inl y := by
    cases hM : M.val (.inl x) with
    | inl y => exact ⟨y,rfl⟩
    | inr i =>
      have he := M.val.injective (hM.trans (padding_forced M i).symm)
      contradiction
  let f (x : B) := Classical.choose (h x)
  have hf (x : B) : M.val (.inl x) = .inl (f x) := Classical.choose_spec (h x)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun x => ?_⟩
  · intro x y he
    exact Sum.inl.inj (M.val.injective ((hf x).trans ((congrArg Sum.inl he).trans (hf y).symm)))
  · intro y
    obtain ⟨x,hx⟩ := M.val.surjective (.inl y)
    cases x with
    | inl x => exact ⟨x,Sum.inl.inj ((hf x).symm.trans hx)⟩
    | inr i => rw [padding_forced] at hx; contradiction
  · have hh := M.property (.inl x)
    rw [hf x] at hh
    exact hh

theorem restrict_spec {a : B} {r : ℕ} (M : Perfect (Adj adj a r)) (x : B) :
    M.val (.inl x) = .inl ((restrict M).val x) := by
  unfold restrict
  exact Classical.choose_spec _

theorem lift_restrict {a : B} {r : ℕ} (M : Perfect (Adj adj a r)) :
    lift a r (restrict M) = M := by
  apply Subtype.ext
  ext x
  cases x with
  | inl x => exact (restrict_spec M x).symm
  | inr i => exact (padding_forced M i).symm

theorem restrict_lift (a : B) (r : ℕ) (M : Perfect adj) : restrict (lift a r M) = M := by
  apply Subtype.ext
  ext x
  exact (Sum.inl.inj (restrict_spec (lift a r M) x)).symm

theorem lift_cycle (a : B) (r : ℕ) {M N : Perfect adj} {h : ℕ}
    (H : Cycle M N h) : Cycle (lift a r M) (lift a r N) h := by
  obtain ⟨c,hh,hi,hn,hout⟩ := H
  refine ⟨Sum.inl ∘ c,hh,Sum.inl_injective.comp hi,fun i => congrArg Sum.inl (hn i),?_⟩
  rintro (x | i) hx
  · exact congrArg Sum.inl (hout x (fun ⟨j,hj⟩ => hx ⟨j,congrArg Sum.inl hj⟩))
  · rfl

theorem restrict_cycle {a : B} {r : ℕ} {M N : Perfect (Adj adj a r)} {h : ℕ}
    (H : Cycle M N h) : Cycle (restrict M) (restrict N) h := by
  classical
  obtain ⟨c,hh,hi,hn,hout⟩ := H
  have hc (i : Fin h) : ∃ x : B, c i = .inl x := by
    cases hci : c i with
    | inl x => exact ⟨x,rfl⟩
    | inr j =>
      have he := hn i
      rw [hci,padding_forced N] at he
      have hfixed := padding_forced M j
      have hIdx := hi (hci.trans (M.val.injective (hfixed.trans he)))
      have hv := congrArg Fin.val hIdx
      have hil := i.isLt
      by_cases h' : i.val+1 < h
      · rw [Nat.mod_eq_of_lt h'] at hv
        omega
      · rw [show i.val+1=h by omega,Nat.mod_self] at hv
        omega
  let d (i : Fin h) := Classical.choose (hc i)
  have hd (i : Fin h) : c i = .inl (d i) := Classical.choose_spec (hc i)
  refine ⟨d,hh,fun i j h => hi ((hd i).trans ((congrArg Sum.inl h).trans (hd j).symm)),?_,?_⟩
  · intro i
    have he := hn i
    rw [hd,hd,restrict_spec N,restrict_spec M] at he
    exact Sum.inl.inj he
  · intro x hx
    have he := hout (.inl x) (fun ⟨i,hi⟩ => hx ⟨i,Sum.inl.inj ((hd i).symm.trans hi)⟩)
    rw [restrict_spec N,restrict_spec M] at he
    exact Sum.inl.inj he

/-- The even pendant padding induces an exact isomorphism of all
cap-restricted reconfiguration graphs. -/
theorem padding_preserves_cap (a : B) (r cap : ℕ) (M N : Perfect adj) :
    Ear.CapRoute Cycle cap (lift a r M) (lift a r N) ↔ Ear.CapRoute Cycle cap M N := by
  constructor
  · intro h
    have h' {P Q : Perfect (Adj adj a r)} (h : Ear.CapRoute Cycle cap P Q) :
        Ear.CapRoute Cycle cap (restrict P) (restrict Q) := by
      induction h with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨k,hk,he⟩ := h
        exact .tail ih ⟨k,hk,restrict_cycle he⟩
    simpa [restrict_lift] using h' h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨k,hk,he⟩ := h
      exact .tail ih ⟨k,hk,lift_cycle a r he⟩

/-- The ear length and padding in Proposition transfer give exactly
20m vertices and the sharp crossing cap 9m−gap+(d−D)/2, written
without subtraction in the cap identity. -/
theorem transfer_parameters (m D gap k : ℕ)
    (hD : D%2 = 1) (hfit : D+2*gap ≤ 2*m-1) (hk : 2*k+1 ≤ 2*m-1) :
    let r := (2*(9*m-gap)-D)/2
    let pad := 10*m-(m+r)
    0 < r ∧ m ≤ r ∧ 2*(m+r+pad) = 20*m ∧
      2*r+1 = 2*(9*m-gap)-D ∧
      2*(r+1+k)+D = 2*(9*m-gap)+(2*k+1) ∧
      (2*k+1 ≤ D → r+1+k ≤ 9*m-gap) ∧
      (D+2*gap ≤ 2*k+1 → 9*m ≤ r+1+k) := by
  dsimp only
  omega

end PmrLogGap.Pendant
