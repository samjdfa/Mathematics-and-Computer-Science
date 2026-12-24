import PmrLogGap.SparsePartition

open scoped BigOperators

namespace PmrLogGap.DirectedBall

variable {V : Type*} [Fintype V] [DecidableEq V]

inductive Walk (arc : V → V → Prop) : V → V → ℕ → Prop
  | nil (x) : Walk arc x x 0
  | tail {x y z l} : Walk arc x y l → arc y z → Walk arc x z (l+1)

noncomputable def ball (arc : V → V → Prop) (x : V) (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∃ l ≤ t, Walk arc x y l)

theorem ball_mono (arc : V → V → Prop) (x : V) :
    Monotone (ball arc x) := by
  intro s t h y hy
  obtain ⟨l,hl,hw⟩ := (Finset.mem_filter.mp hy).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl.trans h,hw⟩

theorem neighbor_ball (arc : V → V → Prop) (x : V) (t : ℕ) {u v : V}
    (hu : u ∈ ball arc x t) (h : arc u v) : v ∈ ball arc x (t+1) := by
  obtain ⟨l,hl,hw⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l+1,Nat.succ_le_succ hl,.tail hw h⟩

theorem adjacent_layer_small (arc : V → V → Prop) (x : V) (d p : ℕ)
    (hd : 0 < d) (hp : Fintype.card V ≤ p) :
    ∃ t, d ≤ t ∧ t < 2*d ∧
      (ball arc x (t+1) \ ball arc x t).card ≤ (p+d-1)/d := by
  classical
  let a := fun t => (ball arc x (t+1) \ ball arc x t).card
  let b := fun t => (ball arc x t).card
  have hab (t : ℕ) : a t+b t = b (t+1) := by
    exact Finset.card_sdiff_add_card_eq_card (ball_mono arc x (Nat.le_succ t))
  have hsum (i : ℕ) : (∑ j ∈ Finset.range i, a (d+j)) + b d = b (d+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h := hab (d+i)
      omega
  have hk : (∑ i ∈ Finset.range d, a (d+i)) ≤ p := by
    have h := hsum d
    have hcard : b (d+d) ≤ p := (Finset.card_le_univ _).trans hp
    omega
  let c := (p+d-1)/d
  by_contra H
  push_neg at H
  have hlow : (∑ _i ∈ Finset.range d, c+1) ≤ ∑ i ∈ Finset.range d, a (d+i) :=
    Finset.sum_le_sum (fun i hi => Nat.succ_le_of_lt (H (d+i) (by omega)
      (by have := Finset.mem_range.mp hi; omega)))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlow
  have hrem := Nat.mod_add_div (p+d-1) d
  have hφ : d*c ≤ p+d-1 := Nat.mul_div_le _ _
  have hmul : d*(c+1) = d*c+d := Nat.mul_succ d c
  have hms : (p+d-1)%d < d := Nat.mod_lt _ hd
  have h₀ : p ≤ p+d-1 := by omega
  have hdc : d*c = d*((p+d-1)/d) := rfl
  rw [← hdc] at hrem
  omega

/-- A critical directed k-cycle has a ball with a large inside and
outside and a small next layer, once the cycle-distance inequality
has been proved for directed paths. -/
theorem forced_ball (arc : V → V → Prop) (p d k : ℕ)
    (hp : Fintype.card V ≤ p) (hd : 0 < d) (hk : 6*d ≤ k)
    (c : Fin k → V) (hci : Function.Injective c)
    (hcycle : ∀ i, arc (c i) (c ⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩))
    (hmetric : ∀ (i : Fin k) l, Walk arc (c ⟨0,by omega⟩) (c i) l →
      min i.val (k-i.val) ≤ l) :
    ∃ U : Finset V, d ≤ U.card ∧ U.card+2*d ≤ Fintype.card V ∧
      ((Finset.univ.filter (fun v => ∃ u ∈ U, arc u v)) \ U).card ≤ (p+d-1)/d := by
  classical
  let x := c ⟨0,by omega⟩
  obtain ⟨t,hdt,htd,hlayer⟩ := adjacent_layer_small arc x d p hd hp
  let U := ball arc x t
  have htk : t < k := by omega
  have pth (j : ℕ) (hj : j < k) : Walk arc x (c ⟨j,hj⟩) j := by
    induction j with
    | zero => exact .nil _
    | succ j ih =>
      have hj' : j < k := by omega
      have he := hcycle ⟨j,hj'⟩
      rw [Nat.mod_eq_of_lt hj] at he
      exact (ih hj').tail he
  let inside (i : Fin (t+1)) : U :=
    ⟨c ⟨i.val,by have := i.isLt; omega⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,i.val,by have := i.isLt; omega,pth i.val (by have := i.isLt; omega)⟩⟩
  have hi : Function.Injective inside := by
    intro i j h
    exact Fin.ext (congrArg Fin.val (hci (congrArg Subtype.val h)))
  have hU : t+1 ≤ U.card := by simpa using Fintype.card_le_of_injective inside hi
  let outside (i : Fin (2*d)) : (Finset.univ \ U : Finset V) :=
    ⟨c ⟨2*d+i.val,by have := i.isLt; omega⟩,by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro h
      obtain ⟨l,hl,hw⟩ := (Finset.mem_filter.mp h).2
      have hm := hmetric ⟨2*d+i.val,by have := i.isLt; omega⟩ l hw
      have hi := i.isLt
      change min (2*d+i.val) (k-(2*d+i.val)) ≤ l at hm
      rw [min_le_iff] at hm
      omega⟩
  have ho : Function.Injective outside := by
    intro i j h
    have he := congrArg Fin.val (hci (congrArg Subtype.val h))
    change 2*d+i.val = 2*d+j.val at he
    exact Fin.ext (Nat.add_left_cancel he)
  have hOut : 2*d ≤ (Finset.univ \ U : Finset V).card := by
    simpa using Fintype.card_le_of_injective outside ho
  have hparts := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  rw [Finset.card_univ] at hparts
  refine ⟨U,by omega,by omega,?_⟩
  apply le_trans (Finset.card_le_card ?_) hlayer
  intro v hv
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨u,hu,harc⟩ := (Finset.mem_filter.mp ha).2
  exact Finset.mem_sdiff.mpr ⟨neighbor_ball arc x t hu harc,hn⟩

end PmrLogGap.DirectedBall
