import PmrLogGap.EarValue

namespace PmrLogGap.SparsePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

def Restricted (arc : V → V → Prop) (S Z : Finset V) (x y : V) : Prop :=
  x ∈ S \ Z ∧ y ∈ S \ Z ∧ arc x y

noncomputable def reachable (arc : V → V → Prop) (S Z : Finset V) (x : V) : Finset V := by
  classical
  exact (S \ Z).filter (Relation.ReflTransGen (Restricted arc S Z) x)

theorem reachable_inside (arc : V → V → Prop) (S Z W : Finset V)
    (hW : ∀ x ∈ W, ∀ y ∈ S \ Z, arc x y → y ∈ W)
    {x : V} (hx : x ∈ W) : reachable arc S Z x ⊆ W := by
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hW _ ih _ hstep.2.1 hstep.2.2

theorem reachable_closed (arc : V → V → Prop) (S Z : Finset V) (x : V)
    {u v : V} (hu : u ∈ reachable arc S Z x) (hv : v ∈ S \ Z) (h : arc u v) :
    v ∈ reachable arc S Z x :=
  Finset.mem_filter.mpr ⟨hv,(Finset.mem_filter.mp hu).2.tail ⟨(Finset.mem_filter.mp hu).1,hv,h⟩⟩

def scan (bound : ℕ) (R : V → Finset V) (xs : List V) (U : Finset V) : Finset V :=
  xs.foldl (fun T x => if (T ∪ R x).card ≤ bound then T ∪ R x else T) U

theorem scan_mono (bound : ℕ) (R : V → Finset V) (xs : List V) (U : Finset V) :
    U ⊆ scan bound R xs U := by
  induction xs generalizing U with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    by_cases h : (U ∪ R x).card ≤ bound
    · exact (Finset.subset_union_left : U ⊆ U ∪ R x).trans (by simpa [scan,h] using ih (U ∪ R x))
    · simpa [scan,h] using ih U

theorem scan_bound (bound : ℕ) (R : V → Finset V) (xs : List V) (U : Finset V)
    (hU : U.card ≤ bound) : (scan bound R xs U).card ≤ bound := by
  induction xs generalizing U with
  | nil => exact hU
  | cons x xs ih =>
    by_cases h : (U ∪ R x).card ≤ bound
    · simpa [scan,h] using ih (U ∪ R x) h
    · simpa [scan,h] using ih U hU

theorem scan_contains_witness (d s : ℕ) (R : V → Finset V) (W : Finset V)
    (hW : W.card+2*d ≤ s) (hR : ∀ x ∈ W, x ∈ R x ∧ R x ⊆ W)
    (xs : List V) (U : Finset V) (hf : (scan (s-d) R xs U).card < d) :
    ∀ x ∈ xs, x ∈ W → x ∈ scan (s-d) R xs U := by
  induction xs generalizing U with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx hW'
    have hu : U.card < d := (Finset.card_le_card (scan_mono _ _ _ _)).trans_lt hf
    by_cases hfit : (U ∪ R y).card ≤ s-d
    · simp only [scan,List.foldl_cons,if_pos hfit] at hf ⊢
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact scan_mono _ _ _ _ (Finset.mem_union_right _ (hR x hW').1)
      · exact ih (U ∪ R y) hf x hx' hW'
    · simp only [scan,List.foldl_cons,if_neg hfit] at hf ⊢
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h₁ := Finset.card_union_le U (R x)
        have h₂ := Finset.card_le_card (hR x hW').2
        exact (hfit (by omega)).elim
      · exact ih U hf x hx' hW'

/-- Searching one deletion set and scanning reachable closures finds
a balanced split whenever the witness has at least twice the required
space on its far side. -/
theorem scan_finds_cut (arc : V → V → Prop) (S Z W : Finset V) (d : ℕ)
    (hW : W ⊆ S \ Z) (hsize : d ≤ W.card) (hroom : W.card+2*d ≤ S.card)
    (hclosed : ∀ x ∈ W, ∀ y ∈ S \ Z, arc x y → y ∈ W) :
    ∃ U : Finset V, U ⊆ S \ Z ∧ d ≤ U.card ∧ U.card+d ≤ S.card ∧
      ∀ x ∈ U, ∀ y ∈ S \ U, arc x y → y ∈ Z := by
  classical
  let R := reachable arc S Z
  let U := scan (S.card-d) R (S \ Z).toList ∅
  have hR (x : V) (hx : x ∈ W) : x ∈ R x ∧ R x ⊆ W :=
    ⟨Finset.mem_filter.mpr ⟨hW hx,.refl⟩,reachable_inside arc S Z W hclosed hx⟩
  have hU : d ≤ U.card := by
    by_contra hn
    have hs := scan_contains_witness d S.card R W hroom hR (S \ Z).toList ∅ (by omega : U.card < d)
    have hw : W ⊆ U := fun x hx => hs x (Finset.mem_toList.mpr (hW hx)) hx
    have := Finset.card_le_card hw
    omega
  have hB := scan_bound (S.card-d) R (S \ Z).toList ∅ (by simp)
  have hprop (xs : List V) (T : Finset V) (hT : T ⊆ S \ Z)
      (hc : ∀ u ∈ T, ∀ v ∈ S \ Z, arc u v → v ∈ T) :
      scan (S.card-d) R xs T ⊆ S \ Z ∧
      ∀ u ∈ scan (S.card-d) R xs T, ∀ v ∈ S \ Z, arc u v → v ∈ scan (S.card-d) R xs T := by
    induction xs generalizing T with
    | nil => exact ⟨hT,hc⟩
    | cons x xs ih =>
      by_cases hx : (T ∪ R x).card ≤ S.card-d
      · simp only [scan,List.foldl_cons,if_pos hx]
        apply ih
        · exact Finset.union_subset hT (Finset.filter_subset _ _)
        · intro u hu v hv he
          rcases Finset.mem_union.mp hu with hu | hu
          · exact Finset.mem_union_left _ (hc u hu v hv he)
          · exact Finset.mem_union_right _ (reachable_closed arc S Z x hu hv he)
      · simpa only [scan,List.foldl_cons,if_neg hx] using ih T hT hc
  obtain ⟨hs,hc⟩ := hprop (S \ Z).toList ∅ (Finset.empty_subset _)
    (fun _ h => (Finset.notMem_empty _ h).elim)
  refine ⟨U,hs,hU,by omega,?_⟩
  intro x hx y hy he
  by_contra hn
  have hy' := Finset.mem_sdiff.mp hy
  exact hy'.2 (hc x hx y (Finset.mem_sdiff.mpr ⟨hy'.1,hn⟩) he)

def leaves (σ : V ≃ V) (U : Finset V) := U.filter (fun x => σ x ∉ U)
def enters (σ : V ≃ V) (U : Finset V) :=
  (Finset.univ \ U).filter (fun x => σ x ∈ U)

theorem leaves_card_eq_enters (σ : V ≃ V) (U : Finset V) :
    (leaves σ U).card = (enters σ U).card := by
  have hL : (leaves σ U).image σ = U.image σ \ U := by
    ext x
    simp only [leaves,Finset.mem_image,Finset.mem_filter,Finset.mem_sdiff]
    exact ⟨fun ⟨y,⟨hy,hn⟩,he⟩ => ⟨⟨y,hy,he⟩,he ▸ hn⟩,
      fun ⟨⟨y,hy,rfl⟩,hn⟩ => ⟨y,⟨hy,hn⟩,rfl⟩⟩
  have hR : (enters σ U).image σ = U \ U.image σ := by
    ext x
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hy,hp⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_sdiff.mpr ⟨hp,?_⟩
      rintro hc
      obtain ⟨z,hz,hze⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_sdiff.mp hy).2 (σ.injective hze ▸ hz)
    · intro h
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨y,rfl⟩ := σ.surjective x
      apply Finset.mem_image.mpr
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hy => hn (Finset.mem_image.mpr ⟨y,hy,rfl⟩)⟩,hx⟩,rfl⟩
  have h₁ := congrArg Finset.card hL
  have h₂ := congrArg Finset.card hR
  rw [Finset.card_image_of_injective _ σ.injective, Finset.card_sdiff] at h₁ h₂
  rw [Finset.inter_comm U (U.image σ),Finset.card_image_of_injective _ σ.injective] at h₂
  exact h₁.trans (by rw [Finset.card_image_of_injective _ σ.injective]; exact h₂.symm)

noncomputable def crossing {P : Type*} (part : V → P) (σ : V ≃ V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => part x ≠ part (σ x))

/-- Splitting one reference part adds at most twice its outward
matching flow. The old cut bound and the bounded outgoing
neighborhood give exactly the recurrence 5q+2c. -/
theorem split_crossing {P : Type*} (part : V → P) (σ : V ≃ V)
    (p : P) (U Z : Finset V) (q c : ℕ)
    (hU : ∀ x ∈ U, part x = p) (hq : (crossing part σ).card ≤ q)
    (hZ : Z.card ≤ q+c)
    (hout : ∀ x ∈ U, σ x ∉ U → part (σ x) = p → σ x ∈ Z) :
    (crossing (fun x => (part x, x ∈ U)) σ).card ≤ 5*q+2*c := by
  classical
  let internal := (leaves σ U).filter (fun x => part (σ x) = p)
  have hInt : internal.image σ ⊆ Z := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hout x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2
  have hi := Finset.card_le_card hInt
  rw [Finset.card_image_of_injective _ σ.injective] at hi
  have hle : leaves σ U ⊆ crossing part σ ∪ internal := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    by_cases h : part (σ x) = p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun he => h (he.symm.trans (hU x hx'.1))⟩)
  have hcard := (Finset.card_le_card hle).trans (Finset.card_union_le _ _)
  have hbal := leaves_card_eq_enters σ U
  have hsplit : crossing (fun x => (part x, x ∈ U)) σ ⊆
      crossing part σ ∪ (leaves σ U ∪ enters σ U) := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    by_cases hp : part x = part (σ x)
    · by_cases h₁ : x ∈ U <;> by_cases h₂ : σ x ∈ U
      · exact (hn (Prod.ext hp (propext (iff_of_true h₁ h₂)))).elim
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h₁,h₂⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h₁⟩,h₂⟩))
      · exact (hn (Prod.ext hp (propext (iff_of_false h₁ h₂)))).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  have hnew := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hc := Finset.card_union_le (leaves σ U) (enters σ U)
  omega

def crossingBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 5*crossingBound c i+2*c

theorem crossingBound_closed (c i : ℕ) :
    2*crossingBound c i+c = c*5^i := by
  induction i with
  | zero => simp [crossingBound]
  | succ i ih => simp only [crossingBound,pow_succ]; linarith

end PmrLogGap.SparsePartition
