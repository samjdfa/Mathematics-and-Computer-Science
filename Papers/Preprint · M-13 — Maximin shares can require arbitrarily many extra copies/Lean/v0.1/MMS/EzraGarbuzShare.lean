import MMS.PrescribedCopy

open scoped BigOperators

namespace MMS.EG

noncomputable instance (n k : ℕ) : Fintype (Good n k) := by
  classical
  let U := (Bool ⊕ (Fin 3 × Fin (2*k))) ⊕ (Fin k ⊕ Fin (n-2*k-2))
  let f : Good n k → U := fun g => match g with
    | .P => .inl (.inl false)
    | .Q => .inl (.inl true)
    | .X j => .inl (.inr (0,j))
    | .Y j => .inl (.inr (1,j))
    | .Z j => .inl (.inr (2,j))
    | .G i => .inr (.inl i)
    | .D i => .inr (.inr i)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  letI := Finite.of_injective f hf
  exact Fintype.ofFinite _

def FullDivision {A M : Type*} (B : A → Finset M) : Prop :=
  Pairwise (fun a b => Disjoint (B a) (B b)) ∧ ∀ g, ∃ a, g ∈ B a

theorem full_division_total {A M : Type*} [Fintype A] [Fintype M]
    [DecidableEq M] (B : A → Finset M) (h : FullDivision B) (w : M → ℤ) :
    (∑ a, ∑ g ∈ B a, w g) = ∑ g, w g := by
  classical
  have hAll : Finset.univ.biUnion B = Finset.univ := by
    ext g
    obtain ⟨i,hi⟩ := h.2 g
    simp only [Finset.mem_univ,iff_true]
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  rw [← Finset.sum_biUnion,hAll]
  exact fun i _ j _ hne => h.1 hne

theorem divider_partition_exact {n k : ℕ} (S : Finset (Fin (2*k)))
    (hcard : S.card = k) (hweight : ∑ j ∈ S, x j = U k) :
    ∃ B : Slot n k → Finset (Good n k), FullDivision B ∧
      ∀ a, (∑ g ∈ B a, value S g) = 3*T k := by
  classical
  let e : {j : Fin (2*k) // j ∈ S} ≃ Fin k :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe,hcard])
  refine ⟨bundles e,⟨?_,?_⟩,?_⟩
  · intro a b hab
    exact Finset.disjoint_left.mpr (fun g ha hb =>
      hab (((mem_bundles e _ _).mp ha).symm.trans ((mem_bundles e _ _).mp hb)))
  · intro g
    exact ⟨owner e g,(mem_bundles e _ _).mpr rfl⟩
  · rintro (a | (j | i))
    · obtain ⟨hp,hq⟩ := special_values (n := n) S S hcard hweight
      cases a
      · simpa [bundles] using hp
      · simpa [bundles] using hq
    · by_cases hj : j ∈ S
      · simp [bundles,hj,Finset.sum_insert,value]
        ring
      · simp [bundles,hj,Finset.sum_insert,value]
        ring
    · simp [bundles,value]

/-- The partition proves attainment at 3T, and total value forces
an upper bound of 3T in every other division into n bundles. -/
theorem exact_share {n k : ℕ} (hn : 2*k+2 ≤ n) (S : Finset (Fin (2*k)))
    (hcard : S.card = k) (hweight : ∑ j ∈ S, x j = U k) :
    Fintype.card (Slot n k) = n ∧
      (∃ B : Slot n k → Finset (Good n k), FullDivision B ∧
        ∀ a, (∑ g ∈ B a, value S g) = 3*T k) ∧
      ∀ C : Slot n k → Finset (Good n k), FullDivision C →
        ∃ a, (∑ g ∈ C a, value S g) ≤ 3*T k := by
  classical
  have hsize : Fintype.card (Slot n k) = n := by
    simp only [Slot,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  obtain ⟨B,hB,hExact⟩ := divider_partition_exact (n := n) S hcard hweight
  refine ⟨hsize,⟨B,hB,hExact⟩,fun C hC => ?_⟩
  by_contra! h
  have hl : (∑ a : Slot n k, (3*T k:ℤ)) < ∑ a, ∑ g ∈ C a, value S g :=
    Finset.sum_lt_sum_of_nonempty (show (Finset.univ : Finset (Slot n k)).Nonempty from
      ⟨Sum.inl false,Finset.mem_univ _⟩) (fun a _ => h a)
  have hMass := full_division_total B hB (value S)
  simp_rw [hExact] at hMass
  rw [full_division_total C hC,hMass] at hl
  exact (lt_irrefl _) hl

/-- The repaired allocation meets the actual MMS of each recipient
in the numbered large-instance goods. -/
theorem prescribed_copy_at_MMS {n k : ℕ} (hn : 2*k+2 ≤ n) (hk : 1 ≤ k)
    (labels : Slot n k → Finset (Fin (2*k))) (hcard : ∀ a, (labels a).card = k)
    (hweight : ∀ a, ∑ j ∈ labels a, x j = U k) (copy : Good n k) :
    (∀ a, (∃ B : Slot n k → Finset (Good n k), FullDivision B ∧
      ∀ j, (∑ g ∈ B j, value (labels a) g) = 3*T k) ∧
      (∀ C : Slot n k → Finset (Good n k), FullDivision C →
        ∃ j, (∑ g ∈ C j, value (labels a) g) ≤ 3*T k)) ∧
    ∃ C B : Slot n k → Finset (Good n k), FullDivision B ∧
      (∀ a, 3*T k ≤ ∑ g ∈ C a, value (labels a) g) ∧
      ∃ P : Slot n k ≃ Slot n k, ∃ recipient : Slot n k,
        ∀ a, C a = if a = recipient then insert copy (B (P a)) else B (P a) := by
  classical
  constructor
  · exact fun a => (exact_share hn (labels a) (hcard a) (hweight a)).2
  · obtain ⟨C,hC,B,hDis,hCover,P,a,hEq⟩ := prescribed_good_full hk labels hcard hweight copy
    exact ⟨C,B,⟨hDis,hCover⟩,hC,P,a,hEq⟩

end MMS.EG
