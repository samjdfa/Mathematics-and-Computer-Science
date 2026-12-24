import MMS.FeigeGrinbergSoloSupply

namespace MMS.FG

/-- Match the occurrence index within each kind to its numbered
original. Exact counts make this a bijection. -/
theorem exact_labelled_supply (ell b Δ : ℕ) (xs : List Kind)
    (h : ∀ a, xs.count a = supply ell b Δ a) :
    ∃ f : Fin xs.length ≃ Original ell b Δ, ∀ i, (f i).1 = xs.get i := by
  classical
  let fiber (a : Kind) := {i : Fin xs.length // xs.get i = a}
  have hr (a : Kind) : Fintype.card (fiber a) = supply ell b Δ a := by
    have hc := filtered_positions xs (fun k => k=a)
    change Fintype.card {i : Fin xs.length // xs.get i = a} = _
    rw [Fintype.card_subtype,← h a]
    simpa [List.count_eq_length_filter] using hc
  let e (a : Kind) : fiber a ≃ Fin (supply ell b Δ a) := Fintype.equivOfCardEq (by simp [hr])
  let classify : Fin xs.length ≃ (Σ a, fiber a) :=
    ⟨fun i => ⟨xs.get i,⟨i,rfl⟩⟩,fun a => a.2.val,fun _ => rfl,by
      rintro ⟨a,⟨i,rfl⟩⟩
      rfl⟩
  let f : Original ell b Δ ≃ (Σ a, fiber a) :=
    ⟨fun a => ⟨a.1,(e a.1).symm a.2⟩,fun a => ⟨a.1,e a.1 a.2⟩,
      fun a => by cases a; simp,fun a => by cases a; simp⟩
  exact ⟨classify.trans f.symm,fun _ => rfl⟩

private theorem completeSolo_value (ell b Δ : ℕ) (τ : Bool) (B : List Kind)
    (h : B ∈ completeSolo ell b Δ τ) : bundleValue ell τ B = share ell := by
  rcases List.mem_cons.mp h with rfl | h
  · have hv := solo_exact_values ell b Δ τ (soloTop τ) (by simp [soloDivision])
    simp only [bundleValue,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
      value,weight,deduction,mul_zero,sub_zero,nsmul_zero,zero_add] at hv ⊢
    exact hv
  · exact solo_exact_values ell b Δ τ B (List.mem_cons_of_mem _ h)

private theorem exact_bundle_partition (I : Good → Kind) (B : List (List Kind)) (m : ℕ)
    (hMap : ((List.range m).map I).Perm B.flatten) :
    ∃ p : Allocation, IsPartition B.length m p ∧ p.map (List.map I) = B := by
  classical
  obtain ⟨ids,hi,hv⟩ := map_lift I _ _ hMap
  obtain ⟨p,hf,hp⟩ := lift_schedule I B ids hv
  refine ⟨p,⟨?_,?_⟩,hp⟩
  · rw [← hp,List.length_map]
  · rwa [hf]

def fgNumericKind (ell b Δ : ℕ) (g : Good) : Kind :=
  ((completeSolo ell b Δ false).flatten[g]?).getD .zero

/-- The individual MMS of both valuations is exactly μ on the
same numbered multiset of goods. -/
theorem fg_exact_MMS (ell b Δ : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) (τ : Bool) :
    let m := (completeSolo ell b Δ false).flatten.length
    IsMMS (4*b-2+Δ) m (fun g => value ell τ (fgNumericKind ell b Δ g)) (share ell) := by
  classical
  let I := fgNumericKind ell b Δ
  let m := (completeSolo ell b Δ false).flatten.length
  let B := completeSolo ell b Δ τ
  have hI : (List.range m).map I = (completeSolo ell b Δ false).flatten := by
    apply List.ext_getElem (by simp [m])
    intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    simp [I,fgNumericKind,List.getElem?_eq_getElem hj]
  have hPerm : ((List.range m).map I).Perm B.flatten := by
    rw [hI,List.perm_iff_count]
    intro a
    exact (completeSolo_inventory ell b Δ false he hb₁ hb₂ a).trans
      (completeSolo_inventory ell b Δ τ he hb₁ hb₂ a).symm
  have hLen : B.length = 4*b-2+Δ := by
    have h : B.length = (soloDivision ell b Δ τ).length := rfl
    rw [h,soloDivision_length ell b Δ τ he hb₁ hb₂]
  obtain ⟨p,hp,hMap⟩ := exact_bundle_partition I B m hPerm
  have hValue (l : Bundle) (hl : l ∈ p) :
      worth (fun g => value ell τ (I g)) l = share ell := by
    rw [worth_tot I _ (value ell τ)]
    exact completeSolo_value ell b Δ τ (l.map I)
      (by rw [← hMap]; exact List.mem_map.mpr ⟨l,hl,rfl⟩)
  have hn : 0 < B.length := by
    have : 0 < (2:ℕ)^(ell-1) := by positivity
    omega
  rw [← hLen]
  apply mms_from_average _ _ _ _ hn _ p hp
  · rw [← worth_perm _ hp.2,← total_eq_flatten,← hp.1]
    clear hp hMap
    induction p with
    | nil => rfl
    | cons l p ih =>
      rw [totalWorth,List.length_cons,repeated,hValue l (by simp)]
      exact congrArg (share ell+·) (ih (fun l hl => hValue l (by simp [hl])))
  · exact (all_iff _ _ _).mpr (fun l hl => (hValue l hl).ge)

/-- Any positive original chosen in either balanced family can be
copied once and used in an allocation meeting both actual MMS values. -/
theorem fg_balanced_family (ell b Δ n x₀ x₁ : ℕ)
    (he : 1 ≤ ell) (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell)
    (hFam : ell = 1 ∨ 4 ≤ b) (hn : n=4*b-2+Δ)
    (hn' : x₀+x₁ = n) (hx₀ : x₀ ≤ x₁+1) (hx₁ : x₁ ≤ x₀+1)
    (copy : Original ell b Δ) (hPositive : 0 < value ell false copy.1 ∨ 0 < value ell true copy.1) :
    ∃ (g : Fin n → Bool) (A B : Fin n → Finset (Original ell b Δ)) (j : Fin n),
      (Finset.univ.filter (fun i => g i = false)).card = x₀ ∧
      (Finset.univ.filter (fun i => g i = true)).card = x₁ ∧
      (∀ i, share ell ≤ ∑ x ∈ A i, value ell (g i) x.1) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ copy ∉ B j ∧
      (∀ i, A i = if i=j then insert copy (B i) else B i) ∧
      ∀ τ, IsMMS n (completeSolo ell b Δ false).flatten.length
        (fun g => value ell τ (fgNumericKind ell b Δ g)) (share ell) := by
  classical
  subst n
  have hI (k : ℕ) (h : copy.1 = .inter k) : k < ell := by
    have hStock := copy.2.isLt
    rw [h] at hStock
    by_contra hk
    simp [supply,carry_outside ell b k (by omega)] at hStock
  have hB (k : ℕ) (h : copy.1 = .bottom k) : k ≤ ell := by
    have hStock := copy.2.isLt
    rw [h] at hStock
    cases k with
    | zero => omega
    | succ k =>
      by_contra hk
      simp [supply,hk] at hStock
  have hPos : copy.1 ≠ .zero := by
    intro h
    rw [h] at hPositive
    simp [value,weight,deduction] at hPositive
  obtain ⟨g,A,B,j,ha,hb,hval,hDis,hCopy,hDef⟩ :=
    prescribed_group_allocation ell b Δ x₀ x₁ he hb₁ hb₂ hFam hn' hx₀ hx₁ copy hI hB hPos
  exact ⟨g,A,B,j,ha,hb,hval,hDis,hCopy,hDef,fg_exact_MMS ell b Δ he hb₁ hb₂⟩

end MMS.FG

namespace MMS.FG

theorem power_family_bounds (ell : ℕ) (he : 1 ≤ ell) :
    2^(ell-1) < 2^ell ∧ (ell = 1 ∨ 4 ≤ (2:ℕ)^ell) := by
  have hs : ell = ell-1+1 := by omega
  refine ⟨?_,?_⟩
  · have hp : 0 < (2:ℕ)^(ell-1) := by positivity
    have hPow : (2:ℕ)^ell = 2^(ell-1)*2 := by conv_lhs => rw [hs,pow_succ]
    omega
  · by_cases h : ell=1
    · exact Or.inl h
    · exact Or.inr (by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ ell by omega))

/-- The first balanced family has no singletons. Its power-of-two
population parameters satisfy the exact capacity assumptions. -/
theorem power_family_prescribed_copy (ell x₀ x₁ : ℕ)
    (he : 1 ≤ ell) (hPop : x₀+x₁ = 4*2^ell-2)
    (hx₀ : x₀ ≤ x₁+1) (hx₁ : x₁ ≤ x₀+1)
    (copy : Original ell (2^ell) 0)
    (hp : 0 < value ell false copy.1 ∨ 0 < value ell true copy.1) :
    let n := 4*2^ell-2
    ∃ (g : Fin n → Bool) (A B : Fin n → Finset (Original ell (2^ell) 0)) (j : Fin n),
      (Finset.univ.filter (fun i => g i = false)).card = x₀ ∧
      (Finset.univ.filter (fun i => g i = true)).card = x₁ ∧
      (∀ i, share ell ≤ ∑ x ∈ A i, value ell (g i) x.1) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ copy ∉ B j ∧
      (∀ i, A i = if i=j then insert copy (B i) else B i) ∧
      ∀ τ, IsMMS n (completeSolo ell (2^ell) 0 false).flatten.length
        (fun g => value ell τ (fgNumericKind ell (2^ell) 0 g)) (share ell) :=
  fg_balanced_family ell (2^ell) 0 _ x₀ x₁ he (power_family_bounds ell he).1 le_rfl
    (power_family_bounds ell he).2 (by simp) hPop hx₀ hx₁ copy hp

/-- The floor construction has a well-defined ceiling-logarithm
inventory and the same prescribed-copy guarantee for each n≥14. -/
theorem floor_family_prescribed_copy (n x₀ x₁ : ℕ)
    (hn : 14 ≤ n) (hPop : x₀+x₁ = n) (hx₀ : x₀ ≤ x₁+1) (hx₁ : x₁ ≤ x₀+1) :
    let b := (n+2)/4
    let Δ := n-(4*b-2)
    ∃ ell, 2^(ell-1) < b ∧ b ≤ 2^ell ∧
      ∀ copy : Original ell b Δ,
        (0 < value ell false copy.1 ∨ 0 < value ell true copy.1) →
        ∃ (g : Fin n → Bool) (A B : Fin n → Finset (Original ell b Δ)) (j : Fin n),
          (Finset.univ.filter (fun i => g i = false)).card = x₀ ∧
          (Finset.univ.filter (fun i => g i = true)).card = x₁ ∧
          (∀ i, share ell ≤ ∑ x ∈ A i, value ell (g i) x.1) ∧
          Pairwise (fun i j => Disjoint (B i) (B j)) ∧ copy ∉ B j ∧
          (∀ i, A i = if i=j then insert copy (B i) else B i) ∧
          ∀ τ, IsMMS n (completeSolo ell b Δ false).flatten.length
            (fun g => value ell τ (fgNumericKind ell b Δ g)) (share ell) := by
  let b := (n+2)/4
  let Δ := n-(4*b-2)
  obtain ⟨ell,hb,he,h₁,h₂,_,hN⟩ := general_family_parameters n hn
  exact ⟨ell,h₁,h₂,fun copy h =>
    fg_balanced_family ell b Δ n x₀ x₁ he h₁ h₂ (Or.inr hb) hN hPop hx₀ hx₁ copy h⟩

end MMS.FG
