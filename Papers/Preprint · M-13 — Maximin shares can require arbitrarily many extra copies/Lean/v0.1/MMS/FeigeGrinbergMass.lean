import MMS.FeigeGrinbergPropagation

namespace MMS.FG

def bundleWeight (ell : ℕ) (B : List Kind) : ℤ := (B.map (weight ell)).sum
def bundleDeduction (τ : Bool) (B : List Kind) : ℤ := (B.map (deduction τ)).sum

theorem bundleValue_mass (ell : ℕ) (τ : Bool) (B : List Kind) :
    bundleValue ell τ B = 4*bundleWeight ell B-bundleDeduction τ B := by
  induction B with
  | nil => rfl
  | cons x xs ih =>
    simp only [bundleValue,bundleWeight,bundleDeduction,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,value]
    ring

theorem deduction_nonnegative (τ : Bool) (g : Kind) : 0 ≤ deduction τ g := by
  cases g <;> simp [deduction,parity] <;> split_ifs <;> omega

theorem qualifying_weight (ell : ℕ) (τ : Bool) (B : List Kind)
    (h : share ell ≤ bundleValue ell τ B) : W ell ≤ bundleWeight ell B := by
  have hd : 0 ≤ bundleDeduction τ B := by
    unfold bundleDeduction
    exact List.sum_nonneg (fun x hx => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact deduction_nonnegative τ a)
  rw [bundleValue_mass] at h
  unfold share at h
  omega

theorem exact_weight_deduction (ell : ℕ) (τ : Bool) (B : List Kind)
    (h : bundleWeight ell B = W ell) :
    share ell ≤ bundleValue ell τ B ↔ bundleDeduction τ B ≤ 3 := by
  rw [bundleValue_mass,h]
  unfold share
  omega

private theorem solo_bundle_weight (ell b Δ : ℕ) (τ : Bool) (B : List Kind)
    (h : B ∈ soloDivision ell b Δ τ) : bundleWeight ell B = W ell := by
  unfold soloDivision at h
  rcases List.mem_cons.mp h with rfl | h
  · cases τ <;> simp [soloTop,bundleWeight,weight] <;> ring
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hk with hI | hB
      · unfold soloInter at hI
        split at hI <;> simp [interBundles,List.mem_append,List.mem_replicate] at hI
        · obtain rfl := hI.2
          simp [ap,bundleWeight,weight]
          ring
        · rcases hI with ⟨_,rfl⟩ | ⟨_,rfl⟩
          · simp [sq,bundleWeight,weight]
            ring
          · simp [lq,bundleWeight,weight]
            ring
      · unfold soloBottom at hB
        split at hB <;> simp [bottomBundles,List.mem_append,List.mem_replicate] at hB
        · obtain rfl := hB.2
          simp [bp,bundleWeight,weight]
          ring
        · obtain rfl := hB.2
          simp [bq,bundleWeight,weight]
          ring
    · obtain rfl := List.eq_of_mem_replicate h
      simp [bundleWeight,weight]

theorem complete_weight (ell b Δ : ℕ) (τ : Bool) (B : List Kind)
    (h : B ∈ completeSolo ell b Δ τ) : bundleWeight ell B = W ell := by
  rcases List.mem_cons.mp h with rfl | h
  · have h := solo_bundle_weight ell b Δ τ (soloTop τ) (by simp [soloDivision])
    simpa [bundleWeight,List.map_append,List.sum_append,List.map_replicate,weight] using h
  · exact solo_bundle_weight ell b Δ τ B (List.mem_cons_of_mem _ h)

private theorem bundle_weights_flatten (ell : ℕ) (B : List (List Kind)) :
    (B.map (bundleWeight ell)).sum = (B.flatten.map (weight ell)).sum := by
  induction B with
  | nil => rfl
  | cons H T ih => simp [bundleWeight,List.sum_append,← ih]

/-- All bundles in a qualifying disjoint division of the genuine
inventory have exactly the common weight W. This uses the total
mass of the actual exact division, independent of the group mix. -/
theorem all_qualifying_weights_exact (ell b Δ : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell)
    (P : List (Bool × List Kind))
    (hLen : P.length = 4*b-2+Δ)
    (hInv : (P.map Prod.snd).flatten.Perm (completeSolo ell b Δ false).flatten)
    (hVal : ∀ z ∈ P, share ell ≤ bundleValue ell z.1 z.2) :
    ∀ z ∈ P, bundleWeight ell z.2 = W ell ∧ bundleDeduction z.1 z.2 ≤ 3 := by
  have hRef : (completeSolo ell b Δ false).length = 4*b-2+Δ :=
    soloDivision_length ell b Δ false he hb₁ hb₂
  have hRefW : ((completeSolo ell b Δ false).map (bundleWeight ell)).sum =
      (W ell)*((4*b-2+Δ:ℕ):ℤ) := by
    have hh (B : List (List Kind)) (h : ∀ v ∈ B, bundleWeight ell v = W ell) :
        (B.map (bundleWeight ell)).sum = W ell*(B.length:ℤ) := by
      induction B with
      | nil => simp
      | cons H T ih =>
        rw [List.map_cons,List.sum_cons,h H (by simp),ih (fun x hx => h x (by simp [hx])),
          List.length_cons,Nat.cast_succ]
        ring
    rw [hh _ (complete_weight ell b Δ false),hRef]
  have hMass : (P.map (fun z => bundleWeight ell z.2)).sum = W ell*(P.length:ℤ) := by
    rw [← List.map_map,bundle_weights_flatten,← hLen,← hRefW,bundle_weights_flatten]
    exact (hInv.map (weight ell)).sum_eq
  have hLo : ∀ z ∈ P, W ell ≤ bundleWeight ell z.2 :=
    fun z h => qualifying_weight ell z.1 z.2 (hVal z h)
  have hExact (P : List (Bool × List Kind))
      (hl : ∀ z ∈ P, W ell ≤ bundleWeight ell z.2)
      (hm : (P.map (fun z => bundleWeight ell z.2)).sum = W ell*(P.length:ℤ)) :
      ∀ z ∈ P, bundleWeight ell z.2 = W ell := by
    induction P with
    | nil => simp
    | cons H T ih =>
      have hH := hl H (by simp)
      have hTail : W ell*(T.length:ℤ) ≤ (T.map (fun z => bundleWeight ell z.2)).sum := by
        clear hm
        induction T with
        | nil => simp
        | cons x xs ih' =>
          have hi := ih' (fun z hz => hl z (by simp [hz]))
          have hx := hl x (by simp)
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
          linarith
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at hm
      have hH' : bundleWeight ell H.2 = W ell := by nlinarith
      have hTail' : (T.map (fun z => bundleWeight ell z.2)).sum = W ell*(T.length:ℤ) := by nlinarith
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hH'
      · exact ih (fun z hz => hl z (by simp [hz])) hTail' z hz
  intro z hz
  have he := hExact P hLo hMass z hz
  exact ⟨he,(exact_weight_deduction ell z.1 z.2 he).mp (hVal z hz)⟩

end MMS.FG
