import Saf.LeastJoinWeights
import Saf.ContractedWeightFormula

open scoped BigOperators Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

noncomputable def sizeForests (D : GainDigraph V E G) (allowed : Finset E → Prop) (t : ℕ) :
    Finset (Finset E) := by
  classical
  exact (allowedForests D allowed).filter (fun J => J.card=t)

theorem mem_sizeForests (D : GainDigraph V E G) (allowed : Finset E → Prop) (t : ℕ) (J : Finset E) :
    J∈sizeForests D allowed t ↔ allowed J ∧ SpanningForest D J ∧ J.card=t := by
  simp [sizeForests,allowedForests,and_assoc]

theorem normalized_coeff_sum_size (D : GainDigraph V E G) (A : RightAction G Q)
    (allowed : Finset E → Prop)
    (hToggle : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (j : ℕ) (hj : j≤Fintype.card V-1) :
    ((normalizedNegative D allowed (successOn A D)).map (Rat.castHom ℝ)).coeff j =
      ∑ J∈sizeForests D allowed (Fintype.card V-1-j), forestWeight A D J := by
  classical
  rw [normalized_forest_polynomial D A allowed hToggle,finset_sum_coeff,sizeForests,Finset.sum_filter]
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  have hF := (Finset.mem_filter.mp hJ).2.2
  have hR := forest_card_rank D J hF
  have hc : 0<componentsCard D J :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
  have he : Fintype.card V-1-J.card=j ↔ J.card=Fintype.card V-1-j := by omega
  simp [coeff_C_mul_X_pow,he]

/-- Count insertions from size t and compare with all reverse
deletions from size t+1, keeping the weight of the resulting
forest in every summand. -/
theorem leastJoin_weighted_double_count
    (D : GainDigraph V E G) (hD : Connected D) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (allowed : Finset E → Prop)
    (hAllowed : ∀ J f, allowed J → allowed (insert f J))
    (t : ℕ) (ht : t<Fintype.card V-1) :
    (((kernelSpins A).card:ℝ)/Fintype.card Q)*((Fintype.card V-1-t:ℕ):ℝ)*
        (∑ J∈sizeForests D allowed t, forestWeight A D J) ≤
      (t+1:ℕ)*(∑ K∈sizeForests D allowed (t+1), forestWeight A D K) := by
  classical
  let S := sizeForests D allowed t
  let T := sizeForests D allowed (t+1)
  let w := forestWeight A D
  let θ : ℝ := ((kernelSpins A).card:ℝ)/Fintype.card Q
  let X := S.sigma (leastJoins D)
  let Y := T.sigma (fun K => K)
  let send (p : Σ _ : Finset E, E) : Σ _ : Finset E, E := ⟨insert p.2 p.1,p.2⟩
  have hMap (p : Σ _ : Finset E, E) (hp : p∈X) : send p∈Y := by
    obtain ⟨hJ,hf⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hA,hF,hCard⟩ := (mem_sizeForests D allowed _ _).mp hJ
    have hLeast : LeastJoin D p.1 p.2 := (Finset.mem_filter.mp hf).2
    obtain ⟨hn,hF'⟩ := leastJoin_forest D p.1 hF p.2 hLeast
    exact Finset.mem_sigma.mpr ⟨(mem_sizeForests D allowed _ _).mpr
      ⟨hAllowed _ _ hA,hF',by rw [Finset.card_insert_of_notMem hn,hCard]⟩,Finset.mem_insert_self _ _⟩
  have hErase (p : Σ _ : Finset E, E) (hp : p∈X) : (send p).1.erase (send p).2=p.1 := by
    obtain ⟨hJ,hf⟩ := Finset.mem_sigma.mp hp
    have hF := ((mem_sizeForests D allowed _ _).mp hJ).2.1
    have hLeast : LeastJoin D p.1 p.2 := (Finset.mem_filter.mp hf).2
    have hn := (leastJoin_forest D p.1 hF p.2 hLeast).1
    simp [send,hn]
  have hInj : Set.InjOn send (↑X : Set (Σ _ : Finset E, E)) := by
    intro p hp q hq h
    have h₁ : p.1=q.1 := by rw [← hErase p hp,← hErase q hq,h]
    have h₂ : p.2=q.2 := congrArg (fun s : Σ _ : Finset E, E => s.2) h
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    cases h₁
    cases h₂
    rfl
  have hw (J : Finset E) : 0≤w J := by dsimp [w,forestWeight]; positivity
  change θ*((Fintype.card V-1-t:ℕ):ℝ)*(∑ J∈S, w J)≤(t+1:ℕ)*(∑ K∈T,w K)
  calc
    _ = ∑ J∈S, ((Fintype.card V-1-t:ℕ):ℝ)*(θ*w J) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      ring
    _ ≤ ∑ J∈S, ∑ f∈leastJoins D J, w (insert f J) := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨_,hF,hCard⟩ := (mem_sizeForests D allowed _ _).mp hJ
      have hRank := forest_card_rank D J hF
      have hMany := leastJoins_many D hD J
      have hCast : ((Fintype.card V-1-t:ℕ):ℝ)≤(leastJoins D J).card := by
        exact_mod_cast (show Fintype.card V-1-t≤(leastJoins D J).card by omega)
      have hθ : 0≤θ := by dsimp [θ]; positivity
      calc
        _ ≤ ((leastJoins D J).card:ℝ)*(θ*w J) :=
          mul_le_mul_of_nonneg_right hCast (mul_nonneg hθ (hw J))
        _ = ∑ _f∈leastJoins D J, θ*w J := by simp [nsmul_eq_mul]
        _ ≤ ∑ f∈leastJoins D J, w (insert f J) :=
          Finset.sum_le_sum (fun f hf => leastJoin_weight A D J hAnti hF f (Finset.mem_filter.mp hf).2)
    _ = ∑ p∈X.image send, w p.1 := by
      rw [Finset.sum_image hInj,Finset.sum_sigma']
      rfl
    _ ≤ ∑ p∈Y, w p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact hMap q hq) (fun p _ _ => hw p.1)
    _ = _ := by
      rw [Finset.sum_sigma',Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      simp [nsmul_eq_mul,((mem_sizeForests D allowed _ _).mp hK).2.2]

theorem antichain_neighboring_coefficients (D : GainDigraph V E G) (hD : Connected D)
    (A : RightAction G Q) (hAnti : ∀ x y : Q, x≤y → x=y)
    (allowed : Finset E → Prop)
    (hAllowed : ∀ J f, allowed J → allowed (insert f J))
    (hToggle : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (j : ℕ) (hj : j<Fintype.card V-1) :
    let P := (normalizedNegative D allowed (successOn A D)).map (Rat.castHom ℝ)
    let d := Fintype.card V-1
    (((kernelSpins A).card:ℝ)/Fintype.card Q)*(j+1)*P.coeff (j+1)≤
      ((d-j:ℕ):ℝ)*P.coeff j := by
  dsimp
  let t := Fintype.card V-1-(j+1)
  have ht : t<Fintype.card V-1 := by dsimp [t]; omega
  have h₀ : Fintype.card V-1-t=j+1 := by dsimp [t]; omega
  have h₁ : t+1=Fintype.card V-1-j := by dsimp [t]; omega
  rw [normalized_coeff_sum_size D A allowed hToggle (j+1) (by omega),
    normalized_coeff_sum_size D A allowed hToggle j (by omega)]
  simpa only [h₀,h₁,Nat.cast_add,Nat.cast_one,t] using
    leastJoin_weighted_double_count D hD A hAnti allowed hAllowed t ht

end Saf
