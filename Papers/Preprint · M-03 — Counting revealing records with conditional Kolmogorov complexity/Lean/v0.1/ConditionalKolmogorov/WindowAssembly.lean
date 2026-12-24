import ConditionalKolmogorov.ProductExperiment
import ConditionalKolmogorov.ComputableCircuitView
import ConditionalKolmogorov.Cardinality

namespace ConditionalKolmogorov

open scoped Classical

theorem posteriorWords_nodup (n : ℕ) : (posteriorWords n).Nodup := by
  induction n with
  | zero => simp [posteriorWords]
  | succ n ih =>
      rw [posteriorWords,List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2),?_⟩
      intro a ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,he⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (List.cons.inj he).1

def scoreEndRank (r : List BitLikelihood) (b : Str) : ℕ :=
  ((posteriorWords r.length).filter fun a => posteriorScore r b ≤ posteriorScore r a).length

/-- UNCHECKED. Uniform length bound for the actual serialized modified
posterior interpreter. The overhead is independent of the cutoff and
the hidden and visible group counts. -/
theorem modified_view_complexity_upper (U : OptimalComputer) :
    ∃ c : ℕ, ∀ (e : ℕ) (G : List ViewGroup) (b : Str),
      let r := G.flatMap (modifiedGroupScores e)
      b.length = r.length →
      C U.run b (encodeModifiedView e G) ≤ blog (scoreEndRank r b)+c := by
  obtain ⟨c,hc⟩ := C_le_blog_of_indexed U (fun p v => decodeRawModifiedView v p)
    (computable_decodeRawModifiedView.comp Computable.snd Computable.fst)
  refine ⟨c,fun e G b hb => ?_⟩
  let r := G.flatMap (modifiedGroupScores e)
  obtain ⟨j,hj,hjle,hdec⟩ := posteriorDecode_has_position r b hb
  have h := hc j (encodeModifiedView e G) b (by rw [decodeRawModifiedView_correct]; exact hdec)
  have hj' : j ≤ scoreEndRank r b := hjle
  have hb' := (pow_le_iff_le_blog (show 0 < scoreEndRank r b by omega)).mp
    ((pow_blog_le j hj).1.trans hj')
  omega

/-- UNCHECKED. Clearing scores against the exact normalized rational
posterior leaves the very same tie-inclusive end rank used by the program. -/
def rationalPosterior (r : List BitLikelihood) (b : Str) : ℚ :=
  (posteriorScore r b : ℚ)/((r.map fun a => a.1+a.2).prod : ℕ)

theorem rationalPosterior_endRank (r : List BitLikelihood) (b : Str)
    (h : ∀ a ∈ r, 0 < a.1+a.2) :
    ((posteriorWords r.length).toFinset.filter fun a =>
      rationalPosterior r b ≤ rationalPosterior r a).card = scoreEndRank r b := by
  let l := posteriorWords r.length
  have hZ : (0:ℚ) < ((r.map fun a => a.1+a.2).prod : ℕ) := by
    exact_mod_cast posteriorNormalizer_pos r h
  have he : l.toFinset.filter (fun a => rationalPosterior r b ≤ rationalPosterior r a) =
      (l.filter fun a => posteriorScore r b ≤ posteriorScore r a).toFinset := by
    ext a
    simp [rationalPosterior,div_le_div_iff_of_pos_right hZ]
  rw [he,List.toFinset_card_of_nodup ((posteriorWords_nodup _).filter _)]
  rfl

theorem blog_mul_two_pow (r j : ℕ) (hr : 0 < r) :
    blog (2^j*r) = j+blog r := by
  have h := pow_blog_le r hr
  have hp : (0 : ℕ) < 2^j := by positivity
  rw [blog_eq_log2]
  apply Nat.log2_unique
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ h.1
  · rw [show j+blog r+1 = j+(blog r+1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h.2 hp

/-- UNCHECKED. All promised channel changes enter the product-law
variation budget at cost at most ρ/2 per bit. -/
theorem modified_experiment_variation {O : Type*} [Fintype O] (n : ℕ)
    (P Q : Fin n → Bool → O → ℝ) (ρ : ℝ)
    (hP : ∀ i a o, 0 ≤ P i a o) (hQ : ∀ i a o, 0 ≤ Q i a o)
    (hPS : ∀ i a, ∑ o, P i a o = 1) (hQS : ∀ i a, ∑ o, Q i a o = 1)
    (hlocal : ∀ i, variation (fun z : Bool × O => P i z.1 z.2/2)
      (fun z => Q i z.1 z.2/2) ≤ ρ/2) :
    variation (fun z : Fin n → Bool × O => ∏ i, P i (z i).1 (z i).2/2)
      (fun z => ∏ i, Q i (z i).1 (z i).2/2) ≤ n*ρ/2 := by
  have hnorm (R : Fin n → Bool → O → ℝ) (hR : ∀ i a, ∑ o, R i a o = 1) (i : Fin n) :
      (∑ z : Bool × O, R i z.1 z.2/2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.sum_div,hR,Fintype.sum_bool]
    norm_num
  apply (variation_fin_product_le n (fun i z : Bool × O => P i z.1 z.2/2)
    (fun i z => Q i z.1 z.2/2) (fun i z => div_nonneg (hP i z.1 z.2) (by norm_num))
    (fun i z => div_nonneg (hQ i z.1 z.2) (by norm_num)) (hnorm P hPS) (hnorm Q hQS)).trans
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hlocal i
  simpa [nsmul_eq_mul,mul_div_assoc] using h

theorem rationalPosterior_sum (r : List BitLikelihood) (h : ∀ a ∈ r, 0 < a.1+a.2) :
    (∑ b ∈ (posteriorWords r.length).toFinset,rationalPosterior r b) = 1 := by
  let Z := (r.map fun a => a.1+a.2).prod
  have hZ : (Z : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (posteriorNormalizer_pos r h))
  have hs := sum_map_of_nodup (posteriorWords r.length) (posteriorScore r) (posteriorWords_nodup _)
  rw [posteriorScore_sum] at hs
  unfold rationalPosterior
  rw [← Finset.sum_div,← Nat.cast_sum,← hs]
  exact div_self hZ

/-- UNCHECKED. The actual rational posterior satisfies the manuscript
tier estimate with its exact integer end-rank error. -/
theorem modified_view_tier (U : OptimalComputer) :
    ∃ c : ℕ, ∀ (e t : ℕ) (gs : List ViewGroup),
      let r := gs.flatMap (modifiedGroupScores e)
      (∀ a ∈ r, 0 < a.1+a.2) →
      let v := encodeModifiedView e gs
      let S := (posteriorWords r.length).toFinset
      (∑ b ∈ S.filter (fun b => ¬ (-(t : ℤ) ≤ (C U.run b v : ℤ)-blog (scoreEndRank r b) ∧
        (C U.run b v : ℤ)-blog (scoreEndRank r b) ≤ c)), rationalPosterior r b) ≤ (1:ℚ)/2^t := by
  classical
  obtain ⟨c,hc⟩ := modified_view_complexity_upper U
  refine ⟨c,fun e t gs h => ?_⟩
  let r := gs.flatMap (modifiedGroupScores e)
  let v := encodeModifiedView e gs
  let S := (posteriorWords r.length).toFinset
  let E := S.filter (fun b => ¬ (-(t : ℤ) ≤ (C U.run b v : ℤ)-blog (scoreEndRank r b) ∧
    (C U.run b v : ℤ)-blog (scoreEndRank r b) ≤ c))
  let w := rationalPosterior r
  have hw (b : Str) : 0 ≤ w b := by dsimp [w,rationalPosterior]; positivity
  have htail := tier_tail U.run v t S w (fun b _ => hw b) (rationalPosterior_sum r h)
  have hsub : E ⊆ badSet U.run v t S w := by
    intro b hb
    obtain ⟨hS,hbad⟩ := Finset.mem_filter.mp hb
    have hl : b.length = r.length :=
      (mem_posteriorWords _ _).mp (List.mem_toFinset.mp hS)
    have htop := hc e gs b hl
    have hrank : 0 < scoreEndRank r b := by
      rw [← rationalPosterior_endRank r b h]
      exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hS,le_rfl⟩⟩
    have hlt : C U.run b v+t+1 ≤ blog (scoreEndRank r b) := by
      have htop' : (C U.run b v : ℤ)-blog (scoreEndRank r b) ≤ c := by exact_mod_cast htop
      have hbad' := fun h' => hbad ⟨h',htop'⟩
      omega
    have hex : ∃ p, U.run p v = some b := by
      obtain ⟨_,hdec⟩ := U.simulate (fun p _ => some p) (by computability)
      obtain ⟨p,hp,_⟩ := hdec b v b rfl
      exact ⟨p,hp⟩
    obtain ⟨p,hp,hmin⟩ := exists_program hex
    apply Finset.mem_filter.mpr
    refine ⟨hS,p,?_ ,hp⟩
    rw [rationalPosterior_endRank r b h,hmin]
    exact (pow_le_iff_le_blog hrank).mpr hlt
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)).trans htail

/-- UNCHECKED. Conditional bad-event bounds hold after averaging over
every finite realized view with its honest probability. -/
theorem average_view_failures {V : Type*} [Fintype V] (prob : V → ℝ)
    (h₀ : ∀ v, 0 ≤ prob v) (h₁ : ∑ v, prob v = 1) (badMass : V → ℝ) (ε : ℝ)
    (h : ∀ v, 0 < prob v → badMass v ≤ ε) :
    ∑ v, prob v*badMass v ≤ ε := by
  calc
    _ ≤ ∑ v, prob v*ε := Finset.sum_le_sum (fun v _ => by
      rcases (h₀ v).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (h v hp) hp.le)
    _ = ε := by rw [← Finset.sum_mul,h₁,one_mul]

end ConditionalKolmogorov
