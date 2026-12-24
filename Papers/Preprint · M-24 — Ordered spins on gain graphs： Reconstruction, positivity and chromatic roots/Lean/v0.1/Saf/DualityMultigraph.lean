import Saf.DualityInclusionExclusion

open scoped BigOperators

namespace Saf

variable {Q G : Type*} [PartialOrder Q] [Fintype Q] [DecidableLE Q] [Group G]

structure BipartiteTest (L R E : Type*) (G : Type*) where
  left : E → L
  right : E → R
  gain : E → G

noncomputable def bipartiteValue {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    (T : BipartiteTest L R E G) (M : G → Q → Q → ℝ) : ℝ := by
  classical
  exact ∑ f : (L → Q) × (R → Q), ∏ e : E, M (T.gain e) (f.1 (T.left e)) (f.2 (T.right e))

noncomputable def injectiveBipartiteValue {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    (T : BipartiteTest L R E G) (M : G → Q → Q → ℝ) : ℝ := by
  classical
  exact ∑ f : (L → Q) × (R → Q), if Function.Injective f.1 ∧ Function.Injective f.2 then
    ∏ e : E, M (T.gain e) (f.1 (T.left e)) (f.2 (T.right e)) else 0

def BipartiteTest.sameSideQuotient {L R E : Type*} (T : BipartiteTest L R E G)
    (H : Finset (DualityTests.EqualityTest L R)) :
    BipartiteTest (DualityTests.LeftQuotient H) (DualityTests.RightQuotient H) E G :=
  ⟨Quotient.mk _ ∘ T.left,Quotient.mk _ ∘ T.right,T.gain⟩

theorem injective_bipartite_eq_of_quotients {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    (T : BipartiteTest L R E G) (A B : G → Q → Q → ℝ)
    (h : ∀ H : Finset (DualityTests.EqualityTest L R),
      letI : Fintype (DualityTests.LeftQuotient H) := Fintype.ofFinite _
      letI : Fintype (DualityTests.RightQuotient H) := Fintype.ofFinite _
      bipartiteValue (T.sameSideQuotient H) A=bipartiteValue (T.sameSideQuotient H) B) :
    injectiveBipartiteValue T A=injectiveBipartiteValue T B := by
  classical
  unfold injectiveBipartiteValue
  rw [DualityTests.injective_quotient_expansion,DualityTests.injective_quotient_expansion]
  exact Finset.sum_congr rfl (fun H _ => congrArg ((-1:ℝ)^H.card*·) (h H))

def BipartiteTest.arcRestriction {L R E : Type*} (T : BipartiteTest L R E G) (S : Finset E) :
    BipartiteTest L R S G :=
  ⟨T.left ∘ Subtype.val,T.right ∘ Subtype.val,T.gain ∘ Subtype.val⟩

private theorem product_sub_one {E : Type*} [DecidableEq E] (S : Finset E) (f : E → ℝ) :
    (∏ e ∈ S, (f e-1))=
      (-1:ℝ)^S.card*∑ T ∈ S.powerset, (-1:ℝ)^T.card*(∏ e ∈ T, f e) := by
  calc
    _ = ∏ e ∈ S, (-1:ℝ)*(1+(-f e)) := Finset.prod_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,DualityTests.powerset_product_expansion]
      congr 1
      apply Finset.sum_congr rfl
      intro T _
      simp only [neg_eq_neg_one_mul,Finset.prod_mul_distrib,Finset.prod_const]

/-- Subtracting the unit weight on each test edge is precisely a
linear combination over its labelled restrictions. -/
theorem injective_bipartite_sub_one {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    (T : BipartiteTest L R E G) (A B : G → Q → Q → ℝ)
    (h : ∀ S : Finset E, injectiveBipartiteValue (T.arcRestriction S) A=
      injectiveBipartiteValue (T.arcRestriction S) B) :
    injectiveBipartiteValue T (fun e x y => A e x y-1)=
      injectiveBipartiteValue T (fun e x y => B e x y-1) := by
  classical
  have hExpand (M : G → Q → Q → ℝ) :
      injectiveBipartiteValue T (fun e x y => M e x y-1)=
        (-1:ℝ)^(Fintype.card E)*∑ S ∈ (Finset.univ : Finset E).powerset,
          (-1:ℝ)^S.card*injectiveBipartiteValue (T.arcRestriction S) M := by
    unfold injectiveBipartiteValue
    calc
      _ = ∑ f : (L → Q) × (R → Q), (-1:ℝ)^(Fintype.card E)*
          (∑ S ∈ (Finset.univ : Finset E).powerset, (-1:ℝ)^S.card*
            (if Function.Injective f.1 ∧ Function.Injective f.2 then
              ∏ e ∈ S, M (T.gain e) (f.1 (T.left e)) (f.2 (T.right e)) else 0)) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : Function.Injective f.1 ∧ Function.Injective f.2
        · simpa [hf] using product_sub_one Finset.univ (fun e => M (T.gain e) (f.1 (T.left e)) (f.2 (T.right e)))
        · simp [hf]
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : Function.Injective f.1 ∧ Function.Injective f.2
        · simp only [hf,if_true,BipartiteTest.arcRestriction,Function.comp_apply,Finset.prod_attach]
        · simp [hf]
  rw [hExpand A,hExpand B]
  exact congrArg ((-1:ℝ)^(Fintype.card E)*·)
    (Finset.sum_congr rfl (fun S _ => congrArg ((-1:ℝ)^S.card*·) (h S)))

end Saf

namespace Saf

variable {Q G : Type*} [PartialOrder Q] [Fintype Q] [DecidableLE Q] [Group G]

noncomputable def forwardArcWeight (A : RightAction G Q) (u : ℝ) (g : G) (x y : Q) : ℝ :=
  u^intervalSize (A.act x g) y

noncomputable def reverseArcWeight (A : RightAction G Q) (u : ℝ) (g : G) (x y : Q) : ℝ :=
  u^intervalSize (A.act y g⁻¹) x

def dualityBipartiteTest (A : RightAction G Q) (S : Finset G) : BipartiteTest Q Q (Tests S Q) G :=
  ⟨fun a => (testArc A S a).1,fun a => (testArc A S a).2.1,fun a => (testArc A S a).2.2⟩

noncomputable def permutationAssignments :
    Equiv.Perm Q × Equiv.Perm Q ≃
      {f : (Q → Q) × (Q → Q) // Function.Injective f.1 ∧ Function.Injective f.2} where
  toFun f := ⟨(f.1,f.2),f.1.injective,f.2.injective⟩
  invFun f :=
    (Equiv.ofBijective f.val.1 ⟨f.property.1,Finite.surjective_of_injective f.property.1⟩,
     Equiv.ofBijective f.val.2 ⟨f.property.2,Finite.surjective_of_injective f.property.2⟩)
  left_inv f := Prod.ext (Equiv.ext (fun _ => rfl)) (Equiv.ext (fun _ => rfl))
  right_inv _ := rfl

/-- Once parallel labelled arcs are admitted, the bounded tests
suffice for the converse. The two inclusion–exclusion operations
never increase either the vertex count or the arc count. -/
theorem reversal_of_bounded_multigraph_tests (A : RightAction G Q) (S : Finset G)
    (hgen : Subgroup.closure (↑S : Set G)=⊤) (u : ℝ) (hu : 0≤u) (hu₁ : u≠1)
    (h : ∀ {L R E : Type*} [Fintype L] [Fintype R] [Fintype E] (T : BipartiteTest L R E G),
      Fintype.card L≤Fintype.card Q → Fintype.card R≤Fintype.card Q →
      Fintype.card E≤Nat.card (Tests S Q) → (∀ e, T.gain e∈insert 1 S) →
      bipartiteValue T (forwardArcWeight A u)=bipartiteValue T (reverseArcWeight A u)) :
    Nonempty (Duality A) := by
  classical
  letI : Fintype (Tests S Q) := Fintype.ofFinite _
  let T := dualityBipartiteTest A S
  let M := forwardArcWeight A u
  let N := reverseArcWeight A u
  have hGain (e : Tests S Q) : T.gain e∈insert 1 S := by
    cases e with
    | inl e => exact Finset.mem_insert_self _ _
    | inr e => exact Finset.mem_insert_of_mem e.1.property
  have hI : injectiveBipartiteValue T (fun e x y => M e x y-1)=
      injectiveBipartiteValue T (fun e x y => N e x y-1) := by
    apply injective_bipartite_sub_one
    intro C
    apply injective_bipartite_eq_of_quotients
    intro H
    letI : Fintype (DualityTests.LeftQuotient H) := Fintype.ofFinite _
    letI : Fintype (DualityTests.RightQuotient H) := Fintype.ofFinite _
    exact h ((T.arcRestriction C).sameSideQuotient H)
      (by rw [← Nat.card_eq_fintype_card]; exact DualityTests.leftQuotient_card H)
      (by rw [← Nat.card_eq_fintype_card]; exact DualityTests.rightQuotient_card H)
      (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
      (fun e => hGain e.val)
  let m := Fintype.card (Tests S Q)
  have hTest (b : Bool) :
      testSum A S u b=(testSign u)^m*injectiveBipartiteValue T
        (fun e x y => (if b then N e x y else M e x y)-1) := by
    have hReindex (F : G → Q → Q → ℝ) :
        injectiveBipartiteValue T F=
          ∑ f : Equiv.Perm Q × Equiv.Perm Q, ∏ e : Tests S Q,
            F (T.gain e) (f.1 (T.left e)) (f.2 (T.right e)) := by
      unfold injectiveBipartiteValue
      rw [← Finset.sum_filter,← Finset.sum_attach]
      exact (Fintype.sum_equiv permutationAssignments _ _ (fun _ => rfl)).symm
    rw [hReindex,Finset.mul_sum]
    unfold testSum
    apply Finset.sum_congr rfl
    intro f _
    cases b <;>
      simp only [Bool.false_eq_true,if_false,if_true,intervalFactor,forwardArcWeight,reverseArcWeight,
        T,M,N,dualityBipartiteTest,Finset.prod_mul_distrib,Finset.prod_const,m]
  apply reversal_from_injective_test A S hgen u hu hu₁
  rw [hTest false,hTest true]
  exact congrArg ((testSign u)^m*·) hI

end Saf
