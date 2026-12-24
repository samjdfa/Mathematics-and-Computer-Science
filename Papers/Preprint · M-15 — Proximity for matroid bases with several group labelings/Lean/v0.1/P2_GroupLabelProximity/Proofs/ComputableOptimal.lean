import P2_GroupLabelProximity.Proofs.BaseEnumeration

namespace BasisExchange.P2

open Finset

private theorem cyclic_presentation {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (c : CyclicCertificate k r) :
    presentationTest k r = true := by
  classical
  letI := c.finite
  letI := c.eqE
  let G := c.A ∪ c.B
  have sizeB : c.B.card = r := (bases_card_eq c.pair.feasible.1 c.pair.first_base).trans c.rank
  have size : G.card = 2*r := by
    dsimp [G]
    rw [card_union_of_disjoint c.pair.disjoint, c.rank, sizeB]
    omega
  let α := Fin (2*r)
  let iso : α ≃ {x // x ∈ G} :=
    (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card {x // x ∈ G} = 2*r)).symm
  let e : α ↪ c.E := iso.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let pull (T : Finset c.E) : Finset α := univ.filter fun x => e x ∈ T
  have memPull (x : α) (T : Finset c.E) : x ∈ pull T ↔ e x ∈ T := by simp [pull]
  have liftIn (x : α) : e x ∈ G := (iso x).property
  have im {T : Finset c.E} (sub : T ⊆ G) : (pull T).map e = T := by
    ext y
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      exact (memPull _ _).mp hx
    · intro h
      let x := iso.symm ⟨y, sub h⟩
      have eq : e x = y := congrArg Subtype.val (iso.apply_symm_apply ⟨y, sub h⟩)
      exact mem_map.mpr ⟨x, (memPull _ _).mpr (eq.symm ▸ h), eq⟩
  have injectImage : Function.Injective (Finset.map e) := by
    intro X Y h
    ext x
    constructor
    · intro hx
      have occurs : e x ∈ Y.map e := h ▸ mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, eq⟩ := mem_map.mp occurs
      exact e.injective eq ▸ hy
    · intro hx
      have occurs : e x ∈ X.map e := h.symm ▸ mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, eq⟩ := mem_map.mp occurs
      exact e.injective eq ▸ hy
  let A := pull c.A
  let B := pull c.B
  have imA : A.map e = c.A := im subset_union_left
  have imB : B.map e = c.B := im subset_union_right
  have hA : A.card = r := by simpa only [card_map, c.rank] using congrArg Finset.card imA
  have hB : B.card = r := by simpa only [card_map, sizeB] using congrArg Finset.card imB
  have disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => Finset.disjoint_left.mp c.pair.disjoint
      ((memPull _ _).mp hx) ((memPull _ _).mp hy)
  have cover : A ∪ B = univ := by
    ext x
    have h := liftIn x
    simpa [A, B, G, memPull] using h
  let F := (univ : Finset (Finset α)).filter (fun X => c.matroid.IsBase (X.map e : Set c.E))
  have bases (X : Finset α) : X ∈ F ↔ c.matroid.IsBase (X.map e : Set c.E) := by simp [F]
  have aF : A ∈ F := (bases A).mpr (imA ▸ c.pair.first_base)
  have bF : B ∈ F := (bases B).mpr (imB ▸ c.pair.feasible.1)
  have cardF (T : Finset α) (hT : T ∈ F) : T ⊆ A ∪ B ∧ T.card = r := by
    refine ⟨by simp [cover], ?_⟩
    simpa only [card_map] using ((bases_card_eq ((bases _).mp hT) c.pair.first_base).trans c.rank)
  have exchange : BasisExchangeTest F := by
    intro X hx Y hy x hxy
    have h := mem_sdiff.mp hxy
    have xIn : e x ∈ X.map e := mem_map.mpr ⟨x, h.1, rfl⟩
    have xOut : e x ∉ Y.map e := by
      rintro hh
      obtain ⟨u, hu, eq⟩ := mem_map.mp hh
      exact h.2 (e.injective eq ▸ hu)
    obtain ⟨y, hy', replaced⟩ := ((bases X).mp hx).exchange ((bases Y).mp hy) (e := e x)
      ⟨xIn, xOut⟩
    obtain ⟨v, hv, hvEq⟩ := mem_map.mp (show y ∈ Y.map e from hy'.1)
    have vOut : v ∉ X := fun hv' => hy'.2 (mem_map.mpr ⟨v, hv', hvEq⟩)
    refine ⟨v, mem_sdiff.mpr ⟨hv, vOut⟩, (bases _).mpr ?_⟩
    simpa [Finset.map_insert, Finset.map_erase, hvEq, coe_insert, coe_erase] using replaced
  let eval (i : Fin k) : (α → ℤ) →+ ZMod (c.modulus i) :=
    { toFun := fun v => ∑ x, v x • c.labels (e x) i
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Pi.add_apply, add_zsmul, sum_add_distrib] }
  have label_sum (T : Finset α) (i : Fin k) :
      eval i (incidence T) = ∑ x ∈ T.map e, c.labels x i := by
    rw [sum_map]
    change (∑ x, incidence T x • c.labels (e x) i) = _
    simp only [incidence, ite_zsmul, one_zsmul, zero_zsmul]
    rw [← Finset.sum_filter]
    simp
  have obstruct (T : Finset α) (hT : T ∈ F.erase B) :
      ∃ i, eval i (incidence T) = 0 := by
    by_contra! all
    have feasible : Feasible c.matroid univ c.labels 0 (T.map e) := by
      refine ⟨(bases T).mp (mem_erase.mp hT).2, ?_⟩
      intro i _
      simpa only [label_sum] using all i
    exact (mem_erase.mp hT).1 (injectImage ((c.pair.unique _ feasible).trans imB.symm))
  let color (T : Finset α) : Fin k :=
    if h : T ∈ F.erase B then (obstruct T h).choose else ⟨0,hk⟩
  have groundSize : (A ∪ B).card = 2*r := by simp [cover, α]
  rw [presentationTest, decide_eq_true_eq]
  refine ⟨A,B,F,⟨disj,hA,hB,aF,bF,cardF,exchange⟩,color,?_⟩
  apply (finiteColorTest_correct (A ∪ B) B r hr hB subset_union_right groundSize
    (F.erase B) (fun T hT => cardF T (mem_erase.mp hT).2) color).mpr
  intro i inside
  have kills (v : α → ℤ)
      (hv : v ∈ incidence '' {T : Finset α | T ∈ F.erase B ∧ color T = i}) :
      eval i v = 0 := by
    obtain ⟨U,⟨hU,hc⟩,rfl⟩ := hv
    have hzero := (obstruct U hU).choose_spec
    have hsame : (obstruct U hU).choose = i := by simpa [color,hU] using hc
    rwa [hsame] at hzero
  have vanish : eval i (incidence B) = 0 := by
    induction inside using Submodule.span_induction with
    | mem x h => exact kills x h
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | smul z x _ hx => rw [map_zsmul,hx,zsmul_zero]
  rw [label_sum,imB] at vanish
  exact c.pair.feasible.2 i (mem_univ _) vanish

theorem presentation_correct {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    presentationTest k r = true ↔ Nonempty (SpanCertificate k r) := by
  constructor
  · exact certified_of_presentation hr
  · intro span
    have rank := (dStar_ge_iff_span_certificate hk hr).mpr span
    obtain ⟨c⟩ := (bounded_cyclic_characterization hk hr).mp rank
    exact cyclic_presentation hk hr c

/-- The computable value in Corollary 5.3, using the bounded
cyclic separators to test the integer spans. -/
def computeOptimal (k : ℕ) : ℕ :=
  certifiedMaximum (proximityBound k) (presentationTest k)

theorem computeOptimal_eq_dStar {k : ℕ} (hk : 0 < k) :
    computeOptimal k = dStar k hk :=
  certifiedMaximum_eq_dStar hk (presentationTest k) (fun _ hr _ => presentation_correct hk hr)

/-- The same value is the optimum for prime-power cyclic labels
with zero forbidden values. -/
theorem optimal_over_prime_power {k : ℕ} (hk : 0 < k) (d : ℕ) :
    dStar k hk ≤ d ↔ ∀ r, 0 < r → Nonempty (CyclicCertificate k r) → r ≤ d := by
  constructor
  · intro le r _ ⟨c⟩
    exact (dStar_ge_of_cyclic hk c).trans le
  · intro all
    by_cases pos : 0 < dStar k hk
    · exact all _ pos ((bounded_cyclic_characterization hk pos).mp le_rfl)
    · omega

end BasisExchange.P2
