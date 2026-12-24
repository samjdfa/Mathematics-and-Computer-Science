import RB_RandomBases.Proofs.RandomOrders

namespace BasisExchange.RB

open Set Filter
open scoped BigOperators Classical Topology
noncomputable section

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] {n : ℕ}

def sharedVector (X Y : OrderedBasis K V n) : Prop :=
  ∃ i j, X.vector i = Y.vector j

private theorem basisVector_ne_zero (Y : OrderedBasis K V n) (i : Fin n) : Y.vector i ≠ 0 := by
  intro h
  have hh : unitRow i = (0 : Rows (Fin n) K) := Y.injective (h.trans (map_zero Y).symm)
  have hOne := congrFun hh i
  simpa [unitRow] using hOne

private def normalizedCoordinate (v : Rows (Fin n) K) (hv : v ≠ 0) :
    UnitPair K (Rows (Fin n) K) := by
  have h : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let i := h.choose
  exact ⟨v,(v i)⁻¹ • LinearMap.proj i,by simpa using inv_mul_cancel₀ h.choose_spec⟩

private theorem nonzero_vector_transport (X : OrderedBasis K V n) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ T : V ≃ₗ[K] V, T v = w := by
  have hv' : X.symm v ≠ 0 := fun h => hv (X.symm.injective (h.trans (map_zero X.symm).symm))
  have hw' : X.symm w ≠ 0 := fun h => hw (X.symm.injective (h.trans (map_zero X.symm).symm))
  let p := normalizedCoordinate (X.symm v) hv'
  let q := normalizedCoordinate (X.symm w) hw'
  let T := (pairFiber_nonempty p q).some
  refine ⟨(X.symm.trans T.val).trans X,?_⟩
  change X (T.val (X.symm v)) = w
  rw [show T.val (X.symm v) = X.symm w from T.property.1,X.apply_symm_apply]

private def columnFiberEquiv {v w : V} (T : V ≃ₗ[K] V) (hT : T v = w) (j : Fin n) :
    {Y : OrderedBasis K V n // Y.vector j = v} ≃
      {Y : OrderedBasis K V n // Y.vector j = w} where
  toFun Y := ⟨Y.val.trans T,by change T (Y.val.vector j) = w; rw [Y.property,hT]⟩
  invFun Y := ⟨Y.val.trans T.symm,by change T.symm (Y.val.vector j) = v; rw [Y.property,← hT,T.symm_apply_apply]⟩
  left_inv Y := Subtype.ext (LinearEquiv.ext fun x => T.symm_apply_apply (Y.val x))
  right_inv Y := Subtype.ext (LinearEquiv.ext fun x => T.apply_symm_apply (Y.val x))

/-- Any specified column of a uniform basis is uniform on the nonzero
vectors. The fiber bijection composes a whole basis with a linear
automorphism taking one prescribed column to the other. -/
theorem uniform_ordered_column (X : OrderedBasis K V n) (j : Fin n) {v : V} (hv : v ≠ 0) :
    uniformProbability (OrderedBasis K V n) (fun Y => Y.vector j = v) =
      1/((Fintype.card K : ℝ)^n-1) := by
  letI : Fintype V := Fintype.ofEquiv (Rows (Fin n) K) X.toEquiv
  letI : Fintype (OrderedBasis K V n) := Fintype.ofEquiv (Sample n K) (orderedBasisPairs X).symm
  let W := {w : V // w ≠ 0}
  let col (Y : OrderedBasis K V n) : W := ⟨Y.vector j,basisVector_ne_zero Y j⟩
  let F := {Y : OrderedBasis K V n // Y.vector j = v}
  have he : OrderedBasis K V n ≃ Σ w : W, {Y : OrderedBasis K V n // Y.vector j = w.val} :=
    ⟨fun Y => ⟨col Y,⟨Y,rfl⟩⟩,fun t => t.2.val,fun _ => rfl,by
      rintro ⟨w,Y⟩
      have h : col Y.val = w := Subtype.ext Y.property
      cases h
      rfl⟩
  have hF (w : W) : Nat.card {Y : OrderedBasis K V n // Y.vector j = w.val} = Nat.card F := by
    obtain ⟨T,hT⟩ := nonzero_vector_transport X w.property hv
    exact Nat.card_congr (columnFiberEquiv T hT j)
  have hCount : Nat.card (OrderedBasis K V n) = Nat.card W*Nat.card F := by
    rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card,hF,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  have hW : Nat.card W = Fintype.card K^n-1 := by
    have hV : Fintype.card V = Fintype.card K^n := (Fintype.card_congr X.toEquiv).symm.trans (by simp [Rows,Fintype.card_fun])
    rw [Nat.card_eq_fintype_card]
    have hS := Fintype.card_congr (Equiv.sumCompl (fun w : V => w = 0))
    have hz : Fintype.card {w : V // w = 0} = 1 :=
      Fintype.card_unique
    rw [Fintype.card_sum,hz,hV] at hS
    change 1+Fintype.card W = _ at hS
    omega
  have hF₀ : 0 < Nat.card F := by
    obtain ⟨T,hT⟩ := nonzero_vector_transport X (basisVector_ne_zero X j) hv
    letI : Nonempty F := ⟨⟨X.trans T,hT⟩⟩
    exact Nat.card_pos
  have hpow : 1 ≤ Fintype.card K^n := Nat.one_le_pow _ _ Fintype.card_pos
  unfold uniformProbability
  rw [hCount,hW,Nat.cast_mul,Nat.cast_sub hpow,Nat.cast_pow,Nat.cast_one]
  field_simp [(by exact_mod_cast hF₀.ne' : (Nat.card F : ℝ) ≠ 0)]

theorem random_bases_overlap_bound (X : OrderedBasis K V n) (hn : 0 < n) :
    uniformProbability (OrderedBasis K V n) (sharedVector X) ≤
      (n : ℝ)^2/((Fintype.card K : ℝ)^n-1) := by
  letI : Fintype (OrderedBasis K V n) := Fintype.ofEquiv (Sample n K) (orderedBasisPairs X).symm
  have hEq (Y : OrderedBasis K V n) : sharedVector X Y ↔
      ∃ p : Fin n × Fin n, Y.vector p.2 = X.vector p.1 :=
    ⟨fun ⟨i,j,h⟩ => ⟨(i,j),h.symm⟩,fun ⟨p,h⟩ => ⟨p.1,p.2,h.symm⟩⟩
  simp_rw [hEq]
  apply (uniformProbability_indexed_union (fun p : Fin n × Fin n => fun Y => Y.vector p.2 = X.vector p.1)).trans_eq
  simp_rw [uniform_ordered_column X _ (basisVector_ne_zero X _)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,pow_two]
  ring

private theorem disjoint_overlap_small {q n : ℕ} (hq : 2 ≤ q) (hn : 8 ≤ n) :
    (n : ℝ)^2/((q : ℝ)^n-1) ≤ 1/2 := by
  have hp (m : ℕ) : 2*((m+8 : ℕ) : ℝ)^2+1 ≤ (2 : ℝ)^(m+8) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m+1+8 = m+8+1 by omega,pow_succ,Nat.cast_succ]
      nlinarith only [ih,sq_nonneg (m : ℝ),show 0 ≤ (m : ℝ) by positivity,Nat.cast_add (R := ℝ) m 8]
  have hb : (2 : ℝ)*n^2+1 ≤ (2 : ℝ)^n := by simpa [Nat.sub_add_cancel hn] using hp (n-8)
  have hP := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast hq) n)
  have hPos : 0 < (q : ℝ)^n-1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hb,hP,sq_pos_of_pos hn']
  rw [div_le_iff₀ hPos]
  linarith only [hb,hP]

theorem uniformProbability_restrict_half {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (B E : Ω → Prop) (hB : uniformProbability Ω B ≤ 1/2) :
    uniformProbability {x : Ω // ¬ B x} (fun x => E x.val) ≤ 2*uniformProbability Ω E := by
  let S : Finset Ω := Finset.univ.filter fun x => ¬ B x
  let bad : Finset Ω := Finset.univ.filter B
  let fail : Finset Ω := Finset.univ.filter E
  have hSum : S.card+bad.card = Fintype.card Ω := by
    rw [← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (p := B)]
    exact Nat.add_comm _ _
  have hN : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hB' : (bad.card : ℝ) ≤ (Fintype.card Ω : ℝ)/2 := by
    rw [uniformProbability_filter] at hB
    exact (div_le_iff₀ hN).mp hB |>.trans_eq (by ring)
  have hS : (Fintype.card Ω : ℝ)/2 ≤ S.card := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hSum
    push_cast at hh
    linarith
  have hS₀ : 0 < (S.card : ℝ) := (by positivity : 0 < (Fintype.card Ω : ℝ)/2).trans_le hS
  let e : {x : Ω // ¬ B x} ≃ ↥S :=
    ⟨fun x => ⟨x.val,by simp [S,x.property]⟩,fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [show (fun x : {x : Ω // ¬ B x} => E x.val) = fun x => E (e x).val from rfl,
    uniformProbability_equiv e,uniformProbability_condition,uniformProbability_filter]
  have hSub : S.filter E ⊆ fail := by intro x hx; simp [fail,(Finset.mem_filter.mp hx).2]
  calc
    _ ≤ (fail.card : ℝ)/S.card := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub) hS₀.le
    _ ≤ (fail.card : ℝ)/((Fintype.card Ω : ℝ)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hS
    _ = _ := by dsimp [fail]; ring

/-- Conditioning on disjoint vector sets retains the field-uniform
failure rate, with an explicit factor of two from n = 8 onward. -/
theorem random_disjoint_bases_exchange (X : OrderedBasis K V n) (hn : 8 ≤ n) :
    let hPos : 0 < n := by omega
    uniformProbability {Y : OrderedBasis K V n // ¬ sharedVector X Y}
      (fun Y => exchangeOnOrderedBases hPos X Y.val = none) ≤
      2*((5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n) := by
  letI : Fintype (OrderedBasis K V n) := Fintype.ofEquiv (Sample n K) (orderedBasisPairs X).symm
  letI : Nonempty (OrderedBasis K V n) := ⟨X⟩
  have hPos : 0 < n := by omega
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hB := (random_bases_overlap_bound X hPos).trans (disjoint_overlap_small hq hn)
  exact (uniformProbability_restrict_half (sharedVector X) (fun Y => exchangeOnOrderedBases hPos X Y = none) hB).trans
    (mul_le_mul_of_nonneg_left (random_ordered_basis_exchange hPos X).2 (by norm_num))


def prespecifiedBasisOrder (X : OrderedBasis K V n) (o : Equiv.Perm (Fin n)) : OrderedBasis K V n :=
  (LinearEquiv.funCongrLeft K K o.symm).trans X

/-- The requested order can be a deterministic function of the
first basis. Averaging over that basis preserves the same absolute
constant, because the second basis is independently uniform. -/
theorem independently_random_bases_exchange (X₀ : OrderedBasis K V n) (hn : 0 < n)
    (request : OrderedBasis K V n → Equiv.Perm (Fin n)) :
    let B := OrderedBasis K V n
    uniformProbability (B × B) (fun p =>
      exchangeOnOrderedBases hn (prespecifiedBasisOrder p.1 (request p.1)) p.2 = none) ≤
      (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n := by
  let B := OrderedBasis K V n
  letI : Fintype B := Fintype.ofEquiv (Sample n K) (orderedBasisPairs X₀).symm
  letI : Nonempty B := ⟨X₀⟩
  let C := (5001+1000/(10*Real.log 2))*(1+Real.log n)*targetRate n
  let E (x y : B) := exchangeOnOrderedBases hn (prespecifiedBasisOrder x (request x)) y = none
  have h (x : B) : uniformProbability B (E x) ≤ C :=
    (random_ordered_basis_exchange hn (prespecifiedBasisOrder x (request x))).2
  have hCard :
      Nat.card {p : B × B // E p.1 p.2} = ∑ x : B, Nat.card {y : B // E x y} := by
    let e : {p : B × B // E p.1 p.2} ≃ Σ x : B, {y : B // E x y} :=
      ⟨fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,
        by intro p; cases p; rfl,by intro p; cases p; rfl⟩
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp [Nat.card_eq_fintype_card]
  have hb : 0 < (Nat.card B : ℝ) := by exact_mod_cast (Nat.card_pos (α := B))
  change uniformProbability (B × B) (fun p => E p.1 p.2) ≤ C
  unfold uniformProbability
  rw [hCard,Nat.card_prod,Nat.cast_sum,Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos hb hb)).mpr
  calc
    _ ≤ ∑ _ : B, C*(Nat.card B : ℝ) :=
      Finset.sum_le_sum fun x _ => (div_le_iff₀ hb).mp (h x)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      ring

end
end BasisExchange.RB
