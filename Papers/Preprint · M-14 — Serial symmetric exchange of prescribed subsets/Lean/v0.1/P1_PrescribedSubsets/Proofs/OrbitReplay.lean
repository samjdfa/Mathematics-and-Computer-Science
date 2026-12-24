import P1_PrescribedSubsets.Proofs.ManuscriptSymmetry

namespace BasisExchange.P1.BinaryTypes
open Set

variable {E : Type} {X : Set E} [Fintype E] [Fintype X] [DecidableEq X]
  [DecidableEq (Pair X)] {n m r : ℕ}

/-- Ordered pairs use a small array of orbit representatives. A witness
sending the pair to its representative also sends every possible third type. -/
structure PrefixOrbits (label : Fin m ↪ Pair X) (r : ℕ) where
  representative : Fin r → Fin m × Fin m
  index : Fin m → Fin m → Fin r
  action : Fin m → Fin m → Equiv.Perm (Fin m)
  symmetry : Fin m → Fin m → PoolSymmetry X
  acts (a b d : Fin m) : label (action a b d) = (symmetry a b).pairs (label d)
  first (a b : Fin m) : action a b a = (representative (index a b)).1
  second (a b : Fin m) : action a b b = (representative (index a b)).2

def PoolTables.fromOrbitTest {label : Fin m ↪ Pair X} (O : PrefixOrbits label r)
    (test : Finset (Fin m) → Bool) : PoolTables m :=
  let stored := memoRows (fun i : Fin r =>
    let rep := O.representative i
    LabelMask.encode (Finset.univ.filter (fun d => test {d,rep.1,rep.2} = true)))
  { singles := LabelMask.encode (Finset.univ.filter (fun d => test {d} = true))
    pairRows := memoRows fun a =>
      LabelMask.encode (Finset.univ.filter (fun d => test {d,a} = true))
    tripleRows := fun a b =>
      let row := stored (O.index a b)
      LabelMask.encode (Finset.univ.filter (fun d => row.has (O.action a b d) = true)) }

theorem PoolTables.fromOrbitTest_honest {label : Fin m ↪ Pair X} (O : PrefixOrbits label r)
    (test : Finset (Fin m) → Bool) (R : FiniteFamily X)
    (hR : ∀ a b, relabelFinite (O.symmetry a b).pairs R = R)
    (ht : ∀ S, S.Nonempty → S.card ≤ 3 → test S = true ↔ S.map label ∈ R) :
    (PoolTables.fromOrbitTest O test).Honest label R := by
  have hOld := PoolTables.fromTest_honest label R test ht
  refine ⟨hOld.1,hOld.2.1,?_⟩
  intro a b d
  simp only [PoolTables.fromOrbitTest,memoRows_apply,LabelMask.has_encode,Finset.mem_filter,
    Finset.mem_univ,true_and,decide_eq_true_eq]
  let A := O.symmetry a b
  let S : Finset (Fin m) := {d,a,b}
  let D : Finset (Fin m) := {O.action a b d,(O.representative (O.index a b)).1,
    (O.representative (O.index a b)).2}
  have hD : D.map label = (S.map label).map A.pairs.toEmbedding := by
    simp only [S,D,A,Finset.map_insert,Finset.map_singleton,O.acts,← O.first a b,← O.second a b]
  have hcard : D.card ≤ 3 := by
    have h₁ := Finset.card_insert_le (s := ({(O.representative (O.index a b)).1,
      (O.representative (O.index a b)).2} : Finset (Fin m))) (O.action a b d)
    have h₂ := Finset.card_insert_le (s := ({(O.representative (O.index a b)).2} : Finset (Fin m)))
      (O.representative (O.index a b)).1
    simp only [D,Finset.card_singleton] at *
    omega
  change test D = true ↔ S.map label ∈ R
  rw [ht D (Finset.insert_nonempty _ _) hcard,hD,← hR a b,mem_relabelFinite]

/-- Store one packed third-column row per ordered-pair orbit while applying
the same simultaneous deletion rule as the manuscript. -/
def tableBatchOrbit (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X)
    (O : PrefixOrbits label r) (T : PoolTables m) : PoolTables m :=
  PoolTables.fromOrbitTest O fun S => readSmall T S &&
    (labelSubsets S).toList.all (fun D => poolSpanStream e (indexedPoolRun label T D))

theorem tableBatchOrbit_honest (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X)
    (O : PrefixOrbits label r) (T : PoolTables m) (R : FiniteFamily X) (hT : T.Honest label R)
    (hR : ∀ a b, relabelFinite (O.symmetry a b).pairs R = R)
    (hU : ∀ a b, (Finset.univ.map label).map (O.symmetry a b).pairs.toEmbedding = Finset.univ.map label) :
    (tableBatchOrbit e label O T).Honest label (manuscriptPrune e (Finset.univ.map label) R) := by
  apply PoolTables.fromOrbitTest_honest
  · intro a b
    rw [← manuscriptPrune_map,hU,hR]
  · intro S hS hc
    have hOld := tableBatch_honest e label T R hT
    have hRead := readSmall_correct _ _ _ hOld S hS hc
    have hTest (f : Finset (Fin m) → Bool) : readSmall (PoolTables.fromTest f) S = f S := by
      classical
      apply Bool.eq_iff_iff.mpr
      let R' : FiniteFamily X := (Finset.univ : Finset (Finset (Fin m))).filter (fun S =>
        f S = true) |>.image (Finset.map label)
      have he (D : Finset (Fin m)) : D.map label ∈ R' ↔ f D = true := by
        simp only [R',Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun ⟨D',h,he⟩ => (Finset.map_injective _ he) ▸ h,fun h => ⟨D,h,rfl⟩⟩
      exact (readSmall_correct _ _ _ (PoolTables.fromTest_honest _ R' f
        (fun D _ _ => (he D).symm)) S hS hc).trans (he S)
    exact (congrArg (· = true) (hTest _)).symm.to_iff.trans hRead

theorem prefixOrbits_preserve_universe (label : Fin m ↪ Pair X) (O : PrefixOrbits label r) (a b : Fin m) :
    (Finset.univ.map label).map (O.symmetry a b).pairs.toEmbedding = Finset.univ.map label := by
  ext p
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,rfl⟩
    exact ⟨O.action a b d,O.acts a b d⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨d,rfl⟩ := (O.action a b).surjective d
    exact ⟨label d,⟨d,rfl⟩,(O.acts a b d).symm⟩

def orbitReplay (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X) (O : PrefixOrbits label r) :
    ℕ → PoolTables m
  | 0 => initialTables m
  | k+1 => tableBatchOrbit e label O (orbitReplay e label O k)

theorem orbitReplay_honest (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X)
    (O : PrefixOrbits label r) (k : ℕ) :
    (orbitReplay e label O k).Honest label
      (((manuscriptPrune e (Finset.univ.map label))^[k]) (initialFinite (Finset.univ.map label))) := by
  induction k with
  | zero => exact initialTables_honest label
  | succ k ih =>
    rw [orbitReplay,Function.iterate_succ_apply']
    have hU := prefixOrbits_preserve_universe label O
    exact tableBatchOrbit_honest e label O _ _ ih
      (fun a b => manuscriptRounds_invariant (O.symmetry a b) e _ (hU a b) k) hU

end BasisExchange.P1.BinaryTypes
