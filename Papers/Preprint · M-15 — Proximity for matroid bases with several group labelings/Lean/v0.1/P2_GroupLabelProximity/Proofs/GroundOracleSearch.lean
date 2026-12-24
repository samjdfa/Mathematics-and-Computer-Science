import P2_GroupLabelProximity.Proofs.OracleSearch

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E]

def groundExchanges (U A : Finset E) (j : ℕ) : Finset (Finset E) :=
  (A.powersetCard j ×ˢ (U\A).powersetCard j).image fun p => (A\p.1)∪p.2

def groundRadius (U A : Finset E) (D : ℕ) : ℕ := min D (min A.card (U.card-A.card))

def groundCandidates (U A : Finset E) (D : ℕ) : Finset (Finset E) :=
  (range (groundRadius U A D+1)).biUnion (groundExchanges U A)

private theorem groundExchange_parts {U A X Y : Finset E} (hX : X⊆A) (hY : Y⊆U\A) :
    A\((A\X)∪Y)=X ∧ ((A\X)∪Y)\A=Y := by
  have onlyOutside : ∀ e∈Y, e∉A := fun _ h => (mem_sdiff.mp (hY h)).2
  constructor <;> ext e
  · have inside : e∈X → e∈A := hX
    have outside := onlyOutside e
    simp only [mem_sdiff,mem_union]
    tauto
  · have outside := onlyOutside e
    simp only [mem_sdiff,mem_union]
    tauto

private theorem groundExchange_card {U A : Finset E} (inGround : A⊆U) (j : ℕ) :
    (groundExchanges U A j).card = A.card.choose j * (U.card-A.card).choose j := by
  unfold groundExchanges
  rw [card_image_of_injOn,card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset inGround]
  intro p hp q hq eq
  obtain ⟨x,y⟩ := mem_product.mp hp
  obtain ⟨x',y'⟩ := mem_product.mp hq
  obtain ⟨left,right⟩ := groundExchange_parts (mem_powersetCard.mp x).1 (mem_powersetCard.mp y).1
  obtain ⟨left',right'⟩ := groundExchange_parts (mem_powersetCard.mp x').1 (mem_powersetCard.mp y').1
  exact Prod.ext (left.symm.trans ((congrArg (A\·) eq).trans left'))
    (right.symm.trans ((congrArg (·\A) eq).trans right'))

theorem groundCandidates_card_bound {U A : Finset E} (inGround : A⊆U) (D : ℕ) :
    (groundCandidates U A D).card≤
      ∑ j ∈ range (groundRadius U A D+1), A.card.choose j * (U.card-A.card).choose j := by
  rw [← Finset.sum_congr rfl (fun j _ => groundExchange_card inGround j)]
  exact card_biUnion_le

theorem groundCandidates_spec {U A T : Finset E} (inGround : A⊆U) (D : ℕ) :
    T∈groundCandidates U A D ↔ T⊆U ∧ T.card=A.card ∧ (A\T).card≤D := by
  constructor
  · intro h
    obtain ⟨j,hj,hT⟩ := mem_biUnion.mp h
    obtain ⟨⟨X,Y⟩,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨xsub,xcard⟩ := mem_powersetCard.mp hx
    obtain ⟨ysub,ycard⟩ := mem_powersetCard.mp hy
    have apart : Disjoint (A\X) Y := Finset.disjoint_left.mpr fun z hz zy =>
      (mem_sdiff.mp (ysub zy)).2 (mem_sdiff.mp hz).1
    refine ⟨union_subset (sdiff_subset.trans inGround) (ysub.trans sdiff_subset),?_ ,?_⟩
    · rw [card_union_of_disjoint apart,card_sdiff_of_subset xsub,xcard,ycard]
      exact Nat.sub_add_cancel (xcard ▸ card_le_card xsub)
    · rw [(groundExchange_parts xsub ysub).1,xcard]
      exact (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
  · rintro ⟨tu,same,close⟩
    let X := A\T
    let Y := T\A
    have knownX : X⊆A := sdiff_subset
    have knownY : Y⊆U\A := fun j hj => mem_sdiff.mpr ⟨tu (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
    have xcard := card_sdiff_of_subset (inter_subset_left : A∩T⊆A)
    have ycard := card_sdiff_of_subset (inter_subset_right : A∩T⊆T)
    have xe : A\(A∩T)=X := by ext e; simp only [mem_sdiff,mem_inter,X]; tauto
    have ye : T\(A∩T)=Y := by ext e; simp only [mem_sdiff,mem_inter,Y]; tauto
    rw [xe] at xcard
    rw [ye,same] at ycard
    have balanced : Y.card=X.card := ycard.trans xcard.symm
    have inside : X.card≤groundRadius U A D := by
      refine le_min close (le_min (card_le_card knownX) ?_)
      rw [← balanced,← card_sdiff_of_subset inGround]
      exact card_le_card knownY
    refine mem_biUnion.mpr ⟨X.card,mem_range.mpr (Nat.lt_succ_of_le inside),?_⟩
    refine mem_image.mpr ⟨(X,Y),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨knownX,rfl⟩,mem_powersetCard.mpr ⟨knownY,balanced⟩⟩,?_⟩
    ext j
    simp only [X,Y,mem_union,mem_sdiff]
    tauto

private theorem choose_le_power (n j : ℕ) : n.choose j≤n^j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      calc
        n.choose j+n.choose (j+1) ≤ n^j+n^(j+1) := Nat.add_le_add (ih j) (ih (j+1))
        _ = n^j*(n+1) := by rw [pow_succ]; ring
        _ ≤ (n+1)^j*(n+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.le_succ _)
        _ = (n+1)^(j+1) := (pow_succ _ _).symm

theorem ground_search_polynomial {U A : Finset E} (inGround : A⊆U) (D : ℕ) :
    (∑ j ∈ range (groundRadius U A D+1), A.card.choose j * (U.card-A.card).choose j)≤
      (D+1)*(U.card+1)^(2*D) := by
  let c := U.card+1
  have r := card_le_card inGround
  calc
    _ ≤ ∑ _j ∈ range (groundRadius U A D+1), c^(2*D) := by
      apply sum_le_sum
      intro j hj
      have jD := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
      have f : A.card.choose j≤c^j :=
        (choose_le_power _ _).trans (Nat.pow_le_pow_left (by dsimp [c]; omega) _)
      have g : (U.card-A.card).choose j≤c^j :=
        (choose_le_power _ _).trans (Nat.pow_le_pow_left (by dsimp [c]; omega) _)
      refine (Nat.mul_le_mul f g).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by dsimp [c]; omega) (by omega)
    _ = (groundRadius U A D+1)*c^(2*D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left _ _))

variable {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)]

private def labelAccum (ψ : E → (i : ι) → G i) (i : ι) : List E → G i × ℕ
  | [] => (0,0)
  | e::es =>
    let rest := labelAccum ψ i es
    (ψ e i+rest.1,rest.2+1)

private theorem labelAccum_spec (ψ : E → (i : ι) → G i) (i : ι) (L : List E) :
    labelAccum ψ i L=((L.map (fun e => ψ e i)).sum,L.length) := by
  induction L with
  | nil => rfl
  | cons e es ih => simp [labelAccum,ih]

private def checkLabels (ψ : E → (i : ι) → G i) (f : (i : ι) → G i)
    (L : List E) : List ι → Bool × ℕ × ℕ
  | [] => (true,0,0)
  | i::is =>
    let value := labelAccum ψ i L
    let r := checkLabels ψ f L is
    (decide (value.1≠f i) && r.1,value.2+r.2.1,r.2.2+1)

private theorem checkLabels_spec (ψ : E → (i : ι) → G i) (f : (i : ι) → G i)
    (L : List E) (I : List ι) :
    ((checkLabels ψ f L I).1=true ↔ ∀ i∈I, (L.map (fun e => ψ e i)).sum≠f i) ∧
    (checkLabels ψ f L I).2.1=I.length*L.length ∧ (checkLabels ψ f L I).2.2=I.length := by
  induction I with
  | nil => simp [checkLabels]
  | cons i I h =>
    simp [checkLabels,labelAccum_spec,h.1,h.2.1,h.2.2,Nat.succ_mul,Nat.add_comm]

private def candidateCheck (independent : Finset E → Bool) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (s : Finset ι) (T : Finset E) : Bool × ℕ × ℕ :=
  if independent T then checkLabels ψ f T.toList s.toList else (false,0,0)

def chargedGroundSearch (independent : Finset E → Bool) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (s : Finset ι) : List (Finset E) → Option (Finset E) × ℕ × ℕ × ℕ
  | [] => (none,0,0,0)
  | T::ts =>
    let c := candidateCheck independent ψ f s T
    if c.1 then (some T,1,c.2.1,c.2.2)
    else
      let r := chargedGroundSearch independent ψ f s ts
      (r.1,r.2.1+1,c.2.1+r.2.2.1,c.2.2+r.2.2.2)

private theorem charge_spec (independent : Finset E → Bool) (ψ : E → (i : ι) → G i)
    (f : (i : ι) → G i) (s : Finset ι) (r : ℕ) (ts : List (Finset E))
    (size : ∀ T∈ts, T.card=r) :
    let run := chargedGroundSearch independent ψ f s ts
    (run.1,run.2.1)=firstPassing (fun T => (candidateCheck independent ψ f s T).1) ts ∧
    run.2.2.1≤run.2.1*(s.card*r) ∧ run.2.2.2≤run.2.1*s.card := by
  induction ts with
  | nil => simp [chargedGroundSearch,firstPassing]
  | cons T ts ih =>
    have rest := ih (fun S ht => size S (List.mem_cons_of_mem _ ht))
    let c := candidateCheck independent ψ f s T
    have maxAdd : c.2.1≤s.card*r := by
      by_cases test : independent T=true
      · simpa [c,candidateCheck,test,size T List.mem_cons_self] using
          ((checkLabels_spec ψ f T.toList s.toList).2.1).le
      · simp [c,candidateCheck,test]
    have maxEq : c.2.2≤s.card := by
      by_cases test : independent T=true
      · simpa [c,candidateCheck,test] using ((checkLabels_spec ψ f T.toList s.toList).2.2).le
      · simp [c,candidateCheck,test]
    by_cases yes : c.1=true
    · simpa [chargedGroundSearch,firstPassing,c,yes,one_mul] using And.intro maxAdd maxEq
    · let run := chargedGroundSearch independent ψ f s ts
      have eq := rest.1
      have add := Nat.add_le_add maxAdd rest.2.1
      have compare := Nat.add_le_add maxEq rest.2.2
      refine ⟨?_ ,?_ ,?_⟩
      · have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        simp only [chargedGroundSearch,firstPassing,← show c=candidateCheck independent ψ f s T from rfl,if_neg yes]
        exact Prod.ext a (congrArg (·+1) b)
      · simpa [chargedGroundSearch,c,yes,Nat.succ_mul,Nat.add_comm] using add
      · simpa [chargedGroundSearch,c,yes,Nat.succ_mul,Nat.add_comm] using compare

/-- The independence oracle is queried only on subsets of the actual
matroid ground. Each queried set has the starting rank, and all charged
group operations are the sums and comparisons performed for that set. -/
theorem ground_independence_search [DecidableEq ι] (M : Matroid E) (U A : Finset E)
    (ground : M.E=(U : Set E)) (start : M.IsBase (A : Set E))
    (independent : Finset E → Bool) (oracle : ∀ T⊆U, independent T=true ↔ M.Indep (T : Set E))
    (s : Finset ι) (ψ : E → (i : ι) → G i) (f : (i : ι) → G i) :
    let D := proximityBound s.card
    let run := chargedGroundSearch independent ψ f s (groundCandidates U A D).toList
    let cap := ∑ j ∈ range (groundRadius U A D+1), A.card.choose j*(U.card-A.card).choose j
    (run.1=none ↔ ¬∃ B, Feasible M s ψ f B) ∧
    (∀ B, run.1=some B → Feasible M s ψ f B ∧ (A\B).card≤D) ∧
    run.2.1≤cap ∧ run.2.2.1≤cap*(s.card*A.card) ∧ run.2.2.2≤cap*s.card := by
  classical
  intro D run cap
  let L := (groundCandidates U A D).toList
  let test := fun T => (candidateCheck independent ψ f s T).1
  have inGround : A⊆U := fun e he => ground ▸ start.subset_ground he
  have mem (T : Finset E) : T∈L ↔ T⊆U ∧ T.card=A.card ∧ (A\T).card≤D := by
    rw [L,mem_toList,groundCandidates_spec inGround D]
  have valid (T : Finset E) (hT : T∈L) : test T=true ↔ Feasible M s ψ f T := by
    obtain ⟨inc,size,_⟩ := (mem T).mp hT
    have rank : M.Indep (T : Set E) ↔ M.IsBase (T : Set E) := by
      constructor
      · intro ind
        obtain ⟨S,hB,hS⟩ : ∃ S : Set E, M.IsBase S ∧ (T : Set E)⊆S := by exact?
        have contained : S⊆(U : Set E) := ground ▸ hB.subset_ground
        have finite : S.Finite := U.finite_toSet.subset contained
        let B := finite.toFinset
        have eq : (B : Set E)=S := finite.coe_toFinset
        have base : M.IsBase (B : Set E) := eq.symm ▸ hB
        have sub : T⊆B := by simpa only [← coe_subset,eq] using hS
        have bsize := (bases_card_eq base start).trans size.symm
        exact (eq_of_subset_of_card_le sub bsize.le).symm ▸ base
      · exact fun h => h.indep
    by_cases yes : independent T=true
    · have base := rank.mp ((oracle T inc).mp yes)
      have chk := (checkLabels_spec ψ f T.toList s.toList).1
      simpa [test,candidateCheck,yes,Feasible,base] using chk
    · have noBase : ¬M.IsBase (T : Set E) :=
        fun b => yes ((oracle T inc).mpr (rank.mpr b))
      simp [test,candidateCheck,yes,Feasible,noBase]
  have counted := charge_spec independent ψ f s A.card L (fun T h => (mem T).mp h |>.2.1)
  have result := congrArg Prod.fst counted.1
  have calls := congrArg Prod.snd counted.1
  have spec := firstPassing_valid test L
  have capBound : run.2.1≤cap := calc
    _ = (firstPassing test L).2 := calls
    _ ≤ L.length := spec.2.2
    _ ≤ cap := by simpa [L,cap] using groundCandidates_card_bound inGround D
  refine ⟨?_ ,?_ ,capBound,counted.2.1.trans (Nat.mul_le_mul_right _ capBound),
    counted.2.2.trans (Nat.mul_le_mul_right _ capBound)⟩
  · rw [result,spec.2.1]
    constructor
    · intro none feasible
      have near : ∃ B, Feasible M s ψ f B ∧ (A\B).card≤D := by
        by_cases h : 0<s.card
        · exact group_label_proximity h start feasible
        · exact zero_constraint_proximity (by omega) start
      obtain ⟨B,ok,close⟩ := near
      have inc : B⊆U := fun e h => ground ▸ ok.1.subset_ground h
      have list := (mem B).mpr ⟨inc,bases_card_eq ok.1 start,close⟩
      exact Bool.noConfusion ((none B list).symm.trans ((valid B list).mpr ok))
    · intro no T hT
      exact Bool.eq_false_of_not_eq_true fun yes => no ⟨T,(valid T hT).mp yes⟩
  · intro B h
    obtain ⟨whereFound,yes⟩ := spec.1 B (result.symm.trans h)
    exact ⟨(valid B whereFound).mp yes,((mem B).mp whereFound).2.2⟩

end BasisExchange.P2
