import PmrLogGap.AffineWireEdgeCount

open scoped BigOperators

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev ShortEdge (F : Incidence occ lit) :=
  {p : EdgeLabel (Edge (g := g) F) // ¬ onWire (.inl p.val.1) ∧ ¬ onWire (.inr p.val.2)}

private abbrev VariablePairTag (occ : Fin v → ℕ) := Σ i : Fin v, Bool × Fin (max 1 (occ i))
private abbrev VariableBetweenTag (occ : Fin v → ℕ) := Σ i : Fin v, Bool × Fin (max 1 (occ i)-1)
private abbrev VariableEndTag (v : ℕ) := Fin v × Bool
private abbrev ClauseEndTag (lit : Fin q → ℕ) := Σ j : Fin q, Option (Fin (lit j))
private abbrev JoinTag (v q : ℕ) := {i : Fin (v+q) // i.val≠0}

private abbrev ShortTag (occ : Fin v → ℕ) (lit : Fin q → ℕ) (g : ℕ) :=
  JoinTag v q ⊕ (VariablePairTag occ ⊕ (VariableBetweenTag occ ⊕
    (VariableEndTag v ⊕ (VariableEndTag v ⊕ (ClauseEndTag lit ⊕ (ClauseEndTag lit ⊕
      (Occurrence lit ⊕ ((Fin q × Fin g) ⊕ (Fin q × Option (Fin g))))))))))

private def loIndex (i : Fin v) (j : Fin (max 1 (occ i)-1)) : Fin (max 1 (occ i)) :=
  ⟨j.val,by have := j.isLt; omega⟩

private def hiIndex (i : Fin v) (j : Fin (max 1 (occ i)-1)) : Fin (max 1 (occ i)) :=
  ⟨j.val+1,by have := j.isLt; omega⟩

private def firstIndex (i : Fin v) : Fin (max 1 (occ i)) :=
  ⟨0,by have := le_max_left 1 (occ i); omega⟩

private def lastIndex (i : Fin v) : Fin (max 1 (occ i)) :=
  ⟨max 1 (occ i)-1,by have := le_max_left 1 (occ i); omega⟩

private def shortPair : ShortTag occ lit g → C (g := g) × C (g := g)
  | .inl j => (separator j.val,separator j.val)
  | .inr (.inl ⟨i,a,j⟩) => (variablePair i a j,variablePair i a j)
  | .inr (.inr (.inl ⟨i,a,j⟩)) =>
    (variablePair i a (hiIndex i j),variablePair i a (loIndex i j))
  | .inr (.inr (.inr (.inl (i,a)))) =>
    (variablePair i a (firstIndex i),separator (variableBlock i))
  | .inr (.inr (.inr (.inr (.inl (i,a))))) =>
    (separator (following (variableBlock i)),variablePair i a (lastIndex i))
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩))))) =>
    (clause i j,separator (clauseBlock i))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))))) =>
    (separator (following (clauseBlock i)),clause i j)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩))))))) =>
    (clause i (some j),clause i (some j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j))))))))) =>
    (skipPair i j,skipPair i j)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,j))))))))) =>
    (skipLabel i j,skipLabel i (skipMate j))

private theorem shortPair_actual (F : Incidence occ lit) (x : ShortTag occ lit g) :
    Edge F (shortPair x).1 (shortPair x).2 := by
  rcases x with (i | ⟨i,a,j⟩ | ⟨i,a,j⟩ | ⟨i,a⟩ | ⟨i,a⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩)
  · exact .join i.val i.property
  · exact .vPair i a j
  · exact .vBetween i a (loIndex i j) (hiIndex i j) rfl
  · exact .vEnter i a (firstIndex i) rfl
  · exact .vExit i a (lastIndex i) (by dsimp [lastIndex]; have := le_max_left 1 (occ i); omega)
  · exact .cEnter i j
  · exact .cExit i j
  · exact .cLiteral i j
  · exact .skipInternal i j j (Or.inl rfl)
  · exact skip_matching_edges F i j

private theorem shortPair_noWire (x : ShortTag occ lit g) :
    ¬ onWire (.inl (shortPair x).1) ∧ ¬ onWire (.inr (shortPair x).2) := by
  have hSkip (i : Fin q) (j : Option (Fin g)) :
      ¬ onWire (.inl (skipLabel (occ := occ) (lit := lit) i j)) ∧
        ¬ onWire (.inr (skipLabel (occ := occ) (lit := lit) i j)) := by
    cases j <;> simp [onWire,skipLabel,clause,skipPair,wirePair]
  rcases x with (_ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨i,j⟩) <;>
    simp [shortPair,onWire,separator,variablePair,clause,skipPair,wirePair]
  exact ⟨(hSkip i j).1,(hSkip i (skipMate j)).2⟩

private theorem skipMate_some_ne_self (j : Fin g) : skipMate (some j)≠some j := by
  unfold skipMate
  split
  · intro he
    have h := congrArg Fin.val (Option.some.inj he)
    omega
  · intro h
    contradiction

private theorem skipLabel_pair_eq {i j : Fin q} {a b : Option (Fin g)}
    (he : skipLabel (occ := occ) (lit := lit) i a=skipLabel j b) : i=j ∧ a=b := by
  cases a <;> cases b <;> simp_all [skipLabel,skipPair,clause]

private theorem shortPair_injective : Function.Injective (shortPair (occ := occ) (lit := lit) (g := g)) := by
  intro A B he
  have hL := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  clear he
  rcases A with (i | ⟨i,a,j⟩ | ⟨i,a,j⟩ | ⟨i,a⟩ | ⟨i,a⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩) <;>
  rcases B with (k | ⟨k,b,l⟩ | ⟨k,b,l⟩ | ⟨k,b⟩ | ⟨k,b⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩) <;>
    simp only [shortPair,Prod.fst,Prod.snd] at hL hR <;>
    try (cases j <;> simp [skipLabel,skipPair,clause,variablePair,separator] at hL hR) <;>
    try (cases l <;> simp [skipLabel,skipPair,clause,variablePair,separator] at hL hR) <;>
    simp_all [variablePair,separator,clause,skipPair,loIndex,hiIndex,firstIndex,lastIndex,
      skipLabel,Subtype.ext_iff,Fin.ext_iff] <;> try omega
  all_goals
    first
    | have he := skipLabel_pair_eq hL
      obtain ⟨rfl,rfl⟩ := he
      rfl
    | have he := skipLabel_pair_eq hL.symm
      obtain ⟨rfl,rfl⟩ := he
      rfl
    | have he := skipLabel_pair_eq hR
      exact (skipMate_some_ne_self _ (by simpa using he.2)).elim
    | have he := skipLabel_pair_eq hR.symm
      exact (skipMate_some_ne_self _ (by simpa using he.2)).elim

private theorem shortPair_surjective (F : Incidence occ lit) (s : ShortEdge (g := g) F) :
    ∃ t : ShortTag occ lit g, shortPair t=s.val.val := by
  obtain ⟨⟨⟨x,y⟩,he⟩,hn⟩ := s
  cases he with
  | join i hi => exact ⟨.inl ⟨i,hi⟩,rfl⟩
  | vPair i a j => exact ⟨.inr (.inl ⟨i,a,j⟩),rfl⟩
  | vBetween i a j k hk =>
    let u : Fin (max 1 (occ i)-1) := ⟨j.val,by have := k.isLt; omega⟩
    refine ⟨.inr (.inr (.inl ⟨i,a,u⟩)),Prod.ext ?_ ?_⟩
    · exact congrArg (variablePair i a) (Fin.ext hk.symm)
    · rfl
  | vEnter i a j hj =>
    exact ⟨.inr (.inr (.inr (.inl (i,a)))),Prod.ext (congrArg (variablePair i a) (Fin.ext hj.symm)) rfl⟩
  | vExit i a j hj =>
    exact ⟨.inr (.inr (.inr (.inr (.inl (i,a))))),Prod.ext rfl
      (congrArg (variablePair i a) (Fin.ext (by dsimp [lastIndex]; omega)))⟩
  | cEnter i j => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩))))),rfl⟩
  | cExit i j => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩)))))),rfl⟩
  | cLiteral i j => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,j⟩))))))),rfl⟩
  | skipDirect i h =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,none))))))))),
      by simp [shortPair,skipMate,skipLabel,h]⟩
  | skipEnter i j h =>
    have hg : 0<g := by have := j.isLt; omega
    have he : (⟨0,hg⟩ : Fin g)=j := Fin.ext h.symm
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,none))))))))),
      by simp [shortPair,skipMate,skipLabel,hg,he]⟩
  | skipInternal i j k h =>
    rcases h with rfl|h
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j))))))))),rfl⟩
    · have hg : j.val+1<g := h ▸ k.isLt
      have he : (⟨j.val+1,hg⟩ : Fin g)=k := Fin.ext h.symm
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,some j))))))))),
        by simp [shortPair,skipMate,skipLabel,hg,he]⟩
  | skipExit i j h =>
    have hg : ¬ j.val+1<g := by omega
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i,some j))))))))),
      by simp [shortPair,skipMate,skipLabel,hg]⟩
  | wireEnter a t j _ => exact (hn.2 ⟨a,t,j,Or.inr rfl⟩).elim
  | wireInternal a t j _ _ => exact (hn.1 ⟨a,t,j,Or.inl rfl⟩).elim
  | wireExit a t j _ => exact (hn.1 ⟨a,t,j,Or.inl rfl⟩).elim

theorem affine_short_count (F : Incidence occ lit) (hq : 0<q) :
    Nat.card (ShortEdge (g := g) F)=
      (v+q-1)+4*variablePairs occ+2*v+3*(∑ j, lit j)+3*q+2*q*g := by
  classical
  let f (x : ShortTag occ lit g) : ShortEdge (g := g) F :=
    ⟨⟨shortPair x,shortPair_actual F x⟩,shortPair_noWire x⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => shortPair_injective (congrArg (fun x => x.val.val) h),fun s => by
      obtain ⟨t,ht⟩ := shortPair_surjective F s
      exact ⟨t,Subtype.ext (Subtype.ext ht)⟩⟩
  have hJoin : Fintype.card (JoinTag v q)=v+q-1 := by
    let e : Fin (v+q-1) ≃ JoinTag v q :=
      ⟨fun i => ⟨⟨i.val+1,by have := i.isLt; omega⟩,by omega⟩,
        fun i => ⟨i.val.val-1,by have := i.val.isLt; have := i.property; omega⟩,
        fun i => Fin.ext (by simp),fun i => Subtype.ext (Fin.ext (by have := i.property; omega))⟩
    rw [← Fintype.card_congr e,Fintype.card_fin]
  have hVar : (∑ i : Fin v, 2*(max 1 (occ i)-1))+2*v=2*variablePairs occ := by
    have he : (∑ i : Fin v, (2*(max 1 (occ i)-1)+2))=∑ i : Fin v, 2*max 1 (occ i) := by
      apply Finset.sum_congr rfl
      intro i _
      have := le_max_left 1 (occ i)
      omega
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,variablePairs,nsmul_eq_mul,mul_comm] using he
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]
  simp only [ShortTag,VariablePairTag,VariableBetweenTag,VariableEndTag,ClauseEndTag,Occurrence,
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_option,hJoin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,← variablePairs]
  omega

private def edgeSplit (F : Incidence occ lit) :
    EdgeLabel (Edge (g := g) F) ≃ ShortEdge F ⊕ WireEdge F := by
  classical
  refine ⟨fun p => if h : onWire (.inl p.val.1) ∨ onWire (.inr p.val.2) then
    .inr ⟨p,h⟩ else .inl ⟨p,not_or.mp h⟩,
    fun x => x.elim Subtype.val Subtype.val,?_ ,?_⟩
  · intro x
    split <;> rfl
  · rintro (x|x)
    · have h := not_or.mpr x.property
      simp [h]
    · simp [x.property]

theorem affine_core_edge_count (F : Incidence occ lit) (hq : 0<q) :
    edgeCount (Edge (g := g) F)=
      4*variablePairs occ+2*v+3*(occurrenceCount occ+q)+(v+q-1)+
        4*occurrenceCount occ+2*q*g+4*occurrenceCount occ*(2*halfWire occ q g) := by
  have hw : (∑ j, lit j)=occurrenceCount occ := by
    have he := Fintype.card_congr F.positions
    simpa [Occurrence,occurrenceCount,Fintype.card_sigma] using he
  rw [edgeCount,Nat.card_congr (edgeSplit F),Nat.card_sum,affine_short_count F hq,affine_wire_edge_count,hw]
  ring

end PmrLogGap.Affine.Core

namespace PmrLogGap.Affine.Core

open BipartiteReach PmrLogGap.RelativeRoute

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem affine_output_cycle_rank (F : Incidence occ lit) (hq : 0<q) (h : 0<v+q)
    (ear pad : ℕ) (hr : 0<ear) (a : C (g := g)) :
    edgeCount (affineOutputAdj F h ear pad a)+1 =
      2*Fintype.card (AffineShore (occ := occ) (lit := lit) (g := g) h ear pad)+
        (v+3*occurrenceCount occ+1) := by
  have hw : (∑ j, lit j)=occurrenceCount occ := by
    have he := Fintype.card_congr F.positions
    simpa [Occurrence,occurrenceCount,Fintype.card_sigma] using he
  have hCore : Fintype.card (Option (Nonterminal (occ := occ) (lit := lit) (g := g) h))=
      Fintype.card (CoreShore occ lit g) := Fintype.card_congr (terminalLabels h)
  rw [affine_extension_edge_count F h ear pad hr a,affine_core_edge_count F hq]
  simp only [AffineShore,Fintype.card_sum,Fintype.card_fin,hCore,core_shore_count occ lit g hw]
  have he := affine_cycle_rank_count v q (occurrenceCount occ) (variablePairs occ) g
    (2*halfWire occ q g+1) ear pad hq
  have hHalf : (2*halfWire occ q g+1-1)/2=halfWire occ q g := by omega
  simp only [hHalf] at he
  omega

/-- Exact affine reduction with the order, maximum degree,
connectedness and cycle rank of the actual graph. -/
theorem affine_reduction_exact (F : Incidence occ lit) (hq : 0<q)
    (hLit : ∀ j : Fin q, 1≤lit j ∧ lit j≤3) (B n : ℕ) (hn : n%2=0)
    (hReserve : 24*(v+q+occurrenceCount occ)^2*(1+g)≤min B (n/2-B)) :
    let h : 0<v+q := by omega
    let m := Fintype.card (CoreShore occ lit g)
    let r := (2*B-baseline occ q)/2
    let pad := n/2-(m+r)
    ∃ (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)),
      let out := affineOutputAdj F h r pad (wirePair a t i)
      2*Fintype.card (AffineShore (occ := occ) (lit := lit) (g := g) h r pad)=n ∧
      edgeCount out+1=n+(v+3*occurrenceCount occ+1) ∧
      Connected out ∧ BoundedDegree out 5 ∧
      ∃ X Y : Perfect out,
        (∀ cap, Ear.CapRoute Cycle cap X Y ↔ B+g*fewestUnsatisfied (incidenceFormula F)≤cap) ∧
        (∀ cap, (∀ P Q : Perfect out, Ear.CapRoute Cycle cap P Q) ↔
          B+g*fewestUnsatisfied (incidenceFormula F)≤cap) := by
  classical
  let h : 0<v+q := by omega
  let r := (2*B-baseline occ q)/2
  let pad := n/2-(Fintype.card (CoreShore occ lit g)+r)
  have hD : baseline occ q % 2=1 := by unfold baseline; omega
  obtain ⟨hB,hSizeB,hSizeRoom⟩ := affine_size_reserve F hq B n hReserve
  have hr : 0<r := (affine_return_parameters _ _ B n g (fewestUnsatisfied (incidenceFormula F))
    hD hB hSizeB hn hSizeRoom).1
  obtain ⟨attachment,⟨a,t,i,rfl⟩,hOrder,hConn,hDeg,X,Y,hPair,hGlobal⟩ :=
    affine_connected_cap F hq hLit B n hn hReserve
  refine ⟨a,t,i,hOrder,?_,hConn,hDeg,X,Y,hPair,hGlobal⟩
  exact (affine_output_cycle_rank F hq h r pad hr (wirePair a t i)).trans
    (congrArg (fun m => m+(v+3*occurrenceCount occ+1)) hOrder)

end PmrLogGap.Affine.Core
