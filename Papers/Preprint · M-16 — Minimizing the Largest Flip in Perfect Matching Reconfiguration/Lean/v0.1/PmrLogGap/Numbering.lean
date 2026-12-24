import PmrLogGap.Degree

namespace PmrLogGap.Subdivision

variable {E V : Type*}

/-- The cubic source input specifies its three incident ports. Site
kind 0 is AND, with its weight-two edge at port 0; kind 1 is OR. -/
structure NclInput (E V : Type*) where
  source : Source E V
  kind : V → Fin 2
  port : ∀ v, Fin 3 ≃ {e : E // source.tail e = v ∨ source.head e = v}

variable (N : NclInput E V) (n : ℕ)

def originalPort (v : V) (p : Fin 3) : Link E n :=
  let e := (N.port v p).val
  (e, if N.source.tail e = v then 0 else ⟨n+2, by omega⟩)

private theorem originalPort_incident (v : V) (p : Fin 3) :
    Incident N.source (.inl v) (originalPort N n v p) := by
  classical
  let e := (N.port v p).val
  change Incident N.source (.inl v) (e, if N.source.tail e = v then 0 else ⟨n+2, by omega⟩)
  apply (original_incident N.source v _).mpr
  by_cases h : N.source.tail e = v
  · exact Or.inl ⟨by simp [h],h.symm⟩
  · have he : N.source.head e = v := (N.port v p).property.resolve_left h
    exact Or.inr ⟨by simp [h],he.symm⟩

def relayPort (e : E) (k : Fin (n+2)) (p : Fin 3) : Option (Link E n) :=
  if p = 0 then some (e,⟨k.val,by have := k.isLt; omega⟩)
  else if p = 1 then some (e,⟨k.val+1,by have := k.isLt; omega⟩)
  else none

private theorem relayPort_incident (e : E) (k : Fin (n+2)) (p : Fin 3) {j : Link E n}
    (h : relayPort n e k p = some j) :
    Incident N.source (.inr (e,k)) j := by
  apply (relay_incident N.source e k j).mpr
  unfold relayPort at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, Or.inl rfl⟩
  · split at h
    · cases Option.some.inj h
      exact ⟨rfl,Or.inr rfl⟩
    · contradiction

noncomputable def ports : Ports N.source n where
  kind s := s.elim (fun v => ⟨(N.kind v).val, (N.kind v).isLt.trans (by decide)⟩) (fun _ => 2)
  link s p := s.elim (fun v => some (originalPort N n v p)) (fun ek => relayPort n ek.1 ek.2 p)
  incident := by
    intro s p i h
    cases s with
    | inl v => cases Option.some.inj h; exact originalPort_incident N n v p
    | inr ek => exact relayPort_incident N n ek.1 ek.2 p h

noncomputable def numbering : ReductionNumbering (ports N n) where
  injective_port := by
    intro s i j l hi hj
    cases s with
    | inl v =>
      have he : originalPort N n v i = originalPort N n v j := (Option.some.inj hi).trans (Option.some.inj hj).symm
      exact (N.port v).injective (Subtype.ext (congrArg Prod.fst he))
    | inr ek =>
      change relayPort n ek.1 ek.2 i = some l at hi
      change relayPort n ek.1 ek.2 j = some l at hj
      have he := hi.trans hj.symm
      fin_cases i <;> fin_cases j <;> simp [relayPort] at hi hj he ⊢
  relay_absent := by
    intro s hs
    cases s with
    | inl v =>
      have h : (N.kind v).val = 2 := congrArg Fin.val hs
      have := (N.kind v).isLt
      omega
    | inr ek => simp [ports,relayPort]
  everyLink := by
    intro s j hj
    cases s with
    | inl v =>
      have hm : N.source.tail j.1 = v ∨ N.source.head j.1 = v := by
        rcases (original_incident N.source v j).mp hj with h | h
        · exact Or.inl h.2.symm
        · exact Or.inr h.2.symm
      let p := (N.port v).symm ⟨j.1,hm⟩
      have he : (N.port v p).val = j.1 := congrArg Subtype.val ((N.port v).apply_symm_apply _)
      refine ⟨p,Option.some.injEq.mpr ?_⟩
      change originalPort N n v p = j
      unfold originalPort
      rw [he]
      refine Prod.ext rfl ?_
      rcases (original_incident N.source v j).mp hj with ⟨hz,ht⟩ | ⟨hl,hh⟩
      · rw [if_pos ht.symm]
        exact Fin.ext hz.symm
      · have hnt : N.source.tail j.1 ≠ v := fun h => N.source.loopless j.1 (h.trans hh)
        rw [if_neg hnt]
        exact Fin.ext hl.symm
    | inr ek =>
      obtain ⟨e,k⟩ := ek
      obtain ⟨hE,hk|hk⟩ := (relay_incident N.source e k j).mp hj
      · refine ⟨0, ?_⟩
        change relayPort n e k 0 = some j
        rw [relayPort,if_pos rfl]
        exact congrArg some (Prod.ext hE (Fin.ext hk.symm))
      · refine ⟨1, ?_⟩
        change relayPort n e k 1 = some j
        rw [relayPort,if_neg (by decide),if_pos rfl]
        exact congrArg some (Prod.ext hE (Fin.ext hk.symm))
  relay_kind _ _ := rfl

section Finite

variable [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- The chain construction now applies directly to a finite cubic,
loopless NCL input with its incident ports. -/
theorem numbered_source_gap (a b : Orientation E)
    (ha : LegalOrientation (ports N n) a) (hb : LegalOrientation (ports N n) b) :
    ∃ X Y : Matching (graph (ports N n)),
      (∀ side x, (neighbors (ports N n) side x).card ≤ 5) ∧
      (Relation.ReflTransGen (Step (LegalOrientation (ports N n))) a b →
        Relation.ReflTransGen (SquareFlip (ports N n)) X Y) ∧
      (Relation.ReflTransGen (fun M N' => partnerCost (ports N n) M N' < n+3) X Y →
        Relation.ReflTransGen (Step (LegalOrientation (ports N n))) a b) := by
  refine ⟨encode (ports N n) (numbering N n) a ha,encode (ports N n) (numbering N n) b hb,
    fun side x => maximum_degree_five _ (numbering N n).toCompleteNumbering.toNumbering side x,?_⟩
  exact combinatorial_gap _ (numbering N n) a b ha hb

end Finite

end PmrLogGap.Subdivision
