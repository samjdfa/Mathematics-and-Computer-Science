import PmrLogGap.Balance

namespace PmrLogGap.Subdivision

open SiteGraph Projection

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V]

private abbrev Match := Matching (graph P)

noncomputable def claims (M : Match P) : Partial E := fun e =>
  if (ownerAt P M e 0).black = some false then some false
  else if (ownerAt P M e (n+2)).black = some true then some true else none

theorem claimed_false (M : Match P) (e : E) (h : claims P M e = some false) :
    (ownerAt P M e 0).black = some false := by
  unfold claims at h
  split at h <;> try assumption
  split at h <;> contradiction

theorem claimed_true (M : Match P) (e : E) (h : claims P M e = some true) :
    (ownerAt P M e (n+2)).black = some true := by
  unfold claims at h
  split at h
  · contradiction
  · split at h <;> first | assumption | contradiction

private theorem partnerCost_comm (M N : Match P) : partnerCost P M N = partnerCost P N M := by
  classical
  unfold partnerCost
  congr 1
  ext x
  simp [changedBlack, eq_comm]

private theorem opposite_cost (M N : Match P) (hM : Balanced P M) (hN : Balanced P N) (e : E)
    (hm : claims P M e = some false) (hn : claims P N e = some true) :
    n+3 ≤ partnerCost P M N := by
  classical
  let support := Finset.univ.filter (fun u : Fin (n+3) × Bool => (e,u.1,u.2) ∈ changedLinks P M N)
  have hsupp : support.card ≤ (changedLinks P M N).card := by
    let fst (u : Fin (n+3) × Bool) : E × Fin (n+3) × Bool := (e,u.1,u.2)
    have hinj : Function.Injective fst := fun _ _ h => congrArg Prod.snd h
    have hsub : support.image fst ⊆ changedLinks P M N := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hu).2
    simpa only [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  have hb (M : Match P) (h : Balanced P M) (i : ℕ) (hi : i < n+3) :
      ¬ Chain.Split (ownerAt P M e i) := by
    have he := ownerAt_fin P M e (⟨i,hi⟩ : Fin (n+3))
    simpa only [he] using (show ¬ Chain.Split (linkOwners (ends P) M (e,⟨i,hi⟩)) from h _)
  apply Chain.opposite_claim_cost (n+3) (partnerCost P M N)
    (ownerAt P M e) (ownerAt P N e) (hb M hM) (hb N hN)
    (balanced_claims_cover P M hM e) (balanced_claims_cover P N hN e) (claimed_false P M e hm)
    (by simpa only [show n+3-1 = n+2 by omega] using claimed_true P N e hn)
    support (hsupp.trans (changedLinks_budget P M N))
  · intro i hi
    rw [ownerAt_fin, ownerAt_fin] at hi
    have h := changed_black_partner (ends P) M N (e,i) hi
    simpa [support, changedLinks, changedBlack] using h
  · intro i hi
    rw [ownerAt_fin, ownerAt_fin] at hi
    have h := changed_white_partner (ends P) M N (e,i) hi
    simpa [support, changedLinks, changedWhite] using h

/-- A short matching move cannot give conflicting directions to any
source edge claimed at both endpoints of the move. -/
theorem short_claims_compatible (M N : Match P) (hM : Balanced P M)
    (hshort : partnerCost P M N < n+3) : Compatible (claims P M) (claims P N) := by
  have hN := short_move_preserves_balance P M N hM hshort
  intro e b c hb hc
  cases b <;> cases c
  · rfl
  · exact (Nat.not_le_of_gt hshort (opposite_cost P M N hM hN e hb hc)).elim
  · have h := opposite_cost P N M hN hM e hc hb
    rw [partnerCost_comm P N M] at h
    exact (Nat.not_le_of_gt hshort h).elim
  · rfl

noncomputable def chooseExtension (p : Partial E) : Orientation E := fun e => (p e).getD false

private theorem choose_extends (p : Partial E) : Extends (chooseExtension p) p := by
  intro e b hb
  simp [chooseExtension,hb]

/-- Soundness of an arbitrary short route once the legality of each
claimed partial orientation has been established at the original sites. -/
theorem short_route_projects [DecidableEq E] (legal : Orientation E → Prop)
    (hlegal : ∀ M : Match P, Balanced P M → ∀ o, Extends o (claims P M) → legal o)
    (M N : Match P) (hM : Balanced P M)
    (hroute : Relation.ReflTransGen (fun M N => partnerCost P M N < n+3) M N)
    (a b : Orientation E) (ha : Extends a (claims P M)) (hb : Extends b (claims P N)) :
    Relation.ReflTransGen (Step legal) a b := by
  have Haux : Balanced P N ∧
      Relation.ReflTransGen (Step legal) a (chooseExtension (claims P N)) := by
    induction hroute with
    | refl =>
      exact ⟨hM,extensions_connected _ legal (hlegal M hM) a _ ha (choose_extends _)⟩
    | @tail X Y _ hXY ih =>
      obtain ⟨hX,hreach⟩ := ih
      have hY := short_move_preserves_balance P X Y hX hXY
      have hcomp := short_claims_compatible P X Y hX hXY
      exact ⟨hY,hreach.trans (compatible_extensions_connected _ _ legal hcomp
        (hlegal X hX) (hlegal Y hY) _ _ (choose_extends _) (choose_extends _))⟩
  exact Haux.2.trans (extensions_connected _ legal (hlegal N Haux.1) _ b (choose_extends _) hb)

end PmrLogGap.Subdivision
