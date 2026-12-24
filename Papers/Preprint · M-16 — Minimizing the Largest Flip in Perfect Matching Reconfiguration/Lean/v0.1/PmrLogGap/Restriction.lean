import PmrLogGap.Soundness

namespace PmrLogGap.Subdivision

open SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)

structure Numbering : Prop where
  injective_port : ∀ s i j l, P.link s i = some l → P.link s j = some l → i = j
  relay_absent : ∀ s, P.kind s = 2 → P.link s 2 = none

private abbrev Match := Matching (graph P)

theorem label_injective (N : Numbering P) (s : Site E V n) (i j : Fin 4)
    (x : SiteGraph.Vertex (Link E n) (Site E V n))
    (hi : atLabel P s i = some x) (hj : atLabel P s j = some x) : i = j := by
  have hi4 := i.isLt
  have hj4 := j.isLt
  unfold atLabel at hi hj
  split at hi <;> split at hj
  · rename_i hi' hj'
    cases hpi : P.link s ⟨i.val,hi'⟩ with
    | none => simp [hpi] at hi
    | some a =>
      cases hpj : P.link s ⟨j.val,hj'⟩ with
      | none => simp [hpj] at hj
      | some b =>
        simp only [hpi,hpj,Option.map_some,Option.some.injEq] at hi hj
        have hab := Sum.inl.inj (hi.trans hj.symm)
        subst b
        exact Fin.ext (congrArg Fin.val (N.injective_port s _ _ a hpi hpj))
  · rename_i hi' _
    cases hp : P.link s ⟨i.val,hi'⟩ <;> simp_all
  · rename_i _ hj'
    cases hp : P.link s ⟨j.val,hj'⟩ <;> simp_all
  · exact Fin.ext (by omega)

private theorem balanced_owners_eq (M : Match P) (hM : Balanced P M) (j : Link E n) :
    blackOwner M j = whiteOwner M j := by
  have hr := rung_both M j
  cases hb : blackOwner M j with
  | none => exact (hr.mp hb).symm
  | some s =>
    cases hw : whiteOwner M j with
    | none =>
      have h := hr.mpr hw
      rw [hb] at h
      contradiction
    | some t =>
      have hbs : Incident H s j := ((graph P).local_at s _ _ (M.owner_local hb)).1
      have hwt : Incident H t j := by
        have h := ((graph P).local_at t _ _ (M.owner_local hw)).2
        simpa using h
      have hcolors : endOwner (ends P) j (some s) = endOwner (ends P) j (some t) := by
        have he : (linkOwners (ends P) M j).black = (linkOwners (ends P) M j).white := by
          simpa [Chain.Split] using hM j
        simpa only [linkOwners,hb,hw] using he
      rcases hbs with rfl | rfl <;> rcases hwt with rfl | rfl
      · rfl
      · simp [endOwner, (ends P).distinct j] at hcolors
      · simp [endOwner, (ends P).distinct j] at hcolors
      · rfl

def Kept (M : Match P) (s : Site E V n) (i : Fin 4) : Prop :=
  ∃ x, atLabel P s i = some x ∧ M.owner x = some s

theorem kept_interior (M : Match P) (s : Site E V n) : Kept P M s 3 :=
  ⟨.inr s, by simp [atLabel], M.owner_black_interior s⟩

private def LocalTarget (M : Match P) (s : Site E V n) (i j : Fin 4) : Prop :=
  Kept P M s j ∧
    ∃ x, atLabel P s i = some x ∧ atLabel P s j = some (M.partner x) ∧
      (Local.adjMask (P.kind s) i).testBit j.val = true

private theorem local_target_exists (N : Numbering P) (M : Match P) (hM : Balanced P M)
    (s : Site E V n) (i : Fin 4) (hi : Kept P M s i) :
    ∃ j, LocalTarget P M s i j := by
  obtain ⟨x,hx,ho⟩ := hi
  obtain ⟨i',j,hi',hj,hadj⟩ := M.owner_local ho
  have he := label_injective P N s i i' x hx hi'
  subst i'
  refine ⟨j, ⟨M.partner x,hj,?_⟩, x,hx,hj,hadj⟩
  cases hp : M.partner x with
  | inl l =>
    have hw : whiteOwner M l = some s := by
      rw [whiteOwner, ← hp, Equiv.symm_apply_apply]
      exact ho
    have he := balanced_owners_eq P M hM l
    exact he.trans hw
  | inr t =>
    have ht := ((graph P).local_at s _ _ (M.owner_local ho)).2
    rw [hp] at ht
    exact ht ▸ M.owner_black_interior t

private noncomputable def localPerm (N : Numbering P) (M : Match P)
    (hM : Balanced P M) (s : Site E V n) (i : Fin 4) : Fin 4 := by
  classical
  exact if hi : Kept P M s i then Classical.choose (local_target_exists P N M hM s i hi) else i

private theorem localPerm_target (N : Numbering P) (M : Match P) (hM : Balanced P M)
    (s : Site E V n) (i : Fin 4) (h : Kept P M s i) :
    LocalTarget P M s i (localPerm P N M hM s i) := by
  simpa only [localPerm, dif_pos h] using
    Classical.choose_spec (local_target_exists P N M hM s i h)

private theorem localPerm_injective (N : Numbering P) (M : Match P) (hM : Balanced P M)
    (s : Site E V n) : Function.Injective (localPerm P N M hM s) := by
  classical
  intro i j he
  by_cases hi : Kept P M s i <;> by_cases hj : Kept P M s j
  · obtain ⟨_,x,hx,hp,_⟩ := localPerm_target P N M hM s i hi
    obtain ⟨_,y,hy,hq,_⟩ := localPerm_target P N M hM s j hj
    rw [he, hq] at hp
    have hxy := M.partner.injective (Option.some.inj hp.symm)
    subst y
    exact label_injective P N s i j x hx hy
  · have hm := (localPerm_target P N M hM s i hi).1
    rw [he, show localPerm P N M hM s j = j by simp [localPerm,hj]] at hm
    exact (hj hm).elim
  · have hm := (localPerm_target P N M hM s j hj).1
    rw [← he, show localPerm P N M hM s i = i by simp [localPerm,hi]] at hm
    exact (hi hm).elim
  · simpa only [localPerm, dif_neg hi, dif_neg hj] using he

def bitMask (a b c : Bool) : Local.Ports :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

theorem bitMask_spec : ∀ (a b c : Bool) (i : Fin 4), Local.includes (bitMask a b c) i = true ↔
    (i = 0 ∧ a = true) ∨ (i = 1 ∧ b = true) ∨ (i = 2 ∧ c = true) := by
  decide +kernel

noncomputable def keptMask (M : Match P) (s : Site E V n) : Local.Ports := by
  classical
  exact bitMask (decide (Kept P M s 0)) (decide (Kept P M s 1)) (decide (Kept P M s 2))

theorem kept_mask_iff (M : Match P) (s : Site E V n) (i : Fin 4) :
    (i = 3 ∨ Local.includes (keptMask P M s) i = true) ↔ Kept P M s i := by
  classical
  rw [keptMask, bitMask_spec]
  fin_cases i <;> simp [kept_interior P M s]

private theorem partners_of_function (f : Fin 4 → Fin 4) (i : Fin 4) :
    Local.partner (f 0,f 1,f 2,f 3) i = f i := by
  fin_cases i <;> rfl

/-- Restrict a balanced perfect matching to the pairs claimed at a
site and its two private interiors. Formal fixed points give exactly
a permutation in the site's local matching table. -/
theorem claimed_ports_legal (N : Numbering P) (M : Match P) (hM : Balanced P M)
    (s : Site E V n) : Local.Incoming (P.kind s) (keptMask P M s) := by
  classical
  let f := localPerm P N M hM s
  apply (Local.local_matching (P.kind s) (keptMask P M s)).1.mp
  refine ⟨(f 0,f 1,f 2,f 3), ?_, ?_, ?_⟩
  · intro hk
    cases he : Local.includes (keptMask P M s) 2 with
    | false => rfl
    | true =>
      obtain ⟨x,hx,_⟩ := (kept_mask_iff P M s 2).mp (Or.inr he)
      simp [atLabel, N.relay_absent s hk] at hx
  · intro i j he
    rw [partners_of_function, partners_of_function] at he
    exact localPerm_injective P N M hM s he
  · intro i
    rw [partners_of_function]
    by_cases hk : Kept P M s i
    · rw [if_pos ((kept_mask_iff P M s i).mpr hk)]
      obtain ⟨_,x,hx,hy,he⟩ := localPerm_target P N M hM s i hk
      exact he
    · rw [if_neg (fun h => hk ((kept_mask_iff P M s i).mp h))]
      simp [f,localPerm,hk]

end PmrLogGap.Subdivision
