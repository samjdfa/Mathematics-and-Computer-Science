import MMS.FeigeGrinberg

open scoped BigOperators

namespace MMS

variable {R M K : Type*} [Fintype R] [Fintype M]

private noncomputable def finiteEmbedding {U V : Type*} [Fintype U] [Fintype V]
    (h : Fintype.card U ≤ Fintype.card V) : U ↪ V :=
  (Fintype.equivFin U).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding)

/-- Each kind can be supplied independently. Combining the fiber
injections never assigns an original good to two requests. -/
theorem labelled_supply (request : R → K) (kind : M → K)
    (h : ∀ k, Nat.card {r // request r = k} ≤ Nat.card {g // kind g = k}) :
    ∃ f : R ↪ M, ∀ r, kind (f r) = request r := by
  classical
  let pick (k : K) : {r // request r = k} ↪ {g // kind g = k} :=
    finiteEmbedding (by simpa only [Nat.card_eq_fintype_card] using h k)
  let f (r : R) := (pick (request r) ⟨r,rfl⟩).val
  have hf (r : R) : kind (f r) = request r := (pick (request r) ⟨r,rfl⟩).property
  refine ⟨⟨f,?_⟩,hf⟩
  intro x y hxy
  have hk : request x = request y := (hf x).symm.trans ((congrArg kind hxy).trans (hf y))
  have same (k : K) (hx : request x = k) (hy : request y = k) :
      (pick k ⟨x,hx⟩).val = (pick k ⟨y,hy⟩).val → x = y :=
    fun he => congrArg Subtype.val ((pick k).injective (Subtype.ext he))
  have hx : f x = (pick (request x) ⟨x,rfl⟩).val := rfl
  have hy : f y = (pick (request x) ⟨y,hk.symm⟩).val := by
    simp [f,hk]
  exact same (request x) rfl hk.symm (hx.symm.trans (hxy.trans hy))

/-- Reserving a particular request for a particular good of its kind
preserves feasibility. A transposition in the output labels suffices. -/
theorem labelled_supply_reserve [DecidableEq M] (request : R → K) (kind : M → K)
    (h : ∀ k, Nat.card {r // request r = k} ≤ Nat.card {g // kind g = k})
    (r : R) (g : M) (hg : kind g = request r) :
    ∃ f : R ↪ M, (∀ r, kind (f r) = request r) ∧ f r = g := by
  obtain ⟨f,hf⟩ := labelled_supply request kind h
  let p := Equiv.swap (f r) g
  have hp (m : M) : kind (p m) = kind m := by
    by_cases h₁ : m = f r
    · subst m
      simp [p,hg,hf]
    · by_cases h₂ : m = g
      · subst m
        simp [p,hg,hf]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  exact ⟨f.trans p.toEmbedding,fun a => (hp (f a)).trans (hf a),Equiv.swap_apply_left _ _⟩

/-- Realize a plan with one additional copy. The copy request is
separated beforehand, so every other request receives a distinct original. -/
theorem labelled_single_copy (request : R → K) (kind : M → K) (fresh : R)
    (copy : M) (hcopy : kind copy = request fresh)
    (h : ∀ k, Nat.card {r : {a // a ≠ fresh} // request r.val = k} ≤
      Nat.card {g // kind g = k}) :
    ∃ f : R ↪ (M ⊕ Unit), f fresh = .inr () ∧
      ∀ r, Sum.elim kind (fun _ => kind copy) (f r) = request r := by
  classical
  obtain ⟨e,he⟩ := labelled_supply (fun r : {a // a ≠ fresh} => request r.val) kind h
  let f (r : R) : M ⊕ Unit := if hr : r = fresh then .inr () else .inl (e ⟨r,hr⟩)
  have hf : Function.Injective f := by
    intro r s h
    by_cases hr : r = fresh <;> by_cases hs : s = fresh
    · exact hr.trans hs.symm
    · simp [f,hr,hs] at h
    · simp [f,hr,hs] at h
    · have heq : e ⟨r,hr⟩ = e ⟨s,hs⟩ := by simpa [f,hr,hs] using h
      exact congrArg Subtype.val (e.injective heq)
  refine ⟨⟨f,hf⟩,by simp [f],?_⟩
  intro r
  by_cases hr : r = fresh
  · subst r
    simp [f,hcopy]
  · simpa [f,hr] using he ⟨r,hr⟩

/-- The original of the copied good can be assigned to a specified
different recipient. Forgetting the extra label then yields actual
bundles of originals with at most one extra use of that good. -/
theorem labelled_single_copy_reserve {A : Type*} [DecidableEq M]
    (recipient : R → A) (request : R → K) (kind : M → K) (fresh reserve : R)
    (hsep : recipient reserve ≠ recipient fresh) (copy : M)
    (hfresh : kind copy = request fresh) (hreserve : kind copy = request reserve)
    (h : ∀ k, Nat.card {r : {a // a ≠ fresh} // request r.val = k} ≤
      Nat.card {g // kind g = k}) :
    ∃ f : R → M, (∀ r, kind (f r) = request r) ∧ f fresh = copy ∧ f reserve = copy ∧
      (∀ r s, r ≠ s → f r = f s →
        (r = fresh ∧ s = reserve) ∨ (r = reserve ∧ s = fresh)) ∧
      (∀ r s, recipient r = recipient s → f r = f s → r = s) := by
  classical
  have hn : reserve ≠ fresh := fun he => hsep (congrArg recipient he)
  obtain ⟨e,he,her⟩ := labelled_supply_reserve (fun r : {a // a ≠ fresh} => request r.val)
    kind h ⟨reserve,hn⟩ copy hreserve
  let f (r : R) := if hr : r = fresh then copy else e ⟨r,hr⟩
  have hpair (r s : R) (hrs : r ≠ s) (hf : f r = f s) :
      (r = fresh ∧ s = reserve) ∨ (r = reserve ∧ s = fresh) := by
    by_cases hr : r = fresh <;> by_cases hs : s = fresh
    · exact (hrs (hr.trans hs.symm)).elim
    · have hx : e ⟨s,hs⟩ = copy := by simpa [f,hr,hs] using hf.symm
      exact Or.inl ⟨hr,congrArg Subtype.val (e.injective (hx.trans her.symm))⟩
    · have hx : e ⟨r,hr⟩ = copy := by simpa [f,hr,hs] using hf
      exact Or.inr ⟨congrArg Subtype.val (e.injective (hx.trans her.symm)),hs⟩
    · have hx : e ⟨r,hr⟩ = e ⟨s,hs⟩ := by simpa [f,hr,hs] using hf
      exact (hrs (congrArg Subtype.val (e.injective hx))).elim
  refine ⟨f,?_,by simp [f],by simp [f,hn,her],hpair,?_⟩
  · intro r
    by_cases hr : r = fresh
    · subst r
      simp [f,hfresh]
    · simpa [f,hr] using he ⟨r,hr⟩
  · intro r s hrs hf
    by_contra hn
    rcases hpair r s hn hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hsep hrs.symm
    · exact hsep hrs

theorem labelled_bundle_value {A : Type*} [DecidableEq M] (recipient : R → A)
    (request : R → K) (kind : M → K) (f : R → M)
    (hf : ∀ r, kind (f r) = request r)
    (hinj : ∀ r s, recipient r = recipient s → f r = f s → r = s)
    (a : A) (v : A → K → ℤ) :
    (∑ g ∈ ((Finset.univ : Finset R).filter (fun r => recipient r = a)).image f, v a (kind g)) =
      ∑ r ∈ (Finset.univ : Finset R).filter (fun r => recipient r = a), v a (request r) := by
  classical
  rw [Finset.sum_image (fun r hr s hs h =>
    hinj r s (((Finset.mem_filter.mp hr).2).trans ((Finset.mem_filter.mp hs).2).symm) h)]
  exact Finset.sum_congr rfl (fun r _ => congrArg (v a) (hf r))

end MMS
