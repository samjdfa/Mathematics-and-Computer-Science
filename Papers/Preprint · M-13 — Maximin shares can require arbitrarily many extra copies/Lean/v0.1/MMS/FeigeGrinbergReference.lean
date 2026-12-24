import MMS.FeigeGrinbergDepletion

namespace MMS.FG

namespace FillerTriple

def topEntry (τ : Bool) : FillerTriple :=
  if τ then ⟨.top,.S 0,.S 0,.L 0⟩ else ⟨.top,.A 0,.A 0,.A 0⟩

def apEntry (k : ℕ) : FillerTriple := ⟨.inter k,.A k,.A (k+1),.A (k+1)⟩
def sqEntry (k : ℕ) : FillerTriple := ⟨.inter k,.S k,.S (k+1),.L (k+1)⟩
def lqEntry (k : ℕ) : FillerTriple := ⟨.inter k,.L k,.S (k+1),.S (k+1)⟩
def bpEntry (k : ℕ) : FillerTriple := ⟨.bottom k,.A k,.A k,.A k⟩
def bqEntry (k : ℕ) : FillerTriple := ⟨.bottom k,.S k,.S k,.L k⟩

def interEntries (ell b : ℕ) (τ : Bool) (k : ℕ) : List FillerTriple :=
  if parity τ k=1 then List.replicate (3*carryCount ell b k) (apEntry k)
  else List.replicate (2*carryCount ell b k) (sqEntry k) ++ List.replicate (carryCount ell b k) (lqEntry k)

def bottomEntries (ell b : ℕ) (τ : Bool) (k : ℕ) : List FillerTriple :=
  List.replicate (2*carryCount ell b k-carryCount ell b (k+1))
    (if parity τ (k+1)=1 then bpEntry (k+1) else bqEntry (k+1))

def referenceEntries (ell b : ℕ) (τ : Bool) : List FillerTriple :=
  topEntry τ :: (List.range ell).flatMap (fun k => interEntries ell b τ k ++ bottomEntries ell b τ k)

theorem reference_items (ell b : ℕ) (τ : Bool) :
    (referenceEntries ell b τ).map items = soloDivision ell b 0 τ := by
  have hTop : (topEntry τ).items = soloTop τ := by cases τ <;> rfl
  have hI (k : ℕ) : (interEntries ell b τ k).map items = soloInter ell b τ k := by
    by_cases h : parity τ k=1 <;>
      simp [interEntries,soloInter,h,interBundles,apEntry,sqEntry,lqEntry,items,ap,sq,lq]
  have hB (k : ℕ) : (bottomEntries ell b τ k).map items = soloBottom ell b τ k := by
    by_cases h : parity τ (k+1)=1 <;>
      simp [bottomEntries,soloBottom,h,bottomBundles,bpEntry,bqEntry,items,bp,bq]
  simp [referenceEntries,soloDivision,hTop,List.map_flatMap,hI,hB]

theorem reference_moment (ell b : ℕ) (τ : Bool) :
    ∀ a ∈ referenceEntries ell b τ,
      filler a.head=true ∧ filler a.first=false ∧ filler a.second=false ∧ filler a.third=false ∧
        a.squareMoment=minimumMoment a.head := by
  intro a h
  rcases List.mem_cons.mp h with rfl | h
  · cases τ <;> simp [topEntry,filler,squareMoment,minimumMoment,levelOf]
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hk with hk | hk
    · by_cases he : parity τ k=1
      · have hEq : a=apEntry k := List.eq_of_mem_replicate (by simpa [interEntries,he] using hk)
        subst a
        simp [apEntry,filler,squareMoment,minimumMoment,levelOf]
      · have hCases : a=sqEntry k ∨ a=lqEntry k := by
          rw [interEntries,if_neg he] at hk
          exact (List.mem_append.mp hk).elim (fun h => Or.inl (List.eq_of_mem_replicate h))
            (fun h => Or.inr (List.eq_of_mem_replicate h))
        rcases hCases with rfl|rfl <;> simp [sqEntry,lqEntry,filler,squareMoment,minimumMoment,levelOf]
    · have ha := List.eq_of_mem_replicate hk
      rw [ha]
      by_cases he : parity τ (k+1)=1 <;> simp [he,bpEntry,bqEntry,filler,squareMoment,minimumMoment,levelOf] <;> ring

/-- The classified filler list of any qualifying division has the
same local level patterns as the exact individual reference. -/
theorem qualifying_filler_levels (ell b : ℕ) (P : List FillerTriple)
    (hP : ∀ a ∈ P, filler a.head=true ∧ mainResidue a.first ≠ 0 ∧
      mainResidue a.second ≠ 0 ∧ mainResidue a.third ≠ 0 ∧ bundleWeight ell a.items=W ell)
    (hInv : (P.flatMap items).Perm (soloDivision ell b 0 false).flatten) :
    ∀ a ∈ P, a.ExactLevels := by
  have he : (referenceEntries ell b false).flatMap items =
      (soloDivision ell b 0 false).flatten := by
    rw [← reference_items]
    simp [List.flatMap_eq_flatten_map]
  exact forced_levels_from_inventory ell P (referenceEntries ell b false) hP
    (reference_moment ell b false) (he.symm ▸ hInv)

end FillerTriple
end MMS.FG
