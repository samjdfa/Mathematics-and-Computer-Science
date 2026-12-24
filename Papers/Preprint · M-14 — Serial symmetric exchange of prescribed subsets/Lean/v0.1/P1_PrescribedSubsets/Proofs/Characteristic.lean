import P1_PrescribedSubsets.Proofs.TraceCut
/-! Theorem 1.3, necessary conditions. -/
namespace BasisExchange.P1.Coordinates
open Set Matroid Submodule Represented Cut Serial Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X Y L : Set E} {d : E}
  {f g : E → V →ₗ[K] K}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem diagonal_zero (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B)
    (hy : Y ⊆ B \ A) (hgood : Good (VM K v) A B X Y)
    (sep : Separated (VM K v) A B X) (d : E) (hd : d ∈ B) :
    g d (proj v f X (v d)) = 0 := by
  by_cases he : ∃ x ∈ X, f x (v d) ≠ 0 ∧ g d (v x) ≠ 0
  · obtain ⟨x,hxx,hu,hw⟩ := he
    have hda : d ∉ A := by
      intro h
      exact hu ((hf x (hx hxx).1 d h).trans (if_neg (fun (eq : x = d) => (hx hxx).2 (eq.symm ▸ hd))))
    have step : Good (VM K v) A B {x} {d} :=
      ⟨swap ha hf (hx hxx).1 hu,swap hb hg hd hw⟩
    obtain ⟨L,hl,_,_,hp,hq⟩ := invariant_cut ha hb (Set.toFinite _) hx hy hgood hxx ⟨hd,hda⟩ step sep
    exact (partial_trace hb hf hg hx hl hgood hp hq hd).1
  · rw [proj_apply,sumOn,map_sum]
    apply Finset.sum_eq_zero
    intro x hxx
    change g d (f x (v d) • v x) = 0
    rw [map_smul,smul_eq_mul]
    by_cases h : f x (v d) = 0
    · exact mul_eq_zero_of_left h _
    · have hzero : g d (v x) = 0 := by
        by_contra hn
        exact he ⟨x,mem_toFinset.mp hxx,h,hn⟩
      rw [hzero,mul_zero]

theorem two_traces (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hx : X ⊆ A \ B) (hne : X.Nonempty) (sep : Separated (VM K v) A B X) :
    (X.ncard : K) = 0 ∧ ∃ h : ℕ, 0 < h ∧ h < X.ncard ∧ (h : K) = 0 := by
  obtain ⟨f,hf⟩ := coords ha
  obtain ⟨g,hg⟩ := coords hb
  obtain ⟨Y,hy,hc,hy₁,hy₂⟩ := multiple_exchange ha hb (Set.toFinite _) hx
  have hh : Good (VM K v) A B X Y := ⟨hy₁,hy₂⟩
  have hz (S : Set E) (hs : S ⊆ B) : sumOn S (fun i => g i (proj v f X (v i))) = 0 :=
    Finset.sum_eq_zero fun i hi => diagonal_zero ha hb hf hg hx hy hh sep i (hs (mem_toFinset.mp hi))
  constructor
  · have ht : sumOn B (fun i => g i (proj v f X (v i))) = (X.ncard : K) :=
      trace_sum (u := v) (g := f) (fun i _ => proj_apply v f X (v i))
        (fun j _ => expand hg Subset.rfl (base_span hb j))
        (fun j hj => (hf j (hx hj).1 j (hx hj).1).trans (if_pos rfl))
    exact ht.symm.trans (hz _ Subset.rfl)
  · obtain ⟨x,hxx⟩ := hne
    obtain ⟨d,hdb,h1,h2⟩ := symmetric_exchange ha hb (hx hxx)
    have step : Good (VM K v) A B {x} {d} := by simpa [Good] using And.intro h1 h2
    obtain ⟨L,hl,hpos,hlt,hp,hq⟩ := invariant_cut ha hb (Set.toFinite _) hx hy hh hxx hdb step sep
    exact ⟨_,hpos,hlt.trans_eq hc,(partial_trace hb hf hg hx hl hh hp hq hdb.1).2.symm.trans
      (hz _ (hl.trans diff_subset))⟩

theorem arithmetic (K : Type) [Field K] {k : ℕ} (hk : (k : K) = 0)
    (hc : ∃ h : ℕ, 0 < h ∧ h < k ∧ (h : K) = 0) :
    (ringChar K).Prime ∧ ringChar K ∣ k ∧ 2 * ringChar K ≤ k := by
  obtain ⟨h,hpos,hlt,hh⟩ := hc
  have h1 := (ringChar.spec K h).mp hh
  have h2 := (ringChar.spec K k).mp hk
  have h3 := Nat.le_of_dvd hpos h1
  have h4 := Nat.le_of_dvd (show 0 < k-h by omega) (Nat.dvd_sub h2 h1)
  have he : NeZero (ringChar K) := ⟨fun h0 => by rw [h0,zero_dvd_iff] at h1; omega⟩
  exact ⟨(CharP.char_is_prime_of_pos K (ringChar K)).out,h2,by omega⟩

/-- All necessity claims on the actual finite labelled vector matroid.
There is no spanning assumption on the ambient vector space. -/
theorem necessary {D : Type} [Finite D] {v : D → V} {A B X : Set D}
    (ha : (vectorMatroid (K := K) v).IsBase A) (hb : (vectorMatroid (K := K) v).IsBase B)
    (hx : X ⊆ A \ B) (hne : X.Nonempty) (sep : Separated (vectorMatroid (K := K) v) A B X) :
    (ringChar K).Prime ∧ ringChar K ∣ X.ncard ∧
      2 * ringChar K ≤ X.ncard ∧ X.ncard + 3 ≤ (A \ B).ncard := by
  letI : Fintype D := Fintype.ofFinite D
  obtain ⟨h,h'⟩ := two_traces ha hb hx hne sep
  obtain ⟨a,b,c⟩ := arithmetic K h h'
  exact ⟨a,b,c,(rank_bound ha hb (Set.toFinite _) hx hne sep).2⟩
end
end BasisExchange.P1.Coordinates
