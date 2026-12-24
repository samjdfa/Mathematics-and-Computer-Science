import MMS.ElevenGoods

open scoped BigOperators

namespace MMS.FG

def openP (ell b k : ℕ) : ℕ :=
  if k = 1 then 1 else 2*carryCount ell b (k-1)-2*takeP ell b (k-1)

def openQ (ell b k : ℕ) : ℕ :=
  if k = 1 then 1 else 2*carryCount ell b (k-1)-2*takeQ ell b (k-1)

theorem before_final_open (ell b k : ℕ) (hk : 1 ≤ k) (hf : k < ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    openP ell b k = carryCount ell b (k-1) ∧
    openQ ell b k = carryCount ell b (k-1) := by
  by_cases h : k = 1
  · subst k
    simp [openP,openQ,carry_first ell b (by omega) hb₁ hb₂]
  · have hprev : k-1 ≠ 0 := by omega
    have hreg : k-1+1 < ell := by omega
    have hd := carry_double ell b (k-2) (by omega)
    have he₁ : k-2+1=k-1 := by omega
    have he₂ : k-1-1=k-2 := by omega
    rw [he₁] at hd
    simp [openP,openQ,takeP,takeQ,h,hprev,hreg,he₂,hd]
    omega

theorem final_open_counts (ell b : ℕ) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    openP ell b ell + openQ ell b ell = 2*carryCount ell b (ell-1) := by
  by_cases h : ell = 1
  · subst ell
    simp [openP,openQ,carry_first 1 b (by omega) hb₁ hb₂]
  · have hprev : 1 ≤ ell-1 := by omega
    obtain ⟨hs,_,_,_,_⟩ := parent_counts ell b (ell-1) hprev (by omega) hb₂
    have hp : takeP ell b (ell-1) ≤ carryCount ell b (ell-1) := by omega
    have hq : takeQ ell b (ell-1) ≤ carryCount ell b (ell-1) := by omega
    simp only [openP,openQ,if_neg h]
    omega

def bottomP (ell b k : ℕ) := openP ell b k-takeP ell b k
def bottomQ (ell b k : ℕ) := openQ ell b k-takeQ ell b k

theorem actual_bottom_counts (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    bottomP ell b k+bottomQ ell b k = 2*carryCount ell b (k-1)-carryCount ell b k := by
  rcases lt_or_eq_of_le he with hl | rfl
  · obtain ⟨hp,hq⟩ := before_final_open ell b k hk hl hb₁ hb₂
    rw [bottomP,bottomQ,hp,hq,bottom_slots ell b k hk he hb₂]
  · have hzero := carry_final ell b
    have hz := (parent_counts ell b ell hk le_rfl hb₂).1
    rw [hzero] at hz
    have hp : takeP ell b ell = 0 := by omega
    have hq : takeQ ell b ell = 0 := by omega
    simpa [bottomP,bottomQ,hp,hq,hzero] using final_open_counts ell b hk hb₁ hb₂

abbrev Planned := Option Bool × List Kind

def groupForP (k : ℕ) : Bool := decide (k%2 = 0)

theorem groupForP_value (k : ℕ) : parity (groupForP k) k = 1 := by
  unfold groupForP
  by_cases h : k%2 = 0
  · simp [h,parity]
  · have h' : k%2 = 1 := by omega
    simp [h,h',parity]

def levelPlan (ell b k : ℕ) : List Planned :=
  let p := takeP ell b k
  let q := takeQ ell b k
  let a := groupForP k
  List.replicate (3*p) (some a,ap k) ++
    List.replicate (2*q) (some (!a),sq k) ++
    List.replicate q (some (!a),lq k) ++
    List.replicate (bottomP ell b k) (none,bp k) ++
    List.replicate (bottomQ ell b k) (none,bq k)

def Suitable (ell : ℕ) (e : Planned) : Prop :=
  ∀ τ, (∀ t, e.1 = some t → τ = t) → share ell ≤ bundleValue ell τ e.2

theorem levelPlan_suitable (ell b k : ℕ) (e : Planned) (he : e ∈ levelPlan ell b k) :
    Suitable ell e := by
  intro τ hτ
  have hp := groupForP_value k
  have hq : parity (!(groupForP k)) k = 0 := by rw [parity_other,hp]; norm_num
  simp only [levelPlan,List.mem_append,List.mem_replicate] at he
  rcases he with (((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩
  · rw [hτ _ rfl,ap_value ell k _ hp]
  · rw [hτ _ rfl,sq_value ell k _ hq]
  · rw [hτ _ rfl,lq_value ell k _ hq]
  · exact (bottom_values ell k τ).1
  · exact (bottom_values ell k τ).2

theorem levelPlan_length (ell b k : ℕ) (hk : 1 ≤ k) (he : k ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    (levelPlan ell b k).length =
      3*carryCount ell b k + (2*carryCount ell b (k-1)-carryCount ell b k) := by
  have h := (parent_counts ell b k hk he hb₂).1
  have hb := actual_bottom_counts ell b k hk he hb₁ hb₂
  simp [levelPlan]
  omega

def alteredRow (g : Kind) : List Kind :=
  if g = .S 0 then [.inter 0,.S 0,.S 0,.A 1,.A 1] else [.inter 0,g,.A 1,.A 1]

def prescribedPlan (ell b Δ : ℕ) (g : Kind) : List Planned :=
  [(some false,[.top,.A 0,.A 0,.A 0]),
   (some false,[.inter 0,.S 0,.S 1,.L 1]),
   (some true,alteredRow g),
   (some true,[.inter 0,.L 0,.S 1,.A 1])] ++
    (List.range ell).flatMap (fun k => levelPlan ell b (k+1)) ++
    List.replicate Δ (none,[Kind.single])

theorem prescribedPlan_suitable (ell b Δ : ℕ) (g : Kind)
    (hg : 11 ≤ value ell true g ∨ g = .S 0) :
    ∀ e ∈ prescribedPlan ell b Δ g, Suitable ell e := by
  intro e he
  simp only [prescribedPlan,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,
    List.mem_flatMap,List.mem_replicate] at he
  rcases he with ((rfl | rfl | rfl | rfl) | ⟨k,_,hk⟩) | ⟨_,rfl⟩
  · intro τ hτ
    rw [hτ false rfl]
    change share ell ≤ bundleValue ell false [.top,.A 0,.A 0,.A 0]
    simp [bundleValue,value,weight,deduction,parity,share]
    omega
  · intro τ hτ
    rw [hτ false rfl]
    change share ell ≤ bundleValue ell false [.inter 0,.S 0,.S 1,.L 1]
    simp [bundleValue,value,weight,deduction,parity,share]
    omega
  · intro τ hτ
    rw [hτ true rfl]
    exact prescribed_header_values ell g hg
  · intro τ hτ
    rw [hτ true rfl]
    change share ell ≤ bundleValue ell true [.inter 0,.L 0,.S 1,.A 1]
    simp [bundleValue,value,weight,deduction,parity,share]
    omega
  · exact levelPlan_suitable ell b (k+1) e hk
  · intro τ _
    simp [bundleValue,value,weight,deduction,share]

theorem prescribedPlan_length (ell b Δ : ℕ) (g : Kind) (he : 1 ≤ ell)
    (hb₁ : 2^(ell-1) < b) (hb₂ : b ≤ 2^ell) :
    (prescribedPlan ell b Δ g).length = 4*b-2+Δ := by
  have hsum (n : ℕ) (hn : n ≤ ell) :
      ((List.range n).flatMap (fun k => levelPlan ell b (k+1))).length =
        (∑ k ∈ Finset.range n, 3*carryCount ell b (k+1)) +
          ∑ k ∈ Finset.range n, (2*carryCount ell b k-carryCount ell b (k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,Finset.sum_range_succ]
      rw [ih (by omega),levelPlan_length ell b (n+1) (by omega) hn hb₁ hb₂,Nat.add_sub_cancel]
      omega
  simp only [prescribedPlan,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  rw [hsum ell le_rfl]
  have hsum' : (∑ k ∈ Finset.range ell, 3*carryCount ell b (k+1))+3 =
      ∑ k ∈ Finset.range ell, 3*carryCount ell b k := by
    have ht : ∀ n, (∑ k ∈ Finset.range n, 3*carryCount ell b (k+1)) +
        3*carryCount ell b 0 =
        (∑ k ∈ Finset.range n, 3*carryCount ell b k)+3*carryCount ell b n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ]; omega
    simpa [carry_first ell b he hb₁ hb₂,carry_final] using ht ell
  obtain ⟨hc₁,hc₂⟩ := filler_totals ell b he hb₁ hb₂
  omega

end MMS.FG
