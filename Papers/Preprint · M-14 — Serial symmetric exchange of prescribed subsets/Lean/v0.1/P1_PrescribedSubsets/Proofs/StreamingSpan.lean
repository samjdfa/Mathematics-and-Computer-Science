import P1_PrescribedSubsets.Proofs.PoolObstructions

/-! Incremental elimination. A pool needs to store at most sixteen
pivot rows, and generation can stop as soon as it spans the target. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule

def padZero {n : ℕ} : BitRow n →ₗ[F] BitRow (n+1) where
  toFun a := Fin.cases 0 a
  map_add' a b := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c a := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem padZero_dropFirst {n : ℕ} (a : BitRow (n+1)) (h : a 0 = 0) :
    padZero (dropFirst a) = a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h.symm
  · rfl

structure Pivot (n : ℕ) where
  row : BitRow (n+1)
  head : row 0 = 1

inductive StreamBasis : ℕ → Type
  | empty : StreamBasis 0
  | next {n} : Option (Pivot n) → StreamBasis n → StreamBasis (n+1)

def StreamBasis.zero : (n : ℕ) → StreamBasis n
  | 0 => .empty
  | n+1 => .next none (StreamBasis.zero n)

def StreamBasis.subspace {n : ℕ} : StreamBasis n → Submodule F (BitRow n)
  | .empty => ⊥
  | .next none tail => tail.subspace.map padZero
  | .next (some p) tail => span F {p.row} ⊔ tail.subspace.map padZero

theorem StreamBasis.zero_subspace (n : ℕ) : (StreamBasis.zero n).subspace = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StreamBasis.zero,StreamBasis.subspace,ih]

def StreamBasis.insert {n : ℕ} (B : StreamBasis n) (a : BitRow n) : StreamBasis n :=
  match B with
  | .empty => .empty
  | .next p tail =>
    if he : a 0 = 0 then .next p (tail.insert (dropFirst a))
    else match p with
      | none => .next (some ⟨a,(FiveTrades.binary_nonzero_iff_one _).mp he⟩) tail
      | some p => .next (some p) (tail.insert (dropFirst (clearFirst p.row a)))

private theorem clearFirst_reconstruct {n : ℕ} (p : Pivot n) (a : BitRow (n+1)) :
    padZero (dropFirst (clearFirst p.row a)) = a-a 0 • p.row := by
  have hz : clearFirst p.row a 0 = 0 := by
    change a 0-a 0*p.row 0 = 0
    rw [p.head,mul_one,sub_self]
  exact padZero_dropFirst _ hz

theorem StreamBasis.insert_subspace {n : ℕ} (B : StreamBasis n) (a : BitRow n) :
    (B.insert a).subspace = span F {a} ⊔ B.subspace := by
  induction B with
  | empty =>
    have ha : a = 0 := by funext i; exact Fin.elim0 i
    simp [StreamBasis.insert,StreamBasis.subspace,ha]
  | @next n op tail ih =>
    by_cases ha : a 0 = 0
    · rw [StreamBasis.insert,dif_pos ha]
      cases op with
      | none =>
        simp only [StreamBasis.subspace,ih,Submodule.map_sup,Submodule.map_span,
          Set.image_singleton,padZero_dropFirst a ha]
      | some p =>
        simp only [StreamBasis.subspace,ih,Submodule.map_sup,Submodule.map_span,
          Set.image_singleton,padZero_dropFirst a ha]
        ac_rfl
    · rw [StreamBasis.insert,dif_neg ha]
      cases op with
      | none => rfl
      | some p =>
        simp only [StreamBasis.subspace,ih,Submodule.map_sup,Submodule.map_span,
          Set.image_singleton,clearFirst_reconstruct]
        have he : span F {p.row} ⊔ span F {a-a 0 • p.row} = span F {a} ⊔ span F {p.row} := by
          apply le_antisymm
          · apply sup_le le_sup_right
            apply span_le.mpr
            intro x hx
            rw [mem_singleton_iff.mp hx]
            exact sub_mem (le_sup_left (subset_span (mem_singleton a)))
              (Submodule.smul_mem _ _ (le_sup_right (subset_span (mem_singleton _))))
          · apply sup_le _ le_sup_left
            apply span_le.mpr
            intro x hx
            rw [mem_singleton_iff.mp hx,← sub_add_cancel a (a 0 • p.row)]
            exact add_mem (le_sup_right (subset_span (mem_singleton _)))
              (Submodule.smul_mem _ _ (le_sup_left (subset_span (mem_singleton _))))
        rw [← sup_assoc, he, sup_assoc]

def StreamBasis.holds {n : ℕ} (B : StreamBasis n) (a : BitRow n) : Bool :=
  match B with
  | .empty => true
  | .next none tail => decide (a 0 = 0) && tail.holds (dropFirst a)
  | .next (some p) tail => tail.holds (dropFirst (clearFirst p.row a))

private theorem mem_padZero_map_iff {n : ℕ} (S : Submodule F (BitRow n)) (a : BitRow (n+1)) :
    a ∈ S.map padZero ↔ a 0 = 0 ∧ dropFirst a ∈ S := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨rfl,hv⟩
  · rintro ⟨h₀,hv⟩
    exact ⟨dropFirst a,hv,padZero_dropFirst a h₀⟩

theorem StreamBasis.holds_iff {n : ℕ} (B : StreamBasis n) (a : BitRow n) :
    B.holds a = true ↔ a ∈ B.subspace := by
  induction B with
  | empty =>
    have ha : a = 0 := by funext i; exact Fin.elim0 i
    simp [StreamBasis.holds,StreamBasis.subspace,ha]
  | @next n op tail ih =>
    cases op with
    | none => simp [StreamBasis.holds,StreamBasis.subspace,ih,mem_padZero_map_iff]
    | some p =>
      rw [StreamBasis.holds,ih,StreamBasis.subspace]
      constructor
      · intro h
        have hmap : a-a 0 • p.row ∈ tail.subspace.map padZero :=
          ⟨_,h,clearFirst_reconstruct p a⟩
        rw [← sub_add_cancel a (a 0 • p.row)]
        exact add_mem (le_sup_right hmap)
          (Submodule.smul_mem _ _ (le_sup_left (subset_span (mem_singleton _))))
      · intro h
        obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
        obtain ⟨w,hw,hwv⟩ := hv
        subst v
        have hhead := congrFun he 0
        rw [← hc] at hhead
        change c*p.row 0+0 = a 0 at hhead
        rw [p.head,mul_one,add_zero] at hhead
        have heq : a-a 0 • p.row = padZero w := by
          rw [← hhead, hc, ← he]
          abel
        have h' := congrArg dropFirst ((clearFirst_reconstruct p a).trans heq)
        change dropFirst (clearFirst p.row a) = w at h'
        rwa [h']

/-- Consume a list of rows, with optional early stopping as soon as
the target already lies in the maintained span. -/
def streamSpan {n : ℕ} (target : BitRow n) : StreamBasis n → List (BitRow n) → Bool
  | B, [] => B.holds target
  | B, r::rest => if B.holds target then true else streamSpan target (B.insert r) rest

theorem streamSpan_iff {n : ℕ} (target : BitRow n) (B : StreamBasis n) (rows : List (BitRow n)) :
    streamSpan target B rows = true ↔ target ∈ B.subspace ⊔ span F {a | a ∈ rows} := by
  induction rows generalizing B with
  | nil => simp [streamSpan,StreamBasis.holds_iff]
  | cons r rows ih =>
    by_cases h : B.holds target = true
    · simp only [streamSpan,if_pos h,true_iff]
      exact le_sup_left ((B.holds_iff target).mp h)
    · rw [streamSpan,if_neg h,ih,StreamBasis.insert_subspace]
      have hset : {a | a ∈ r :: rows} = insert r {a | a ∈ rows} := by ext; simp
      rw [hset,span_insert]
      ac_rfl

theorem streamSpan_zero_iff {n : ℕ} (target : BitRow n) (rows : List (BitRow n)) :
    streamSpan target (StreamBasis.zero n) rows = true ↔ target ∈ span F {a | a ∈ rows} := by
  rw [streamSpan_iff,StreamBasis.zero_subspace,bot_sup_eq]

end BasisExchange.P1.BinaryTypes
