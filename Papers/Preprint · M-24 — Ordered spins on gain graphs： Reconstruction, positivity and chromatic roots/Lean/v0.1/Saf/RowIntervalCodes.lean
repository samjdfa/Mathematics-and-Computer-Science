import Saf.MarkerCancellation

open scoped BigOperators

namespace Saf.Scalar

variable {G : Type*} [Group G] [Fintype G] {L : ℕ}

private noncomputable instance rowDecidableLE : DecidableLE (RowPoint L G) := Classical.decRel _

private theorem row_base_card (x y : RowPoint L G) (h : x < y) :
    Nat.card {z : RowPoint L G // x ≤ z ∧ z ≤ y} =
      2+(y.row.val-x.row.val-1)*Fintype.card G := by
  classical
  have hrow : x.row.val < y.row.val := (rowPoint_lt _ _).mp h
  let d := y.row.val-x.row.val-1
  let f (u : Bool ⊕ (Fin d × G)) : {z : RowPoint L G // x ≤ z ∧ z ≤ y} :=
    match u with
    | .inl false => ⟨x,le_rfl,h.le⟩
    | .inl true => ⟨y,h.le,le_rfl⟩
    | .inr ⟨i,g⟩ =>
      ⟨⟨⟨x.row.val+1+i.val,by have := y.row.isLt; have := i.isLt; dsimp [d] at *; omega⟩,g⟩,
        Or.inr (by omega),Or.inr (by have := i.isLt; dsimp [d] at *; omega)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (b | ⟨i,g⟩) (b' | ⟨i',g'⟩) he
      · cases b <;> cases b' <;> simp [f,h.ne,h.ne.symm] at he ⊢
      · cases b <;> have hr := congrArg (fun x => x.val.row.val) he <;>
          simp only [f] at hr <;> have := i'.isLt <;> dsimp [d] at * <;> omega
      · cases b' <;> have hr := congrArg (fun x => x.val.row.val) he <;>
          simp only [f] at hr <;> have := i.isLt <;> dsimp [d] at * <;> omega
      · have hi := congrArg (fun x => x.val.row.val) he
        have hg := congrArg (fun x => x.val.sheet) he
        apply congrArg Sum.inr
        apply Prod.ext
        · apply Fin.ext
          change x.row.val+1+i.val=x.row.val+1+i'.val at hi
          omega
        · exact hg
    · rintro ⟨z,hxz,hzy⟩
      rcases hxz with rfl | hxz
      · exact ⟨.inl false,rfl⟩
      · rcases hzy with rfl | hzy
        · exact ⟨.inl true,rfl⟩
        · let i : Fin d := ⟨z.row.val-x.row.val-1,by
            change x.row.val < z.row.val at hxz
            change z.row.val < y.row.val at hzy
            dsimp [d]
            omega⟩
          refine ⟨.inr (i,z.sheet),Subtype.ext ?_⟩
          cases z
          congr
          apply Fin.ext
          change x.row.val+1+(i.val) = _
          dsimp [i]
          change x.row.val < _ at hxz
          omega
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_sum,Nat.card_prod]
  simp [Nat.card_eq_fintype_card,d]

def spanType (t : RowType L G) : ℕ := t.val.2.1.val-t.val.1.val

def rowBaseCount (t : RowType L G) : ℕ :=
  2+(spanType t-1)*Fintype.card G

private theorem typeSpan_eq (p : Anchors (RowPoint L G)) : spanType (pairType p) = rowSpan p := rfl

private theorem type_representative (t : RowType L G) (h : G) :
    pairType (pairFromType t h) = t :=
  congrArg Prod.fst ((pairTypeEquiv L).apply_symm_apply (t,h))

def representative (t : RowType L G) : Anchors (RowPoint L G) := pairFromType t 1

noncomputable def containedMultiplicity (i j : RowType L G) : ℕ := by
  classical
  let p := representative i
  exact ((Finset.univ : Finset (Anchors (RowPoint L G))).filter (fun a =>
    Contained p.val.1 p.val.2 a ∧ pairType a = j)).card

private theorem multiplicity_self (i : RowType L G) :
    containedMultiplicity i i = 1 := by
  classical
  let p := representative i
  have hSingle : (Finset.univ : Finset (Anchors (RowPoint L G))).filter
      (fun a => Contained p.val.1 p.val.2 a ∧ pairType a = i) = {p} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha,hb⟩,he⟩
      by_contra H
      have hlt := smaller_contained_anchors p a ha hb (Ne.symm H)
      change rowSpan a < rowSpan p at hlt
      rw [← typeSpan_eq a,← typeSpan_eq p,he,type_representative] at hlt
      exact (lt_irrefl _ hlt)
    · rintro rfl
      exact ⟨⟨le_rfl,le_rfl⟩,type_representative i 1⟩
  simp [containedMultiplicity,p,hSingle]

private theorem multiplicity_zero (i j : RowType L G) (hne : i ≠ j)
    (h : spanType i ≤ spanType j) : containedMultiplicity i j = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (Finset.mem_filter.mp ha).2
  have hne' : representative i ≠ a := fun he =>
    hne ((type_representative i 1).symm.trans ((congrArg pairType he).trans h₃))
  have hlt := smaller_contained_anchors (representative i) a h₁ h₂ hne'
  rw [← typeSpan_eq a,← typeSpan_eq (representative i),h₃,type_representative] at hlt
  exact hlt.not_ge h

/-- The marked interval at a representative satisfies the exact
triangular count with the advertised base contribution. -/
theorem row_interval_formula (v : RowType L G → ℕ) (i : RowType L G) :
    let p := representative i
    markedIntervalCount (v := fun a => v (pairType a)) (.inl p.val.1) (.inl p.val.2) =
      rowBaseCount i + (∑ j : {j // spanType j < spanType i},
        containedMultiplicity i j.val * v j.val) + v i := by
  classical
  let p := representative i
  let S := (Finset.univ : Finset (Anchors (RowPoint L G))).filter (Contained p.val.1 p.val.2)
  have hBase : Nat.card {z : RowPoint L G // p.val.1 ≤ z ∧ z ≤ p.val.2} = rowBaseCount i := by
    rw [row_base_card _ _ p.property]
    change 2+(rowSpan p-1)*Fintype.card G = rowBaseCount i
    rw [← typeSpan_eq,type_representative,rowBaseCount]
  have hSum :
      (∑ a : {q : Anchors (RowPoint L G) // Contained p.val.1 p.val.2 q}, v (pairType a.val)) =
        ∑ j : RowType L G, containedMultiplicity i j * v j := by
    rw [← Finset.sum_filter]
    simp only [containedMultiplicity]
    calc
      _ = ∑ a ∈ S, ∑ j : RowType L G, if pairType a = j then v j else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.filter_filter,S]
  let smaller := (Finset.univ : Finset (RowType L G)).filter (fun j => spanType j < spanType i)
  have hSplit :
      (∑ j : RowType L G, containedMultiplicity i j * v j) =
        (∑ j ∈ smaller, containedMultiplicity i j*v j)+v i := by
    have he : (∑ j : RowType L G, containedMultiplicity i j * v j) =
        ∑ j ∈ insert i smaller, containedMultiplicity i j*v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h := Finset.notMem_insert.mp hj
      rw [multiplicity_zero i j (Ne.symm h.1) (by
        exact le_of_not_gt (fun ht => h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))),zero_mul]
    rw [he,Finset.sum_insert (by simp [smaller]),multiplicity_self,one_mul,add_comm]
  rw [base_interval_count,hBase,hSum,hSplit]
  rw [Finset.sum_attach]
  ring

/-- For every row-pair type the enlarged interval has the prescribed
residue, with a count divisible by p for each marker orbit. -/
theorem prescribed_row_residues (M p : ℕ) [NeZero M] (hp : 0 < p) (hcop : p.Coprime M)
    (target : RowType L G → ℕ) :
    ∃ v : RowType L G → ℕ, (∀ t, p ∣ v t) ∧ (∀ t, v t < p*M) ∧
      ∀ t, let a := representative t
        (markedIntervalCount (v := fun q => v (pairType q)) (.inl a.val.1) (.inl a.val.2) : ZMod M) =
          target t := by
  obtain ⟨v,h₁,h₂,h⟩ := marker_multiplicities M p hp hcop spanType rowBaseCount
    containedMultiplicity target
  exact ⟨v,h₁,h₂,fun i => by rw [row_interval_formula]; exact h i⟩

end Saf.Scalar
