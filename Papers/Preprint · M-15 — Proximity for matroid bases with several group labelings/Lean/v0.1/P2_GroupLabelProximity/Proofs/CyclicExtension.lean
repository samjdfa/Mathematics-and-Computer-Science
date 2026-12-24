import P2_GroupLabelProximity.Proofs.CyclicFactors

namespace BasisExchange.P2

variable {A : Type} [AddCommGroup A]

private theorem order_divides_zsmul {G : Type*} [AddGroup G] (x : G) (z : ℤ) :
    (addOrderOf x : ℤ) ∣ z ↔ z • x = 0 := by
  first
  | exact addOrderOf_dvd_iff_zsmul_eq_zero
  | exact addOrderOf_dvd_iff_zsmul_eq_zero x z
  | exact?

private theorem order_divides_nsmul {G : Type*} [AddGroup G] (x : G) (n : ℕ) :
    addOrderOf x ∣ n ↔ n • x = 0 := by
  first
  | exact addOrderOf_dvd_iff_nsmul_eq_zero
  | exact addOrderOf_dvd_iff_nsmul_eq_zero x n
  | exact?

private theorem quotient_zero {S : AddSubgroup A} (x : A) :
    (QuotientAddGroup.mk' S) x = 0 ↔ x ∈ S := by
  first | exact QuotientAddGroup.eq_zero_iff | exact?

private def adjoinOne (S : AddSubgroup A) (x : A) : AddSubgroup A where
  carrier := {w | ∃ (u : S) (i : ℤ), w = u.val + i • x}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,i,rfl⟩ ⟨v,j,rfl⟩
    exact ⟨u+v,i+j,by simp only [AddSubgroup.coe_add, add_zsmul]; abel⟩
  neg_mem' := by
    rintro a ⟨u,i,rfl⟩
    exact ⟨-u,-i,by simp [neg_add_rev, add_comm]⟩

private theorem le_adjoinOne (S : AddSubgroup A) (x : A) : S ≤ adjoinOne S x :=
  fun w hw => ⟨⟨w,hw⟩,0,by simp⟩

private theorem mem_adjoinOne (S : AddSubgroup A) (x : A) : x ∈ adjoinOne S x :=
  ⟨0,1,by simp⟩

/-- A compatible value on one new element extends an additive
character. Compatibility has to be checked only on the first
positive multiple lying in the old subgroup. -/
theorem extend_over_cyclic {B : Type*} [AddCommGroup B] (S : AddSubgroup A)
    (x : A) (f : S →+ B) (t : B) :
    let q := QuotientAddGroup.mk' S
    let k := addOrderOf (q x)
    let y : S := ⟨k • x, (quotient_zero _).mp (by
      rw [map_nsmul]
      exact (order_divides_nsmul (q x) k).mp dvd_rfl)⟩
    k • t = f y →
      ∃ g : adjoinOne S x →+ B, (∀ u : S, g ⟨u.val,le_adjoinOne S x u.property⟩ = f u) ∧
        g ⟨x,mem_adjoinOne S x⟩ = t := by
  classical
  dsimp only
  intro consistent
  let q := QuotientAddGroup.mk' S
  let k := addOrderOf (q x)
  have member : k • x ∈ S := (quotient_zero _).mp (by
    rw [map_nsmul]
    exact (order_divides_nsmul (q x) k).mp dvd_rfl)
  let y : S := ⟨k • x,member⟩
  change k • t = f y at consistent
  have well (u v : S) (i j : ℤ) (eq : u.val+i • x = v.val+j • x) :
      f u+i • t = f v+j • t := by
    have diff : (i-j) • x = v.val-u.val := by
      rw [sub_zsmul]
      calc
        i • x-j • x = (u.val+i • x)-(u.val+j • x) := by abel
        _ = (v.val+j • x)-(u.val+j • x) := by rw [eq]
        _ = v.val-u.val := by abel
    have contains : (i-j) • x ∈ S := diff.symm ▸ S.sub_mem v.property u.property
    have vanish : (i-j) • q x = 0 := by
      rw [← map_zsmul]
      exact (quotient_zero _).mpr contains
    obtain ⟨c,hc⟩ := (order_divides_zsmul (q x) (i-j)).mpr vanish
    have smulEq : (i-j) • x = c • (k • x) := by
      rw [hc, mul_comm, mul_zsmul, natCast_zsmul]
    have groupEq : v-u = c • y := by
      apply Subtype.ext
      change v.val-u.val = c • (k • x)
      exact diff.symm.trans smulEq
    have image : f v-f u = (i-j) • t := by
      rw [← map_sub, groupEq, map_zsmul, ← consistent, ← natCast_zsmul, ← mul_zsmul,
        mul_comm c, ← hc]
    rw [sub_zsmul] at image
    calc
      f u+i • t = f u+(f v-f u+j • t) := by rw [← image]; abel
      _ = f v+j • t := by abel
  have repr (w : adjoinOne S x) : ∃ (u : S) (i : ℤ), w.val = u.val+i • x := w.property
  choose u a eq using repr
  let g₀ (w : adjoinOne S x) := f (u w)+a w • t
  have rule (w : adjoinOne S x) (v : S) (j : ℤ) (h : w.val = v.val+j • x) :
      g₀ w = f v+j • t := well _ v _ j ((eq w).symm.trans h)
  let g : adjoinOne S x →+ B :=
    { toFun := g₀
      map_zero' := by simpa using rule 0 0 0 (by simp)
      map_add' := by
        intro w z
        rw [rule (w+z) (u w+u z) (a w+a z)]
        · simp only [g₀, map_add, add_zsmul]
          abel
        · change w.val+z.val = (u w).val+(u z).val+(a w+a z) • x
          rw [eq w, eq z, add_zsmul]
          abel }
  refine ⟨g, ?_, ?_⟩
  · intro v
    simpa using rule ⟨v.val,le_adjoinOne S x v.property⟩ v 0 (by simp)
  · simpa using rule ⟨x,mem_adjoinOne S x⟩ 0 1 (by simp)

private theorem zmod_nsmul_solve {M k : ℕ} [NeZero M] {y : ZMod M}
    (d : k ∣ M) (k0 : k ≠ 0) (ann : (M/k) • y = 0) :
    ∃ t : ZMod M, k • t = y := by
  let b := M/k
  have prod : b*k=M := Nat.div_mul_cancel d
  have bpos : 0 < b := by
    by_contra! no
    have hz : b=0 := Nat.eq_zero_of_le_zero no
    simp [hz,NeZero.ne M] at prod
  have repr : (y.val : ZMod M) = y := ZMod.natCast_zmod_val y
  have zero : ((b*y.val : ℕ) : ZMod M) = 0 := by
    rw [Nat.cast_mul, repr, ← nsmul_eq_mul]
    exact ann
  have divides : M ∣ b*y.val := by
    first | exact (ZMod.natCast_eq_zero_iff _ _).mp zero | exact?
  obtain ⟨c,hc⟩ := divides
  have eq : y.val=k*c := Nat.eq_of_mul_eq_mul_left bpos (by rw [hc,← prod, Nat.mul_assoc])
  refine ⟨(c : ZMod M), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← eq, repr]

/-- When the group is annihilated by M, characters into the cyclic
group of order M extend from every subgroup. -/
theorem extend_character {M : ℕ} [NeZero M] (ann : ∀ a : A, M • a = 0)
    (S : AddSubgroup A) (f : S →+ ZMod M) (xs : List A) :
    ∃ U : AddSubgroup A, ∃ h : S ≤ U, ∃ g : U →+ ZMod M,
      (∀ a : S, g ⟨a.val,h a.property⟩ = f a) ∧ ∀ x ∈ xs, x ∈ U := by
  induction xs generalizing S with
  | nil => exact ⟨S,le_rfl,f,fun a => rfl,by simp⟩
  | cons x xs ih =>
    let q := QuotientAddGroup.mk' S
    let k := addOrderOf (q x)
    have divides : k ∣ M := (order_divides_nsmul (q x) M).mpr (by
      rw [← map_nsmul, ann, map_zero])
    have k0 : k ≠ 0 := fun hz => NeZero.ne M (by simpa [hz] using divides)
    have members : k • x ∈ S := (quotient_zero _).mp (by
      rw [map_nsmul]
      exact (order_divides_nsmul (q x) k).mp dvd_rfl)
    let y : S := ⟨k • x,members⟩
    have kills : (M/k) • f y = 0 := by
      rw [← map_nsmul, ← f.map_zero]
      congr 1
      apply Subtype.ext
      change (M/k) • (k • x) = 0
      rw [smul_smul, Nat.div_mul_cancel divides, ann]
    obtain ⟨t,ht⟩ := zmod_nsmul_solve divides k0 kills
    obtain ⟨g,old,_⟩ := extend_over_cyclic S x f t ht
    obtain ⟨T,htop,g',hOld,tail⟩ := ih (adjoinOne S x) g
    refine ⟨T,(le_adjoinOne S x).trans htop,g',?_,?_⟩
    · intro u
      exact (hOld ⟨u.val,le_adjoinOne S x u.property⟩).trans (old u)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact htop (mem_adjoinOne S x)
      · exact tail z hz

/-- An elementary finite cyclic detector, independent of a chosen
elementary-divisor decomposition. -/
theorem finite_character_detect [Fintype A] (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ ZMod (Fintype.card A), f x ≠ 0 := by
  classical
  let M := Fintype.card A
  have Mpos : 0 < M := Fintype.card_pos
  letI : NeZero M := ⟨Nat.ne_of_gt Mpos⟩
  have divides (v : A) : addOrderOf v ∣ M := by
    first | exact addOrderOf_dvd_card_univ | exact addOrderOf_dvd_card | exact?
  have ann (v : A) : M • v = 0 := (order_divides_nsmul v M).mp (divides v)
  let k := addOrderOf x
  have kd : k ∣ M := divides x
  have k0 : k ≠ 0 := fun hz => NeZero.ne M (by simpa [hz] using kd)
  have k1 : 1 < k := by
    by_contra! le
    have eq : k=1 := by omega
    have h := (order_divides_nsmul x 1).mp (by change k ∣ 1; rw [eq])
    exact hx (by simpa using h)
  let t : ZMod M := ((M/k : ℕ) : ZMod M)
  have tn : t ≠ 0 := by
    have size : M/k < M := Nat.div_lt_self Mpos k1
    have nz : M/k ≠ 0 := by
      intro hz
      have eq := Nat.div_mul_cancel kd
      simp [hz,NeZero.ne M] at eq
    intro h
    have d : M ∣ M/k := by first | exact (ZMod.natCast_eq_zero_iff _ _).mp h | exact?
    exact nz (Nat.eq_zero_of_dvd_of_lt d size)
  have tk : k • t = 0 := by
    rw [nsmul_eq_mul]
    change (k : ZMod M)*((M/k : ℕ) : ZMod M)=0
    rw [← Nat.cast_mul, Nat.mul_comm, Nat.div_mul_cancel kd]
    simp
  let bot : AddSubgroup A := ⊥
  have botZero (a : A) : (QuotientAddGroup.mk' bot) a = 0 ↔ a=0 := by
    rw [quotient_zero]
    rfl
  have order : addOrderOf ((QuotientAddGroup.mk' bot) x) = k := by
    apply Nat.dvd_antisymm
    · apply (order_divides_nsmul _ k).mpr
      rw [← map_nsmul, botZero]
      exact (order_divides_nsmul x k).mp dvd_rfl
    · apply (order_divides_nsmul _ _).mpr
      rw [← botZero, map_nsmul]
      exact (order_divides_nsmul _ _).mp dvd_rfl
  have compat : addOrderOf ((QuotientAddGroup.mk' bot) x) • t = (0 : ZMod M) := by
    rw [order]
    exact tk
  obtain ⟨f,_,fx⟩ := extend_over_cyclic bot x (0 : bot →+ ZMod M) t (by simpa using compat)
  obtain ⟨U,inc,g,hg,covered⟩ := extend_character ann (adjoinOne bot x) f
    (Finset.univ : Finset A).toList
  have all (a : A) : a ∈ U := covered a (by simp)
  let ofA : A →+ U :=
    { toFun := fun a => ⟨a,all a⟩; map_zero' := rfl; map_add' := fun _ _ => rfl }
  refine ⟨g.comp ofA, ?_⟩
  change g ⟨x,all x⟩ ≠ 0
  rw [show g ⟨x,all x⟩ = t from (hg ⟨x,mem_adjoinOne bot x⟩).trans fx]
  exact tn

end BasisExchange.P2
