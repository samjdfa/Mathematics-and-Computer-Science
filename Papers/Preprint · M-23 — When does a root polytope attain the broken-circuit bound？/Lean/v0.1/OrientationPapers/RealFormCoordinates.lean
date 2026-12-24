import OrientationPapers.RealStressKoszul

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module ℝ V] {d r : ℕ}

noncomputable def expandForm (D : V →ₗ[ℝ] (Fin d → ℝ)) :
    (List (Fin d) → ℝ) → List V → ℝ
  | f, [] => f []
  | f, x::u => ∑ j, D x j*expandForm D (fun a => f (j::a)) u

theorem expandForm_add (D : V →ₗ[ℝ] (Fin d → ℝ)) (f g : List (Fin d) → ℝ) (u : List V) :
    expandForm D (f+g) u=expandForm D f u+expandForm D g u := by
  induction u generalizing f g with
  | nil => rfl
  | cons x u ih =>
    change (∑ j, D x j*expandForm D ((fun a => f (j::a))+(fun a => g (j::a))) u)=_
    simp only [expandForm,ih,mul_add,Finset.sum_add_distrib]

theorem expandForm_scale (D : V →ₗ[ℝ] (Fin d → ℝ)) (c : ℝ) (f : List (Fin d) → ℝ) (u : List V) :
    expandForm D (c • f) u=c*expandForm D f u := by
  induction u generalizing f with
  | nil => rfl
  | cons x u ih =>
    change (∑ j, D x j*expandForm D (c • (fun a => f (j::a))) u)=_
    simp only [expandForm,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem expandForm_zero (D : V →ₗ[ℝ] (Fin d → ℝ)) (u : List V) :
    expandForm D 0 u=0 := by
  simpa using expandForm_scale D 0 0 u

theorem expandForm_append (D : V →ₗ[ℝ] (Fin d → ℝ)) (f : List (Fin d) → ℝ) (p q : List V) :
    expandForm D f (p++q)=expandForm D (fun a => expandForm D (fun b => f (a++b)) q) p := by
  induction p generalizing f with
  | nil => rfl
  | cons x p ih => simp only [List.cons_append,expandForm,ih]

private theorem expandForm_congr_length (D : V →ₗ[ℝ] (Fin d → ℝ)) (u : List V)
    {f g : List (Fin d) → ℝ} (e : ∀ a, a.length=u.length → f a=g a) :
    expandForm D f u=expandForm D g u := by
  induction u generalizing f g with
  | nil => exact e [] rfl
  | cons x u ih =>
    simp only [expandForm]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (fun a ha => e (j::a) (by simp [ha]))]

private theorem expandForm_alt_at_head (D : V →ₗ[ℝ] (Fin d → ℝ))
    (f : List (Fin d) → ℝ) (alt : ∀ j k a, f (j::k::a)+f (k::j::a)=0)
    (x y : V) (q : List V) :
    expandForm D f (x::y::q)+expandForm D f (y::x::q)=0 := by
  simp only [expandForm,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => D y j*(D x k*expandForm D (fun a => f (j::k::a)) q)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have van : (fun a => f (j::k::a))+(fun a => f (k::j::a))=0 := funext (alt j k)
  have eq := expandForm_add D (fun a => f (j::k::a)) (fun a => f (k::j::a)) q
  rw [van,expandForm_zero] at eq
  rw [show D y k*(D x j*expandForm D (fun a => f (k::j::a)) q)=
    D x j*(D y k*expandForm D (fun a => f (k::j::a)) q) by ring]
  rw [← mul_add,← mul_add,← eq,mul_zero,mul_zero]

/-- The alternating and arity relations on coordinate words suffice
for their unique multilinear extension to arbitrary real vectors. -/
theorem expandForm_isForm (D : V →ₗ[ℝ] (Fin d → ℝ)) {f : List (Fin d) → ℝ}
    (hf : Cochain (fun _ => True) r f) : IsRealForm r (expandForm D f) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p x y q
    rw [expandForm_append D f p (x::y::q),expandForm_append D f p (y::x::q),← expandForm_add]
    have eq : (fun a => expandForm D (fun b => f (a++b)) (x::y::q))+
        (fun a => expandForm D (fun b => f (a++b)) (y::x::q))=0 :=
      funext (fun a => expandForm_alt_at_head D _ (fun j k b => hf.1 a j k b) x y q)
    rw [eq,expandForm_zero]
  · intro u len
    rw [← expandForm_zero D u]
    exact expandForm_congr_length D u (fun a eq => hf.2 a (.inl (eq ▸ len)))
  · intro p q x y a b
    rw [expandForm_append,expandForm_append D f p (x::q),expandForm_append D f p (y::q),
      ← expandForm_scale,← expandForm_scale,← expandForm_add]
    apply congrArg (fun coeff => expandForm D coeff p)
    funext j
    simp only [expandForm,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem form_slot_sum {f : List V → ℝ} (hf : IsRealForm r f) (p q : List V)
    {J : Type} (s : Finset J) (c : J → ℝ) (x : J → V) :
    f (p++(∑ j∈s, c j • x j)::q)=∑ j∈s, c j*f (p++x j::q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.2.2 p q (0 : V) 0 0 0
  | insert j s fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh]
    simpa only [one_smul,one_mul] using
      (hf.2.2 p q (x j) (∑ j∈s, c j • x j) (c j) 1).trans
        (by rw [one_mul,ih])

theorem form_expanded (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (basis : ∀ x, (∑ j, D x j • b j)=x)
    {f : List V → ℝ} (hf : IsRealForm r f) (u : List V) :
    expandForm D (fun a => f (a.map b)) u=f u := by
  have expand (p u : List V) :
      expandForm D (fun a => f (p++a.map b)) u=f (p++u) := by
    induction u generalizing p with
    | nil => rfl
    | cons x u ih =>
      rw [expandForm]
      have each (j : Fin d) :
          expandForm D (fun a => f (p++(j::a).map b)) u=f (p++b j::u) := by
        simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih (p++[b j])
      simp only [each]
      have e := form_slot_sum hf p u Finset.univ (D x) b
      rwa [basis] at e
  simpa using expand [] u

theorem expandForm_basis (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (delta : ∀ i j, D (b i) j=if j=i then 1 else 0)
    (f : List (Fin d) → ℝ) (u : List (Fin d)) :
    expandForm D f (u.map b)=f u := by
  induction u generalizing f with
  | nil => rfl
  | cons j u ih =>
    simp only [List.map_cons,expandForm,delta,ih]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp

noncomputable def realFormCoordinates (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (basis : ∀ x, (∑ j, D x j • b j)=x)
    (delta : ∀ i j, D (b i) j=if j=i then 1 else 0) (r : ℕ) :
    realFormSpace V r ≃ₗ[ℝ] exteriorWordSpace (K := ℝ) (n := d) (fun _ => True) r :=
  LinearEquiv.ofBijective
    { toFun := fun f => ⟨fun a => f.val (a.map b),by
        constructor
        · intro p x y q
          simpa only [List.map_append,List.map_cons] using f.property.1 (p.map b) (b x) (b y) (q.map b)
        · intro a h
          exact f.property.2.1 _ (by simpa only [List.length_map] using h.resolve_right (by simp))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ⟨fun f g eq => Subtype.ext (by
        funext u
        rw [← form_expanded D b basis f.property u,← form_expanded D b basis g.property u]
        exact congrArg (fun h => expandForm D h u) (congrArg Subtype.val eq)),
      fun c => ⟨⟨expandForm D c.val,expandForm_isForm D c.property⟩,
        Subtype.ext (funext (expandForm_basis D b delta c.val))⟩⟩

def annFormSpace (b : Fin d → V) (A : Finset (Fin d)) (r : ℕ) :
    Submodule ℝ (List V → ℝ) where
  carrier := {f | IsRealForm r f ∧ ∀ j∈A, ∀ p q, f (p++b j::q)=0}
  zero_mem' := ⟨(realFormSpace V r).zero_mem,by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨(realFormSpace V r).add_mem hf.1 hg.1,fun j hj p q => by simp [hf.2 j hj,hg.2 j hj]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨(realFormSpace V r).smul_mem c hf.1,fun j hj p q => by simp [hf.2 j hj]⟩

private theorem expandForm_with_basis_column (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (delta : ∀ i j, D (b i) j=if j=i then 1 else 0) (f : List (Fin d) → ℝ) (e : Fin d)
    (h : ∀ p q, f (p++e::q)=0) (p q : List V) :
    expandForm D f (p++b e::q)=0 := by
  rw [expandForm_append]
  have column : (fun a => expandForm D (fun t => f (a++t)) (b e::q))=0 := by
    funext a
    simp only [expandForm,delta]
    rw [Finset.sum_eq_single e]
    · simp [h,expandForm_zero D q]
    · intro j _ hj; simp [hj]
    · simp
  rw [column,expandForm_zero]

/-- In a chart containing the face columns, its annihilator exterior
forms have precisely the coordinates indexed by subsets of the
complementary chart directions. -/
noncomputable def annFormCoordinates (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (basis : ∀ x, (∑ j, D x j • b j)=x)
    (delta : ∀ i j, D (b i) j=if j=i then 1 else 0) (A : Finset (Fin d)) (r : ℕ) :
    annFormSpace b A r ≃ₗ[ℝ] exteriorWordSpace (K := ℝ) (fun U => Disjoint U A) r :=
  LinearEquiv.ofBijective
    { toFun := fun f => ⟨fun a => f.val (a.map b),by
        constructor
        · intro p x y q
          simpa only [List.map_append,List.map_cons] using f.property.1.1 (p.map b) (b x) (b y) (q.map b)
        · intro w h
          rcases h with len | outside
          · exact f.property.1.2.1 _ (by simpa only [List.length_map] using len)
          · obtain ⟨j,hm,ha⟩ : ∃ j, j∈w ∧ j∈A := by
              by_contra! no
              exact outside (Finset.disjoint_left.mpr (fun j hj => no j (List.mem_toFinset.mp hj)))
            obtain ⟨p,q,rfl⟩ := List.append_of_mem hm
            simpa only [List.map_append,List.map_cons] using f.property.2 j ha (p.map b) (q.map b)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ⟨fun f g eq => Subtype.ext (by
        funext u
        rw [← form_expanded D b basis f.property.1 u,← form_expanded D b basis g.property.1 u]
        exact congrArg (fun h => expandForm D h u) (congrArg Subtype.val eq)),
      fun c => ⟨⟨expandForm D c.val,by
          refine ⟨expandForm_isForm D ⟨c.property.1,?_⟩,?_⟩
          · intro a h
            exact c.property.2 a (.inl (h.resolve_right (by simp)))
          · intro e he p q
            apply expandForm_with_basis_column D b delta c.val e
            intro a z
            apply c.property.2
            right
            intro disj
            exact Finset.disjoint_left.mp disj (List.mem_toFinset.mpr (by simp)) he⟩,
        Subtype.ext (funext (expandForm_basis D b delta c.val))⟩⟩

theorem annForm_dimension (D : V →ₗ[ℝ] (Fin d → ℝ)) (b : Fin d → V)
    (basis : ∀ x, (∑ j, D x j • b j)=x)
    (delta : ∀ i j, D (b i) j=if j=i then 1 else 0) (A : Finset (Fin d)) (r : ℕ) :
    Module.finrank ℝ (annFormSpace b A r)=(d-A.card).choose r := by
  classical
  let X : Finset (Fin d) → Prop := fun U => Disjoint U A
  let B := (Finset.univ : Finset (Fin d))\A
  let F := B.powersetCard r
  have memb (U : Finset (Fin d)) : U∈F ↔ U.card=r ∧ X U := by
    rw [Finset.mem_powersetCard]
    constructor
    · rintro ⟨sub,size⟩
      exact ⟨size,Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (sub h)).2⟩
    · rintro ⟨size,disj⟩
      exact ⟨fun j h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp disj h⟩,size⟩
  letI : Fintype (ExteriorFace X r) := Fintype.ofFinset F memb
  have card : Fintype.card (ExteriorFace X r)=(d-A.card).choose r := by
    rw [Fintype.card_ofFinset F memb,Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin]
  rw [(annFormCoordinates D b basis delta A r).finrank_eq,
    (exteriorWordEquiv (K := ℝ) X r).finrank_eq,Module.finrank_fintype_fun_eq_card,card]

end Papers.RealStress
