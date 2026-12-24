import OrientationPapers.RelativeFaceChains

namespace Papers.ShellingCohomology

open scoped BigOperators

variable {n : ℕ} {K : Type} [Field K] [CharZero K]

/-- In a coordinate symmetric monomial, every vertex in the
support must survive a face projection. -/
def supportedFaces (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (F : Finset (Fin n)) : Prop :=
  relativeFaces X Y F ∧ A⊆F

theorem supportedFaces_link (X Y : Finset (Fin n) → Prop) (A L : Finset (Fin n))
    (hd : Disjoint L A) :
    supportedFaces X Y A (A∪L) ↔ relativeFaces (linkOf X A) (linkOf Y A) L := by
  unfold supportedFaces relativeFaces linkOf
  simp [hd,Finset.union_comm,show A⊆A∪L from fun j hj => Finset.mem_union_left _ hj]

theorem supportedFace_split (X Y : Finset (Fin n) → Prop) (A F : Finset (Fin n))
    (h : supportedFaces X Y A F) :
    Disjoint (F\A) A ∧ F=A∪(F\A) ∧
      relativeFaces (linkOf X A) (linkOf Y A) (F\A) := by
  have dis : Disjoint (F\A) A := Finset.disjoint_left.mpr (fun _ hx ha => (Finset.mem_sdiff.mp hx).2 ha)
  have eq : F=A∪(F\A) := by
    classical
    ext j
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun hj => if ha : j∈A then .inl ha else .inr ⟨hj,ha⟩,
      fun h' => h'.elim (fun a => h.2 a) And.left⟩
  exact ⟨dis,eq,(supportedFaces_link X Y A (F\A) dis).mp (eq ▸ h)⟩

theorem coboundary_smul (w : List (Fin n)) (c : K) (f : List (Fin n) → K) :
    coboundary w (fun s => c*f s)=c*coboundary w f := by
  induction w generalizing f with
  | nil => simp [coboundary]
  | cons a w ih => simp [coboundary,ih,mul_sub]

theorem coboundary_append (p s : List (Fin n)) (f : List (Fin n) → K) :
    coboundary (p++s) f=coboundary p (fun t => f (t++s))+
      (-1 : K)^p.length*coboundary s (fun t => f (p++t)) := by
  induction p generalizing f with
  | nil => simp [coboundary]
  | cons a p ih =>
    simp only [List.cons_append,coboundary,ih,List.length_cons,pow_succ]
    ring

private theorem prepend_alternates (A : Finset (Fin n)) {f : List (Fin n) → K}
    (h : Alternates f) : Alternates (fun L => f (faceWord A++L)) := by
  intro p a b s
  simpa [List.append_assoc] using h (faceWord A++p) a b s

private theorem prepended_set (A : Finset (Fin n)) (L : List (Fin n)) :
    (faceWord A++L).toFinset=A∪L.toFinset := by
  simp [List.toFinset_append,faceWord_set]

private theorem prepended_nodup (A : Finset (Fin n)) (L : List (Fin n))
    (nd : L.Nodup) (dis : Disjoint L.toFinset A) : (faceWord A++L).Nodup := by
  refine List.nodup_append.mpr ⟨faceWord_nodup A,nd,?_⟩
  intro a left right
  exact (Finset.disjoint_left.mp dis) (List.mem_toFinset.mpr right)
    (by simpa [faceWord_set] using List.mem_toFinset.mpr left)

private theorem prepended_repetition (A : Finset (Fin n)) (L : List (Fin n))
    (overlap : ¬Disjoint L.toFinset A) : ¬(faceWord A++L).Nodup := by
  intro nd
  exact overlap (Finset.disjoint_left.mpr fun a left right =>
    (List.nodup_append.mp nd).2.2 a ((List.mem_toFinset.mp (by simpa [faceWord_set] using right)))
      (List.mem_toFinset.mp left))

theorem supported_extract_cochain (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ)
    (f : List (Fin n) → K) (good : Cochain (supportedFaces X Y A) (A.card+i) f) :
    Cochain (relativeFaces (linkOf X A) (linkOf Y A)) i (fun w => f (faceWord A++w)) := by
  classical
  refine ⟨prepend_alternates A good.1,?_⟩
  intro w h
  rcases h with length | outside
  · apply good.2 _ (.inl ?_)
    rw [List.length_append,faceWord_length]
    omega
  · by_cases dis : Disjoint w.toFinset A
    · apply good.2 _ (.inr ?_)
      rw [prepended_set]
      exact fun h => outside ((supportedFaces_link X Y A _ dis).mp h)
    · exact good.1.repetition (prepended_repetition A w dis)

/-- Sorting the combined face contributes an explicit sign.
Its square is one, so support-first orientation gives a true
linear coordinate equivalence. -/
noncomputable def supported_extract (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ) :
    exteriorWordSpace (K := K) (supportedFaces X Y A) (A.card+i) →ₗ[K]
      exteriorWordSpace (K := K) (relativeFaces (linkOf X A) (linkOf Y A)) i where
  toFun := fun f => ⟨fun w => f.val (faceWord A++w),supported_extract_cochain X Y A i f.val f.property⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem supported_extract_injective (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ) :
    Function.Injective (supported_extract (K := K) X Y A i) := by
  classical
  intro f g eq
  let h (w : List (Fin n)) := f.val w-g.val w
  have alt : Alternates h := by
    intro p a b s
    have q := f.property.1 p a b s
    have r := g.property.1 p a b s
    linear_combination q-r
  apply Subtype.ext
  apply exterior_coordinates_injective f.property g.property
  intro F
  obtain ⟨dis,split,link⟩ := supportedFace_split X Y A F.val F.property.2
  let G := F.val\A
  have setEq : (faceWord A++faceWord G).toFinset=(faceWord F.val).toFinset := by
    rw [prepended_set,faceWord_set,faceWord_set]
    exact split.symm
  have nd : (faceWord A++faceWord G).Nodup :=
    prepended_nodup A _ (faceWord_nodup G) (by simpa [faceWord_set,G] using dis)
  have perm : (faceWord A++faceWord G).Perm (faceWord F.val) :=
    List.Perm.of_nodup_nodup_toFinset_eq nd (faceWord_nodup F.val) setEq
  have e := congrFun (congrArg Subtype.val eq) (faceWord G)
  have z : h (faceWord A++faceWord G)=0 := sub_eq_zero.mpr e
  exact sub_eq_zero.mp (by simpa using (permutation_zero alt perm []).mp (by simpa using z))

private theorem supported_extract_surjective (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ) :
    Function.Surjective (supported_extract (K := K) X Y A i) := by
  classical
  let Link := relativeFaces (linkOf X A) (linkOf Y A)
  intro g
  let c (F : ExteriorFace (supportedFaces X Y A) (A.card+i)) : K :=
    let G := F.val\A
    (-1 : K)^inversions (faceWord A++faceWord G)*g.val (faceWord G)
  let f := extendExterior (supportedFaces X Y A) (A.card+i) c
  let co : exteriorWordSpace (K := K) (supportedFaces X Y A) (A.card+i) :=
    ⟨f,extendExterior_cochain _ _ c⟩
  refine ⟨co,Subtype.ext (exterior_coordinates_injective
    ((supported_extract X Y A i) co).property g.property ?_)⟩
  intro F
  have dis : Disjoint F.val A := F.property.2.1.1
  let W := faceWord A++faceWord F.val
  have nd : W.Nodup := prepended_nodup A _ (faceWord_nodup _) (by simpa [faceWord_set] using dis)
  have len : W.length=A.card+i := by simp [W,faceWord_length,F.property.1]
  have setEq : W.toFinset=A∪F.val := by simp [W,prepended_set,faceWord_set]
  have h : supportedFaces X Y A W.toFinset := by
    rw [setEq,supportedFaces_link X Y A F.val dis]
    exact F.property.2
  have good := And.intro nd (And.intro len h)
  have diff : W.toFinset\A=F.val := by
    rw [setEq]
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun hj => ⟨.inr hj,fun ha => (Finset.disjoint_left.mp dis) hj ha⟩⟩
  change f W=g.val (faceWord F.val)
  rw [f,extendExterior,dif_pos good]
  change (-1 : K)^inversions W*((-1 : K)^inversions (faceWord A++faceWord (W.toFinset\A))*
    g.val (faceWord (W.toFinset\A)))=_
  rw [diff,← mul_assoc,← pow_two,← pow_mul,show inversions W*2=2*inversions W by omega,pow_mul]
  norm_num

noncomputable def supported_exterior_equiv (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ) :
    exteriorWordSpace (K := K) (supportedFaces X Y A) (A.card+i) ≃ₗ[K]
      exteriorWordSpace (K := K) (relativeFaces (linkOf X A) (linkOf Y A)) i :=
  LinearEquiv.ofBijective (supported_extract X Y A i)
    ⟨supported_extract_injective X Y A i,supported_extract_surjective X Y A i⟩

/-- Deleting a support vertex contributes zero. With the support
listed first, every retained deletion has the ordinary link
sign times the single orientation factor (-1)^|A|. -/
theorem supported_coboundary (X Y : Finset (Fin n) → Prop) (A : Finset (Fin n)) (i : ℕ)
    (f : exteriorWordSpace (K := K) (supportedFaces X Y A) (A.card+i)) (w : List (Fin n))
    (dis : Disjoint w.toFinset A) :
    coboundary (faceWord A++w) f.val =
      (-1 : K)^A.card*coboundary w ((supported_extract X Y A i) f).val := by
  rw [coboundary_append,faceWord_length]
  suffices gone : coboundary (faceWord A) (fun t => f.val (t++w))=0 by
    rw [gone,zero_add]
    rfl
  have zero (t : List (Fin n)) (ht : t.Sublist (faceWord A))
      (len : t.length+1=(faceWord A).length) : f.val (t++w)=0 := by
    apply f.property.2 _ (.inr ?_)
    intro supported
    have no : A⊆t.toFinset := by
      intro a ha
      have inc := supported.2 ha
      rw [List.toFinset_append,Finset.mem_union] at inc
      exact inc.resolve_right (fun aw => (Finset.disjoint_left.mp dis) aw ha)
    have cap := Finset.card_le_card no
    rw [List.toFinset_card_of_nodup ((faceWord_nodup A).sublist ht)] at cap
    rw [faceWord_length] at len
    omega
  rw [coboundary_ext _ (fun _ => 0) _ zero]
  generalize hw : faceWord A=z
  induction z with
  | nil => rfl
  | cons a s ih =>
    change 0-coboundary s (fun _ => (0 : K))=0
    rw [ih,sub_zero]

end Papers.ShellingCohomology
