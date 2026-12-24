import P1_PrescribedSubsets.Proofs.TradeMinors

namespace BasisExchange.P1.Serial

open Set Matroid

/-- Extend an unrestricted walk by exchanging two previously unused labels. -/
theorem Walk.add_fresh {E : Type} {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    {a b : E} (hP : P ⊆ A \ B) (hQ : Q ⊆ B \ A)
    (ha : a ∈ A \ B) (hpa : a ∉ P) (hb : b ∈ B \ A) (hqb : b ∉ Q)
    (w : Walk M A B n ((A \ P) ∪ Q) ((B \ Q) ∪ P))
    (hg : Good M A B (insert a P) (insert b Q)) :
    Walk M A B (n + 1) ((A \ insert a P) ∪ insert b Q)
      ((B \ insert b Q) ∪ insert a P) := by
  have hqa : a ∉ Q := fun h => ha.2 (hQ h).1
  have hpb : b ∉ P := fun h => hb.2 (hP h).1
  exact Walk.step (a := a) (b := b) w
    ⟨Or.inl ⟨ha.1, hpa⟩, fun h => h.elim (fun h => ha.2 h.1) hpa⟩
    ⟨Or.inl ⟨hb.1, hqb⟩, fun h => h.elim (fun h => hb.2 h.1) hqb⟩
    (fresh_left hpa hqa).symm (fresh_left hqb hpb).symm hg.1 hg.2

end BasisExchange.P1.Serial

namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Matroid Represented Coordinates Minors Serial

def readType {E V : Type} [AddCommGroup V] [Module F V] (v : E → V)
    (f g : E → V →ₗ[F] F) (a : Fin 4 → E) (b : E) : Type4 :=
  (fun j => f (a j) (v b), fun j => g b (v (a j)))

variable {E V : Type} [Fintype E] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {v : E → V} {A B : Set E} {f g : E → V →ₗ[F] F}

private theorem good_prefix
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g)
    {a : Fin 4 → E} (hia : Function.Injective a) (hA : range a ⊆ A \ B)
    {n : ℕ} (hn : n ≤ 4) {p : Fin n → Type4} (hi : BothIndependent hn p)
    (b : Fin n → E) (hB : range b ⊆ B \ A)
    (ht : ∀ i, readType v f g a (b i) = p i) :
    Good (VM F v) A B (range (a ∘ prefix hn)) (range b) := by
  have hp : Function.Injective (prefix hn) := fun i j h =>
    Fin.ext (congrArg Fin.val h)
  have hsub : range (a ∘ prefix hn) ⊆ A \ B := by
    rintro _ ⟨i, rfl⟩
    exact hA ⟨prefix hn i, rfl⟩
  apply good_of_indexed_minors ha hb hf hg (a ∘ prefix hn) b (hia.comp hp) hsub hB
  · have he : (fun i j => f ((a ∘ prefix hn) j) (v (b i))) = outputs hn p := by
      funext i j
      exact congrFun (congrArg Prod.fst (ht i)) (prefix hn j)
    rw [he]
    exact hi.1
  · have he : (fun i j => g (b i) (v ((a ∘ prefix hn) j))) = rows hn p := by
      funext i j
      exact congrFun (congrArg Prod.snd (ht i)) (prefix hn j)
    rw [he]
    exact hi.2

private theorem range_vec_one (x : E) : range (![x] : Fin 1 → E) = {x} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exact mem_singleton _
  · intro h
    exact ⟨0, (mem_singleton_iff.mp h).symm⟩

private theorem range_vec_two (x y : E) : range (![x,y] : Fin 2 → E) = {x,y} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases (show j = x ∨ j = y by simpa using h) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem range_vec_three (x y z : E) :
    range (![x,y,z] : Fin 3 → E) = {x,y,z} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases (show j = x ∨ j = y ∨ j = z by simpa using h) with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem range_vec_four (x y z w : E) :
    range (![x,y,z,w] : Fin 4 → E) = {x,y,z,w} := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases (show j = x ∨ j = y ∨ j = z ∨ j = w by simpa using h) with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- The actual five-exchange sequence for the normalized coordinate choice. -/
theorem walk_from_types
    (ha : (VM F v).IsBase A) (hb : (VM F v).IsBase B)
    (hf : Coord F v A f) (hg : Coord F v B g)
    (a : Fin 4 → E) (hia : Function.Injective a) (hA : range a ⊆ A \ B)
    {d b₁ b₂ c b₃ : E}
    (hd : d ∈ B \ A) (hb₁ : b₁ ∈ B \ A) (hb₂ : b₂ ∈ B \ A)
    (hc : c ∈ B \ A) (hb₃ : b₃ ∈ B \ A)
    (hdU : (readType v f g a d).1 = u123 ∨ (readType v f g a d).1 = u124)
    (hdV : (readType v f g a d).2 = v12 ∨ (readType v f g a d).2 = v134)
    (ht₁ : readType v f g a b₁ = p₁) (ht₂ : readType v f g a b₂ = p₂)
    (htc : readType v f g a c = f₁) (ht₃ : readType v f g a b₃ = g₃) :
    ∃ Y ⊆ B \ A, Walk (VM F v) A B 5 ((A \ range a) ∪ Y) ((B \ Y) ∪ range a) := by
  let P₁ : Set E := {a 0}
  let P₂ : Set E := insert (a 1) P₁
  let P₃ : Set E := insert (a 2) P₂
  let P₄ : Set E := insert (a 3) P₃
  let Q₁ : Set E := {d}
  let Q₂ : Set E := insert b₁ Q₁
  let Q₃ : Set E := insert c Q₂
  let Q₄ : Set E := {b₂, b₁, c}
  let Q₅ : Set E := insert b₃ Q₄
  have hsrc (i : Fin 4) := hA (mem_range_self i)
  have haNe {i j : Fin 4} (hne : i ≠ j) : a i ≠ a j := fun h => hne (hia h)
  have h1P : P₁ ⊆ A \ B := singleton_subset_iff.mpr (hsrc 0)
  have h2P : P₂ ⊆ A \ B := insert_subset (hsrc 1) h1P
  have h3P : P₃ ⊆ A \ B := insert_subset (hsrc 2) h2P
  have h1Q : Q₁ ⊆ B \ A := singleton_subset_iff.mpr hd
  have h2Q : Q₂ ⊆ B \ A := insert_subset hb₁ h1Q
  have h3Q : Q₃ ⊆ B \ A := insert_subset hc h2Q
  have h4Q : Q₄ ⊆ B \ A := insert_subset hb₂ (insert_subset hb₁ (singleton_subset_iff.mpr hc))
  have h5Q : Q₅ ⊆ B \ A := insert_subset hb₃ h4Q
  have hP₁ : range (a ∘ prefix (n := 1) (by decide)) = P₁ := by
    rw [show (a ∘ prefix (n := 1) (by decide)) = ![a 0] by funext i; fin_cases i; rfl]
    exact range_vec_one _
  have hP₂ : range (a ∘ prefix (n := 2) (by decide)) = P₂ := by
    rw [show (a ∘ prefix (n := 2) (by decide)) = ![a 1,a 0] ∘ (Equiv.swap (0 : Fin 2) 1) by
      funext i; fin_cases i <;> rfl]
    rw [Set.range_comp, (Equiv.swap (0 : Fin 2) 1).surjective.range_eq, Set.image_univ]
    exact range_vec_two _ _
  have hP₃ : range (a ∘ prefix (n := 3) (by decide)) = P₃ := by
    rw [show (a ∘ prefix (n := 3) (by decide)) = ![a 0,a 1,a 2] by funext i; fin_cases i <;> rfl,
      range_vec_three]
    ext x; simp [P₃, P₂, P₁, or_comm, or_left_comm, or_assoc]
  have hP₄ : range a = P₄ := by
    rw [show a = ![a 0,a 1,a 2,a 3] by funext i; fin_cases i <;> rfl, range_vec_four]
    ext x; simp [P₄, P₃, P₂, P₁, or_comm, or_left_comm, or_assoc]
  have h1 : Good (VM F v) A B P₁ Q₁ := by
    rw [← hP₁, ← range_vec_one d]
    exact good_prefix ha hb hf hg hia hA (by decide) (trade₁_independent hdU hdV) ![d]
      (by rw [range_vec_one]; exact h1Q) (by intro i; fin_cases i; rfl)
  have h2 : Good (VM F v) A B P₂ Q₂ := by
    have hQ : range (![d,b₁] : Fin 2 → E) = Q₂ := by
      rw [range_vec_two]; ext x; simp [Q₂, Q₁, or_comm]
    rw [← hP₂, ← hQ]
    exact good_prefix ha hb hf hg hia hA (by decide) (trade₂_independent hdU hdV) ![d,b₁]
      (hQ.symm ▸ h2Q) (by intro i; fin_cases i <;> simp [trade₂, ht₁])
  have h3 : Good (VM F v) A B P₃ Q₃ := by
    have hQ : range (![d,b₁,c] : Fin 3 → E) = Q₃ := by
      rw [range_vec_three]; ext x; simp [Q₃, Q₂, Q₁, or_comm, or_left_comm, or_assoc]
    rw [← hP₃, ← hQ]
    exact good_prefix ha hb hf hg hia hA (by decide) (trade₃_independent hdU hdV) ![d,b₁,c]
      (hQ.symm ▸ h3Q) (by intro i; fin_cases i <;> simp [trade₃, ht₁, htc])
  have h4 : Good (VM F v) A B P₃ Q₄ := by
    rw [← hP₃, ← range_vec_three b₂ b₁ c]
    exact good_prefix ha hb hf hg hia hA (by decide) trade₄_independent ![b₂,b₁,c]
      (by rw [range_vec_three]; exact h4Q) (by intro i; fin_cases i <;> simp [trade₄, ht₂, ht₁, htc])
  have h5 : Good (VM F v) A B P₄ Q₅ := by
    have hQ : range (![b₂,b₁,c,b₃] : Fin 4 → E) = Q₅ := by
      rw [range_vec_four]; ext x; simp [Q₅, Q₄, or_comm, or_left_comm, or_assoc]
    rw [← hP₄, ← hQ]
    have hcast : a ∘ prefix (n := 4) (by decide) = a := by
      funext i
      exact congrArg a (Fin.ext rfl)
    rw [← hcast]
    exact good_prefix ha hb hf hg hia hA (by decide) trade₅_independent ![b₂,b₁,c,b₃]
      (hQ.symm ▸ h5Q) (by intro i; fin_cases i <;> simp [trade₅, ht₂, ht₁, htc, ht₃])
  have hB1d : b₁ ≠ d := by
    intro he
    have h := congrFun (congrArg Prod.fst ht₁) 1
    rw [he] at h
    rcases hdU with hu | hu <;> rw [hu] at h <;> simp [u123, u124, p₁, e] at h
  have hCd : c ≠ d := by
    intro he
    have h := congrFun (congrArg Prod.fst htc) 0
    rw [he] at h
    rcases hdU with hu | hu <;> rw [hu] at h <;> simp [u123, u124, f₁, u34] at h
  have h2d : b₂ ≠ d := by
    intro he
    have h := congrFun (congrArg Prod.fst ht₂) 0
    rw [he] at h
    rcases hdU with hu | hu <;> rw [hu] at h <;> simp [u123, u124, p₂, e] at h
  have hCb : c ≠ b₁ := by
    intro h
    have he := congrFun (congrArg Prod.fst ((congrArg (readType v f g a) h).trans ht₁)) 0
    rw [htc] at he
    simp [f₁, u34, p₁, e] at he
  have h2b : b₂ ≠ b₁ := by
    intro h
    have he := congrFun (congrArg Prod.fst ((congrArg (readType v f g a) h).trans ht₁)) 0
    rw [ht₂] at he
    simp [p₂, p₁, e] at he
  have h2c : b₂ ≠ c := by
    intro h
    have he := congrFun (congrArg Prod.fst ((congrArg (readType v f g a) h).trans htc)) 1
    rw [ht₂] at he
    simp [p₂, e, f₁, u34] at he
  have h3fresh : b₃ ∉ Q₄ := by
    intro hm
    rcases (show b₃ = b₂ ∨ b₃ = b₁ ∨ b₃ = c by simpa [Q₄] using hm) with h | h | h
    · have he := congrFun (congrArg Prod.fst (ht₃.symm.trans ((congrArg (readType v f g a) h).trans ht₂))) 0
      simp [g₃, u124, p₂, e] at he
    · have he := congrFun (congrArg Prod.fst (ht₃.symm.trans ((congrArg (readType v f g a) h).trans ht₁))) 1
      simp [g₃, u124, p₁, e] at he
    · have he := congrFun (congrArg Prod.fst (ht₃.symm.trans ((congrArg (readType v f g a) h).trans htc))) 0
      simp [g₃, u124, f₁, u34] at he
  have w₁ : Walk (VM F v) A B 1 ((A \ P₁) ∪ Q₁) ((B \ Q₁) ∪ P₁) := by
    exact fresh_walk ha hb (Path.step Path.start (hsrc 0) (not_mem_empty _) hd (not_mem_empty _) h1)
  have w₂ := w₁.add_fresh h1P h1Q (hsrc 1)
    (by simpa [P₁] using haNe (i := 1) (j := 0) (by decide)) hb₁
    (by simpa [Q₁] using hB1d) h2
  have w₃ := w₂.add_fresh h2P h2Q (hsrc 2)
    (by simp [P₂, P₁, haNe (i := 2) (j := 1) (by decide), haNe (i := 2) (j := 0) (by decide)])
    hc (by simp [Q₂, Q₁, hCb, hCd]) h3
  have hreplace : insert b₂ (Q₃ \ {d}) = Q₄ := by
    ext x
    simp only [Q₃, Q₂, Q₁, Q₄, mem_insert_iff, mem_singleton_iff, mem_diff]
    have hdC := hCd
    have hdb := hB1d
    grind
  have w₄ := w₃.replace_partner h3P h3Q (by simp [Q₃, Q₂, Q₁])
    hb₂ (by simp [Q₃, Q₂, Q₁, h2d, h2b, h2c]) (hreplace.symm ▸ h4)
  rw [hreplace] at w₄
  have w₅ := w₄.add_fresh h3P h4Q (hsrc 3)
    (by simp [P₃, P₂, P₁, haNe (i := 3) (j := 2) (by decide),
      haNe (i := 3) (j := 1) (by decide), haNe (i := 3) (j := 0) (by decide)])
    hb₃ h3fresh h5
  exact ⟨Q₅, h5Q, hP₄.symm ▸ w₅⟩

end BasisExchange.P1.BinaryTypes.FiveTrades
