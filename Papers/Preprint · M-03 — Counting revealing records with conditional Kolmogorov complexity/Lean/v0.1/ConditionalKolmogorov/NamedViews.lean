import ConditionalKolmogorov.ComputableCatalogue

namespace ConditionalKolmogorov

open Finset
open scoped Classical

variable {q : ℕ}

def namedGroups (A : Finset (Fin q)) (L : ℕ) (records : Fin q → CircuitRecord) : List ViewGroup :=
  List.ofFn fun i => if i ∈ A then .visible (records i) else .hidden L

def namedView (A : Finset (Fin q)) (L : ℕ) (records : Fin q → CircuitRecord) : Str :=
  encodeModifiedView (2*L) (namedGroups A L records)

def rowClass (exponent : ℕ) (R : CircuitRecord) : ChannelClass :=
  (⟨R.first.table,R.second.table⟩ : OutputTables).classify exponent

def visibleMiddle (A : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord) : Finset (Fin q) :=
  A.filter fun i => rowClass (2*L) (R i) = .middle

def visibleHigh (A : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord) : Finset (Fin q) :=
  A.filter fun i => rowClass (2*L) (R i) = .high

theorem modifiedScores_length (R : CircuitRecord) (exponent : ℕ) :
    (R.modifiedScores exponent).length = R.observations.length := by
  unfold CircuitRecord.modifiedScores
  split <;> simp [CircuitRecord.scores]

theorem namedView_layout_length (A : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord)
    (hR : ∀ i, (R i).observations.length = L) :
    ((namedGroups A L R).flatMap (modifiedGroupScores (2*L))).length = q*L := by
  have h (n : ℕ) (G : Fin n → ViewGroup)
      (hg : ∀ i, (modifiedGroupScores (2*L) (G i)).length = L) :
      ((List.ofFn G).flatMap (modifiedGroupScores (2*L))).length = n*L := by
    induction n with
    | zero => simp
    | succ n ih =>
        simp [List.ofFn_succ,ih (fun i => G i.succ) (fun i => hg i.succ),
          Nat.succ_mul,add_comm,hg 0]
  apply h q
  intro i
  split <;> simp [modifiedGroupScores,modifiedScores_length,hR]

/-- UNCHECKED. Admissible changes of visibility leave every middle
record in both views or in neither view. -/
theorem visibleMiddle_equal (A D : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord)
    (h : ∀ i, rowClass (2*L) (R i) = .middle → (i ∈ A ↔ i ∈ D)) :
    visibleMiddle A L R = visibleMiddle D L R := by
  ext i
  simp only [visibleMiddle,mem_filter]
  exact ⟨fun hi => ⟨(h i hi.2).mp hi.1,hi.2⟩,fun hi => ⟨(h i hi.2).mpr hi.1,hi.2⟩⟩

theorem visibleMiddle_disjoint_high (A : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord) :
    Disjoint (visibleMiddle A L R) (visibleHigh A L R) := by
  rw [Finset.disjoint_left]
  intro i hM hH
  have he := (mem_filter.mp hM).2.symm.trans (mem_filter.mp hH).2
  contradiction

def fairCount (A : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord) : ℕ :=
  L*(q-(visibleMiddle A L R).card-(visibleHigh A L R).card)

theorem named_fairCounts_difference (A D : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord)
    (h : ∀ i, rowClass (2*L) (R i) = .middle → (i ∈ A ↔ i ∈ D)) :
    ((fairCount A L R : ℕ) : ℤ)-fairCount D L R =
      (L : ℤ)*(((visibleHigh D L R).card : ℤ)-(visibleHigh A L R).card) := by
  let M := univ.filter fun i : Fin q => rowClass (2*L) (R i) = .middle
  let H := univ.filter fun i : Fin q => rowClass (2*L) (R i) = .high
  have hD : Disjoint M H := by
    rw [disjoint_left]
    intro i hi hj
    have he := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    contradiction
  have hm (B : Finset (Fin q)) : B ∩ M = visibleMiddle B L R := by
    ext i
    simp [M,visibleMiddle]
  have hh (B : Finset (Fin q)) : B ∩ H = visibleHigh B L R := by
    ext i
    simp [H,visibleHigh]
  have he := fair_coordinate_difference M H A D hD
    (by rw [hm,hm,visibleMiddle_equal A D L R h])
  rw [hm,hm,hh,hh,Fintype.card_fin] at he
  unfold fairCount
  push_cast only [Nat.cast_mul]
  rw [← mul_sub,he]

/-- UNCHECKED. The actual end-rank factors of two named posteriors yield
the exact integer gain, including floor logarithms. -/
theorem named_logRank_difference (A D : Finset (Fin q)) (L : ℕ) (R : Fin q → CircuitRecord)
    (hA : ∀ i, rowClass (2*L) (R i) = .middle → (i ∈ A ↔ i ∈ D))
    (x y e : ℕ) (he : 0 < e)
    (hx : x = 2^(fairCount A L R)*e) (hy : y = 2^(fairCount D L R)*e) :
    (blog x : ℤ)-blog y =
      (L : ℤ)*(((visibleHigh D L R).card : ℤ)-(visibleHigh A L R).card) := by
  rw [hx,hy,blog_mul_two_pow _ _ he,blog_mul_two_pow _ _ he]
  push_cast
  have h := named_fairCounts_difference A D L R hA
  linarith

/-- UNCHECKED. Direct list-score proof that one fair bit doubles every
tie-inclusive rank. -/
theorem scoreEndRank_cons_fair (r : List BitLikelihood) (b : Bool) (bs : Str) :
    scoreEndRank ((1,1)::r) (b::bs) = 2*scoreEndRank r bs := by
  cases b <;>
    simp [scoreEndRank,posteriorWords,posteriorScore,List.filter_append,List.filter_map,
      Function.comp_def,two_mul]

/-- UNCHECKED. Inserting a known bit keeps exactly one copy of each
candidate whose score is large enough to tie the supported outcome. -/
theorem scoreEndRank_cons_fixed (r : List BitLikelihood) (b : Bool) (bs : Str)
    (h : 0 < posteriorScore r bs) :
    scoreEndRank (posteriorBitLikelihood (.determined b)::r) (b::bs) = scoreEndRank r bs := by
  cases b <;>
    simp [scoreEndRank,posteriorWords,posteriorScore,posteriorBitLikelihood,List.filter_append,
      List.filter_map,Function.comp_def,not_le.mpr h]

theorem scoreEndRank_fair_prefix (m : ℕ) (r : List BitLikelihood) (b c : Str)
    (hb : b.length = m) :
    scoreEndRank (List.replicate m (1,1)++r) (b++c) = 2^m*scoreEndRank r c := by
  induction b generalizing m with
  | nil =>
      have hm : m = 0 := by simpa using hb.symm
      subst m
      simp
  | cons a b ih =>
      have hm : m = b.length+1 := hb.symm
      subst m
      rw [List.replicate_succ,List.cons_append,List.cons_append,scoreEndRank_cons_fair,
        ih b.length rfl,pow_succ]
      ring

theorem posteriorScore_fixed_prefix (b : Str) (r : List BitLikelihood) (c : Str) :
    posteriorScore (b.map (fun a => posteriorBitLikelihood (.determined a))++r) (b++c) =
      posteriorScore r c := by
  induction b with
  | nil => rfl
  | cons a b ih =>
      simp [posteriorScore_determined_prefix,ih]

theorem scoreEndRank_fixed_prefix (b : Str) (r : List BitLikelihood) (c : Str)
    (h : 0 < posteriorScore r c) :
    scoreEndRank (b.map (fun a => posteriorBitLikelihood (.determined a))++r) (b++c) =
      scoreEndRank r c := by
  induction b with
  | nil => rfl
  | cons a b ih =>
      simp only [List.map_cons,List.cons_append]
      rw [scoreEndRank_cons_fixed,ih]
      rwa [posteriorScore_fixed_prefix]

/-- UNCHECKED. The ordered product consisting of determined, fair and
middle outcomes has the exact common end rank required by thm:window. -/
theorem scoreEndRank_ordered_components (fixed fair middle : Str) (rows : List BitLikelihood)
    (hs : 0 < posteriorScore rows middle) :
    scoreEndRank (fixed.map (fun a => posteriorBitLikelihood (.determined a))++
      (List.replicate fair.length (1,1)++rows)) (fixed++(fair++middle)) =
      2^fair.length*scoreEndRank rows middle := by
  have hp (xs : Str) :
      posteriorScore (List.replicate xs.length (1,1)++rows) (xs++middle) =
        posteriorScore rows middle := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
        simp only [List.length_cons,List.replicate_succ,List.cons_append,
          posteriorScore_hidden_prefix,ih]
  rw [scoreEndRank_fixed_prefix _ _ _ (by rwa [hp]),scoreEndRank_fair_prefix _ _ _ _ rfl]

/-- UNCHECKED. The histogram of all candidate scores depends only
on the multiset of likelihood rows. -/
def scoreHistogram : List BitLikelihood → List ℕ
  | [] => [1]
  | a::r => (scoreHistogram r).map (a.1*·) ++ (scoreHistogram r).map (a.2*·)

theorem scoreHistogram_eq (r : List BitLikelihood) :
    scoreHistogram r = (posteriorWords r.length).map (posteriorScore r) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
      simp [scoreHistogram,posteriorWords,posteriorScore,ih,List.map_append,
        List.map_map,Function.comp_def]

theorem scoreHistogram_perm {r s : List BitLikelihood} (h : r.Perm s) :
    (scoreHistogram r).Perm (scoreHistogram s) := by
  induction h with
  | nil => rfl
  | cons a h ih => exact (ih.map (a.1*·)).append (ih.map (a.2*·))
  | swap a b r =>
      let H (c : ℕ) := (scoreHistogram r).map (c*·)
      have he (c e : ℕ) : ((scoreHistogram r).map (c*·)).map (e*·) = H (e*c) := by
        simp [H,List.map_map,Function.comp_def,mul_assoc]
      simp only [scoreHistogram,List.map_append,he]
      simp only [show a.1*b.1 = b.1*a.1 by ring,show a.2*b.2=b.2*a.2 by ring,
        show a.1*b.2=b.2*a.1 by ring,show a.2*b.1=b.1*a.2 by ring]
      simp only [List.append_assoc]
      exact List.Perm.append_left _ ((List.Perm.append_comm _ _).append_right _)
  | trans h h' ih ih' => exact ih.trans ih'

theorem scoreEndRank_histogram (r : List BitLikelihood) (b : Str) :
    scoreEndRank r b = ((scoreHistogram r).filter fun a => posteriorScore r b ≤ a).length := by
  rw [scoreHistogram_eq]
  simp [scoreEndRank,List.filter_map]

def pairedLikelihood (a : BitLikelihood × Bool) : ℕ :=
  if a.2 then a.1.2 else a.1.1

theorem pairedLayout_score (l : List (BitLikelihood × Bool)) :
    posteriorScore (l.map Prod.fst) (l.map Prod.snd) = (l.map pairedLikelihood).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [posteriorScore,pairedLikelihood,ih]

/-- UNCHECKED. Reordering the actual likelihood rows together with
their realized target bits preserves the normalized posterior end rank. -/
theorem pairedLayout_endRank_perm {l r : List (BitLikelihood × Bool)} (h : l.Perm r) :
    scoreEndRank (l.map Prod.fst) (l.map Prod.snd) =
      scoreEndRank (r.map Prod.fst) (r.map Prod.snd) := by
  rw [scoreEndRank_histogram,scoreEndRank_histogram,pairedLayout_score,pairedLayout_score]
  have hp := (h.map pairedLikelihood).prod_eq
  rw [hp]
  exact ((scoreHistogram_perm (h.map Prod.fst)).filter
    (fun a => decide ((r.map pairedLikelihood).prod ≤ a))).length_eq

inductive PosteriorPosition where
  | fixed
  | fair
  | middle
  deriving DecidableEq

abbrev TaggedRow := PosteriorPosition × BitLikelihood × Bool

def positionData (r : TaggedRow) : BitLikelihood × Bool := r.2

def positionRows (p : PosteriorPosition) (l : List TaggedRow) : List TaggedRow :=
  l.filter fun r => r.1 = p

theorem positionRows_permutation (l : List TaggedRow) :
    l.Perm (positionRows .fixed l ++ positionRows .fair l ++ positionRows .middle l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have h (xs ys : List TaggedRow) : (a::(xs++ys)).Perm (xs++a::ys) := by
        induction xs with
        | nil => rfl
        | cons x xs ih' => exact (List.Perm.swap _ _ _).trans (ih'.cons x)
      cases ha : a.1 with
      | fixed => simpa [positionRows,ha] using ih.cons a
      | fair =>
          refine (ih.cons a).trans ?_
          simpa [positionRows,ha,List.append_assoc] using
            h (positionRows .fixed l) (positionRows .fair l++positionRows .middle l)
      | middle =>
          refine (ih.cons a).trans ?_
          simpa [positionRows,ha,List.append_assoc] using
            h (positionRows .fixed l++positionRows .fair l) (positionRows .middle l)

theorem positionRows_data_of_known (l : List TaggedRow)
    (h : ∀ r ∈ l, r.2.1 = posteriorBitLikelihood (.determined r.2.2)) :
    l.map (fun r => r.2.1) = (l.map fun r => r.2.2).map
      (fun a => posteriorBitLikelihood (.determined a)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,h r (by simp),
        ih (fun a ha => h a (by simp [ha]))]

theorem positionRows_data_of_fair (l : List TaggedRow) (h : ∀ r ∈ l, r.2.1 = (1,1)) :
    l.map (fun r => r.2.1) = List.replicate l.length (1,1) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
      rw [List.map_cons,h r (by simp),List.length_cons,List.replicate_succ,
        ih (fun a ha => h a (by simp [ha]))]

/-- UNCHECKED. The actual rank factors into the common middle rank times
two to the number of fair positions, in the original bit order. -/
theorem taggedLayout_rank (l : List TaggedRow)
    (hk : ∀ a ∈ l, a.1 = .fixed → a.2.1 = posteriorBitLikelihood (.determined a.2.2))
    (hf : ∀ a ∈ l, a.1 = .fair → a.2.1 = (1,1))
    (hm : 0 < posteriorScore ((positionRows .middle l).map fun r => r.2.1)
      ((positionRows .middle l).map fun r => r.2.2)) :
    scoreEndRank (l.map fun r => r.2.1) (l.map fun r => r.2.2) =
      2^(positionRows .fair l).length *
        scoreEndRank ((positionRows .middle l).map fun r => r.2.1)
          ((positionRows .middle l).map fun r => r.2.2) := by
  let K := positionRows .fixed l
  let F := positionRows .fair l
  let M := positionRows .middle l
  have hp := pairedLayout_endRank_perm ((positionRows_permutation l).map positionData)
  simp only [List.map_map,Function.comp_def,positionData,List.map_append] at hp
  rw [hp]
  change scoreEndRank ((K.map fun r => r.2.1)++(F.map fun r => r.2.1)++M.map (fun r => r.2.1))
    ((K.map fun r => r.2.2)++(F.map fun r => r.2.2)++M.map (fun r => r.2.2)) = _
  rw [positionRows_data_of_known K (fun r hr => hk r (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2),
    positionRows_data_of_fair F (fun r hr => hf r (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2),
    List.append_assoc,List.append_assoc,← List.length_map (f := fun r : TaggedRow => r.2.2) F]
  exact scoreEndRank_ordered_components _ _ _ _ hm

end ConditionalKolmogorov
