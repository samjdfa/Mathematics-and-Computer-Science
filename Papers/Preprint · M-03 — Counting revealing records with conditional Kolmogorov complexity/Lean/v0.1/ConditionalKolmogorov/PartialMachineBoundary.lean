import ConditionalKolmogorov.SimultaneousCatalogue

namespace ConditionalKolmogorov

def programsThrough (n : ℕ) : List Str :=
  (List.range (n+1)).flatMap wordsByIteration

theorem mem_programsThrough (n : ℕ) (p : Str) :
    p ∈ programsThrough n ↔ p.length ≤ n := by
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp h
    have he := (mem_posteriorWords i p).mp (by rwa [← wordsByIteration_eq])
    rw [he]
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)
  · intro h
    exact List.mem_flatMap.mpr ⟨p.length,List.mem_range.mpr (by omega),
      by rw [wordsByIteration_eq]; exact (mem_posteriorWords _ _).mpr rfl⟩

theorem length_programsThrough (n : ℕ) :
    (programsThrough n).length+1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold programsThrough
      rw [List.range_succ,List.flatMap_append,List.length_append]
      simp only [← programsThrough,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        wordsByIteration_eq,posteriorWords_length]
      rw [pow_succ]
      omega

def outputList (run : Str → Str → Option Str) (v : Str) : List Str :=
  (programsThrough v.length).filterMap fun p => run p v

/-- UNCHECKED. A total machine can be diagonalized at each input by
choosing a fresh word one bit longer than the program budget. -/
def diagonalWord (run : Str → Str → Option Str) (v : Str) : Option Str :=
  (wordsByIteration (v.length+1)).find? fun b => b ∉ outputList run v

theorem diagonalWord_exists (run : Str → Str → Option Str) (v : Str) :
    ∃ b, diagonalWord run v = some b := by
  classical
  let domain := wordsByIteration (v.length+1)
  have hd : domain.toFinset.card = 2^(v.length+1) := by
    dsimp [domain]
    rw [wordsByIteration_eq,List.toFinset_card_of_nodup (posteriorWords_nodup _),
      posteriorWords_length]
  have hbound : (outputList run v).toFinset.card < 2^(v.length+1) := by
    have h₁ : (outputList run v).toFinset.card ≤ (outputList run v).length :=
      List.toFinset_card_le
    have h₂ : (outputList run v).length ≤ (programsThrough v.length).length :=
      List.length_filterMap_le _
    have h₃ := length_programsThrough v.length
    omega
  cases hh : diagonalWord run v with
  | some b => exact ⟨b,rfl⟩
  | none =>
      have he : domain.toFinset ⊆ (outputList run v).toFinset := by
        intro b hb
        have hnone : domain.find? (fun b => decide (b ∉ outputList run v)) = none := hh
        have h := List.find?_eq_none.mp hnone b (List.mem_toFinset.mp hb)
        simpa using h
      have hc := Finset.card_le_card he
      omega

theorem diagonalWord_unprinted (run : Str → Str → Option Str) (v b p : Str)
    (hb : diagonalWord run v = some b) (hp : p.length ≤ v.length) :
    run p v ≠ some b := by
  intro he
  have hf : b ∉ outputList run v := of_decide_eq_true (List.find?_some hb)
  exact hf (List.mem_filterMap.mpr ⟨p,(mem_programsThrough _ _).mpr hp,he⟩)

/-- UNCHECKED. The old Option-valued semantics may represent an optimal
partial machine, but an optimal run function cannot be total computable.
This is the exact obstruction to using a total computability hypothesis
for the unrestricted machine in Model.lean. -/
theorem optimal_run_not_total_computable (U : OptimalComputer) :
    ¬ Computable₂ U.run := by
  intro hu
  have hw := computable_wordsByIteration
  let dec (_ : Str) (v : Str) := diagonalWord U.run v
  have hdec : Computable₂ dec := by
    unfold dec diagonalWord outputList programsThrough
    computability
  obtain ⟨c,hc⟩ := U.simulate dec hdec
  let v : Str := List.replicate c false
  obtain ⟨b,hb⟩ := diagonalWord_exists U.run v
  obtain ⟨p,hp,hplen⟩ := hc [] v b hb
  exact diagonalWord_unprinted U.run v b p hb (by simpa [v] using hplen) hp

end ConditionalKolmogorov
