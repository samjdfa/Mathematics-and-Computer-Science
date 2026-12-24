import ConditionalKolmogorov.PartialMachineBoundary

namespace ConditionalKolmogorov

abbrev PartialDecoder := Str → Str → Part Str

/-- UNCHECKED. Universality is a property of a partial-recursive
computer. Undefined computations remain undefined in this model. -/
structure PartialOptimalComputer where
  eval : PartialDecoder
  computable_eval : Partrec (Function.uncurry eval)
  simulate : ∀ d : PartialDecoder, Partrec (Function.uncurry d) → ∃ c : ℕ,
    ∀ p v b, b ∈ d p v → ∃ p' : Str, b ∈ eval p' v ∧ p'.length ≤ p.length+c

def partialC (run : PartialDecoder) (b v : Str) : ℕ :=
  sInf {n | ∃ p : Str, p.length = n ∧ b ∈ run p v}

theorem partialC_le {run : PartialDecoder} {b v p : Str} (h : b ∈ run p v) :
    partialC run b v ≤ p.length :=
  Nat.sInf_le ⟨p,rfl,h⟩

theorem partialC_program {run : PartialDecoder} {b v : Str} (h : ∃ p, b ∈ run p v) :
    ∃ p : Str, b ∈ run p v ∧ p.length = partialC run b v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨p',hlen,hout⟩ := Nat.sInf_mem
    (s := {n | ∃ p : Str, p.length = n ∧ b ∈ run p v}) ⟨p.length,p,rfl,hp⟩
  exact ⟨p',hout,hlen⟩

/-- UNCHECKED. Encode a total Option-valued decoder into partial
semantics. A reported none corresponds to an undefined output. -/
def optionPartial {α : Type*} (o : Option α) : Part α :=
  match o with
  | none => Part.none
  | some x => Part.some x

theorem mem_optionPartial {α : Type*} (a : α) (o : Option α) :
    a ∈ optionPartial o ↔ o = some a := by
  cases o <;> simp [optionPartial,eq_comm]

/-- UNCHECKED. The old semantic Option representation can be read off
classically from a partial value, without claiming total computability. -/
noncomputable def semanticOption {α : Type*} (p : Part α) : Option α := by
  classical
  exact if h : p.Dom then some (p.get h) else none

theorem semanticOption_eq_some {α : Type*} (p : Part α) (a : α) :
    semanticOption p = some a ↔ a ∈ p := by
  classical
  unfold semanticOption
  split
  · rename_i h
    constructor
    · intro he
      exact ⟨h,Option.some.inj he⟩
    · rintro ⟨ha,he⟩
      exact congrArg Option.some he
  · rename_i h
    constructor
    · simp
    · rintro ⟨ha,_⟩
      exact (h ha).elim

theorem partialC_semanticOption (run : PartialDecoder) (b v : Str) :
    partialC run b v = C (fun p v => semanticOption (run p v)) b v := by
  unfold partialC C
  simp only [semanticOption_eq_some]

/-- UNCHECKED. Uniform view translation for actual partial-recursive
optimal machines. Only the translator is required to be total. -/
theorem partialC_view_certificate (U : PartialOptimalComputer)
    (d : PartialDecoder) (hd : Partrec (Function.uncurry d)) :
    ∃ c : ℕ, ∀ p v b, b ∈ d p v → partialC U.eval b v ≤ p.length+c := by
  obtain ⟨c,hc⟩ := U.simulate d hd
  refine ⟨c,fun p v b h => ?_⟩
  obtain ⟨p',hp',hl⟩ := hc p v b h
  exact (partialC_le hp').trans hl

theorem partialC_le_of_translate (U V : PartialOptimalComputer)
    (translate : Str → Str) (ht : Computable translate) :
    ∃ c : ℕ, ∀ b v, (∃ p, b ∈ V.eval p (translate v)) →
      partialC U.eval b v ≤ partialC V.eval b (translate v)+c := by
  let d : PartialDecoder := fun p v => V.eval p (translate v)
  have hmap : Computable (fun r : Str × Str => (r.1,translate r.2)) :=
    Computable.fst.pair (ht.comp Computable.snd)
  have hd : Partrec (Function.uncurry d) := V.computable_eval.comp hmap
  obtain ⟨c,hc⟩ := partialC_view_certificate U d hd
  refine ⟨c,fun b v hb => ?_⟩
  obtain ⟨p,hp,hplen⟩ := partialC_program hb
  simpa [hplen] using hc p v b hp

end ConditionalKolmogorov
