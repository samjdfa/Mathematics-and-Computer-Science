import ConditionalKolmogorov.Model

namespace ConditionalKolmogorov

/-- UNCHECKED. An entry `some b` is supplied by a decoded record. An entry
`none` consumes the next literal bit. A valid program must exhaust its payload. -/
def decodeMasked : List (Option Bool) → Str → Option Str
  | [], [] => some []
  | [], _ :: _ => none
  | some b :: mask, payload => (decodeMasked mask payload).map (List.cons b)
  | none :: _, [] => none
  | none :: mask, b :: payload => (decodeMasked mask payload).map (List.cons b)

def unknownCount : List (Option Bool) → ℕ
  | [] => 0
  | none :: mask => unknownCount mask + 1
  | some _ :: mask => unknownCount mask

/-- Literal payload for the positions omitted by the record decoder. -/
def maskedPayload : List (Option Bool) → Str → Str
  | [], _ => []
  | _ :: _, [] => []
  | none :: mask, b :: xs => b :: maskedPayload mask xs
  | some _ :: mask, _ :: xs => maskedPayload mask xs

def MaskAgrees : List (Option Bool) → Str → Prop
  | [], [] => True
  | none :: mask, _ :: xs => MaskAgrees mask xs
  | some b :: mask, a :: xs => b = a ∧ MaskAgrees mask xs
  | _, _ => False

/-- UNCHECKED. The decoder reconstructs every consistent target, using
exactly the unrecorded bits as literal payload (lem:flat). -/
theorem decodeMasked_correct {mask : List (Option Bool)} {target : Str}
    (h : MaskAgrees mask target) :
    decodeMasked mask (maskedPayload mask target) = some target ∧
      (maskedPayload mask target).length = unknownCount mask := by
  induction mask generalizing target with
  | nil =>
      cases target with
      | nil => simp [decodeMasked, maskedPayload, unknownCount]
      | cons a xs => exact False.elim h
  | cons ob mask ih =>
      cases target with
      | nil => cases ob <;> exact False.elim h
      | cons a xs =>
          cases ob with
          | none =>
              obtain ⟨hd, hl⟩ := ih h
              simp [maskedPayload, decodeMasked, unknownCount, hd, hl]
          | some b =>
              obtain ⟨rfl, hxs⟩ := h
              obtain ⟨hd, hl⟩ := ih hxs
              simp [maskedPayload, decodeMasked, unknownCount, hd, hl]

end ConditionalKolmogorov
