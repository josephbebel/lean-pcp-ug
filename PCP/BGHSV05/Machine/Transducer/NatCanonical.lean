import PCP.BGHSV05.Machine.Transducer.Circuit

/-!
# Canonical numeral payloads

`Computability.encodeNat` writes a natural number as a little-endian bit list with no trailing
`false` (the most significant bit, which sits at the end of the list, is always `true`).
`Computability.decodeNat` is a left inverse of it, but it is not injective: it accepts a payload
with trailing zeros and normalises it.

This file characterises the payloads that survive the decode/encode round trip, the *canonical*
ones: exactly the empty list (which codes `0`) and the lists ending in `true`.
-/

namespace PCP.BGHSV05
section

open Computability

/-- `encodePosNum` never emits a trailing `false`: its last bit is always `true`. -/
theorem encodePosNum_getLast? (n : PosNum) : (encodePosNum n).getLast? = some true := by
  induction n with
  | one => rfl
  | bit0 m hm =>
    show (false :: encodePosNum m).getLast? = some true
    cases h : encodePosNum m with
    | nil => exact absurd h (encodePosNum_nonempty m)
    | cons b t =>
      rw [List.getLast?_cons_cons, ← h]
      exact hm
  | bit1 m hm =>
    show (true :: encodePosNum m).getLast? = some true
    cases h : encodePosNum m with
    | nil => exact absurd h (encodePosNum_nonempty m)
    | cons b t =>
      rw [List.getLast?_cons_cons, ← h]
      exact hm

/-- A payload ending in `true` is reproduced exactly by decoding then re-encoding it. -/
theorem encodePosNum_decodePosNum (l : List Bool) (h : l.getLast? = some true) :
    encodePosNum (decodePosNum l) = l := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    match t, ih with
    | [], _ =>
      cases b with
      | false => simp at h
      | true => rfl
    | c :: t', ih =>
      rw [List.getLast?_cons_cons] at h
      cases b with
      | false =>
        show false :: encodePosNum (decodePosNum (c :: t')) = _
        rw [ih h]
      | true =>
        show encodePosNum (ite ((c :: t') = []) PosNum.one
          (PosNum.bit1 (decodePosNum (c :: t')))) = _
        rw [ite_eq_right (List.cons_ne_nil _ _)]
        show true :: encodePosNum (decodePosNum (c :: t')) = _
        rw [ih h]

/-- The `Num`-level characterisation of canonical payloads. -/
theorem encodeNum_decodeNum_eq_iff (q : List Bool) :
    encodeNum (decodeNum q) = q ↔ (q = [] ∨ q.getLast? = some true) := by
  constructor
  · intro h
    by_cases hq : q = []
    · exact Or.inl hq
    · refine Or.inr ?_
      rw [decodeNum, ite_eq_right hq] at h
      rw [PosNum.cast_to_num] at h
      rw [← h]
      exact encodePosNum_getLast? _
  · rintro (rfl | h)
    · rfl
    · have hq : q ≠ [] := by
        rintro rfl
        simp at h
      rw [decodeNum, ite_eq_right hq, PosNum.cast_to_num]
      exact encodePosNum_decodePosNum q h

/-- A payload is canonical exactly when it is empty or ends in `true`.

`Computability.decodeNat` normalises away trailing `false` bits, so the decode/encode round trip
is the identity precisely on the payloads `encodeNat` itself can produce: the empty list (coding
`0`) and the lists whose last bit is `true`. -/
theorem encodeNat_decodeNat_eq_iff (q : List Bool) :
    encodeNat (decodeNat q) = q ↔ (q = [] ∨ q.getLast? = some true) := by
  rw [← encodeNum_decodeNum_eq_iff]
  unfold encodeNat decodeNat
  rw [Num.of_to_nat]

end
end PCP.BGHSV05
