import UniqueGames.KMS.Encoding.Source
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

namespace UniqueGames.KMS.ComputationalEncoding

open PCP.BGHSV05 Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Read three unary prefixes and return the declared dimensions and remaining payload.
The flag checks termination of each prefix and exact agreement with the payload length. -/
def frontierSourceParse (bits : List Bool) : Bool × ℕ × ℕ × List Bool :=
  let n := bits.idxOf false
  let rest := bits.drop (n + 1)
  let m := rest.idxOf false
  let body := rest.drop (m + 1)
  let len := body.idxOf false
  let payload := body.drop (len + 1)
  (decide (n < bits.length) && decide (m < rest.length) &&
    decide (len < body.length) && decide (len = payload.length), n, m, payload)

theorem frontierSourceParse_computableInPolyTime :
    ComputableInPolyTime frontierSourceParse encBits
      (encPair encBool (encPair encUnary (encPair encUnary encBits))) := by
  have input := id' (encIn := encBits)
  have hn := idxOfWithInput bitsToList (const false)
  have hrest := bitsDropWithInput input (unary_add' hn (const 1))
  have hm := (idxOfWithInput bitsToList (const false)).comp hrest
  have hbody := bitsDropWithInput hrest (unary_add' hm (const 1))
  have hlen := (idxOfWithInput bitsToList (const false)).comp hbody
  have hp := bitsDropWithInput hbody (unary_add' hlen (const 1))
  have hflag := bool_and'
    (bool_and' (bool_and' (unary_lt' hn length_bits) (unary_lt' hm (length_bits.comp hrest)))
      (unary_lt' hlen (length_bits.comp hbody)))
    (unary_eq' hlen (length_bits.comp hp))
  apply (hflag.prod (hn.prod (hm.prod hp))).of_enc_eq
  intro bits
  simp only [frontierSourceParse, Function.comp_def]

theorem universalDecodeUnary_eq_idxOf (bits : List Bool) :
    universalDecodeUnary bits =
      if bits.idxOf false < bits.length then
        some (bits.idxOf false, bits.drop (bits.idxOf false + 1)) else none := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [universalDecodeUnary]
    | true =>
      by_cases h : bs.idxOf false < bs.length <;> simp [universalDecodeUnary, ih, h]

theorem rawSourceThinDecodeInput_eq_frontier (bits : List Bool) :
    rawSourceThinDecodeInput bits =
      if (frontierSourceParse bits).1 then some (frontierSourceParse bits).2 else none := by
  let n := bits.idxOf false
  let rest := bits.drop (n + 1)
  let m := rest.idxOf false
  let body := rest.drop (m + 1)
  let len := body.idxOf false
  let payload := body.drop (len + 1)
  rw [rawSourceThinDecodeInput]
  dsimp only
  rw [universalDecodeUnary_eq_idxOf bits]
  change (match (if n < bits.length then some (n, rest) else none) with
    | none => none
    | some (n', rest') =>
      match universalDecodeUnary rest' with
      | none => none
      | some (m', body') =>
        match universalDecodeWord body' with
        | some (source, []) => some (n', m', source)
        | _ => none) =
    if (decide (n < bits.length) && decide (m < rest.length) &&
      decide (len < body.length) && decide (len = payload.length)) then some (n, m, payload) else none
  by_cases hn : n < bits.length
  · simp only [if_pos hn, universalDecodeUnary_eq_idxOf rest]
    change (match (if m < rest.length then some (m, body) else none) with
      | none => none
      | some (m', body') =>
        match universalDecodeWord body' with
        | some (source, []) => some (n, m', source)
        | _ => none) = _
    by_cases hm : m < rest.length
    · simp only [if_pos hm, universalDecodeWord, universalDecodeUnary_eq_idxOf body]
      change (match (match (if len < body.length then some (len, payload) else none) with
        | none => none
        | some (k, p) => if k ≤ p.length then some (p.take k, p.drop k) else none) with
        | some (source, []) => some (n, m, source)
        | _ => none) = _
      by_cases hl : len < body.length
      · by_cases he : len = payload.length
        · simp [hn, hm, he, he ▸ hl]
        · by_cases hle : len ≤ payload.length
          · have hne : payload.drop len ≠ [] := by
              intro hnil
              have hzero := congrArg List.length hnil
              simp only [List.length_drop, List.length_nil] at hzero
              omega
            cases hdrop : payload.drop len with
            | nil => exact (hne hdrop).elim
            | cons b bs =>
              simp [hn, hm, hl, he, hle, hdrop]
          · simp [hn, hm, hl, he, hle]
      · simp [hn, hm, hl]
    · simp [hn, hm]
  · simp [hn]

end UniqueGames.KMS.ComputationalEncoding
