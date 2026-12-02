import UniqueGames.KMS.Raw.EncodedMap

/-!
# Successful parses of the reduction's input are canonical encodings

The encoded Khot–Minzer–Safra (KMS) reduction map reads its Boolean input as two unary numbers
`n`, `m` followed by a self-delimiting source word, with nothing left over
(`rawSourceThinDecodeInput`).  This file proves that the parse succeeds with result
`(n, m, source)` exactly when the input is
`universalUnaryNat n ++ universalUnaryNat m ++ universalEncodeWord source`
(`rawSourceThinDecodeInput_eq_some_iff`), and computes the length of such an input.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open PCP.BGHSV05

noncomputable section

theorem universalDecodeUnary_eq_some_iff {bits : List Bool} {n : ℕ}
    {rest : List Bool} :
    universalDecodeUnary bits = some (n, rest) ↔
      bits = universalUnaryNat n ++ rest := by
  constructor
  · intro h
    induction bits generalizing n rest with
    | nil => simp [universalDecodeUnary] at h
    | cons bit bits ih =>
        cases bit with
        | false =>
            simp only [universalDecodeUnary] at h
            have hpair : (0, bits) = (n, rest) := Option.some.inj h
            cases hpair
            simp [universalUnaryNat]
        | true =>
            cases hdecode : universalDecodeUnary bits with
            | none => simp [universalDecodeUnary, hdecode] at h
            | some p =>
                obtain ⟨n', tail⟩ := p
                have hpair : some (n' + 1, tail) = some (n, rest) := by
                  simpa [universalDecodeUnary, hdecode] using h
                have htail := ih (n := n') (rest := tail) hdecode
                cases Option.some.inj hpair
                rw [htail]
                simp [universalUnaryNat, List.replicate_succ, List.append_assoc]
  · intro h
    subst bits
    exact universalDecodeUnary_unaryNat n rest

theorem universalDecodeWord_eq_some_iff {bits : List Bool} {word rest : List Bool} :
    universalDecodeWord bits = some (word, rest) ↔
      bits = universalEncodeWord word ++ rest := by
  constructor
  · intro h
    unfold universalDecodeWord at h
    cases hdecode : universalDecodeUnary bits with
    | none => simp [hdecode] at h
    | some p =>
        obtain ⟨length, tail⟩ := p
        by_cases hlength : length ≤ tail.length
        ·
            have hpair : (tail.take length, tail.drop length) = (word, rest) :=
              Option.some.inj (by
                simpa [hdecode, hlength] using h)
            have htake : tail.take length = word := congrArg Prod.fst hpair
            have hdrop : tail.drop length = rest := congrArg Prod.snd hpair
            have hlen : length = word.length := by
              have htake_len : (tail.take length).length = length := by
                rw [List.length_take]
                simp [hlength]
              simpa [htake] using htake_len.symm
            have htail : tail = word ++ rest := by
              rw [← htake, ← hdrop]
              exact (List.take_append_drop length tail).symm
            calc
              bits = universalUnaryNat length ++ tail :=
                universalDecodeUnary_eq_some_iff.mp hdecode
              _ = universalUnaryNat word.length ++ (word ++ rest) := by
                rw [hlen, htail]
              _ = universalEncodeWord word ++ rest := by
                simp [universalEncodeWord, List.append_assoc]
        · simp [hdecode, hlength] at h
  · intro h
    subst bits
    exact universalDecodeWord_encode word rest

/-- The input parses as `(n, m, source)` iff it is the canonical encoding
`universalUnaryNat n ++ universalUnaryNat m ++ universalEncodeWord source`. -/
theorem rawSourceThinDecodeInput_eq_some_iff {input : List Bool}
    {n m : ℕ} {source : List Bool} :
    rawSourceThinDecodeInput input = some (n, m, source) ↔
      input = universalUnaryNat n ++ universalUnaryNat m ++
        universalEncodeWord source := by
  constructor
  · intro h
    simp only [rawSourceThinDecodeInput] at h
    cases hN : universalDecodeUnary input with
    | none => simp [hN] at h
    | some p =>
        obtain ⟨n', restN⟩ := p
        simp only [hN] at h
        cases hM : universalDecodeUnary restN with
        | none => simp [hM] at h
        | some q =>
            obtain ⟨m', restM⟩ := q
            simp only [hM] at h
            cases hword : universalDecodeWord restM with
            | none => simp [hword] at h
            | some r =>
                obtain ⟨source', tail⟩ := r
                cases tail with
                | nil =>
                    have htriple : (n', m', source') = (n, m, source) := by
                      apply Option.some.inj
                      simpa only [hword] using h
                    cases htriple
                    have hinput : input = universalUnaryNat n ++ restN :=
                      universalDecodeUnary_eq_some_iff.mp hN
                    have hrestN : restN = universalUnaryNat m ++ restM :=
                      universalDecodeUnary_eq_some_iff.mp hM
                    have hrestM : restM = universalEncodeWord source := by
                      simpa using (universalDecodeWord_eq_some_iff.mp hword)
                    rw [hinput, hrestN, hrestM]
                    simp [List.append_assoc]
                | cons bit tail =>
                    simp [hword] at h
  · intro h
    subst input
    simp only [rawSourceThinDecodeInput]
    rw [show universalUnaryNat n ++ universalUnaryNat m ++ universalEncodeWord source =
      universalUnaryNat n ++ (universalUnaryNat m ++ universalEncodeWord source) by
      simp [List.append_assoc]]
    simp only [universalDecodeUnary_unaryNat]
    cases hword : universalDecodeWord (universalEncodeWord source) with
    | none =>
        have henc : universalDecodeWord (universalEncodeWord source) = some (source, []) := by
          simpa using (universalDecodeWord_encode source [])
        rw [hword] at henc
        cases henc
    | some p =>
        obtain ⟨source', tail⟩ := p
        have henc : universalDecodeWord (universalEncodeWord source) = some (source, []) := by
          simpa using (universalDecodeWord_encode source [])
        rw [hword] at henc
        have hp : (source', tail) = (source, []) := Option.some.inj henc
        cases hp
        rfl

/-- An input that parses as `(n, m, source)` has length
`(n + 1) + (m + 1) + (|source| + 1) + |source|`. -/
theorem rawSourceThinDecodeInput_success_length
    {input : List Bool} {n m : ℕ} {source : List Bool}
    (h : rawSourceThinDecodeInput input = some (n, m, source)) :
    input.length = (n + 1) + (m + 1) + (source.length + 1) + source.length := by
  rw [rawSourceThinDecodeInput_eq_some_iff.mp h]
  simp [universalUnaryNat, universalEncodeWord, List.length_append, Nat.add_assoc]
  omega

end
end ComputationalEncoding
end UniqueGames.KMS
