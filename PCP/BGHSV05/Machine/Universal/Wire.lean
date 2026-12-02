import Mathlib.Data.Nat.Basic

/-! Self-delimiting unary numbers and Boolean words for the BGHSV universal input format. -/

namespace PCP.BGHSV05

/-! ### Self-delimiting binary fields -/

/-- The unary code of `n`: `n` copies of `true` followed by a terminating `false`. -/
def universalUnaryNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Decodes a unary prefix: counts leading `true`s up to the first `false` and returns the count
together with the remaining bits; `none` if no `false` occurs. -/
def universalDecodeUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match universalDecodeUnary rest with
      | none => none
      | some (n, tail) => some (n + 1, tail)

theorem universalDecodeUnary_unaryNat (n : ℕ) (rest : List Bool) :
    universalDecodeUnary (universalUnaryNat n ++ rest) = some (n, rest) := by
  induction n generalizing rest with
  | zero => simp [universalUnaryNat, universalDecodeUnary]
  | succ n ih =>
      simp only [universalUnaryNat, List.replicate_succ, List.cons_append,
        universalDecodeUnary]
      have h := ih rest
      dsimp [universalUnaryNat] at h
      have h' : universalDecodeUnary (List.replicate n true ++ false :: rest) =
          some (n, rest) := by
        simpa using h
      rw [h]

/-- The self-delimiting encoding of a bit word: its length in unary, then the word itself. -/
def universalEncodeWord (w : List Bool) : List Bool :=
  universalUnaryNat w.length ++ w

/-- Decodes a word written by `universalEncodeWord`, returning it with the remaining bits;
`none` if the length prefix is malformed or exceeds the available bits. -/
def universalDecodeWord (bits : List Bool) : Option (List Bool × List Bool) :=
  match universalDecodeUnary bits with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

theorem universalDecodeWord_encode (w rest : List Bool) :
    universalDecodeWord (universalEncodeWord w ++ rest) = some (w, rest) := by
  unfold universalDecodeWord universalEncodeWord
  have h := universalDecodeUnary_unaryNat w.length (w ++ rest)
  dsimp [universalUnaryNat] at h
  have h' : universalDecodeUnary (List.replicate w.length true ++ false :: (w ++ rest)) =
      some (w.length, w ++ rest) := by
    simpa using h
  have hassoc : universalUnaryNat w.length ++ w ++ rest =
      universalUnaryNat w.length ++ (w ++ rest) := by
    simp [List.append_assoc]
  rw [hassoc, universalDecodeUnary_unaryNat]
  simp

end PCP.BGHSV05
