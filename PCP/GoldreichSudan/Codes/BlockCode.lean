import PCP.GoldreichSudan.Basic

/-!
# Block codes

The Friedl–Sudan (FS) code of Goldreich–Sudan encodes a message of field symbols as a word of
blocks: one block of `ell` field elements per line. `PCP.GoldreichSudan.Code` uses one alphabet for
both message and word, so this file introduces `BlockCode`, whose messages are field symbols and
whose word symbols are blocks in `Sym F ell`, with block linearity and local testability
(a tester query reads a whole block). Flattening the word into field symbols instead would change
the number of queries of a tester.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

universe u

/-! ### Block codes with distinct message and block alphabets -/

/-- A block code: messages are `k` field symbols and codewords are `n` blocks of length `ell`.
The truncated FS map `P_{m,d} → (F^{d+1})^n`, after a choice of coefficient basis for `P_{m,d}`,
has this type. -/
structure BlockCode (F : Type u) (ell k n : ℕ) where
  /-- The encoding map from field-symbol messages to block words. -/
  encode : (Fin k → F) → (Fin n → Sym F ell)

namespace BlockCode

variable {F : Type u} {ell k n : ℕ}

/-- The set of block words produced by a block code. -/
def codewords (C : BlockCode F ell k n) : Set (Fin n → Sym F ell) :=
  Set.range C.encode

/-! ### Linearity -/

/-- `F`-linearity of a block code, with the message and output alphabets kept distinct. -/
def IsBlockLinearCode [Field F] (C : BlockCode F ell k n) : Prop :=
  ∀ (a b : F) (p q : Fin k → F),
    C.encode (a • p + b • q) = a • C.encode p + b • C.encode q

/-! ### Local testability with block queries -/

/-- Local testability for a block code.  The tester queries positions in the `n`-block word, so
one query returns an entire `Sym F ell` symbol, as in GS §3.2. -/
def LocallyTestable [Fintype F] [DecidableEq F] (C : BlockCode F ell k n)
    (queryCount : ℕ) : Prop :=
  ∃ (Rand : Type u) (_ : Fintype Rand) (c : ℝ), 0 < c ∧
    Nonempty (CodewordTester (Sym F ell) C.codewords queryCount Rand (fun ε => c * ε))

end BlockCode

end
end
end PCP.GoldreichSudan
