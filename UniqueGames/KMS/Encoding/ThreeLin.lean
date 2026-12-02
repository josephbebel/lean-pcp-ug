import UniqueGames.DKKMS.Statements
import UniqueGames.KMS.Grassmann.Agreement
import PCP.BGHSV05.Spec.QueryCircuitComposition

/-!
# Bit encoding of 3-Lin source instances

The source of the reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and
Grassmann Graphs*, is a finite 3-Lin instance: each equation lists three variables and one
right-hand-side bit. This file encodes an instance on `Fin n` variables and `Fin m` equations as
a table of `m` records, each the characteristic vector of the equation's variable set followed by
its right-hand side (via `boolF2Equiv : Bool ≃ F2`). The fixed-width bit string of a table is
the binary expansion, of width `m * (n + 1)`, of its index in an enumeration of all tables
(`CanonicalBitEncoding`).

The decoders check that every variable set has exactly three elements and, for bundled sources,
that the instance is regular; they return `none` otherwise. The main results are the round trips
`threeLinDecode_encode`, `decodeBundledThreeLin_encode` and `decodeBundledThreeLinBits_encode`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace SourceEncoding

open DKKMS

open Classical
open PCP.BGHSV05 Boolean

/-! ## Finite source-table types -/

/-- The bits used to encode one `3`-Lin equation. -/
abbrev ThreeLinEquationCode (n : ℕ) := (Fin n → Bool) × Bool

/-- The code of a source table with `n` variables and `m` equations: one equation code per
equation. -/
abbrev ThreeLinTableCode (n m : ℕ) := Fin m → ThreeLinEquationCode n

/-- The code of a source table together with its two sizes `n` and `m`. -/
abbrev BundledThreeLinCode := Σ n : ℕ, Σ m : ℕ, ThreeLinTableCode n m

/-- The number of bits in the code of a source table: `m` records of `n + 1` bits each. -/
def threeLinTableBitCount (n m : ℕ) : ℕ :=
  m * (n + 1)

theorem card_threeLinEquationCode (n : ℕ) :
    Fintype.card (ThreeLinEquationCode n) = 2 ^ (n + 1) := by
  simp [ThreeLinEquationCode, Fintype.card_prod, pow_succ]

theorem card_threeLinTableCode (n m : ℕ) :
    Fintype.card (ThreeLinTableCode n m) = 2 ^ threeLinTableBitCount n m := by
  rw [Fintype.card_fun, Fintype.card_fin, card_threeLinEquationCode]
  calc
    (2 ^ (n + 1)) ^ m = 2 ^ ((n + 1) * m) := (pow_mul 2 (n + 1) m).symm
    _ = 2 ^ threeLinTableBitCount n m := by
      dsimp [threeLinTableBitCount]
      rw [Nat.mul_comm]

/-! ## Finite-set bit representation -/

/-- The characteristic Boolean vector of a finite subset of `Fin n`. -/
def finsetBits {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ s)

/-- Decode a Boolean vector as the finite set of coordinates carrying `true`. -/
def bitsFinset {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = true)

@[simp] theorem mem_bitsFinset_iff {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    i ∈ bitsFinset b ↔ b i = true := by
  simp [bitsFinset]

@[simp] theorem bitsFinset_finsetBits {n : ℕ} (s : Finset (Fin n)) :
    bitsFinset (finsetBits s) = s := by
  ext i
  simp [bitsFinset, finsetBits]

/-! ## Equation records -/

/-- One source equation encoded as variable-membership bits and a Boolean right-hand side. -/
def threeLinEquationEncode {n m : ℕ}
    (inst : ThreeLin (Fin n) (Fin m)) (e : Fin m) : ThreeLinEquationCode n :=
  (finsetBits (inst.vars e), boolF2Equiv.symm (inst.rhs e))

/-- Decode one equation record, before checking that its variable set has size three. -/
def threeLinEquationDecode {n : ℕ}
    (code : (Fin n → Bool) × Bool) : Finset (Fin n) × F2 :=
  (bitsFinset code.1, boolF2Equiv code.2)

@[simp] theorem threeLinEquationDecode_encode {n m : ℕ}
    (inst : ThreeLin (Fin n) (Fin m)) (e : Fin m) :
    threeLinEquationDecode (threeLinEquationEncode inst e) =
      (inst.vars e, inst.rhs e) := by
  simp [threeLinEquationDecode, threeLinEquationEncode]

theorem threeLinEquationDecode_card_vars {n m : ℕ}
    (inst : ThreeLin (Fin n) (Fin m)) (e : Fin m) :
    (threeLinEquationDecode (threeLinEquationEncode inst e)).1.card = 3 := by
  rw [threeLinEquationDecode_encode]
  exact inst.card_vars e

/-! ## Whole finite source tables -/

/-- Encode every equation of a source instance on `Fin n` variables and `Fin m` equations. -/
def threeLinEncode {n m : ℕ} (inst : ThreeLin (Fin n) (Fin m)) :
    ThreeLinTableCode n m :=
  fun e => threeLinEquationEncode inst e

/-- Decode a source table, given that every decoded equation has exactly three variables. -/
def threeLinDecode {n m : ℕ}
    (code : ThreeLinTableCode n m)
    (hcard : ∀ e, (bitsFinset (code e).1).card = 3) :
    ThreeLin (Fin n) (Fin m) where
  vars := fun e => bitsFinset (code e).1
  card_vars := hcard
  rhs := fun e => boolF2Equiv (code e).2

theorem threeLinDecode_encode {n m : ℕ}
    (inst : ThreeLin (Fin n) (Fin m)) :
    threeLinDecode (threeLinEncode inst)
      (fun e => threeLinEquationDecode_card_vars inst e) = inst := by
  cases inst with
  | mk vars card_vars rhs =>
      simp [threeLinDecode, threeLinEncode, threeLinEquationEncode,
        bitsFinset_finsetBits]

/-! ## Bundled regular sources -/

/-- Encode the table of a bundled regular source instance, together with its sizes. -/
def encodeBundledThreeLin (I : BundledThreeLin) : BundledThreeLinCode :=
  ⟨I.n, I.m, threeLinEncode I.inst⟩

/-- Decode a source code, returning `none` unless every equation has exactly three variables and
the decoded instance is regular. -/
def decodeBundledThreeLin (code : BundledThreeLinCode) : Option BundledThreeLin :=
  if hcard : ∀ e, (bitsFinset (code.2.2 e).1).card = 3 then
    let inst := threeLinDecode code.2.2 hcard
    if hreg : inst.IsRegular then
      some { n := code.1, m := code.2.1, inst := inst, regular := hreg }
    else none
  else none

/-! ## Fixed-width source bitstrings -/

/-- The canonical bit encoding of source tables with `n` variables and `m` equations: a table
is written as the binary expansion of its index under `Fintype.equivFin`. The width
`threeLinTableBitCount n m` is exactly the base-2 logarithm of the number of tables. -/
def canonicalThreeLinTableEncoding (n m : ℕ) :
    CanonicalBitEncoding (ThreeLinTableCode n m) where
  bits := threeLinTableBitCount n m
  fits := by
    rw [card_threeLinTableCode]
  default := fun _ => (fun _ => false, false)

@[simp] theorem canonicalThreeLinTableEncoding_decode_encode
    (n m : ℕ) (code : ThreeLinTableCode n m) :
    (canonicalThreeLinTableEncoding n m).decode
        ((canonicalThreeLinTableEncoding n m).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- The fixed-width bit string of a bundled regular source. -/
def encodeBundledThreeLinBits (I : BundledThreeLin) :
    Fin (threeLinTableBitCount I.n I.m) → Bool :=
  (canonicalThreeLinTableEncoding I.n I.m).encode (threeLinEncode I.inst)

/-- Decode a fixed-width source bit string, through `decodeBundledThreeLin`. -/
def decodeBundledThreeLinBits (n m : ℕ)
    (bits : Fin (threeLinTableBitCount n m) → Bool) : Option BundledThreeLin :=
  decodeBundledThreeLin
    ⟨n, m, (canonicalThreeLinTableEncoding n m).decode bits⟩

theorem decodeBundledThreeLin_encode (I : BundledThreeLin) :
    decodeBundledThreeLin (encodeBundledThreeLin I) = some I := by
  have hcard : ∀ e : Fin I.m,
      (bitsFinset ((threeLinEncode I.inst) e).1).card = 3 := by
    intro e
    simpa [threeLinEquationDecode, threeLinEncode, threeLinEquationEncode] using
      threeLinEquationDecode_card_vars I.inst e
  unfold decodeBundledThreeLin
  dsimp [encodeBundledThreeLin]
  by_cases hcard' : ∀ e : Fin I.m,
      (bitsFinset ((threeLinEncode I.inst) e).1).card = 3
  · have hinst' : threeLinDecode (threeLinEncode I.inst) hcard' = I.inst := by
      convert threeLinDecode_encode I.inst using 1
    simp [hcard', hinst']
    exact I.regular
  · exact (hcard' hcard).elim

/-- Decoding the fixed-width bit string of a bundled regular source returns that source. -/
theorem decodeBundledThreeLinBits_encode (I : BundledThreeLin) :
    decodeBundledThreeLinBits I.n I.m (encodeBundledThreeLinBits I) = some I := by
  unfold decodeBundledThreeLinBits encodeBundledThreeLinBits
  rw [canonicalThreeLinTableEncoding_decode_encode]
  simpa [encodeBundledThreeLin] using decodeBundledThreeLin_encode I

end SourceEncoding
end UniqueGames.KMS
