import PCP.BGHSV04.Bundle.Physical.Verifier
import PCP.BGHSV04.Binary.SymbolLift

/-!
# The per-position error-correcting-code block for bundled physical proofs

In Section 8.3 of the paper, each physical proof position holds one whole bundled field symbol,
followed by the Spielman codeword of its Boolean coordinates. This file defines that augmented
binary proof (`bundledPhysicalAlgebraicEccProof`) and the binary verifier that reads it
(`bundledPhysicalAlgebraicEccVerifier`), and shows that the binary verifier accepts the augmented
honest proof exactly when the bundled physical verifier accepts the honest symbol proof. The
queries are those of the bundled physical verifier; only the proof table changes.
-/

namespace PCP.BGHSV04
section

open PCP
open Codes.Spielman

noncomputable section

/-! ### Normalizing the empty input split

The symbol and binary transformations of `PCP.BGHSV04.Binary.SymbolLift` and
`PCP.BGHSV04.Binary.ECC` write the combined oracle length as `0 + proofLen` when there is no
Boolean input. The physical bundled verifier has no Boolean input, so the definitions below
cast its query table along `0 + proofLen = proofLen`, preserving acceptance. This is the
zero-input case of the paper's construction.
-/

/-- A query verifier on proofs of length `proofLen`, viewed as one on oracles of length
`0 + proofLen` by casting its query positions. -/
def zeroInputQueryVerifier
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand) :
    QueryPCPVerifier Unit (0 + proofLen) answerBits queryCount Rand where
  query := fun x R j =>
    Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query x R j)
  acceptLocal := V.acceptLocal
  validProof := fun x p =>
    V.validProof x (fun i => p (Fin.cast (Eq.symm (Nat.zero_add proofLen)) i))

theorem zeroInputQueryVerifier_accepts_empty_iff
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (R : Rand) :
    (zeroInputQueryVerifier V).accepts () (fun i : Fin (0 + proofLen) =>
      π (Fin.cast (Nat.zero_add proofLen) i)) R ↔
      V.accepts () π R := by
  unfold QueryPCPVerifier.accepts QueryPCPVerifier.localView
    zeroInputQueryVerifier
  change
    V.acceptLocal () R
      (fun i => π (Fin.cast (Nat.zero_add proofLen)
        (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R i)))) ↔
    V.acceptLocal () R (fun i => π (V.query () R i))
  have hview :
      (fun i => π (Fin.cast (Nat.zero_add proofLen)
        (Fin.cast (Eq.symm (Nat.zero_add proofLen)) (V.query () R i)))) =
      (fun i => π (V.query () R i)) := by
    funext i
    apply congrArg π
    apply Fin.ext
    rfl
  rw [hview]

/-- The symbol-to-bits lift (`symbolQueryLift`) of a zero-input query verifier, as a mixed
verifier with no Boolean input positions. -/
def zeroInputSymbolLift
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (hbits : 2 ≤ 2 ^ answerBits) :
    MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand :=
  symbolQueryLift (K := 0) (zeroInputQueryVerifier V) hbits

theorem zeroInputSymbolLift_accepts_iff
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Unit proofLen answerBits queryCount Rand)
    (hbits : 2 ≤ 2 ^ answerBits)
    (π : Fin proofLen → Fin answerBits → Bool) (R : Rand) :
    (zeroInputSymbolLift V hbits).accepts () (fun i : Fin 0 => Fin.elim0 i) π R ↔
      V.accepts () (fun p => Fin.ofBits (π p)) R := by
  rw [zeroInputSymbolLift, symbolQueryLift_accepts_iff]
  have hzero : (fun i : Fin 0 => boolSymbol hbits (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → Fin (2 ^ answerBits)) := by
    funext i
    exact Fin.elim0 i
  rw [hzero]
  rw [Fin.elim0_append]
  exact zeroInputQueryVerifier_accepts_empty_iff V
    (fun p => Fin.ofBits (π p)) R

/-! ### Augmented binary proof verifier -/

/-- The binary verifier with error-correcting-code blocks for a mixed verifier with no Boolean
input: it reads the augmented binary proof through `binaryProofQueryVerifier`, and its valid
proofs are the augmented proofs `augmentedBinaryProof answerBits proofLen π`. -/
def zeroInputBinaryEccVerifier
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (M : MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand)
    (hA : 0 < answerBits) :
    QueryPCPVerifier Unit (binaryProofLength answerBits proofLen) 1
      (binaryQueryCount answerBits queryCount) Rand where
  query := fun x R p =>
    let B := binaryProofQueryVerifier M hA
    Fin.cast (by omega) (B.query x R p)
  acceptLocal := fun x R answers =>
    (binaryProofQueryVerifier M hA).acceptLocal x R answers
  validProof := fun _ proof =>
    ∃ π : Fin proofLen → Fin answerBits → Bool,
      proof = augmentedBinaryProof answerBits proofLen π

theorem zeroInputBinaryEccVerifier_accepts_augmented_iff
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (M : MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand)
    (hA : 0 < answerBits)
    (π : Fin proofLen → Fin answerBits → Bool) (R : Rand) :
    (zeroInputBinaryEccVerifier M hA).accepts ()
        (augmentedBinaryProof answerBits proofLen π) R ↔
      M.accepts () (fun i : Fin 0 => Fin.elim0 i) π R := by
  let B := binaryProofQueryVerifier M hA
  let z₀ : Fin (0 + binaryProofLength answerBits proofLen) → Fin 2 :=
    fun p => (augmentedBinaryProof answerBits proofLen π) (Fin.cast (by omega) p)
  have hempty :
      (fun i : Fin 0 => eccBoolToFinTwo (Fin.elim0 i)) =
        (Fin.elim0 : Fin 0 → Fin 2) := by
    funext i
    exact Fin.elim0 i
  have happ : binaryAugmentedOracle (fun i : Fin 0 => Fin.elim0 i) π =
      (augmentedBinaryProof answerBits proofLen π) ∘
        Fin.cast (Nat.zero_add (binaryProofLength answerBits proofLen)) := by
    unfold binaryAugmentedOracle
    rw [hempty, Fin.elim0_append]
  have hz : z₀ = binaryAugmentedOracle (fun i : Fin 0 => Fin.elim0 i) π := by
    rw [happ]
    funext p
    apply congrArg (augmentedBinaryProof answerBits proofLen π)
    apply Fin.ext
    rfl
  change B.accepts () z₀ R ↔ _
  rw [hz]
  exact binaryProofQueryVerifier_accepts_augmented_iff M hA ()
    (fun i : Fin 0 => Fin.elim0 i) π R

/-! ### Local-distance transport across the normalized proof index -/

/-- A binary proof viewed as an oracle of length `0 + binaryProofLength answerBits proofLen`. -/
def zeroInputBinaryProof
    {proofLen answerBits : ℕ}
    (z : Fin (binaryProofLength answerBits proofLen) → Fin 2) :
    Fin (0 + binaryProofLength answerBits proofLen) → Fin 2 :=
  fun p => z (Fin.cast (by omega) p)

/-- The local distance to acceptance of `zeroInputBinaryEccVerifier M hA` on the binary proof
`z` at randomness `R`: the distance of the local view of `z` from the accepted local views. -/
def zeroInputBinaryLocalDistToAccept
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (M : MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand)
    (hA : 0 < answerBits)
    (z : Fin (binaryProofLength answerBits proofLen) → Fin 2) (R : Rand) : ℝ :=
  RobustLTC.distanceToCode
    {w | (zeroInputBinaryEccVerifier M hA).acceptLocal () R w}
    ((zeroInputBinaryEccVerifier M hA).localView () z R)

theorem zeroInputBinaryLocalDistToAccept_eq_binary
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (M : MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand)
    (hA : 0 < answerBits)
    (z : Fin (binaryProofLength answerBits proofLen) → Fin 2) (R : Rand) :
    zeroInputBinaryLocalDistToAccept M hA z R =
      binaryLocalDistToAccept M hA () (zeroInputBinaryProof z) R := by
  rfl

theorem zeroInputBinaryLocalDistToAccept_ge_factor_mul_mixed
    {Rand : Type*} [Fintype Rand]
    {proofLen answerBits queryCount : ℕ}
    (M : MixedQueryPCPVerifier Unit 0 proofLen answerBits queryCount Rand)
    (hA : 0 < answerBits) (hQ : 0 < queryCount)
    (z : Fin (binaryProofLength answerBits proofLen) → Fin 2) (R : Rand) :
    spielmanRobustFactor answerBits *
        MixedQueryPCPVerifier.localDistToAccept M ()
          (binaryDecodedLocalViewNearest M hA () (zeroInputBinaryProof z) R) R ≤
      zeroInputBinaryLocalDistToAccept M hA z R := by
  rw [zeroInputBinaryLocalDistToAccept_eq_binary]
  exact binaryLocalDistToAccept_ge_factor_mul_mixed M hA hQ ()
    (zeroInputBinaryProof z) R

/-! ### The bundled physical symbol and its ECC block -/

/-- The honest bundled physical proof written in bits: at each position, the `bundleBits`
binary digits of the encoded bundle of `assignment` and `constraint`. -/
def bundledPhysicalAlgebraicBitProof
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool :=
  fun p => symbolBits (bundledPhysicalBinaryProof hcard (n + 1) assignment constraint p)

theorem bundledPhysicalAlgebraicBitProof_ofBits
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (p : Fin (bundledProofLength F (n + 1))) :
    Fin.ofBits (bundledPhysicalAlgebraicBitProof hcard assignment constraint p) =
      bundledPhysicalBinaryProof hcard (n + 1) assignment constraint p := by
  exact ofBits_symbolBits _

/-- The honest augmented binary proof: the bits of each bundled physical symbol followed by
their Spielman codeword. -/
def bundledPhysicalAlgebraicEccProof
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    Fin (binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2 :=
  augmentedBinaryProof bundleBits (bundledProofLength F (n + 1))
    (bundledPhysicalAlgebraicBitProof hcard assignment constraint)

theorem bundledPhysicalAlgebraicEccProof_originalBit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (p : Fin (bundledProofLength F (n + 1))) (b : Fin bundleBits) :
    eccFinTwoToBool
        (bundledPhysicalAlgebraicEccProof hcard assignment constraint
          (originalBitPosition bundleBits (bundledProofLength F (n + 1)) p b)) =
      bundledPhysicalAlgebraicBitProof hcard assignment constraint p b := by
  exact augmentedBinaryProof_originalBit bundleBits
    (bundledProofLength F (n + 1))
    (bundledPhysicalAlgebraicBitProof hcard assignment constraint) p b

theorem bundledPhysicalAlgebraicEccProof_encodedBit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l n bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (p : Fin (bundledProofLength F (n + 1)))
    (b : Fin (eccBlockLength bundleBits)) :
    eccFinTwoToBool
        (bundledPhysicalAlgebraicEccProof hcard assignment constraint
          (encodedBitPosition bundleBits (bundledProofLength F (n + 1)) p b)) =
      spielmanECCFamily.encode bundleBits
        (bundledPhysicalAlgebraicBitProof hcard assignment constraint p) b := by
  exact augmentedBinaryProof_encodedBit bundleBits
    (bundledProofLength F (n + 1))
    (bundledPhysicalAlgebraicBitProof hcard assignment constraint) p b

/-- The binary bundled physical verifier with error-correcting-code blocks: the bundled physical
algebraic verifier, lifted to bits and then to the augmented binary proof. -/
def bundledPhysicalAlgebraicEccVerifier
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    QueryPCPVerifier Unit
      (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
      (binaryQueryCount bundleBits (bundledPhysicalAlgebraicQueryCount F h))
      (AlgebraicTestRandom F Y l n h pivot) :=
  zeroInputBinaryEccVerifier
    (zeroInputSymbolLift
      (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint) hbits) hA

theorem bundledPhysicalAlgebraicEccVerifier_validProof
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    (bundledPhysicalAlgebraicEccVerifier hcard hbits hA direction pivot
      assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ assignment constraint).validProof ()
      (bundledPhysicalAlgebraicEccProof hcard assignment constraint) := by
  exact ⟨bundledPhysicalAlgebraicBitProof hcard assignment constraint, rfl⟩

/-- The binary verifier with code blocks accepts the augmented honest proof at randomness `R` if
and only if the bundled physical verifier accepts the honest symbol proof at `R`. -/
theorem bundledPhysicalAlgebraicEccVerifier_accepts_canonical_iff
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : AlgebraicTestRandom F Y l n h pivot) :
    (bundledPhysicalAlgebraicEccVerifier hcard hbits hA direction pivot
      assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ assignment constraint).accepts ()
        (bundledPhysicalAlgebraicEccProof hcard assignment constraint) R ↔
      (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).accepts ()
        (bundledPhysicalBinaryProof hcard (n + 1) assignment constraint) R := by
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := zeroInputSymbolLift V hbits
  let π := bundledPhysicalAlgebraicBitProof hcard assignment constraint
  have hecc := zeroInputBinaryEccVerifier_accepts_augmented_iff M hA π R
  have hsymbol := zeroInputSymbolLift_accepts_iff V hbits π R
  have hofbits :
      (fun p => Fin.ofBits (π p)) =
        bundledPhysicalBinaryProof hcard (n + 1) assignment constraint := by
    funext p
    exact bundledPhysicalAlgebraicBitProof_ofBits hcard assignment constraint p
  change (zeroInputBinaryEccVerifier M hA).accepts ()
      (augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) π) R ↔ _
  rw [hecc, hsymbol, hofbits]

end

end
end PCP.BGHSV04
