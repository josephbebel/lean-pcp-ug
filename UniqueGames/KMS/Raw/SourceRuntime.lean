import UniqueGames.KMS.Encoding.Runtime
import UniqueGames.KMS.Candidate.Enumeration
import UniqueGames.KMS.Encoding.Color

/-!
# KMS: the relation table computed from raw source bits

This file computes the encoded conflict table of the biased-long-code (BLC) graph of the
Khot–Minzer–Safra (KMS) reduction directly from the row-major bit encoding of a 3-Lin source.
The evaluator `encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect` checks the three
source promises on the bits (three variables per equation, two equations share at most one
variable, every variable lies in five equations), enumerates the raw candidate vertices, and
emits one fixed-width word for each ordered pair of candidate vertices with cube labels whose
cloud compatibility test fails.
`encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_eq_rawBits` shows that it agrees
with the reference evaluator `encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic`.

The `...Work` and `...WorkAt` definitions count the steps of these scans and the bits they
output, and are bounded by polynomials in the number of equations
(`rawDirectRelationTableMachineWorkAt_polyInN`). They are explicit operation counts, not the
running time of a concrete machine.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

noncomputable section

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open ExecutableCandidateEnumeration
open ExecutableColorEncoding
open ExecutableRowReduction
open ExecutableSourceEncoding
open OuterPoints
open SourceEncoding
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

/-! ## Sizes of the generator scans -/

theorem greedyIndependentGeneratorSet_card_le
    {q : ℕ} (s : Finset (Fin q → F2)) :
    (greedyIndependentGeneratorSet s).card ≤ s.card := by
  classical
  let step : Finset (Fin q → F2) → (Fin q → F2) → Finset (Fin q → F2) :=
    fun acc v =>
      if generatorFamilyIndependent? (insert v acc) = true then insert v acc else acc
  have hfold : ∀ (xs : List (Fin q → F2)) (acc : Finset (Fin q → F2)),
      (List.foldl step acc xs).card ≤ acc.card + xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        simp
    | cons v xs ih =>
        intro acc
        have hstep : (step acc v).card ≤ acc.card + 1 := by
          dsimp [step]
          split <;> simp [Finset.card_insert_le]
        calc
          (List.foldl step acc (v :: xs)).card =
              (List.foldl step (step acc v) xs).card := rfl
          _ ≤ (step acc v).card + xs.length := ih (acc := step acc v)
          _ ≤ acc.card + 1 + xs.length := Nat.add_le_add_right hstep _
          _ = acc.card + (v :: xs).length := by
            simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h := hfold (orderedGeneratorList s) ∅
  have hlength : (orderedGeneratorList s).length = s.card := by
    let _ : DecidableRel (@generatorVectorLE q) := fun v w => by
      change Decidable (generatorVectorCode v ≤ generatorVectorCode w)
      infer_instance
    let _ : IsTrans (Fin q → F2) (@generatorVectorLE q) := generatorVectorLE_trans
    let _ : Std.Antisymm (@generatorVectorLE q) := generatorVectorLE_antisymm
    let _ : Std.Total (@generatorVectorLE q) := generatorVectorLE_total
    change (s.sort generatorVectorLE).length = s.card
    exact Finset.length_sort (s := s) (r := generatorVectorLE)
  simpa [greedyIndependentGeneratorSet, step, hlength] using h

theorem generatorFunctionalRestrictionCodes_card_le_pow
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).card ≤
      2 ^ b.card := by
  classical
  unfold generatorFunctionalRestrictionCodes
  calc
    (Finset.univ.filter (fun d : b → F2 =>
        resLE hH₁ (generatorFunctionalLinearMap b W hspan hb d) = side₁ ∧
        resLE hH₂ (generatorFunctionalLinearMap b W hspan hb d) = side₂)).card ≤
        (Finset.univ : Finset (b → F2)).card := Finset.card_filter_le _ _
    _ = 2 ^ b.card := by simp

/-- `2 ^ (2 ^ (3k) + k)`, the number of coefficient tables on a generator set of at most
`2 ^ (3k) + k` vectors. It bounds the number of functionals with prescribed restrictions
(`generatorFunctionalRestrictionCodes_card_le_workAt`). -/
def globalBlockJointRestrictionScanWorkAt (k : ℕ) : ℕ :=
  2 ^ (2 ^ (3 * k) + k)

/-- The work of the restriction check in the joint-generator scan
`generatorFunctionalRestrictionCodesByGenerators`.

The first factor counts the coefficient tables on the joint basis. The second counts the two
lists of restriction generators, plus one step for combining the two checks. Equality of
functions is counted generator by generator, not as a single step. -/
def globalBlockJointRestrictionCoordinateScanWorkAt (k : ℕ) : ℕ :=
  2 ^ (2 ^ (3 * k) + k) * (2 ^ (3 * k) + k + k + 1)

theorem generatorFunctionalRestrictionCoordinateScanWork_le_at
    {n k : ℕ} {b b₁ b₂ : Finset (Fin n → F2)}
    (hbcard : b.card ≤ 2 ^ (3 * k) + k)
    (hb₁card : b₁.card ≤ 2 ^ (3 * k) + k)
    (hb₂card : b₂.card ≤ k) :
    2 ^ b.card * (b₁.card + b₂.card + 1) ≤
      globalBlockJointRestrictionCoordinateScanWorkAt k := by
  have hpow : 2 ^ b.card ≤ 2 ^ (2 ^ (3 * k) + k) :=
    Nat.pow_le_pow_right (by omega) hbcard
  have hcount : b₁.card + b₂.card + 1 ≤ 2 ^ (3 * k) + k + k + 1 := by
    omega
  exact Nat.mul_le_mul hpow hcount

theorem equationSpaceGreedyGeneratorSet_card_le
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) :
    (greedyIndependentGeneratorSet (equationSpaceGenerators I U)).card ≤ k := by
  calc
    (greedyIndependentGeneratorSet (equationSpaceGenerators I U)).card ≤
        (equationSpaceGenerators I U).card :=
      greedyIndependentGeneratorSet_card_le _
    _ ≤ U.card := Finset.card_image_le
    _ = k := card_of_mem_legitTuples hU

theorem generatorFunctionalRestrictionCodes_card_le_workAt
    {n k : ℕ} (b : Finset (Fin n → F2))
    (hbcard : b.card ≤ 2 ^ (3 * k) + k)
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).card ≤
      globalBlockJointRestrictionScanWorkAt k := by
  have hcodes := generatorFunctionalRestrictionCodes_card_le_pow b W hspan hb
    H₁ H₂ hH₁ hH₂ side₁ side₂
  unfold globalBlockJointRestrictionScanWorkAt
  exact hcodes.trans (Nat.pow_le_pow_right (by omega) hbcard)

theorem greedyBlockSpanGenerators_card_le
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    {U' : Finset (Fin I.m)} (hU' : U' ∈ legitTuples I.inst k) :
    (greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U')).card ≤
      2 ^ (3 * k) + k := by
  exact (greedyIndependentGeneratorSet_card_le _).trans
    (blockSpanGenerators_card_le I hU bits hU')

theorem globalBlockConstraintCoordinateWork_le_at
    (I : BundledThreeLin) {ell k : ℕ} {x y : GlobalBlockVertex I.inst ell k} :
    let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
    let bX := greedyIndependentGeneratorSet
      (blockSpanGenerators I x.1.2 bitsX x.1.1)
    let bJoint := greedyIndependentGeneratorSet
      (blockSpanGenerators I x.1.2 bitsX y.1.1)
    let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
    2 ^ bJoint.card * (bX.card + bEquation.card + 1) ≤
      globalBlockJointRestrictionCoordinateScanWorkAt k := by
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  let bX := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX x.1.1)
  let bJoint := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX y.1.1)
  let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
  change 2 ^ bJoint.card * (bX.card + bEquation.card + 1) ≤
    globalBlockJointRestrictionCoordinateScanWorkAt k
  exact generatorFunctionalRestrictionCoordinateScanWork_le_at
    (greedyBlockSpanGenerators_card_le I x.1.2 bitsX y.1.2)
    (greedyBlockSpanGenerators_card_le I x.1.2 bitsX x.1.2)
    (equationSpaceGreedyGeneratorSet_card_le I y.1.2)

/-- A bound on the work `2 ^ |b| * ((n + 1) * (|b| + 2))` of one combination lookup over a
generator set `b ⊆ F₂^n` with at most `2 ^ (3k) + k` vectors, vector equality being checked
coordinate by coordinate (`generatorCombinationCoordinateLookupWork_le_at`). -/
def generatorCombinationCoordinateLookupWorkAt (n k : ℕ) : ℕ :=
  2 ^ (2 ^ (3 * k) + k) * ((n + 1) * (2 ^ (3 * k) + k + 2))

theorem generatorCombinationCoordinateLookupWork_le_at
    {n k : ℕ} {b : Finset (Fin n → F2)}
    (hbcard : b.card ≤ 2 ^ (3 * k) + k) :
    2 ^ b.card * ((n + 1) * (b.card + 2)) ≤
      generatorCombinationCoordinateLookupWorkAt n k := by
  have hpow : 2 ^ b.card ≤ 2 ^ (2 ^ (3 * k) + k) :=
    Nat.pow_le_pow_right (by omega) hbcard
  have hcount : b.card + 2 ≤ 2 ^ (3 * k) + k + 2 := by
    omega
  have hcost : (n + 1) * (b.card + 2) ≤
      (n + 1) * (2 ^ (3 * k) + k + 2) :=
    Nat.mul_le_mul_left _ hcount
  exact Nat.mul_le_mul hpow hcost

/-- A bound on the work of computing the constraint between two block vertices of the global
block game by joint-generator scans (`globalBlockConstraintMachineWork_le_at`): the restriction
scan times the combination lookup. It is linear in `n`
(`globalBlockJointRestrictionMachineWorkAt_polyInN`). -/
def globalBlockJointRestrictionMachineWorkAt (n k : ℕ) : ℕ :=
  globalBlockJointRestrictionCoordinateScanWorkAt k *
    generatorCombinationCoordinateLookupWorkAt n k

theorem generatorFunctionalRestrictionMachineWork_le_at
    {n k : ℕ} {b b₁ b₂ : Finset (Fin n → F2)}
    (hbcard : b.card ≤ 2 ^ (3 * k) + k)
    (hb₁card : b₁.card ≤ 2 ^ (3 * k) + k)
    (hb₂card : b₂.card ≤ k) :
    (2 ^ b.card * (b₁.card + b₂.card + 1)) *
        (2 ^ b.card * ((n + 1) * (b.card + 2))) ≤
      globalBlockJointRestrictionMachineWorkAt n k := by
  exact Nat.mul_le_mul
    (generatorFunctionalRestrictionCoordinateScanWork_le_at hbcard hb₁card hb₂card)
    (generatorCombinationCoordinateLookupWork_le_at hbcard)

theorem globalBlockConstraintMachineWork_le_at
    (I : BundledThreeLin) {ell k : ℕ} {x y : GlobalBlockVertex I.inst ell k} :
    let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
    let bX := greedyIndependentGeneratorSet
      (blockSpanGenerators I x.1.2 bitsX x.1.1)
    let bJoint := greedyIndependentGeneratorSet
      (blockSpanGenerators I x.1.2 bitsX y.1.1)
    let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
    (2 ^ bJoint.card * (bX.card + bEquation.card + 1)) *
        (2 ^ bJoint.card * ((I.n + 1) * (bJoint.card + 2))) ≤
      globalBlockJointRestrictionMachineWorkAt I.n k := by
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  let bX := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX x.1.1)
  let bJoint := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX y.1.1)
  let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
  change (2 ^ bJoint.card * (bX.card + bEquation.card + 1)) *
      (2 ^ bJoint.card * ((I.n + 1) * (bJoint.card + 2))) ≤
    globalBlockJointRestrictionMachineWorkAt I.n k
  exact generatorFunctionalRestrictionMachineWork_le_at
    (greedyBlockSpanGenerators_card_le I x.1.2 bitsX y.1.2)
    (greedyBlockSpanGenerators_card_le I x.1.2 bitsX x.1.2)
    (equationSpaceGreedyGeneratorSet_card_le I y.1.2)

theorem globalBlockJointRestrictionMachineWorkAt_polyInN (k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun n => (globalBlockJointRestrictionMachineWorkAt n k : ℝ)) := by
  let A : ℕ := globalBlockJointRestrictionCoordinateScanWorkAt k
  let B : ℕ := 2 ^ (2 ^ (3 * k) + k) * (2 ^ (3 * k) + k + 2)
  let bound : ℕ := 2 * A * B
  let degree : ℕ := 1
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro n hn
    have hn1 : n + 1 ≤ 2 * n := by omega
    have hnat : globalBlockJointRestrictionMachineWorkAt n k ≤
        (1 + bound) * n := by
      calc
        globalBlockJointRestrictionMachineWorkAt n k = A * B * (n + 1) := by
          simp [globalBlockJointRestrictionMachineWorkAt,
            generatorCombinationCoordinateLookupWorkAt, A, B]
          ring
        _ ≤ A * B * (2 * n) := Nat.mul_le_mul_left _ hn1
        _ = bound * n := by simp [bound]; ring
        _ ≤ (1 + bound) * n := Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (globalBlockJointRestrictionMachineWorkAt n k : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    simpa [globalBlockJointRestrictionMachineWorkAt,
      generatorCombinationCoordinateLookupWorkAt, A, B, bound, degree,
      Real.rpow_natCast] using hcast

/-- The reference evaluator on raw source bits: decode `bits` to a regular 3-Lin instance `I`
(`Raw.decodeBundledThreeLinFromRawBits?`) and return `I` with its encoded BLC relation table
`encodedLocalCharacteristicBLCRelationTableFromScan`; `none` if the bits do not encode a regular
instance. -/
def encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) := by
  exact match Raw.decodeBundledThreeLinFromRawBits? bits with
  | some I =>
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩
  | none => none

/-- The encoded constraint between two raw candidate vertices, computed from the raw source rows.

The result is `none` unless both candidates pass the header test `rawLegitimateHeader?` and the
local-span test `rawLocalBlockSpanValid?`. Otherwise it is the identity 1-to-1 constraint if the
two decoded vertices are equal, the 1-to-1 or 2-to-2 constraint selected by the raw rank tests
(which are equivalent to `blockOneToOne` and `blockTwoToTwo` on the decoded vertices), and `none`
if neither test passes. `rawCandidateConstraintCodeFromScan?_of_valid` identifies the result with
`globalBlockGameConstraintCodeFromScan`. -/
noncomputable def rawCandidateConstraintCodeFromScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  exact if hleftHeader : rawLegitimateHeader? T k leftSourceBits = true then
    if hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true then
      if hrightHeader : rawLegitimateHeader? T k rightSourceBits = true then
        if hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true then
          let x := rawCandidateVertexOfValid T hcard hthin hdegree
            leftSourceBits leftBits hleftHeader hleftValid
          let y := rawCandidateVertexOfValid T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid
          let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
            leftSourceBits leftBits hleftHeader hleftValid
          let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
            rightSourceBits rightBits hrightHeader hrightValid
          if hxy : x = y then
            some (constraintEncode
              (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1))
          else if hOneRaw :
              rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true then
            let hOne : blockOneToOne x.2 y.2 :=
              (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
                leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
                hleftDecode hrightDecode).1 hOneRaw
            let hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
              rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
            let hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
              rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
            let hleftU : bitsFinset leftSourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
              (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
            let hrightU : bitsFinset rightSourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
              (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
            let hleftCount :
                (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length =
                  2 ^ ell :=
              rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
                leftSourceBits hleftU hleftSupport leftBits hleftValid
            let hrightCount :
                (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length =
                  2 ^ ell :=
              rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
                rightSourceBits hrightU hrightSupport rightBits hrightValid
            match rawOneToOneColorIndexFixed? T hcard hthin hdegree ell
                leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
                hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount with
            | some map => some (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) map))
            | none => none
          else if hTwoRaw :
              rawTwoToTwoRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true then
            let hTwo : blockTwoToTwo x.2 y.2 :=
              (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
                leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
                hleftDecode hrightDecode).1 hTwoRaw
            let hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
              rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
            let hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
              rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
            let hleftU : bitsFinset leftSourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
              (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
            let hrightU : bitsFinset rightSourceBits ∈
                legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
              (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
            let hleftCount :
                (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length =
                  2 ^ ell :=
              rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
                leftSourceBits hleftU hleftSupport leftBits hleftValid
            let hrightCount :
                (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length =
                  2 ^ ell :=
              rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
                rightSourceBits hrightU hrightSupport rightBits hrightValid
            let hcommonCount :
                (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
                  hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1) :=
              rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
                leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
                hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
            match rawTwoToTwoColorIndexFixed? T hcard hthin hdegree ell hell
                leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
                hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount
                hcommonCount hTwoRaw with
            | some (leftMap, rightMap) =>
                some (.inr
                  (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) leftMap,
                   finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) rightMap))
            | none => none
          else none
        else none
      else none
    else none
  else none

theorem rawCandidateConstraintCodeFromScan?_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true) :
    rawCandidateConstraintCodeFromScan? T hcard hthin hdegree hell
        leftSourceBits leftBits rightSourceBits rightBits =
      globalBlockGameConstraintCodeFromScan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell
        (rawCandidateVertexOfValid T hcard hthin hdegree
          leftSourceBits leftBits hleftHeader hleftValid)
      (rawCandidateVertexOfValid T hcard hthin hdegree
          rightSourceBits rightBits hrightHeader hrightValid) := by
  classical
  let hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    leftSourceBits leftBits hleftHeader hleftValid
  let hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
    rightSourceBits rightBits hrightHeader hrightValid
  unfold rawCandidateConstraintCodeFromScan?
  simp only [dite_eq_left hleftHeader, dite_eq_left hleftValid,
    dite_eq_left hrightHeader, dite_eq_left hrightValid]
  by_cases hxy :
      rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
          hleftHeader hleftValid =
        rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
          hrightHeader hrightValid
  · simp [hxy, globalBlockGameConstraintCodeFromScan]
  · by_cases hOneRaw :
        rawOneToOneRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true
    · have hOne : blockOneToOne
          (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
            hleftHeader hleftValid).2
          (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
            hrightHeader hrightValid).2 :=
        (rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
          leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
          hleftDecode hrightDecode).1 hOneRaw
      let hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
      let hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
        rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
      let hleftU : bitsFinset leftSourceBits ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
      let hrightU : bitsFinset rightSourceBits ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
      let hleftCount :
          (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          leftSourceBits hleftU hleftSupport leftBits hleftValid
      let hrightCount :
          (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length =
            2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          rightSourceBits hrightU hrightSupport rightBits hrightValid
      have hfixed :
          rawOneToOneColorIndexFixed? T hcard hthin hdegree ell leftSourceBits leftBits
              rightSourceBits rightBits hleftHeader hleftValid hrightHeader hrightValid
              hleftSupport hrightSupport hleftCount hrightCount =
            some (globalBlockOneToOneScanFunction
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hOne) := by
        simpa only using
          (rawOneToOneColorIndexFixed?_eq_some_of_valid T hcard hthin hdegree ell
            leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
            hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount hOneRaw)
      simp [hxy, hOneRaw, hOne, hfixed, globalBlockOneToOneConstraintCodeFromScan,
        globalBlockGameConstraintCodeFromScan]
    · have hOne : ¬ blockOneToOne
          (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
            hleftHeader hleftValid).2
          (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
            hrightHeader hrightValid).2 := by
        intro h
        exact hOneRaw ((rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
          leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
          hleftDecode hrightDecode).2 h)
      by_cases hTwoRaw :
          rawTwoToTwoRankTestOfCard T leftSourceBits leftBits rightSourceBits rightBits = true
      · have hTwo : blockTwoToTwo
            (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
              hleftHeader hleftValid).2
            (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
              hrightHeader hrightValid).2 :=
          (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
            leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
            hleftDecode hrightDecode).1 hTwoRaw
        let hleftSupport : (rawLocalSupport T leftSourceBits).card = 3 * k :=
          rawLocalSupport_card_of_rawLegitimateHeader T hcard leftSourceBits hleftHeader
        let hrightSupport : (rawLocalSupport T rightSourceBits).card = 3 * k :=
          rawLocalSupport_card_of_rawLegitimateHeader T hcard rightSourceBits hrightHeader
        let hleftU : bitsFinset leftSourceBits ∈
            legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
          (rawLegitimateHeader?_iff T hcard leftSourceBits).1 hleftHeader
        let hrightU : bitsFinset rightSourceBits ∈
            legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
          (rawLegitimateHeader?_iff T hcard rightSourceBits).1 hrightHeader
        let hleftCount :
            (rawBlockSpanSideColorCodes T leftSourceBits hleftSupport leftBits).length = 2 ^ ell :=
          rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
            leftSourceBits hleftU hleftSupport leftBits hleftValid
        let hrightCount :
            (rawBlockSpanSideColorCodes T rightSourceBits hrightSupport rightBits).length =
              2 ^ ell :=
          rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
            rightSourceBits hrightU hrightSupport rightBits hrightValid
        let hcommonCount :
            (rawTwoToTwoCommonSideColorCodes T leftSourceBits rightSourceBits
              hleftSupport hrightSupport leftBits rightBits).length = 2 ^ (ell - 1) :=
          rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
            leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
            hrightHeader hrightValid hleftSupport hrightSupport hTwoRaw
        have hfixed :
            rawTwoToTwoColorIndexFixed? T hcard hthin hdegree ell hell leftSourceBits leftBits
                rightSourceBits rightBits hleftHeader hleftValid hrightHeader hrightValid
                hleftSupport hrightSupport hleftCount hrightCount hcommonCount hTwoRaw =
              some
                (globalBlockTwoToTwoScanFunctionLeft
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
                  hell hTwo,
                 globalBlockTwoToTwoScanFunctionRight
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                  (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
                  hell hTwo) := by
          simpa only using
            (rawTwoToTwoColorIndexFixed?_eq_some_of_valid T hcard hthin hdegree ell hell
              leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
              hrightHeader hrightValid hleftSupport hrightSupport hleftCount hrightCount
              hcommonCount hTwoRaw)
        simp [hxy, hOneRaw, hTwoRaw, hOne, hTwo, hfixed,
          globalBlockTwoToTwoConstraintCodeFromScan, globalBlockGameConstraintCodeFromScan]
      · have hTwo : ¬ blockTwoToTwo
            (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
              hleftHeader hleftValid).2
            (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
              hrightHeader hrightValid).2 := by
          intro h
          exact hTwoRaw ((rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
            leftSourceBits hleftHeader leftBits rightSourceBits hrightHeader rightBits
            hleftDecode hrightDecode).2 h)
        simp [hxy, hOneRaw, hTwoRaw, hOne, hTwo,
          globalBlockGameConstraintCodeFromScan]

/-! ## Work bounds for the constraint computation -/

/-- A bound on the work of `rawCandidateConstraintCodeFromScan?` on one candidate pair. The
factor `2` on `rawRankTestWorkAt` covers the 1-to-1 rank test followed by the 2-to-2 rank test.
The factor `2 * (2^ell + 1)` covers the two output maps of the 2-to-2 case and one pass over the
table to decode the case. The case of equal vertices costs less. -/
def rawCandidateConstraintMachineWorkAt
    (ell k n m : ℕ) : ℕ :=
  1 + 2 * rawRankTestWorkAt n m k +
    (2 * (2 ^ ell + 1)) * globalBlockJointRestrictionMachineWorkAt n k

/-- The coefficient `C` in the cubic bound
`rawCandidateConstraintMachineWorkAt ell k m m ≤ C * m ^ 3` of
`rawCandidateConstraintMachineWorkAt_le_polyBound`. -/
def rawCandidateConstraintMachineWorkPolyBoundAt (ell k : ℕ) : ℕ :=
  let A : ℕ := 2 ^ (3 * k)
  let R : ℕ := 4 * (A + 1) * (2 * A + 3) + 4 * A * (4 * A + 1)
  let L : ℕ := globalBlockJointRestrictionCoordinateScanWorkAt k *
    (2 ^ (2 ^ (3 * k) + k) * (2 ^ (3 * k) + k + 2))
  let D : ℕ := 2 * (2 ^ ell + 1)
  2 + 2 * R + 2 * D * L

theorem rawRankTestWorkAt_mono_ambient
    {n m k : ℕ} (hnm : n ≤ m) :
    rawRankTestWorkAt n m k ≤ rawRankTestWorkAt m m k := by
  unfold rawRankTestWorkAt
  have hnm1 : n + 1 ≤ m + 1 := Nat.add_le_add_right hnm 1
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left
        ((2 ^ (3 * k) + m) * (2 * (2 ^ (3 * k) + m) + 1)) hnm1))
    (Nat.mul_le_mul_left
      ((2 * 2 ^ (3 * k)) * (2 * (2 * 2 ^ (3 * k)) + 1)) hnm1)

theorem globalBlockJointRestrictionMachineWorkAt_mono_ambient
    {n m k : ℕ} (hnm : n ≤ m) :
    globalBlockJointRestrictionMachineWorkAt n k ≤
      globalBlockJointRestrictionMachineWorkAt m k := by
  unfold globalBlockJointRestrictionMachineWorkAt
    generatorCombinationCoordinateLookupWorkAt
  have hnm1 : n + 1 ≤ m + 1 := Nat.add_le_add_right hnm 1
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnm1))

theorem rawCandidateConstraintMachineWorkAt_le_source_size
    {n m ell k : ℕ} (hnm : n ≤ m) :
    rawCandidateConstraintMachineWorkAt ell k n m ≤
      rawCandidateConstraintMachineWorkAt ell k m m := by
  unfold rawCandidateConstraintMachineWorkAt
  exact Nat.add_le_add
    (Nat.add_le_add (le_refl 1)
      (Nat.mul_le_mul_left 2 (rawRankTestWorkAt_mono_ambient hnm)))
    (Nat.mul_le_mul_left (2 * (2 ^ ell + 1))
      (globalBlockJointRestrictionMachineWorkAt_mono_ambient hnm))

theorem rawCandidateConstraintMachineWorkAt_le_source_size_of_rawTable
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    rawCandidateConstraintMachineWorkAt ell k n m ≤
      rawCandidateConstraintMachineWorkAt ell k m m := by
  exact rawCandidateConstraintMachineWorkAt_le_source_size
    (bundledThreeLin_variableCount_le_equationCount
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree))

theorem rawCandidateConstraintMachineWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidateConstraintMachineWorkAt ell k m m : ℝ)) := by
  let A : ℕ := 2 ^ (3 * k)
  let R : ℕ := 4 * (A + 1) * (2 * A + 3) + 4 * A * (4 * A + 1)
  let L : ℕ := globalBlockJointRestrictionCoordinateScanWorkAt k *
    (2 ^ (2 ^ (3 * k) + k) * (2 ^ (3 * k) + k + 2))
  let D : ℕ := 2 * (2 ^ ell + 1)
  let bound : ℕ := 1 + 2 * R + 2 * D * L
  let degree : ℕ := 3
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hm1 : 1 ≤ m := by omega
    have hmplus : m + 1 ≤ 2 * m := by omega
    have hA : A ≤ A * m := by
      calc
        A = A * 1 := by simp
        _ ≤ A * m := Nat.mul_le_mul_left A hm1
    have hAm : A + m ≤ (A + 1) * m := by
      calc
        A + m ≤ A * m + m := Nat.add_le_add_right hA m
        _ = (A + 1) * m := by ring
    have h2A : 2 * A ≤ 2 * A * m := by
      calc
        2 * A = (2 * A) * 1 := by simp
        _ ≤ (2 * A) * m := Nat.mul_le_mul_left (2 * A) hm1
    have h2m : 2 * m + 1 ≤ 3 * m := by omega
    have h2Am : 2 * (A + m) + 1 ≤ (2 * A + 3) * m := by
      calc
        2 * (A + m) + 1 = 2 * A + (2 * m + 1) := by ring
        _ ≤ 2 * A * m + 3 * m := Nat.add_le_add h2A h2m
        _ = (2 * A + 3) * m := by ring
    have hmPow : m ≤ m ^ 3 := by
      have hpow : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm1 2
      calc
        m = m * 1 := by simp
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m hpow
        _ = m ^ 3 := by ring
    have hleft :
        (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
          2 * (A + 1) * (2 * A + 3) * m ^ 3 := by
      calc
        (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
            ((A + 1) * m) * ((2 * A + 3) * m) * (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul hAm h2Am) hmplus
        _ = 2 * (A + 1) * (2 * A + 3) * m ^ 3 := by ring
    have hpair :
        (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
          4 * A * (4 * A + 1) * m ^ 3 := by
      calc
        (2 * A) * (2 * (2 * A) + 1) * (m + 1) =
            (2 * A) * (4 * A + 1) * (m + 1) := by ring
        _ ≤ (2 * A) * (4 * A + 1) * (2 * m) :=
          Nat.mul_le_mul_left ((2 * A) * (4 * A + 1)) hmplus
        _ = 4 * A * (4 * A + 1) * m := by ring
        _ ≤ 4 * A * (4 * A + 1) * m ^ 3 :=
          Nat.mul_le_mul_left (4 * A * (4 * A + 1)) hmPow
    have hrank : rawRankTestWorkAt m m k ≤ R * m ^ 3 := by
      change
        2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
            (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤ R * m ^ 3
      calc
        2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
              (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
            2 * (2 * (A + 1) * (2 * A + 3) * m ^ 3) +
              4 * A * (4 * A + 1) * m ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hleft) hpair
        _ = R * m ^ 3 := by
          dsimp [R]
          ring
    have hmachine_eq :
        globalBlockJointRestrictionMachineWorkAt m k = L * (m + 1) := by
      simp [globalBlockJointRestrictionMachineWorkAt,
        generatorCombinationCoordinateLookupWorkAt, L]
      ring
    have hmachine :
        globalBlockJointRestrictionMachineWorkAt m k ≤ 2 * L * m := by
      rw [hmachine_eq]
      calc
        L * (m + 1) ≤ L * (2 * m) := Nat.mul_le_mul_left L hmplus
        _ = 2 * L * m := by ring
    have hglobal :
        D * globalBlockJointRestrictionMachineWorkAt m k ≤
          2 * D * L * m ^ 3 := by
      calc
        D * globalBlockJointRestrictionMachineWorkAt m k ≤ D * (2 * L * m) :=
          Nat.mul_le_mul_left D hmachine
        _ ≤ D * (2 * L * m ^ 3) := by
          exact Nat.mul_le_mul_left D
            (Nat.mul_le_mul_left (2 * L) hmPow)
        _ = 2 * D * L * m ^ 3 := by ring
    have hwork :
        rawCandidateConstraintMachineWorkAt ell k m m ≤ bound * m ^ 3 := by
      unfold rawCandidateConstraintMachineWorkAt
      calc
        1 + 2 * rawRankTestWorkAt m m k +
              D * globalBlockJointRestrictionMachineWorkAt m k ≤
            1 + 2 * (R * m ^ 3) + 2 * D * L * m ^ 3 :=
          Nat.add_le_add
            (Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_left 2 hrank)) hglobal
        _ ≤ 1 * m ^ 3 + 2 * (R * m ^ 3) + 2 * D * L * m ^ 3 := by
          exact Nat.add_le_add
            (Nat.add_le_add (by simpa using one_le_pow_of_one_le' hm1 3) (le_refl _))
            (le_refl _)
        _ = bound * m ^ 3 := by
          dsimp [bound]
          ring
    have hnat :
        rawCandidateConstraintMachineWorkAt ell k m m ≤
          (1 + bound) * m ^ degree := by
      dsimp [degree]
      calc
        rawCandidateConstraintMachineWorkAt ell k m m ≤ bound * m ^ 3 := hwork
        _ ≤ (1 + bound) * m ^ 3 :=
          Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawCandidateConstraintMachineWorkAt ell k m m : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawCandidateConstraintMachineWorkAt, rawRankTestWorkAt,
      globalBlockJointRestrictionMachineWorkAt,
      generatorCombinationCoordinateLookupWorkAt, A, R, L, D, bound, degree,
      Real.rpow_natCast] using hcast

/-- A second proof of `rawCandidateConstraintMachineWorkAt_polyInN`, from
`ExecutableCandidateEnumeration.rawRankTestWorkAt_polyInN` and
`globalBlockJointRestrictionMachineWorkAt_polyInN` by closure of `PCP.SlidingScale.PolyInN` under
sums, constant multiples and monotonicity. -/
theorem rawCandidateConstraintMachineWorkAt_polyInN_viaComposition (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidateConstraintMachineWorkAt ell k m m : ℝ)) := by
  have h1 : PCP.SlidingScale.PolyInN (fun m => (2 * rawRankTestWorkAt m m k : ℝ)) := by
    have h1' := (rawRankTestWorkAt_polyInN k).const_mul (c := (2 : ℝ)) (by norm_num)
    refine h1'.mono (fun m _ => le_of_eq ?_)
    ring
  have h2 : PCP.SlidingScale.PolyInN
      (fun m => ((2 * (2 ^ ell + 1) : ℕ) * globalBlockJointRestrictionMachineWorkAt m k : ℝ)) := by
    have h2' := (globalBlockJointRestrictionMachineWorkAt_polyInN k).const_mul
      (c := ((2 * (2 ^ ell + 1) : ℕ) : ℝ)) (by positivity)
    refine h2'.mono (fun m _ => le_of_eq ?_)
    push_cast
    ring
  have h3 : PCP.SlidingScale.PolyInN
      (fun m => (1 + 2 * rawRankTestWorkAt m m k +
        (2 * (2 ^ ell + 1)) * globalBlockJointRestrictionMachineWorkAt m k : ℝ)) := by
    have h3' := ((PCP.SlidingScale.polyInN_const (c := 1) one_pos).add h1).add h2
    refine h3'.mono (fun m _ => le_of_eq ?_)
    push_cast
    ring
  refine h3.mono (fun m _ => le_of_eq ?_)
  simp only [rawCandidateConstraintMachineWorkAt]
  push_cast
  ring

theorem rawCandidateConstraintMachineWorkAt_le_polyBound
    {ell k m : ℕ} (hm : 2 ≤ m) :
    rawCandidateConstraintMachineWorkAt ell k m m ≤
      rawCandidateConstraintMachineWorkPolyBoundAt ell k * m ^ 3 := by
  let A : ℕ := 2 ^ (3 * k)
  let R : ℕ := 4 * (A + 1) * (2 * A + 3) + 4 * A * (4 * A + 1)
  let L : ℕ := globalBlockJointRestrictionCoordinateScanWorkAt k *
    (2 ^ (2 ^ (3 * k) + k) * (2 ^ (3 * k) + k + 2))
  let D : ℕ := 2 * (2 ^ ell + 1)
  have hbound : rawCandidateConstraintMachineWorkPolyBoundAt ell k =
      1 + (1 + 2 * R + 2 * D * L) := by
    simp [rawCandidateConstraintMachineWorkPolyBoundAt, A, R, L, D]
    ring
  have hm1 : 1 ≤ m := by omega
  have hmplus : m + 1 ≤ 2 * m := by omega
  have hA : A ≤ A * m := by
    calc
      A = A * 1 := by simp
      _ ≤ A * m := Nat.mul_le_mul_left A hm1
  have hAm : A + m ≤ (A + 1) * m := by
    calc
      A + m ≤ A * m + m := Nat.add_le_add_right hA m
      _ = (A + 1) * m := by ring
  have h2A : 2 * A ≤ 2 * A * m := by
    calc
      2 * A = (2 * A) * 1 := by simp
      _ ≤ (2 * A) * m := Nat.mul_le_mul_left (2 * A) hm1
  have h2m : 2 * m + 1 ≤ 3 * m := by omega
  have h2Am : 2 * (A + m) + 1 ≤ (2 * A + 3) * m := by
    calc
      2 * (A + m) + 1 = 2 * A + (2 * m + 1) := by ring
      _ ≤ 2 * A * m + 3 * m := Nat.add_le_add h2A h2m
      _ = (2 * A + 3) * m := by ring
  have hmPow : m ≤ m ^ 3 := by
    have hpow : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm1 2
    calc
      m = m * 1 := by simp
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m hpow
      _ = m ^ 3 := by ring
  have hleft :
      (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
        2 * (A + 1) * (2 * A + 3) * m ^ 3 := by
    calc
      (A + m) * (2 * (A + m) + 1) * (m + 1) ≤
          ((A + 1) * m) * ((2 * A + 3) * m) * (2 * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul hAm h2Am) hmplus
      _ = 2 * (A + 1) * (2 * A + 3) * m ^ 3 := by ring
  have hpair :
      (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
        4 * A * (4 * A + 1) * m ^ 3 := by
    calc
      (2 * A) * (2 * (2 * A) + 1) * (m + 1) =
          (2 * A) * (4 * A + 1) * (m + 1) := by ring
      _ ≤ (2 * A) * (4 * A + 1) * (2 * m) :=
        Nat.mul_le_mul_left ((2 * A) * (4 * A + 1)) hmplus
      _ = 4 * A * (4 * A + 1) * m := by ring
      _ ≤ 4 * A * (4 * A + 1) * m ^ 3 :=
        Nat.mul_le_mul_left (4 * A * (4 * A + 1)) hmPow
  have hrank : rawRankTestWorkAt m m k ≤ R * m ^ 3 := by
    change
      2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
          (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤ R * m ^ 3
    calc
      2 * ((A + m) * (2 * (A + m) + 1) * (m + 1)) +
            (2 * A) * (2 * (2 * A) + 1) * (m + 1) ≤
          2 * (2 * (A + 1) * (2 * A + 3) * m ^ 3) +
            4 * A * (4 * A + 1) * m ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hleft) hpair
      _ = R * m ^ 3 := by
        dsimp [R]
        ring
  have hmachine_eq :
      globalBlockJointRestrictionMachineWorkAt m k = L * (m + 1) := by
    simp [globalBlockJointRestrictionMachineWorkAt,
      generatorCombinationCoordinateLookupWorkAt, L]
    ring
  have hmachine :
      globalBlockJointRestrictionMachineWorkAt m k ≤ 2 * L * m := by
    rw [hmachine_eq]
    calc
      L * (m + 1) ≤ L * (2 * m) := Nat.mul_le_mul_left L hmplus
      _ = 2 * L * m := by ring
  have hglobal :
      D * globalBlockJointRestrictionMachineWorkAt m k ≤
        2 * D * L * m ^ 3 := by
    calc
      D * globalBlockJointRestrictionMachineWorkAt m k ≤ D * (2 * L * m) :=
        Nat.mul_le_mul_left D hmachine
      _ ≤ D * (2 * L * m ^ 3) := by
        exact Nat.mul_le_mul_left D
          (Nat.mul_le_mul_left (2 * L) hmPow)
      _ = 2 * D * L * m ^ 3 := by ring
  have hwork :
      rawCandidateConstraintMachineWorkAt ell k m m ≤
        (1 + 2 * R + 2 * D * L) * m ^ 3 := by
    unfold rawCandidateConstraintMachineWorkAt
    calc
      1 + 2 * rawRankTestWorkAt m m k +
            D * globalBlockJointRestrictionMachineWorkAt m k ≤
          1 + 2 * (R * m ^ 3) + 2 * D * L * m ^ 3 :=
        Nat.add_le_add
          (Nat.add_le_add (le_refl 1) (Nat.mul_le_mul_left 2 hrank)) hglobal
      _ ≤ 1 * m ^ 3 + 2 * (R * m ^ 3) + 2 * D * L * m ^ 3 := by
        exact Nat.add_le_add
          (Nat.add_le_add (by simpa using one_le_pow_of_one_le' hm1 3) (le_refl _))
          (le_refl _)
      _ = (1 + 2 * R + 2 * D * L) * m ^ 3 := by ring
  rw [hbound]
  exact hwork.trans (Nat.mul_le_mul_right _ (by omega))

/-! ## The candidate-pair word stream -/

/-- Enumerate all Boolean-cube labels by their explicit binary codes. -/
def rawCubeCodes (ell : ℕ) : List (Boolean.BooleanCube (2 ^ ell)) :=
  ExecutableSourceEncoding.Raw.finList (2 ^ (2 ^ ell)) |>.map
    (boolVectorDecode (2 ^ ell))

theorem rawCubeCodes_toFinset (ell : ℕ) :
    (rawCubeCodes ell).toFinset =
      (Finset.univ : Finset (Boolean.BooleanCube (2 ^ ell))) := by
  ext cube
  simp only [rawCubeCodes, List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
  exact ⟨boolVectorEncode (2 ^ ell) cube,
    ExecutableSourceEncoding.Raw.finList_mem _ _, boolVectorDecode_encode _ _⟩

theorem rawCubeCodes_length_eq (ell : ℕ) :
    (rawCubeCodes ell).length = 2 ^ (2 ^ ell) := by
  unfold rawCubeCodes
  rw [List.length_map,
    ← List.toFinset_card_of_nodup
      (ExecutableSourceEncoding.Raw.finList_nodup (2 ^ (2 ^ ell))),
    ExecutableSourceEncoding.Raw.finList_toFinset]
  simp

/-- `(2^ell)^2`, the size of the pair set `Fin (2^ell) × Fin (2^ell)` scanned by
`cloudCompatibilityPairs`; it bounds the work of one cloud compatibility test. -/

def cloudCompatibilityScanWorkAt (ell : ℕ) : ℕ :=
  (2 ^ ell) ^ 2

theorem cloudCompatibilityScanCarrier_card (ell : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ ell))).product
      (Finset.univ : Finset (Fin (2 ^ ell)))).card =
      cloudCompatibilityScanWorkAt ell) := by
  simp [cloudCompatibilityScanWorkAt, Finset.product_eq_sprod, pow_two]

theorem cloudCompatibilityPairs_card_le_workAt
    {ell t : ℕ} (c : Constraint (2 ^ ell) t)
    (A B : Boolean.BooleanCube (2 ^ ell)) :
    (cloudCompatibilityPairs c A B).card ≤ cloudCompatibilityScanWorkAt ell := by
  simpa [cloudCompatibilityScanWorkAt] using cloudCompatibilityPairs_card_le c A B

/-- The number of combinations (left candidate, right candidate, left cube, right cube) visited
by `rawCandidatePairWordsFromScan?`, counted before rejected combinations are dropped. -/

def rawCandidatePairScanWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  (rawCandidateCodes (ell := ell) (k := k) T).length ^ 2 *
    (rawCubeCodes ell).length ^ 2

theorem rawCandidatePairScanWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairScanWork (ell := ell) (k := k) T ≤
      (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 := by
  unfold rawCandidatePairScanWork
  have hcandidate := rawCandidateCodes_length_le (ell := ell) (k := k) T
  have hcandidatePow :
      (rawCandidateCodes (ell := ell) (k := k) T).length ^ 2 ≤
        (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 :=
    Nat.pow_le_pow_left hcandidate 2
  calc
    (rawCandidateCodes (ell := ell) (k := k) T).length ^ 2 *
        (rawCubeCodes ell).length ^ 2 ≤
        (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 *
          (rawCubeCodes ell).length ^ 2 :=
      Nat.mul_le_mul_right _ hcandidatePow
    _ = (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 := by
      rw [rawCubeCodes_length_eq]

/-- A bound depending only on `m` on the work of computing the constraint for every combination
of two candidates and two cube labels: the bound `(m^k · 2^(2^(3k)))² · (2^(2^ell))²` on the
number of combinations times `rawCandidateConstraintMachineWorkAt ell k m m`. Every combination is
charged, whether or not it is rejected. -/
def rawCandidatePairConstraintMachineWorkAt (ell k m : ℕ) : ℕ :=
  (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
    rawCandidateConstraintMachineWorkAt ell k m m

/-- The work of computing the constraint for every combination visited by the candidate-pair
scan of `T`: `rawCandidatePairScanWork T` times `rawCandidateConstraintMachineWorkAt ell k m m`. -/
def rawCandidatePairConstraintMachineWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  rawCandidatePairScanWork (ell := ell) (k := k) T *
    rawCandidateConstraintMachineWorkAt ell k m m

theorem rawCandidatePairConstraintMachineWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T ≤
      rawCandidatePairConstraintMachineWorkAt ell k m := by
  unfold rawCandidatePairConstraintMachineWork
    rawCandidatePairConstraintMachineWorkAt
  have hscan := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
  exact Nat.mul_le_mul_right _ hscan

theorem rawCandidatePairConstraintMachineWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidatePairConstraintMachineWorkAt ell k m : ℝ)) := by
  obtain ⟨C, p, hC, hp, hconstraint⟩ :=
    rawCandidateConstraintMachineWorkAt_polyInN ell k
  let pFactor : ℕ := 2 ^ (2 ^ (3 * k))
  let qFactor : ℕ := 2 ^ (2 ^ ell)
  let factorCoeff : ℝ := (pFactor : ℝ) ^ 2 * (qFactor : ℝ) ^ 2
  let degree : ℝ := p + (2 * k : ℕ)
  have hfactor : 0 < factorCoeff := by
    dsimp [factorCoeff, pFactor, qFactor]
    positivity
  have hdegree : 0 ≤ degree := by
    dsimp [degree]
    exact add_nonneg hp (by positivity)
  refine ⟨C * factorCoeff, degree, mul_pos hC hfactor, hdegree, ?_⟩
  intro m hm
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (show 0 < m by omega)
  have hconstraintm :
      (rawCandidateConstraintMachineWorkAt ell k m m : ℝ) ≤
        C * (m : ℝ) ^ p := hconstraint m hm
  have hfactorNat :
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 =
        pFactor ^ 2 * qFactor ^ 2 * m ^ (2 * k) := by
    calc
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 =
          ((m ^ k * pFactor) * qFactor) ^ 2 := by
        simp only [mul_pow]
      _ = (m ^ k * (pFactor * qFactor)) ^ 2 := by
        congr 1
        ring
      _ = (m ^ k) ^ 2 * (pFactor * qFactor) ^ 2 := by rw [mul_pow]
      _ = m ^ (k * 2) * (pFactor * qFactor) ^ 2 := by rw [← pow_mul]
      _ = pFactor ^ 2 * qFactor ^ 2 * m ^ (2 * k) := by
        rw [Nat.mul_comm k 2, mul_pow]
        ring
  have hfactorReal :
      (((m ^ k * pFactor) ^ 2 * qFactor ^ 2 : ℕ) : ℝ) =
        factorCoeff * (m : ℝ) ^ (2 * k : ℕ) := by
    rw [hfactorNat]
    simp [factorCoeff]
  have hpow :
      (m : ℝ) ^ (2 * k : ℕ) * (m : ℝ) ^ p =
        (m : ℝ) ^ (p + (2 * k : ℕ)) := by
    rw [← Real.rpow_natCast (m : ℝ) (2 * k), ← Real.rpow_add hm0]
    congr 1
    ring
  have hleftNonneg :
      0 ≤ factorCoeff * (m : ℝ) ^ (2 * k : ℕ) := by
    exact mul_nonneg hfactor.le (by positivity)
  have hmain :
      (((m ^ k * pFactor) ^ 2 * qFactor ^ 2 : ℕ) : ℝ) *
          (rawCandidateConstraintMachineWorkAt ell k m m : ℝ) ≤
        (C * factorCoeff) * (m : ℝ) ^ degree := by
    calc
      (((m ^ k * pFactor) ^ 2 * qFactor ^ 2 : ℕ) : ℝ) *
            (rawCandidateConstraintMachineWorkAt ell k m m : ℝ) =
          factorCoeff * (m : ℝ) ^ (2 * k : ℕ) *
            (rawCandidateConstraintMachineWorkAt ell k m m : ℝ) := by
        rw [hfactorReal]
      _ ≤ factorCoeff * (m : ℝ) ^ (2 * k : ℕ) *
            (C * (m : ℝ) ^ p) := by
        exact mul_le_mul_of_nonneg_left hconstraintm hleftNonneg
      _ = C * factorCoeff *
            ((m : ℝ) ^ (2 * k : ℕ) * (m : ℝ) ^ p) := by
        ring
      _ = (C * factorCoeff) * (m : ℝ) ^ degree := by
        dsimp [degree]
        rw [hpow]
  simpa [rawCandidatePairConstraintMachineWorkAt, pFactor, qFactor,
    Nat.cast_mul] using hmain

/-- The word for one combination: if both candidates decode to block vertices `x`, `y`, their
constraint decodes to `c`, and the cube labels are not cloud compatible under `c`, the
fixed-width encoding of `((x, leftCube), (y, rightCube))`; otherwise `none`. -/
noncomputable def rawCandidatePairWordFromScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate : RawCandidateCode m k)
    (rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)) :
    Option (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) := by
  classical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  change Option (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)
  exact match rawCandidateVertexFromScan? (ell := ell) T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2,
      rawCandidateVertexFromScan? (ell := ell) T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 with
    | some x, some y =>
        match rawCandidateConstraintCodeFromScan? (ell := ell) T hcard hthin hdegree hell
          leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2 with
        | some code =>
            match constraintDecode? code with
            | some c =>
                if hcompatible :
                    (cloudCompatibilityPairs c leftCube rightCube).Nonempty then
                  none
                else
                  some ((canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode
                    ((localCharacteristicGlobalBlockVertexEncode I x, leftCube),
                      (localCharacteristicGlobalBlockVertexEncode I y, rightCube)))
            | none => none
        | none => none
    | _, _ => none

theorem rawCandidatePairWordFromScan?_of_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftSourceBits : Fin m → Bool) (leftBits : LocalSubspaceBitString k)
    (rightSourceBits : Fin m → Bool) (rightBits : LocalSubspaceBitString k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftSourceBits = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftSourceBits leftBits = true)
    (hrightHeader : rawLegitimateHeader? T k rightSourceBits = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightSourceBits rightBits = true) :
    rawCandidatePairWordFromScan? T hcard hthin hdegree hell
        (leftSourceBits, leftBits) (rightSourceBits, rightBits) leftCube rightCube =
      some ((canonicalLocalCharacteristicBLCOrderedPairEncoding
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
        ((localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
              hleftHeader hleftValid), leftCube),
          (localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
              hrightHeader hrightValid), rightCube))) ↔
        localCharacteristicBLCConflictFromScan?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
              hleftHeader hleftValid), leftCube)
          (localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
              hrightHeader hrightValid), rightCube) := by
  classical
  let hconstraint := rawCandidateConstraintCodeFromScan?_of_valid T hcard hthin hdegree hell
    leftSourceBits leftBits rightSourceBits rightBits hleftHeader hleftValid
    hrightHeader hrightValid
  simp only [rawCandidatePairWordFromScan?, rawCandidateVertexFromScan?,
    dite_eq_left hleftHeader, dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid]
  rw [hconstraint]
  cases hgame : globalBlockGameConstraintCodeFromScan
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell
      (rawCandidateVertexOfValid T hcard hthin hdegree leftSourceBits leftBits
        hleftHeader hleftValid)
      (rawCandidateVertexOfValid T hcard hthin hdegree rightSourceBits rightBits
        hrightHeader hrightValid) with
  | none =>
      simp [hgame, localCharacteristicBLCConflictFromScan?,
        localCharacteristicGlobalBlockGameConstraintCodeFromScan?]
  | some code =>
      cases hdecode : constraintDecode? code with
      | none =>
          simp [hgame, hdecode, localCharacteristicBLCConflictFromScan?,
            localCharacteristicGlobalBlockGameConstraintCodeFromScan?]
      | some c =>
          by_cases hcompatible : TransitiveFamily.cloudCompatible c leftCube rightCube
          · have hscan : (cloudCompatibilityPairs c leftCube rightCube).Nonempty :=
              (cloudCompatible_iff_cloudCompatibilityPairs_nonempty c leftCube rightCube).1
                hcompatible
            simp [hgame, hdecode, hcompatible, hscan, localCharacteristicBLCConflictFromScan?,
              localCharacteristicGlobalBlockGameConstraintCodeFromScan?]
          · have hscan : ¬(cloudCompatibilityPairs c leftCube rightCube).Nonempty := by
              intro h
              exact hcompatible
                ((cloudCompatible_iff_cloudCompatibilityPairs_nonempty c leftCube rightCube).2 h)
            simp [hgame, hdecode, hcompatible, hscan, localCharacteristicBLCConflictFromScan?,
              localCharacteristicGlobalBlockGameConstraintCodeFromScan?]
            congr 1

/-- The words of `rawCandidatePairWordFromScan?` over all combinations of two raw candidates and
two cube labels, as a list that may contain duplicates. -/
noncomputable def rawCandidatePairWordsFromScan?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    List (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) := by
  let candidates := rawCandidateCodes (ell := ell) (k := k) T
  let cubes := rawCubeCodes ell
  exact candidates.flatMap (fun leftCandidate =>
    candidates.flatMap (fun rightCandidate =>
      cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromScan? T hcard hthin hdegree hell
            leftCandidate rightCandidate leftCube rightCube))))

theorem rawCandidatePairWordsFromScan_length_le_work
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length ≤
      rawCandidatePairScanWork (ell := ell) (k := k) T := by
  classical
  let candidates : List (RawCandidateCode m k) :=
    rawCandidateCodes (ell := ell) (k := k) T
  let cubes : List (Boolean.BooleanCube (2 ^ ell)) := rawCubeCodes ell
  have hflat_le :
      ∀ {α β : Type} (xs : List α) (f : α → List β) (bound : ℕ),
        (∀ x, (f x).length ≤ bound) →
          (xs.flatMap f).length ≤ xs.length * bound := by
    intro α β xs f bound hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        calc
          (f x).length + (xs.flatMap f).length ≤
              bound + xs.length * bound := Nat.add_le_add (hf x) ih
          _ = (xs.length + 1) * bound := by ring
  have hcube : ∀ leftCandidate rightCandidate : RawCandidateCode m k,
      (cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromScan? T hcard hthin hdegree hell
            leftCandidate rightCandidate leftCube rightCube))).length ≤
        cubes.length * cubes.length := by
    intro leftCandidate rightCandidate
    refine hflat_le
      (α := Boolean.BooleanCube (2 ^ ell))
      (β := Fin (localCharacteristicBLCOrderedPairBitWidth
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool)
      (xs := cubes)
      (f := fun leftCube => cubes.filterMap (fun rightCube =>
        rawCandidatePairWordFromScan? T hcard hthin hdegree hell
          leftCandidate rightCandidate leftCube rightCube))
      (bound := cubes.length) ?_
    intro leftCube
    exact List.length_filterMap_le _ _
  have hmiddle : ∀ leftCandidate : RawCandidateCode m k,
      (candidates.flatMap (fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromScan? T hcard hthin hdegree hell
              leftCandidate rightCandidate leftCube rightCube)))).length ≤
        candidates.length * (cubes.length * cubes.length) := by
    intro leftCandidate
    refine hflat_le
      (α := RawCandidateCode m k)
      (β := Fin (localCharacteristicBLCOrderedPairBitWidth
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool)
      (xs := candidates)
      (f := fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromScan? T hcard hthin hdegree hell
              leftCandidate rightCandidate leftCube rightCube)))
      (bound := cubes.length * cubes.length) ?_
    intro rightCandidate
    exact hcube leftCandidate rightCandidate
  have houter :
      (candidates.flatMap (fun leftCandidate =>
        candidates.flatMap (fun rightCandidate =>
          cubes.flatMap (fun leftCube =>
            cubes.filterMap (fun rightCube =>
              rawCandidatePairWordFromScan? T hcard hthin hdegree hell
                leftCandidate rightCandidate leftCube rightCube))))).length ≤
        candidates.length * (candidates.length * (cubes.length * cubes.length)) := by
    refine hflat_le
      (α := RawCandidateCode m k)
      (β := Fin (localCharacteristicBLCOrderedPairBitWidth
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool)
      (xs := candidates)
      (f := fun leftCandidate =>
        candidates.flatMap (fun rightCandidate =>
          cubes.flatMap (fun leftCube =>
            cubes.filterMap (fun rightCube =>
              rawCandidatePairWordFromScan? T hcard hthin hdegree hell
                leftCandidate rightCandidate leftCube rightCube))))
      (bound := candidates.length * (cubes.length * cubes.length)) ?_
    intro leftCandidate
    exact hmiddle leftCandidate
  change
    (candidates.flatMap (fun leftCandidate =>
      candidates.flatMap (fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromScan? T hcard hthin hdegree hell
              leftCandidate rightCandidate leftCube rightCube))))).length ≤
      candidates.length ^ 2 * cubes.length ^ 2
  calc
    (candidates.flatMap (fun leftCandidate =>
      candidates.flatMap (fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromScan? T hcard hthin hdegree hell
              leftCandidate rightCandidate leftCube rightCube))))).length ≤
        candidates.length * (candidates.length * (cubes.length * cubes.length)) := houter
    _ = candidates.length ^ 2 * cubes.length ^ 2 := by ring

/-- The output work of the word stream: its length times the word width
`localCharacteristicBLCOrderedPairBitWidth`. -/

def rawCandidatePairWordsWireWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) : ℕ :=
  (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length *
    localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k

/-- A bound depending only on `m` on `rawCandidatePairWordsWireWork`: the bound on the number of
combinations times the word width `localCharacteristicBLCOrderedPairBitWidthAt ell k m`. -/
def rawCandidatePairWireWorkAt (ell k m : ℕ) : ℕ :=
  (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
    localCharacteristicBLCOrderedPairBitWidthAt ell k m

/-- A bound depending only on `m` on `rawCandidatePairSlotMachineWork`: constraint computation,
word output and one cloud compatibility scan for every combination. -/
def rawCandidatePairSlotMachineWorkAt (ell k m : ℕ) : ℕ :=
  rawCandidatePairConstraintMachineWorkAt ell k m +
    rawCandidatePairWireWorkAt ell k m +
    (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
      cloudCompatibilityScanWorkAt ell

/-- The coefficient `C` in the bound `rawCandidatePairSlotMachineWorkAt ell k m ≤ C * m ^ (2k + 3)`
of `rawCandidatePairSlotMachineWorkAt_le_polyBound`. -/
def rawCandidatePairSlotMachineWorkPolyBoundAt (ell k : ℕ) : ℕ :=
  let pFactor : ℕ := 2 ^ (2 ^ (3 * k))
  let qFactor : ℕ := 2 ^ (2 ^ ell)
  let rFactor : ℕ := 2 ^ (3 * k)
  let sFactor : ℕ := 2 ^ ell
  (rawCandidateConstraintMachineWorkPolyBoundAt ell k +
      2 * (1 + rFactor + sFactor) + cloudCompatibilityScanWorkAt ell) *
    (pFactor * qFactor) ^ 2

theorem rawCandidatePairWireWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun n => (rawCandidatePairWireWorkAt ell k n : ℝ)) := by
  let pFactor : ℕ := 2 ^ (2 ^ (3 * k))
  let qFactor : ℕ := 2 ^ (2 ^ ell)
  let rFactor : ℕ := 2 ^ (3 * k)
  let sFactor : ℕ := 2 ^ ell
  let bound : ℕ := 2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2
  let degree : ℕ := 2 * k + 1
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro n hn
    have hn1 : 1 ≤ n := by omega
    have hrFactor : rFactor ≤ rFactor * n := by
      simpa using Nat.mul_le_mul_left rFactor hn1
    have hsFactor : sFactor ≤ sFactor * n := by
      simpa using Nat.mul_le_mul_left sFactor hn1
    have hwidth : n + rFactor + sFactor ≤ (1 + rFactor + sFactor) * n := by
      calc
        n + rFactor + sFactor ≤ n + rFactor * n + sFactor * n := by
          exact Nat.add_le_add (Nat.add_le_add (le_refl n) hrFactor) hsFactor
        _ = (1 + rFactor + sFactor) * n := by ring
    have hpow :
        (n ^ k * pFactor) ^ 2 * qFactor ^ 2 =
          (pFactor * qFactor) ^ 2 * n ^ (2 * k) := by
      calc
        (n ^ k * pFactor) ^ 2 * qFactor ^ 2 =
            ((n ^ k * pFactor) * qFactor) ^ 2 := by
          simp only [mul_pow]
        _ = (n ^ k * (pFactor * qFactor)) ^ 2 := by
          congr 1
          ring
        _ = (n ^ k) ^ 2 * (pFactor * qFactor) ^ 2 := by rw [mul_pow]
        _ = n ^ (k * 2) * (pFactor * qFactor) ^ 2 := by rw [← pow_mul]
        _ = (pFactor * qFactor) ^ 2 * n ^ (2 * k) := by
          rw [Nat.mul_comm k 2]
          ring
    have hmain :
        (n ^ k * pFactor) ^ 2 * qFactor ^ 2 *
            (2 * (n + rFactor + sFactor)) ≤ bound * n ^ degree := by
      rw [hpow]
      dsimp [bound, degree]
      calc
        (pFactor * qFactor) ^ 2 * n ^ (2 * k) *
              (2 * (n + rFactor + sFactor)) ≤
            (pFactor * qFactor) ^ 2 * n ^ (2 * k) *
              (2 * ((1 + rFactor + sFactor) * n)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hwidth)
        _ = 2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
              n ^ (2 * k + 1) := by
          rw [pow_succ]
          ring
    have hnat :
        rawCandidatePairWireWorkAt ell k n ≤ (1 + bound) * n ^ degree := by
      dsimp [rawCandidatePairWireWorkAt, localCharacteristicBLCOrderedPairBitWidthAt,
        pFactor, qFactor, rFactor, sFactor, bound, degree]
      calc
        (n ^ k * pFactor) ^ 2 * qFactor ^ 2 *
              (2 * (n + rFactor + sFactor)) ≤ bound * n ^ degree := hmain
        _ ≤ (1 + bound) * n ^ degree := by
          exact Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawCandidatePairWireWorkAt ell k n : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (n : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawCandidatePairWireWorkAt, localCharacteristicBLCOrderedPairBitWidthAt,
      pFactor, qFactor, rFactor, sFactor, bound, degree, Real.rpow_natCast] using hcast

theorem rawCandidatePairWordsWireWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    rawCandidatePairWordsWireWork (k := k) T hcard hthin hdegree hell ≤
      rawCandidatePairWireWorkAt ell k m := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hlength := rawCandidatePairWordsFromScan_length_le_work
    (k := k) T hcard hthin hdegree hell
  have hscan := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
  change
    (rawCandidatePairWordsFromScan? T hcard hthin hdegree hell).length *
        localCharacteristicBLCOrderedPairBitWidth I ell k ≤
      (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
        localCharacteristicBLCOrderedPairBitWidthAt ell k m
  calc
    (rawCandidatePairWordsFromScan? T hcard hthin hdegree hell).length *
        localCharacteristicBLCOrderedPairBitWidth I ell k ≤
        rawCandidatePairScanWork (ell := ell) (k := k) T *
          localCharacteristicBLCOrderedPairBitWidth I ell k :=
      Nat.mul_le_mul_right _ hlength
    _ ≤ (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
          localCharacteristicBLCOrderedPairBitWidth I ell k := by
      exact Nat.mul_le_mul_right _ hscan
    _ = (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
      rw [localCharacteristicBLCOrderedPairBitWidth_eq_at I ell k]
      congr 1

/-- The total work of the candidate-pair scan of `T`: constraint computation, one word of output
and one cloud compatibility scan, charged for every combination, including rejected ones. -/
def rawCandidatePairSlotMachineWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T +
    rawCandidatePairScanWork (ell := ell) (k := k) T *
      localCharacteristicBLCOrderedPairBitWidthAt ell k m +
    rawCandidatePairScanWork (ell := ell) (k := k) T *
      cloudCompatibilityScanWorkAt ell

theorem rawCandidatePairScanWork_le_slotMachineWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairScanWork (ell := ell) (k := k) T ≤
      rawCandidatePairSlotMachineWork (ell := ell) (k := k) T := by
  have hconstraint :
      1 ≤ rawCandidateConstraintMachineWorkAt ell k m m := by
    unfold rawCandidateConstraintMachineWorkAt
    omega
  have hscanConstraint :
      rawCandidatePairScanWork (ell := ell) (k := k) T ≤
        rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T := by
    unfold rawCandidatePairConstraintMachineWork
    simpa using Nat.mul_le_mul_left
      (rawCandidatePairScanWork (ell := ell) (k := k) T) hconstraint
  unfold rawCandidatePairSlotMachineWork
  calc
    rawCandidatePairScanWork (ell := ell) (k := k) T ≤
        rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T :=
      hscanConstraint
    _ ≤ rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
      Nat.le_add_right _ _
    _ ≤ rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            cloudCompatibilityScanWorkAt ell :=
      Nat.le_add_right _ _

theorem rawCandidatePairSlotMachineWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    rawCandidatePairSlotMachineWork (ell := ell) (k := k) T ≤
      rawCandidatePairSlotMachineWorkAt ell k m := by
  unfold rawCandidatePairSlotMachineWork rawCandidatePairSlotMachineWorkAt
  have hconstraint := rawCandidatePairConstraintMachineWork_le_at
    (ell := ell) (k := k) T
  have hscan := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
  calc
    rawCandidatePairConstraintMachineWork (ell := ell) (k := k) T +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            cloudCompatibilityScanWorkAt ell ≤
        rawCandidatePairConstraintMachineWorkAt ell k m +
          (m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2 *
            localCharacteristicBLCOrderedPairBitWidthAt ell k m +
          rawCandidatePairScanWork (ell := ell) (k := k) T *
            cloudCompatibilityScanWorkAt ell := by
      exact Nat.add_le_add
        (Nat.add_le_add hconstraint
          (Nat.mul_le_mul_right _ hscan)) (le_refl _)
    _ ≤ rawCandidatePairSlotMachineWorkAt ell k m := by
      unfold rawCandidatePairSlotMachineWorkAt rawCandidatePairWireWorkAt
      exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ hscan)

theorem rawCandidatePairSlotMachineWorkAt_le_polyBound
    {ell k m : ℕ} (hm : 2 ≤ m) :
    rawCandidatePairSlotMachineWorkAt ell k m ≤
      rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) := by
  let pFactor : ℕ := 2 ^ (2 ^ (3 * k))
  let qFactor : ℕ := 2 ^ (2 ^ ell)
  let rFactor : ℕ := 2 ^ (3 * k)
  let sFactor : ℕ := 2 ^ ell
  let B : ℕ := rawCandidateConstraintMachineWorkPolyBoundAt ell k
  have hm1 : 1 ≤ m := by omega
  have hcarrier :
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 =
        (pFactor * qFactor) ^ 2 * m ^ (2 * k) := by
    calc
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 =
          ((m ^ k * pFactor) * qFactor) ^ 2 := by
        simp only [mul_pow]
      _ = (m ^ k * (pFactor * qFactor)) ^ 2 := by
        congr 1
        ring
      _ = (m ^ k) ^ 2 * (pFactor * qFactor) ^ 2 := by rw [mul_pow]
      _ = m ^ (k * 2) * (pFactor * qFactor) ^ 2 := by rw [← pow_mul]
      _ = (pFactor * qFactor) ^ 2 * m ^ (2 * k) := by
        rw [Nat.mul_comm k 2]
        ring
  have hmPow2 : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm1 2
  have hmPow3 : 1 ≤ m ^ 3 := one_le_pow_of_one_le' hm1 3
  have hpowWire : m ^ (2 * k + 1) ≤ m ^ (2 * k + 3) := by
    calc
      m ^ (2 * k + 1) = m ^ (2 * k + 1) * 1 := by simp
      _ ≤ m ^ (2 * k + 1) * m ^ 2 := Nat.mul_le_mul_left _ hmPow2
      _ = m ^ (2 * k + 3) := by
        rw [← pow_add]
  have hpowCloud : m ^ (2 * k) ≤ m ^ (2 * k + 3) := by
    calc
      m ^ (2 * k) = m ^ (2 * k) * 1 := by simp
      _ ≤ m ^ (2 * k) * m ^ 3 := Nat.mul_le_mul_left _ hmPow3
      _ = m ^ (2 * k + 3) := by
        rw [← pow_add]
  have hpowPer : m ^ (2 * k) * m ^ 3 = m ^ (2 * k + 3) := by
    rw [← pow_add]
  have hper := rawCandidateConstraintMachineWorkAt_le_polyBound
    (ell := ell) (k := k) hm
  have hconstraint :
      rawCandidatePairConstraintMachineWorkAt ell k m ≤
        B * (pFactor * qFactor) ^ 2 * m ^ (2 * k + 3) := by
    unfold rawCandidatePairConstraintMachineWorkAt
    calc
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 *
            rawCandidateConstraintMachineWorkAt ell k m m ≤
          (m ^ k * pFactor) ^ 2 * qFactor ^ 2 * (B * m ^ 3) :=
        Nat.mul_le_mul_left _ hper
      _ = B * (pFactor * qFactor) ^ 2 * m ^ (2 * k + 3) := by
        rw [hcarrier]
        calc
          (pFactor * qFactor) ^ 2 * m ^ (2 * k) * (B * m ^ 3) =
              B * (pFactor * qFactor) ^ 2 *
                (m ^ (2 * k) * m ^ 3) := by ring
          _ = B * (pFactor * qFactor) ^ 2 * m ^ (2 * k + 3) := by
            rw [hpowPer]
  have hwidth : m + rFactor + sFactor ≤
      (1 + rFactor + sFactor) * m := by
    have hrFactor : rFactor ≤ rFactor * m := by
      simpa using Nat.mul_le_mul_left rFactor hm1
    have hsFactor : sFactor ≤ sFactor * m := by
      simpa using Nat.mul_le_mul_left sFactor hm1
    calc
      m + rFactor + sFactor ≤ m + rFactor * m + sFactor * m := by
        exact Nat.add_le_add (Nat.add_le_add (le_refl m) hrFactor) hsFactor
      _ = (1 + rFactor + sFactor) * m := by ring
  have hwire :
      rawCandidatePairWireWorkAt ell k m ≤
        2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
          m ^ (2 * k + 3) := by
    unfold rawCandidatePairWireWorkAt localCharacteristicBLCOrderedPairBitWidthAt
    change
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 *
          (2 * (m + rFactor + sFactor)) ≤
        2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
          m ^ (2 * k + 3)
    calc
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 *
            (2 * (m + rFactor + sFactor)) ≤
          (m ^ k * pFactor) ^ 2 * qFactor ^ 2 *
            (2 * ((1 + rFactor + sFactor) * m)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hwidth)
      _ = 2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
            m ^ (2 * k + 1) := by
        rw [hcarrier, pow_succ]
        ring
      _ ≤ 2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
            m ^ (2 * k + 3) :=
        Nat.mul_le_mul_left _ hpowWire
  have hcloud :
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 * cloudCompatibilityScanWorkAt ell ≤
        cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2 *
          m ^ (2 * k + 3) := by
    calc
      (m ^ k * pFactor) ^ 2 * qFactor ^ 2 * cloudCompatibilityScanWorkAt ell =
          cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2 *
            m ^ (2 * k) := by
        rw [hcarrier]
        ring
      _ ≤ cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2 *
            m ^ (2 * k + 3) := Nat.mul_le_mul_left _ hpowCloud
  have hsum :
      rawCandidatePairSlotMachineWorkAt ell k m ≤
        (B * (pFactor * qFactor) ^ 2 +
            2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 +
            cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2) *
          m ^ (2 * k + 3) := by
    unfold rawCandidatePairSlotMachineWorkAt
    change
      rawCandidatePairConstraintMachineWorkAt ell k m +
          rawCandidatePairWireWorkAt ell k m +
          (m ^ k * pFactor) ^ 2 * qFactor ^ 2 * cloudCompatibilityScanWorkAt ell ≤
        (B * (pFactor * qFactor) ^ 2 +
            2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 +
            cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2) *
          m ^ (2 * k + 3)
    calc
      rawCandidatePairConstraintMachineWorkAt ell k m +
            rawCandidatePairWireWorkAt ell k m +
            (m ^ k * pFactor) ^ 2 * qFactor ^ 2 * cloudCompatibilityScanWorkAt ell ≤
          B * (pFactor * qFactor) ^ 2 * m ^ (2 * k + 3) +
            2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 *
              m ^ (2 * k + 3) +
            cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2 *
              m ^ (2 * k + 3) :=
        Nat.add_le_add (Nat.add_le_add hconstraint hwire) hcloud
      _ = (B * (pFactor * qFactor) ^ 2 +
            2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 +
            cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2) *
          m ^ (2 * k + 3) := by ring
  calc
    rawCandidatePairSlotMachineWorkAt ell k m ≤
        (B * (pFactor * qFactor) ^ 2 +
            2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 2 +
            cloudCompatibilityScanWorkAt ell * (pFactor * qFactor) ^ 2) *
          m ^ (2 * k + 3) := hsum
    _ = rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) := by
      dsimp [rawCandidatePairSlotMachineWorkPolyBoundAt, B, pFactor, qFactor,
        rFactor, sFactor]
      ring

theorem rawCandidatePairSlotMachineWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidatePairSlotMachineWorkAt ell k m : ℝ)) := by
  let degree : ℕ := 2 * k + 3
  refine ⟨(1 + rawCandidatePairSlotMachineWorkPolyBoundAt ell k : ℕ),
    (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + rawCandidatePairSlotMachineWorkPolyBoundAt ell k by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hnat :
        rawCandidatePairSlotMachineWorkAt ell k m ≤
          (1 + rawCandidatePairSlotMachineWorkPolyBoundAt ell k) * m ^ degree := by
      dsimp [degree]
      calc
        rawCandidatePairSlotMachineWorkAt ell k m ≤
            rawCandidatePairSlotMachineWorkPolyBoundAt ell k * m ^ (2 * k + 3) := by
              exact rawCandidatePairSlotMachineWorkAt_le_polyBound hm
        _ ≤ (1 + rawCandidatePairSlotMachineWorkPolyBoundAt ell k) * m ^ (2 * k + 3) :=
          Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawCandidatePairSlotMachineWorkAt ell k m : ℝ) ≤
          ((1 + rawCandidatePairSlotMachineWorkPolyBoundAt ell k : ℕ) : ℝ) *
            (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawCandidatePairSlotMachineWorkAt, rawCandidatePairWireWorkAt,
      localCharacteristicBLCOrderedPairBitWidthAt, degree, Real.rpow_natCast] using hcast

/-! ## Work of source validation and candidate enumeration -/

/-- `2 m (n + 1)`: two passes over the `m` source rows of `n + 1` bits, one to read the
row-major wire and one to form the row supports, before the three promise checks. -/
def rawSourceTableMaterializationWorkAt (n m : ℕ) : ℕ :=
  2 * m * (n + 1)

/-- `m (n + 1)`: the work of checking that every source row has three variables
(`Raw.sourceCardValid?`). -/
def rawSourceCardCheckWorkAt (n m : ℕ) : ℕ :=
  m * (n + 1)

/-- `m² (n + 1)`: the work of checking that two rows share at most one variable, over all pairs
of rows (`Raw.sourcePairwiseThin?`). -/
def rawSourcePairwiseThinCheckWorkAt (n m : ℕ) : ℕ :=
  m ^ 2 * (n + 1)

/-- `n (m + 1)`: the work of checking that every variable lies in five equations
(`Raw.sourceDegreeFive?`). -/
def rawSourceDegreeFiveCheckWorkAt (n m : ℕ) : ℕ :=
  n * (m + 1)

/-- The work of reading the source rows and running the three promise checks. -/
def rawSourceValidationMachineWorkAt (n m : ℕ) : ℕ :=
  1 + rawSourceTableMaterializationWorkAt n m +
    rawSourceCardCheckWorkAt n m +
    rawSourcePairwiseThinCheckWorkAt n m +
    rawSourceDegreeFiveCheckWorkAt n m

theorem rawSourceValidationMachineWorkAt_le_sourceSize
    {n m : ℕ} (hn : n ≤ m) (hm : 1 ≤ m) :
    rawSourceValidationMachineWorkAt n m ≤ 11 * m ^ 3 := by
  have hnplus : n + 1 ≤ 2 * m := by omega
  have hmplus : m + 1 ≤ 2 * m := by omega
  have hmaterial : 2 * m * (n + 1) ≤ 4 * m ^ 2 := by
    calc
      2 * m * (n + 1) ≤ 2 * m * (2 * m) :=
        Nat.mul_le_mul_left (2 * m) hnplus
      _ = 4 * m ^ 2 := by ring
  have hcard : m * (n + 1) ≤ 2 * m ^ 2 := by
    calc
      m * (n + 1) ≤ m * (2 * m) := Nat.mul_le_mul_left m hnplus
      _ = 2 * m ^ 2 := by ring
  have hthin : m ^ 2 * (n + 1) ≤ 2 * m ^ 3 := by
    calc
      m ^ 2 * (n + 1) ≤ m ^ 2 * (2 * m) :=
        Nat.mul_le_mul_left (m ^ 2) hnplus
      _ = 2 * m ^ 3 := by ring
  have hdegree : n * (m + 1) ≤ 2 * m ^ 2 := by
    calc
      n * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hn
      _ ≤ m * (2 * m) := Nat.mul_le_mul_left m hmplus
      _ = 2 * m ^ 2 := by ring
  have hm2 : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm 2
  have hm3 : 1 ≤ m ^ 3 := one_le_pow_of_one_le' hm 3
  have hm2le3 : m ^ 2 ≤ m ^ 3 := by
    calc
      m ^ 2 = m ^ 2 * 1 := by simp
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
      _ = m ^ 3 := by ring
  unfold rawSourceValidationMachineWorkAt rawSourceTableMaterializationWorkAt
    rawSourceCardCheckWorkAt rawSourcePairwiseThinCheckWorkAt
    rawSourceDegreeFiveCheckWorkAt
  calc
    1 + 2 * m * (n + 1) + m * (n + 1) + m ^ 2 * (n + 1) + n * (m + 1) ≤
        1 + 4 * m ^ 2 + 2 * m ^ 2 + 2 * m ^ 3 + 2 * m ^ 2 := by
      omega
    _ ≤ m ^ 3 + 4 * m ^ 3 + 2 * m ^ 3 + 2 * m ^ 3 + 2 * m ^ 3 := by
      omega
    _ = 11 * m ^ 3 := by ring

/-- A bound on the work of the header test for one tuple code: reading the code, the pairwise
scan of the selected rows, and the `rawRowsLegitB?` scan over two variable coordinates and a
source row. -/
def rawCandidateHeaderWorkAt (n m k : ℕ) : ℕ :=
  1 + k + m + m ^ 2 * (n + 1) + m ^ 3 * (n + 1) ^ 2

/-- A bound on the work of the local-table test for one candidate: form the selected support,
map all local vectors to ambient rows, and run the three pivot-rank computations of
`rawLocalBlockSpanValid?`. -/
def rawCandidateLocalValidationWorkAt (k n m : ℕ) : ℕ :=
  1 + m * (n + 1) + 2 ^ (3 * k) * (n + 1) +
    3 * ((2 ^ (3 * k) + m) * (2 * (2 ^ (3 * k) + m) + 1) * (n + 1))

theorem rawCandidateHeaderWorkAt_mono_ambient
    {n m k : ℕ} (hn : n ≤ m) :
    rawCandidateHeaderWorkAt n m k ≤ rawCandidateHeaderWorkAt m m k := by
  have hnplus : n + 1 ≤ m + 1 := Nat.add_le_add_right hn 1
  have hnpow : (n + 1) ^ 2 ≤ (m + 1) ^ 2 :=
    Nat.pow_le_pow_left hnplus 2
  have hfirst : m ^ 2 * (n + 1) ≤ m ^ 2 * (m + 1) :=
    Nat.mul_le_mul_left _ hnplus
  have hsecond : m ^ 3 * (n + 1) ^ 2 ≤ m ^ 3 * (m + 1) ^ 2 :=
    Nat.mul_le_mul_left _ hnpow
  unfold rawCandidateHeaderWorkAt
  omega

theorem rawCandidateLocalValidationWorkAt_mono_ambient
    {k n m : ℕ} (hn : n ≤ m) :
    rawCandidateLocalValidationWorkAt k n m ≤ rawCandidateLocalValidationWorkAt k m m := by
  have hnplus : n + 1 ≤ m + 1 := Nat.add_le_add_right hn 1
  have hfirst : m * (n + 1) ≤ m * (m + 1) := Nat.mul_le_mul_left _ hnplus
  have hsecond : 2 ^ (3 * k) * (n + 1) ≤ 2 ^ (3 * k) * (m + 1) :=
    Nat.mul_le_mul_left _ hnplus
  have hthird :
      (2 ^ (3 * k) + m) * (2 * (2 ^ (3 * k) + m) + 1) * (n + 1) ≤
        (2 ^ (3 * k) + m) * (2 * (2 ^ (3 * k) + m) + 1) * (m + 1) :=
    Nat.mul_le_mul_left _ hnplus
  unfold rawCandidateLocalValidationWorkAt
  omega

theorem rawCandidateHeaderWorkAt_le_polyBound
    {k m : ℕ} (hm : 1 ≤ m) :
    rawCandidateHeaderWorkAt m m k ≤ (k + 8) * m ^ 5 := by
  have hmplus : m + 1 ≤ 2 * m := by omega
  have hm2 : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm 2
  have hm3 : 1 ≤ m ^ 3 := one_le_pow_of_one_le' hm 3
  have hm5 : 1 ≤ m ^ 5 := one_le_pow_of_one_le' hm 5
  have hmle5 : m ≤ m ^ 5 := by
    calc
      m = m * 1 := by simp
      _ ≤ m * m ^ 4 := Nat.mul_le_mul_left _ (one_le_pow_of_one_le' hm 4)
      _ = m ^ 5 := by ring
  have hm3le5 : m ^ 3 ≤ m ^ 5 := by
    calc
      m ^ 3 = m ^ 3 * 1 := by simp
      _ ≤ m ^ 3 * m ^ 2 := Nat.mul_le_mul_left _ hm2
      _ = m ^ 5 := by rw [← pow_add]
  have hconst : 1 + k ≤ (k + 1) * m ^ 5 := by
    calc
      1 + k = k + 1 := by omega
      _ ≤ (k + 1) * m ^ 5 := by
        simpa using Nat.mul_le_mul_left (k + 1) hm5
  have hrow : m ^ 2 * (m + 1) ≤ 2 * m ^ 3 := by
    calc
      m ^ 2 * (m + 1) ≤ m ^ 2 * (2 * m) :=
        Nat.mul_le_mul_left (m ^ 2) hmplus
      _ = 2 * m ^ 3 := by ring
  have hlegit : m ^ 3 * (m + 1) ^ 2 ≤ 4 * m ^ 5 := by
    have hsq : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hmplus 2
    calc
      m ^ 3 * (m + 1) ^ 2 ≤ m ^ 3 * (2 * m) ^ 2 :=
        Nat.mul_le_mul_left _ hsq
      _ = 4 * m ^ 5 := by ring
  unfold rawCandidateHeaderWorkAt
  calc
    1 + k + m + m ^ 2 * (m + 1) + m ^ 3 * (m + 1) ^ 2 ≤
        (k + 1) * m ^ 5 + m ^ 5 + 2 * m ^ 3 + 4 * m ^ 5 := by
      omega
    _ ≤ (k + 1) * m ^ 5 + m ^ 5 + 2 * m ^ 5 + 4 * m ^ 5 := by
      omega
    _ = (k + 8) * m ^ 5 := by ring

theorem rawCandidateLocalValidationWorkAt_le_polyBound
    {k m : ℕ} (hm : 1 ≤ m) :
    rawCandidateLocalValidationWorkAt k m m ≤
      (3 + 2 * 2 ^ (3 * k) +
        6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)) * m ^ 3 := by
  let p : ℕ := 2 ^ (3 * k)
  have hmplus : m + 1 ≤ 2 * m := by omega
  have hm3 : 1 ≤ m ^ 3 := one_le_pow_of_one_le' hm 3
  have hm2le3 : m ^ 2 ≤ m ^ 3 := by
    calc
      m ^ 2 = m ^ 2 * 1 := by simp
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
      _ = m ^ 3 := by ring
  have hmn : m * (m + 1) ≤ 2 * m ^ 3 := by
    calc
      m * (m + 1) ≤ m * (2 * m) := Nat.mul_le_mul_left m hmplus
      _ = 2 * m ^ 2 := by ring
      _ ≤ 2 * m ^ 3 := Nat.mul_le_mul_left 2 hm2le3
  have hpn : p * (m + 1) ≤ 2 * p * m ^ 3 := by
    calc
      p * (m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hmplus
      _ = 2 * p * m := by ring
      _ ≤ 2 * p * m ^ 3 := by
        exact Nat.mul_le_mul_left (2 * p)
          (calc
            m = m * 1 := by simp
            _ ≤ m * m ^ 2 := Nat.mul_le_mul_left _ (one_le_pow_of_one_le' hm 2)
            _ = m ^ 3 := by ring)
  have hbase : p + m ≤ (p + 1) * m := by
    calc
      p + m ≤ p * m + m := by
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left p hm) m
      _ = (p + 1) * m := by ring
  have hcoeff : 2 * (p + m) + 1 ≤ (2 * p + 3) * m := by
    calc
      2 * (p + m) + 1 ≤ 2 * ((p + 1) * m) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbase) 1
      _ ≤ (2 * p + 3) * m := by
        calc
          2 * ((p + 1) * m) + 1 = 2 * p * m + 2 * m + 1 := by ring
          _ ≤ 2 * p * m + 3 * m := by
            exact Nat.add_le_add_left (show 2 * m + 1 ≤ 3 * m by omega) (2 * p * m)
          _ = (2 * p + 3) * m := by ring
  have hrank :
      3 * ((p + m) * (2 * (p + m) + 1) * (m + 1)) ≤
        6 * (p + 1) * (2 * p + 3) * m ^ 3 := by
    calc
      3 * ((p + m) * (2 * (p + m) + 1) * (m + 1)) ≤
          3 * ((p + 1) * m * ((2 * p + 3) * m) * (2 * m)) := by
        exact Nat.mul_le_mul_left 3
          (Nat.mul_le_mul
            (Nat.mul_le_mul hbase hcoeff) hmplus)
      _ = 6 * (p + 1) * (2 * p + 3) * m ^ 3 := by ring
  have hconst : 1 ≤ m ^ 3 := hm3
  have htotal :
      1 + m * (m + 1) + p * (m + 1) +
          3 * ((p + m) * (2 * (p + m) + 1) * (m + 1)) ≤
        m ^ 3 + 2 * m ^ 3 + 2 * p * m ^ 3 +
          6 * (p + 1) * (2 * p + 3) * m ^ 3 := by
    omega
  calc
    rawCandidateLocalValidationWorkAt k m m ≤
        m ^ 3 + 2 * m ^ 3 + 2 * 2 ^ (3 * k) * m ^ 3 +
          6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3) * m ^ 3 := by
      simpa [rawCandidateLocalValidationWorkAt, p] using htotal
    _ = (3 + 2 * 2 ^ (3 * k) +
        6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)) * m ^ 3 := by ring

/-- The work of building the candidate list `rawCandidateCodes T`: the header test for each of
the `m^k` tuple codes, and the local-table test for each pair of a legitimate header and a local
table. -/
def rawCandidateEnumerationWork
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) : ℕ :=
  m ^ k * rawCandidateHeaderWorkAt n m k +
    (rawLegitimateHeaderCodes T k).length *
      (rawLocalCharacteristicTableCodes k).length *
        rawCandidateLocalValidationWorkAt k n m

/-- A bound depending only on `m` on `rawCandidateEnumerationWork`, using at most `m^k` legitimate
headers and `2^(2^(3k))` local tables. -/
def rawCandidateEnumerationWorkAt (k m : ℕ) : ℕ :=
  m ^ k * rawCandidateHeaderWorkAt m m k +
    m ^ k * 2 ^ (2 ^ (3 * k)) * rawCandidateLocalValidationWorkAt k m m

theorem rawLocalCharacteristicTableCodes_length_eq (k : ℕ) :
    (rawLocalCharacteristicTableCodes k).length = 2 ^ (2 ^ (3 * k)) := by
  unfold rawLocalCharacteristicTableCodes
  rw [List.length_map,
    ← List.toFinset_card_of_nodup
      (ExecutableSourceEncoding.Raw.finList_nodup (2 ^ (2 ^ (3 * k)))),
    ExecutableSourceEncoding.Raw.finList_toFinset]
  simp

theorem rawCandidateEnumerationWork_le_at
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hn : n ≤ m) :
    rawCandidateEnumerationWork (k := k) T ≤
      rawCandidateEnumerationWorkAt k m := by
  have hheader := rawCandidateHeaderWorkAt_mono_ambient (n := n) (m := m) (k := k) hn
  have hlocal := rawCandidateLocalValidationWorkAt_mono_ambient (k := k) (n := n) (m := m) hn
  have hheaders := rawLegitimateHeaderCodes_length_le (k := k) T
  have htables := rawLocalCharacteristicTableCodes_length_eq k
  unfold rawCandidateEnumerationWork rawCandidateEnumerationWorkAt
  rw [htables]
  calc
    m ^ k * rawCandidateHeaderWorkAt n m k +
          (rawLegitimateHeaderCodes T k).length *
            2 ^ (2 ^ (3 * k)) * rawCandidateLocalValidationWorkAt k n m ≤
        m ^ k * rawCandidateHeaderWorkAt m m k +
          m ^ k * 2 ^ (2 ^ (3 * k)) * rawCandidateLocalValidationWorkAt k n m := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hheader)
        (by
          simpa [Nat.mul_assoc] using
            Nat.mul_le_mul_right
              (2 ^ (2 ^ (3 * k)) * rawCandidateLocalValidationWorkAt k n m)
              hheaders)
    _ ≤ m ^ k * rawCandidateHeaderWorkAt m m k +
          m ^ k * 2 ^ (2 ^ (3 * k)) * rawCandidateLocalValidationWorkAt k m m := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hlocal) _

theorem rawCandidateEnumerationWorkAt_le_polyBound
    {k m : ℕ} (hm : 1 ≤ m) :
    rawCandidateEnumerationWorkAt k m ≤
      ((k + 8) + 2 ^ (2 ^ (3 * k)) *
        (3 + 2 * 2 ^ (3 * k) +
          6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3))) * m ^ (k + 5) := by
  let Q : ℕ := 2 ^ (2 ^ (3 * k))
  let L : ℕ := 3 + 2 * 2 ^ (3 * k) +
    6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)
  have hheader := rawCandidateHeaderWorkAt_le_polyBound (k := k) hm
  have hlocal := rawCandidateLocalValidationWorkAt_le_polyBound (k := k) hm
  have hm2 : 1 ≤ m ^ 2 := one_le_pow_of_one_le' hm 2
  have hlocal5 : rawCandidateLocalValidationWorkAt k m m ≤ L * m ^ 5 := by
    dsimp [L]
    calc
      rawCandidateLocalValidationWorkAt k m m ≤
          (3 + 2 * 2 ^ (3 * k) +
            6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)) * m ^ 3 := hlocal
      _ ≤ (3 + 2 * 2 ^ (3 * k) +
            6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)) * m ^ 5 := by
        exact Nat.mul_le_mul_left _
          (calc
            m ^ 3 = m ^ 3 * 1 := by simp
            _ ≤ m ^ 3 * m ^ 2 := Nat.mul_le_mul_left _ hm2
            _ = m ^ 5 := by rw [← pow_add])
  have hpow : m ^ k * m ^ 5 = m ^ (k + 5) := by rw [← pow_add]
  have hcoeff :
      m ^ k * rawCandidateHeaderWorkAt m m k +
          m ^ k * Q * rawCandidateLocalValidationWorkAt k m m ≤
        m ^ k * ((k + 8) * m ^ 5) + m ^ k * Q * (L * m ^ 5) := by
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ hheader)
      (Nat.mul_le_mul_left (m ^ k * Q) hlocal5)
  calc
    rawCandidateEnumerationWorkAt k m ≤
        m ^ k * ((k + 8) * m ^ 5) + m ^ k * Q * (L * m ^ 5) := by
      unfold rawCandidateEnumerationWorkAt
      simpa [Q, L] using hcoeff
    _ = (k + 8 + Q * L) * (m ^ k * m ^ 5) := by ring
    _ = (k + 8 + Q * L) * m ^ (k + 5) := by rw [hpow]
    _ = ((k + 8) + 2 ^ (2 ^ (3 * k)) *
        (3 + 2 * 2 ^ (3 * k) +
          6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3))) * m ^ (k + 5) := by
      simp [Q, L]

theorem rawCandidateEnumerationWorkAt_polyInN (k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidateEnumerationWorkAt k m : ℝ)) := by
  let degree : ℕ := k + 5
  let bound : ℕ := (k + 8) + 2 ^ (2 ^ (3 * k)) *
    (3 + 2 * 2 ^ (3 * k) +
      6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3))
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hnat :
        rawCandidateEnumerationWorkAt k m ≤
          (1 + bound) * m ^ degree := by
      dsimp [degree, bound]
      calc
        rawCandidateEnumerationWorkAt k m ≤ bound * m ^ (k + 5) := by
          exact rawCandidateEnumerationWorkAt_le_polyBound (by omega)
        _ ≤ (1 + bound) * m ^ (k + 5) :=
          Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawCandidateEnumerationWorkAt k m : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawCandidateEnumerationWorkAt, degree, bound, Real.rpow_natCast] using hcast

/-! ## Duplicate elimination and the total work -/

/-- The work of removing duplicates from the word stream with `List.toFinset`. Each word is
compared with the words kept so far, and a comparison of two words costs one step per bit, so the
square of the stream length times the word width bounds the total. -/
def rawCandidatePairDuplicateEliminationWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) : ℕ :=
  (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length ^ 2 *
    localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k

/-- A bound depending only on `m` on `rawCandidatePairDuplicateEliminationWork`. -/
def rawCandidatePairDuplicateEliminationWorkAt (ell k m : ℕ) : ℕ :=
  (((m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2) ^ 2) *
    localCharacteristicBLCOrderedPairBitWidthAt ell k m

theorem rawCandidatePairDuplicateEliminationWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    rawCandidatePairDuplicateEliminationWork (k := k) T hcard hthin hdegree hell ≤
      rawCandidatePairDuplicateEliminationWorkAt ell k m := by
  have hlength := rawCandidatePairWordsFromScan_length_le_work
    (k := k) T hcard hthin hdegree hell
  have hscan := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
  have hlengthSq :
      (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length ^ 2 ≤
        rawCandidatePairScanWork (ell := ell) (k := k) T ^ 2 :=
    Nat.pow_le_pow_left hlength 2
  have hscanSq :
      rawCandidatePairScanWork (ell := ell) (k := k) T ^ 2 ≤
        ((m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hscan 2
  unfold rawCandidatePairDuplicateEliminationWork
    rawCandidatePairDuplicateEliminationWorkAt
  change
    (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length ^ 2 *
        localCharacteristicBLCOrderedPairBitWidthAt ell k m ≤
      ((m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2) ^ 2 *
        localCharacteristicBLCOrderedPairBitWidthAt ell k m
  calc
    (rawCandidatePairWordsFromScan? (k := k) T hcard hthin hdegree hell).length ^ 2 *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m ≤
        rawCandidatePairScanWork (ell := ell) (k := k) T ^ 2 *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
      Nat.mul_le_mul_right _ hlengthSq
    _ ≤ ((m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 * (2 ^ (2 ^ ell)) ^ 2) ^ 2 *
          localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
      Nat.mul_le_mul_right _ hscanSq

/-- The coefficient `C` in the bound
`rawCandidatePairDuplicateEliminationWorkAt ell k m ≤ C * m ^ (4k + 1)` of
`rawCandidatePairDuplicateEliminationWorkAt_le_polyBound`. -/
def rawCandidatePairDuplicateEliminationWorkPolyBoundAt (ell k : ℕ) : ℕ :=
  2 * (1 + 2 ^ (3 * k) + 2 ^ ell) *
    (2 ^ (2 ^ (3 * k)) * 2 ^ (2 ^ ell)) ^ 4

theorem rawCandidatePairDuplicateEliminationWorkAt_le_polyBound
    {ell k m : ℕ} (hm : 1 ≤ m) :
    rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
      rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k * m ^ (4 * k + 1) := by
  let pFactor : ℕ := 2 ^ (2 ^ (3 * k))
  let qFactor : ℕ := 2 ^ (2 ^ ell)
  let rFactor : ℕ := 2 ^ (3 * k)
  let sFactor : ℕ := 2 ^ ell
  let bound : ℕ := 2 * (1 + rFactor + sFactor) * (pFactor * qFactor) ^ 4
  have hcarrier :
      ((m ^ k * pFactor) ^ 2 * qFactor ^ 2) ^ 2 =
        (pFactor * qFactor) ^ 4 * m ^ (4 * k) := by
    calc
      ((m ^ k * pFactor) ^ 2 * qFactor ^ 2) ^ 2 =
          ((m ^ k * pFactor) * qFactor) ^ 4 := by ring
      _ = (m ^ k * (pFactor * qFactor)) ^ 4 := by
        congr 1
        ring
      _ = (m ^ k) ^ 4 * (pFactor * qFactor) ^ 4 := by rw [mul_pow]
      _ = m ^ (k * 4) * (pFactor * qFactor) ^ 4 := by rw [← pow_mul]
      _ = (pFactor * qFactor) ^ 4 * m ^ (4 * k) := by
        rw [Nat.mul_comm k 4]
        ring
  have hwidthBase : m + rFactor + sFactor ≤
      (1 + rFactor + sFactor) * m := by
    have hrFactor : rFactor ≤ rFactor * m := by
      simpa using Nat.mul_le_mul_left rFactor hm
    have hsFactor : sFactor ≤ sFactor * m := by
      simpa using Nat.mul_le_mul_left sFactor hm
    calc
      m + rFactor + sFactor ≤ m + rFactor * m + sFactor * m := by
        exact Nat.add_le_add (Nat.add_le_add (le_refl m) hrFactor) hsFactor
      _ = (1 + rFactor + sFactor) * m := by ring
  have hwidth : 2 * (m + rFactor + sFactor) ≤
      2 * ((1 + rFactor + sFactor) * m) :=
    Nat.mul_le_mul_left 2 hwidthBase
  have hmain :
      rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
        bound * m ^ (4 * k + 1) := by
    unfold rawCandidatePairDuplicateEliminationWorkAt
    change
      ((m ^ k * pFactor) ^ 2 * qFactor ^ 2) ^ 2 *
          (2 * (m + rFactor + sFactor)) ≤
        bound * m ^ (4 * k + 1)
    rw [hcarrier]
    calc
      (pFactor * qFactor) ^ 4 * m ^ (4 * k) *
            (2 * (m + rFactor + sFactor)) ≤
          (pFactor * qFactor) ^ 4 * m ^ (4 * k) *
            (2 * ((1 + rFactor + sFactor) * m)) :=
        Nat.mul_le_mul_left _ hwidth
      _ = bound * m ^ (4 * k + 1) := by
        dsimp [bound]
        rw [pow_succ]
        ring
  calc
    rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
        bound * m ^ (4 * k + 1) := hmain
    _ = rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k * m ^ (4 * k + 1) := by
      dsimp [rawCandidatePairDuplicateEliminationWorkPolyBoundAt, bound,
        pFactor, qFactor, rFactor, sFactor]

theorem rawCandidatePairDuplicateEliminationWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawCandidatePairDuplicateEliminationWorkAt ell k m : ℝ)) := by
  let degree : ℕ := 4 * k + 1
  let bound : ℕ := rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hnat :
        rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
          (1 + bound) * m ^ degree := by
      dsimp [degree, bound]
      calc
        rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
            rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k * m ^ (4 * k + 1) := by
              exact rawCandidatePairDuplicateEliminationWorkAt_le_polyBound (by omega)
        _ ≤ (1 + rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k) *
              m ^ (4 * k + 1) := Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawCandidatePairDuplicateEliminationWorkAt ell k m : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawCandidatePairDuplicateEliminationWorkAt, degree, bound,
      Real.rpow_natCast] using hcast

/-- The total work of computing the relation table from a validated source table `T`: candidate
enumeration, the candidate-pair scan and duplicate elimination. -/
def rawValidatedRelationTableMachineWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) : ℕ :=
  rawCandidateEnumerationWork (k := k) T +
    rawCandidatePairSlotMachineWork (ell := ell) (k := k) T +
    rawCandidatePairDuplicateEliminationWork (k := k) T hcard hthin hdegree hell

/-- A bound depending only on `m` on `rawValidatedRelationTableMachineWork`. -/
def rawValidatedRelationTableMachineWorkAt (ell k m : ℕ) : ℕ :=
  rawCandidateEnumerationWorkAt k m +
    rawCandidatePairSlotMachineWorkAt ell k m +
    rawCandidatePairDuplicateEliminationWorkAt ell k m

/-- The coefficient `C` in the bound
`rawValidatedRelationTableMachineWorkAt ell k m ≤ C * m ^ (4k + 5)` of
`rawValidatedRelationTableMachineWorkAt_le_polyBound`. -/
def rawValidatedRelationTableMachineWorkPolyBoundAt (ell k : ℕ) : ℕ :=
  (k + 8) + 2 ^ (2 ^ (3 * k)) *
      (3 + 2 * 2 ^ (3 * k) +
        6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3)) +
    rawCandidatePairSlotMachineWorkPolyBoundAt ell k +
    rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k

theorem rawValidatedRelationTableMachineWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (hn : n ≤ m) :
    rawValidatedRelationTableMachineWork (k := k) T hcard hthin hdegree hell ≤
      rawValidatedRelationTableMachineWorkAt ell k m := by
  have hcand := rawCandidateEnumerationWork_le_at (k := k) T hn
  have hslot := rawCandidatePairSlotMachineWork_le_at
    (ell := ell) (k := k) T
  have hdedup := rawCandidatePairDuplicateEliminationWork_le_at
    (ell := ell) (k := k) T hcard hthin hdegree hell
  unfold rawValidatedRelationTableMachineWork rawValidatedRelationTableMachineWorkAt
  exact Nat.add_le_add (Nat.add_le_add hcand hslot) hdedup

theorem rawValidatedRelationTableMachineWorkAt_le_polyBound
    {ell k m : ℕ} (hm : 2 ≤ m) :
    rawValidatedRelationTableMachineWorkAt ell k m ≤
      rawValidatedRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
  let candidateBound : ℕ := (k + 8) + 2 ^ (2 ^ (3 * k)) *
    (3 + 2 * 2 ^ (3 * k) +
      6 * (2 ^ (3 * k) + 1) * (2 * 2 ^ (3 * k) + 3))
  let slotBound : ℕ := rawCandidatePairSlotMachineWorkPolyBoundAt ell k
  let duplicateBound : ℕ := rawCandidatePairDuplicateEliminationWorkPolyBoundAt ell k
  have hm1 : 1 ≤ m := by omega
  have hcand :
      rawCandidateEnumerationWorkAt k m ≤ candidateBound * m ^ (k + 5) := by
    dsimp [candidateBound]
    exact rawCandidateEnumerationWorkAt_le_polyBound hm1
  have hslot :
      rawCandidatePairSlotMachineWorkAt ell k m ≤ slotBound * m ^ (2 * k + 3) := by
    dsimp [slotBound]
    exact rawCandidatePairSlotMachineWorkAt_le_polyBound hm
  have hduplicate :
      rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
        duplicateBound * m ^ (4 * k + 1) := by
    dsimp [duplicateBound]
    exact rawCandidatePairDuplicateEliminationWorkAt_le_polyBound hm1
  have hpowCandidate : m ^ (k + 5) ≤ m ^ (4 * k + 5) := by
    have hfactor : 1 ≤ m ^ (3 * k) := one_le_pow_of_one_le' hm1 (3 * k)
    calc
      m ^ (k + 5) = m ^ (k + 5) * 1 := by simp
      _ ≤ m ^ (k + 5) * m ^ (3 * k) := Nat.mul_le_mul_left _ hfactor
      _ = m ^ (4 * k + 5) := by
        rw [← pow_add]
        congr 1
        ring
  have hpowSlot : m ^ (2 * k + 3) ≤ m ^ (4 * k + 5) := by
    have hfactor : 1 ≤ m ^ (2 * k + 2) := one_le_pow_of_one_le' hm1 (2 * k + 2)
    calc
      m ^ (2 * k + 3) = m ^ (2 * k + 3) * 1 := by simp
      _ ≤ m ^ (2 * k + 3) * m ^ (2 * k + 2) := Nat.mul_le_mul_left _ hfactor
      _ = m ^ (4 * k + 5) := by
        rw [← pow_add]
        congr 1
        ring
  have hpowDuplicate : m ^ (4 * k + 1) ≤ m ^ (4 * k + 5) := by
    have hfactor : 1 ≤ m ^ 4 := one_le_pow_of_one_le' hm1 4
    calc
      m ^ (4 * k + 1) = m ^ (4 * k + 1) * 1 := by simp
      _ ≤ m ^ (4 * k + 1) * m ^ 4 := Nat.mul_le_mul_left _ hfactor
      _ = m ^ (4 * k + 5) := by
        rw [← pow_add]
  have hsum :
      rawValidatedRelationTableMachineWorkAt ell k m ≤
        (candidateBound + slotBound + duplicateBound) * m ^ (4 * k + 5) := by
    unfold rawValidatedRelationTableMachineWorkAt
    calc
      rawCandidateEnumerationWorkAt k m +
            rawCandidatePairSlotMachineWorkAt ell k m +
            rawCandidatePairDuplicateEliminationWorkAt ell k m ≤
          candidateBound * m ^ (k + 5) +
            slotBound * m ^ (2 * k + 3) +
            duplicateBound * m ^ (4 * k + 1) := by
        exact Nat.add_le_add (Nat.add_le_add hcand hslot) hduplicate
      _ ≤ candidateBound * m ^ (4 * k + 5) +
            slotBound * m ^ (4 * k + 5) +
            duplicateBound * m ^ (4 * k + 5) := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.mul_le_mul_left candidateBound hpowCandidate)
            (Nat.mul_le_mul_left slotBound hpowSlot))
          (Nat.mul_le_mul_left duplicateBound hpowDuplicate)
      _ = (candidateBound + slotBound + duplicateBound) * m ^ (4 * k + 5) := by ring
  calc
    rawValidatedRelationTableMachineWorkAt ell k m ≤
        (candidateBound + slotBound + duplicateBound) * m ^ (4 * k + 5) := hsum
    _ = rawValidatedRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
      dsimp [rawValidatedRelationTableMachineWorkPolyBoundAt, candidateBound,
        slotBound, duplicateBound]

theorem rawValidatedRelationTableMachineWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawValidatedRelationTableMachineWorkAt ell k m : ℝ)) := by
  let degree : ℕ := 4 * k + 5
  let bound : ℕ := rawValidatedRelationTableMachineWorkPolyBoundAt ell k
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hnat :
        rawValidatedRelationTableMachineWorkAt ell k m ≤
          (1 + bound) * m ^ degree := by
      dsimp [degree, bound]
      calc
        rawValidatedRelationTableMachineWorkAt ell k m ≤
            rawValidatedRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
              exact rawValidatedRelationTableMachineWorkAt_le_polyBound hm
        _ ≤ (1 + rawValidatedRelationTableMachineWorkPolyBoundAt ell k) *
              m ^ (4 * k + 5) := Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawValidatedRelationTableMachineWorkAt ell k m : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawValidatedRelationTableMachineWorkAt, degree, bound,
      Real.rpow_natCast] using hcast

/-- The total work of the raw-bit evaluator on a source table `T`: the promise checks
`rawSourceValidationMachineWorkAt n m` followed by `rawValidatedRelationTableMachineWork`. -/
def rawDirectRelationTableMachineWork
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) : ℕ :=
  rawSourceValidationMachineWorkAt n m +
    rawValidatedRelationTableMachineWork (k := k) T hcard hthin hdegree hell

/-- A bound depending only on `m` on `rawDirectRelationTableMachineWork`; the promise checks cost
at most `11 m³` because a regular source has `n ≤ m`
(`rawSourceValidationMachineWorkAt_le_sourceSize`). -/
def rawDirectRelationTableMachineWorkAt (ell k m : ℕ) : ℕ :=
  11 * m ^ 3 + rawValidatedRelationTableMachineWorkAt ell k m

/-- The coefficient `C` in the bound
`rawDirectRelationTableMachineWorkAt ell k m ≤ C * m ^ (4k + 5)` of
`rawDirectRelationTableMachineWorkAt_le_polyBound`. -/
def rawDirectRelationTableMachineWorkPolyBoundAt (ell k : ℕ) : ℕ :=
  11 + rawValidatedRelationTableMachineWorkPolyBoundAt ell k

theorem rawDirectRelationTableMachineWork_le_at
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (hn : n ≤ m) (hm : 2 ≤ m) :
    rawDirectRelationTableMachineWork (k := k) T hcard hthin hdegree hell ≤
      rawDirectRelationTableMachineWorkAt ell k m := by
  have hsource := rawSourceValidationMachineWorkAt_le_sourceSize hn (by omega)
  have hvalidated := rawValidatedRelationTableMachineWork_le_at
    (ell := ell) (k := k) T hcard hthin hdegree hell hn
  unfold rawDirectRelationTableMachineWork rawDirectRelationTableMachineWorkAt
  exact Nat.add_le_add hsource hvalidated

theorem rawDirectRelationTableMachineWorkAt_le_polyBound
    {ell k m : ℕ} (hm : 2 ≤ m) :
    rawDirectRelationTableMachineWorkAt ell k m ≤
      rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
  have hm1 : 1 ≤ m := by omega
  have hsourcePow : m ^ 3 ≤ m ^ (4 * k + 5) := by
    have hfactor : 1 ≤ m ^ (4 * k + 2) := one_le_pow_of_one_le' hm1 (4 * k + 2)
    calc
      m ^ 3 = m ^ 3 * 1 := by simp
      _ ≤ m ^ 3 * m ^ (4 * k + 2) := Nat.mul_le_mul_left _ hfactor
      _ = m ^ (4 * k + 5) := by
        rw [← pow_add]
        congr 1
        ring
  have hvalidated := rawValidatedRelationTableMachineWorkAt_le_polyBound
    (ell := ell) (k := k) (m := m) hm
  unfold rawDirectRelationTableMachineWorkAt
  calc
    11 * m ^ 3 + rawValidatedRelationTableMachineWorkAt ell k m ≤
        11 * m ^ (4 * k + 5) +
          rawValidatedRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left 11 hsourcePow) hvalidated
    _ = rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
      dsimp [rawDirectRelationTableMachineWorkPolyBoundAt]
      ring

/-- The total work of the raw-bit evaluator is bounded by a polynomial (of degree `4k + 5`) in the
number of source equations. -/
theorem rawDirectRelationTableMachineWorkAt_polyInN (ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun m => (rawDirectRelationTableMachineWorkAt ell k m : ℝ)) := by
  let degree : ℕ := 4 * k + 5
  let bound : ℕ := rawDirectRelationTableMachineWorkPolyBoundAt ell k
  refine ⟨(1 + bound : ℕ), (degree : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 1 + bound by omega)
  · exact_mod_cast (Nat.zero_le degree)
  · intro m hm
    have hnat :
        rawDirectRelationTableMachineWorkAt ell k m ≤
          (1 + bound) * m ^ degree := by
      dsimp [degree, bound]
      calc
        rawDirectRelationTableMachineWorkAt ell k m ≤
            rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := by
              exact rawDirectRelationTableMachineWorkAt_le_polyBound hm
        _ ≤ (1 + rawDirectRelationTableMachineWorkPolyBoundAt ell k) *
              m ^ (4 * k + 5) := Nat.mul_le_mul_right _ (by omega)
    have hcast :
        (rawDirectRelationTableMachineWorkAt ell k m : ℝ) ≤
          ((1 + bound : ℕ) : ℝ) * (m : ℝ) ^ (degree : ℝ) := by
      exact_mod_cast hnat
    simpa [rawDirectRelationTableMachineWorkAt, degree, bound,
      Real.rpow_natCast] using hcast

/-- The encoded BLC relation table of a validated raw source table: the words of
`rawCandidatePairWordsFromScan?`, as a finite set. It equals
`encodedLocalCharacteristicBLCRelationTableFromScan` on the decoded instance
(`encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan`). -/
noncomputable def encodedLocalCharacteristicBLCRelationTableFromRawScan
    {n m k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    Finset (Fin (localCharacteristicBLCOrderedPairBitWidth
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k) → Bool) :=
  (rawCandidatePairWordsFromScan? T hcard hthin hdegree hell).toFinset

theorem encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableFromRawScan
        (ell := ell) (k := k) T hcard hthin hdegree hell =
      encodedLocalCharacteristicBLCRelationTableFromScan
        (k := k)
        (I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell := by
  classical
  change (rawCandidatePairWordsFromScan? (ell := ell) (k := k)
      T hcard hthin hdegree hell).toFinset =
    (localCharacteristicBLCRelationTableFromScan
      (I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell).image
      (canonicalLocalCharacteristicBLCOrderedPairEncoding
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
  ext word
  constructor
  · intro hword
    rw [List.mem_toFinset] at hword
    simp only [rawCandidatePairWordsFromScan?, List.mem_flatMap, List.mem_filterMap] at hword
    rcases hword with ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      leftCube, hleftCube, rightCube, hrightCube, hwordEq⟩
    have hleft := (mem_rawCandidateCodes_iff T hcard leftCandidate).1 hleftCandidate
    have hright := (mem_rawCandidateCodes_iff T hcard rightCandidate).1 hrightCandidate
    rcases hleft with ⟨hleftHeader, hleftValid⟩
    rcases hright with ⟨hrightHeader, hrightValid⟩
    have hconstraint := rawCandidateConstraintCodeFromScan?_of_valid T hcard hthin hdegree hell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2
      hleftHeader hleftValid hrightHeader hrightValid
    have hwordData :
        word = (canonicalLocalCharacteristicBLCOrderedPairEncoding
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).encode
          ((localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                leftCandidate.1 leftCandidate.2 hleftHeader hleftValid), leftCube),
            (localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                rightCandidate.1 rightCandidate.2 hrightHeader hrightValid), rightCube)) ∧
        localCharacteristicBLCConflictFromScan?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                leftCandidate.1 leftCandidate.2 hleftHeader hleftValid), leftCube)
          (localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                rightCandidate.1 rightCandidate.2 hrightHeader hrightValid), rightCube) := by
      by_cases hconflict :
          localCharacteristicBLCConflictFromScan?
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
            hell
            (localCharacteristicGlobalBlockVertexEncode
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                (rawCandidateVertexOfValid T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid), leftCube)
            (localCharacteristicGlobalBlockVertexEncode
                (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
                (rawCandidateVertexOfValid T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid), rightCube)
      · have hrawCanonical :=
          (rawCandidatePairWordFromScan?_of_valid T hcard hthin hdegree hell
            leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2 leftCube rightCube
            hleftHeader hleftValid hrightHeader hrightValid).2 hconflict
        have hsome := hrawCanonical.symm.trans hwordEq
        have hcanonical := Option.some.inj hsome
        exact ⟨hcanonical.symm, hconflict⟩
      · have hrawNone :
            rawCandidatePairWordFromScan? T hcard hthin hdegree hell
              leftCandidate rightCandidate leftCube rightCube = none := by
          simp only [rawCandidatePairWordFromScan?, rawCandidateVertexFromScan?,
            dite_eq_left hleftHeader, dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid]
          rw [hconstraint]
          cases hgame : globalBlockGameConstraintCodeFromScan
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell
              (rawCandidateVertexOfValid T hcard hthin hdegree
                leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                rightCandidate.1 rightCandidate.2 hrightHeader hrightValid) with
          | none => simp
          | some code =>
              cases hdecode : constraintDecode? code with
              | none => simp [hdecode]
              | some c =>
                  have hcompatible : TransitiveFamily.cloudCompatible c leftCube rightCube := by
                    by_contra hnot
                    apply hconflict
                    simp [hgame, hdecode, hnot, localCharacteristicBLCConflictFromScan?,
                      localCharacteristicGlobalBlockGameConstraintCodeFromScan?]
                  have hscan : (cloudCompatibilityPairs c leftCube rightCube).Nonempty :=
                    (cloudCompatible_iff_cloudCompatibilityPairs_nonempty c leftCube rightCube).1
                      hcompatible
                  simp [hdecode, hscan]
        have hbad := hrawNone.symm.trans hwordEq
        cases hbad
    refine Finset.mem_image.mpr ⟨
      ((localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            leftCandidate.1 leftCandidate.2 hleftHeader hleftValid), leftCube),
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            rightCandidate.1 rightCandidate.2 hrightHeader hrightValid), rightCube)), ?_,
      hwordData.1.symm⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hwordData.2⟩
    apply Finset.mem_product.mpr
    constructor
    · change (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            leftCandidate.1 leftCandidate.2 hleftHeader hleftValid), leftCube) ∈
        (localCharacteristicGlobalBlockVertexCodeImage
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).product
          (Finset.univ : Finset (Boolean.BooleanCube (2 ^ ell)))
      exact Finset.mem_product.mpr ⟨
          localCharacteristicGlobalBlockVertexEncode_mem_codeImage _ _, Finset.mem_univ _⟩
    · change (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            rightCandidate.1 rightCandidate.2 hrightHeader hrightValid), rightCube) ∈
        (localCharacteristicGlobalBlockVertexCodeImage
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k).product
          (Finset.univ : Finset (Boolean.BooleanCube (2 ^ ell)))
      exact Finset.mem_product.mpr ⟨
          localCharacteristicGlobalBlockVertexEncode_mem_codeImage _ _, Finset.mem_univ _⟩
  · intro hword
    rcases Finset.mem_image.mp hword with ⟨z, hz, hzw⟩
    rcases z with ⟨⟨leftCode, leftCube⟩, ⟨rightCode, rightCube⟩⟩
    unfold localCharacteristicBLCRelationTableFromScan at hz
    have hz' := Finset.mem_filter.mp hz
    have hzprod := Finset.mem_product.mp hz'.1
    have hzleft := Finset.mem_product.mp hzprod.1
    have hzright := Finset.mem_product.mp hzprod.2
    have hconflict := hz'.2
    rcases Finset.mem_image.mp hzleft.1 with ⟨x, _, hleftCode⟩
    rcases Finset.mem_image.mp hzright.1 with ⟨y, _, hrightCode⟩
    have hleftCode' : localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x = leftCode := by
      simpa using hleftCode
    have hrightCode' : localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y = rightCode := by
      simpa using hrightCode
    subst leftCode
    subst rightCode
    have hconflict' : localCharacteristicBLCConflictFromScan?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x, leftCube)
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y, rightCube) := by
      simpa using hconflict
    let leftCandidate : RawCandidateCode m k :=
      (finsetBits x.1.1, localSubspaceEncodeOfBlockSpan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        x.1.2 x.2.1)
    let rightCandidate : RawCandidateCode m k :=
      (finsetBits y.1.1, localSubspaceEncodeOfBlockSpan
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        y.1.2 y.2.1)
    have hleftCandidate : leftCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T := by
      exact mem_rawCandidateCodes_of_vertex T hcard hthin hdegree x
    have hrightCandidate : rightCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T := by
      exact mem_rawCandidateCodes_of_vertex T hcard hthin hdegree y
    have hleft := (mem_rawCandidateCodes_iff T hcard leftCandidate).1 hleftCandidate
    have hright := (mem_rawCandidateCodes_iff T hcard rightCandidate).1 hrightCandidate
    have hleftDecodeRaw := rawCandidateVertexOfValid_decode T hcard hthin hdegree
      leftCandidate.1 leftCandidate.2 hleft.1 hleft.2
    have hrightDecodeRaw := rawCandidateVertexOfValid_decode T hcard hthin hdegree
      rightCandidate.1 rightCandidate.2 hright.1 hright.2
    have hleftDecodeSem : localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
        (leftCandidate.1, leftCandidate.2) = some x := by
      convert (localCharacteristicGlobalBlockVertexDecode?_encode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x) using 1
      simp [leftCandidate, localCharacteristicGlobalBlockVertexEncode]
      rfl
    have hrightDecodeSem : localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
        (rightCandidate.1, rightCandidate.2) = some y := by
      convert (localCharacteristicGlobalBlockVertexDecode?_encode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) y) using 1
      simp [rightCandidate, localCharacteristicGlobalBlockVertexEncode]
      rfl
    have hxraw : rawCandidateVertexOfValid T hcard hthin hdegree
        leftCandidate.1 leftCandidate.2 hleft.1 hleft.2 = x := by
      exact Option.some.inj (hleftDecodeRaw.symm.trans hleftDecodeSem)
    have hyraw : rawCandidateVertexOfValid T hcard hthin hdegree
        rightCandidate.1 rightCandidate.2 hright.1 hright.2 = y := by
      exact Option.some.inj (hrightDecodeRaw.symm.trans hrightDecodeSem)
    have hconflictRaw : localCharacteristicBLCConflictFromScan?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
        hell
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            leftCandidate.1 leftCandidate.2 hleft.1 hleft.2), leftCube)
        (localCharacteristicGlobalBlockVertexEncode
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
          (rawCandidateVertexOfValid T hcard hthin hdegree
            rightCandidate.1 rightCandidate.2 hright.1 hright.2), rightCube) := by
      simpa [hxraw, hyraw] using hconflict'
    have hrawWord := (rawCandidatePairWordFromScan?_of_valid T hcard hthin hdegree hell
      leftCandidate.1 leftCandidate.2 rightCandidate.1 rightCandidate.2 leftCube rightCube
      hleft.1 hleft.2 hright.1 hright.2).2 hconflictRaw
    apply List.mem_toFinset.mpr
    simp only [rawCandidatePairWordsFromScan?, List.mem_flatMap, List.mem_filterMap]
    refine ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      leftCube, ?_, rightCube, ?_, ?_⟩
    · rw [← List.mem_toFinset, rawCubeCodes_toFinset]
      exact Finset.mem_univ _
    · rw [← List.mem_toFinset, rawCubeCodes_toFinset]
      exact Finset.mem_univ _
    · rw [← hzw]
      rw [hxraw, hyraw] at hrawWord
      exact hrawWord

/-- The raw-bit evaluator: if `bits` satisfies the three source promises, the decoded instance
together with `encodedLocalCharacteristicBLCRelationTableFromRawScan`; otherwise `none`. -/
noncomputable def encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) := by
  classical
  exact if hcard : Raw.sourceCardValid? bits = true then
    let hcard' : ∀ e : Fin m,
        (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e).card = 3 :=
      Raw.sourceCardValid_condition bits hcard
    if hthin : Raw.sourcePairwiseThin? bits = true then
      let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e ∩
            Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e').card ≤ 1 :=
        Raw.sourcePairwiseThin_condition bits hthin
      if hdegree : Raw.sourceDegreeFive? bits = true then
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ Raw.sourceTableVarsFinset
                (Raw.sourceTableDecode bits) e)).card = 5 :=
          Raw.sourceDegreeFive_condition bits hdegree
        let T := Raw.sourceTableDecode bits
        let I := Raw.sourceTableToBundled T hcard' hthin' hdegree'
        some ⟨I, encodedLocalCharacteristicBLCRelationTableFromRawScan
          T hcard' hthin' hdegree' hell⟩
      else none
    else none
  else none

/-- The relation table produced by the raw-bit evaluator has at most
`rawDirectRelationTableMachineWorkAt ell k m` words. -/
theorem encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_card_le_work
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool)
    {I : BundledThreeLin}
    {R : Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)}
    (hresult : encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect
        n m ell k hell bits = some ⟨I, R⟩) :
    R.card ≤ rawDirectRelationTableMachineWorkAt ell k m := by
  classical
  by_cases hcard : Raw.sourceCardValid? bits = true
  · let hcard' : ∀ e : Fin m,
        (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e).card = 3 :=
      Raw.sourceCardValid_condition bits hcard
    by_cases hthin : Raw.sourcePairwiseThin? bits = true
    · let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e ∩
            Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e').card ≤ 1 :=
        Raw.sourcePairwiseThin_condition bits hthin
      by_cases hdegree : Raw.sourceDegreeFive? bits = true
      · let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ Raw.sourceTableVarsFinset
                (Raw.sourceTableDecode bits) e)).card = 5 :=
          Raw.sourceDegreeFive_condition bits hdegree
        let T := Raw.sourceTableDecode bits
        let I₀ := Raw.sourceTableToBundled T hcard' hthin' hdegree'
        let R₀ := encodedLocalCharacteristicBLCRelationTableFromRawScan
          (ell := ell) (k := k) T hcard' hthin' hdegree' hell
        have hresult' :
            (some ⟨I₀, R₀⟩ :
              Option (Sigma fun I : BundledThreeLin =>
                Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool))) =
              some ⟨I, R⟩ := by
          simpa [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
            T, I₀, R₀, hcard, hthin, hdegree] using hresult
        have hsig := Option.some.inj hresult'
        have hcomponents := Sigma.mk.inj_iff.mp hsig
        have hI : I₀ = I := hcomponents.1
        have hR : R₀ ≍ R := hcomponents.2
        let cardFn : ∀ J : BundledThreeLin,
            Finset (Fin (localCharacteristicBLCOrderedPairBitWidth J ell k) → Bool) → ℕ :=
          fun _ S => S.card
        have hcardR : R₀.card = R.card := by
          simpa [cardFn] using congr_heq (congr_arg_heq cardFn hI) hR
        have hlength := rawCandidatePairWordsFromScan_length_le_work
          (k := k) T hcard' hthin' hdegree' hell
        have hscan := rawCandidatePairScanWork_le_slotMachineWork
          (ell := ell) (k := k) T
        have hslot := rawCandidatePairSlotMachineWork_le_at
          (ell := ell) (k := k) T
        have hvalidated :
            rawCandidatePairSlotMachineWorkAt ell k m ≤
              rawValidatedRelationTableMachineWorkAt ell k m := by
          unfold rawValidatedRelationTableMachineWorkAt
          omega
        have hdirect :
            rawValidatedRelationTableMachineWorkAt ell k m ≤
              rawDirectRelationTableMachineWorkAt ell k m := by
          unfold rawDirectRelationTableMachineWorkAt
          omega
        rw [← hcardR]
        dsimp [R₀]
        calc
          (rawCandidatePairWordsFromScan? (k := k) T hcard' hthin' hdegree' hell).toFinset.card ≤
              (rawCandidatePairWordsFromScan? (k := k) T hcard' hthin' hdegree' hell).length :=
            List.toFinset_card_le _
          _ ≤ rawCandidatePairScanWork (ell := ell) (k := k) T := hlength
          _ ≤ rawCandidatePairSlotMachineWork (ell := ell) (k := k) T := hscan
          _ ≤ rawCandidatePairSlotMachineWorkAt ell k m := hslot
          _ ≤ rawValidatedRelationTableMachineWorkAt ell k m := hvalidated
          _ ≤ rawDirectRelationTableMachineWorkAt ell k m := hdirect
      · simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
          hcard, hthin, hdegree] at hresult
    · simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
        hcard, hthin] at hresult
  · simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
      hcard] at hresult

/-- The raw-bit evaluator agrees with the reference evaluator
`encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic` on every input. -/
theorem encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_eq_rawBits
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect n m ell k hell bits =
      encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic n m ell k hell bits := by
  classical
  by_cases hcard : Raw.sourceCardValid? bits = true
  · let hcard' : ∀ e : Fin m,
        (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e).card = 3 :=
      Raw.sourceCardValid_condition bits hcard
    by_cases hthin : Raw.sourcePairwiseThin? bits = true
    · let hthin' : ∀ e e' : Fin m, e ≠ e' →
          (Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e ∩
            Raw.sourceTableVarsFinset (Raw.sourceTableDecode bits) e').card ≤ 1 :=
        Raw.sourcePairwiseThin_condition bits hthin
      by_cases hdegree : Raw.sourceDegreeFive? bits = true
      · let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈ Raw.sourceTableVarsFinset
                (Raw.sourceTableDecode bits) e)).card = 5 :=
          Raw.sourceDegreeFive_condition bits hdegree
        simp only [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
          encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic,
          Raw.decodeBundledThreeLinFromRawBits?, dite_eq_left hcard, dite_eq_left hthin,
          dite_eq_left hdegree]
        rw [encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan
          (Raw.sourceTableDecode bits) hcard' hthin' hdegree' hell]
      · simp only [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
          encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic,
          Raw.decodeBundledThreeLinFromRawBits?, dite_eq_left hcard, dite_eq_left hthin,
          dite_eq_right hdegree]
    · simp only [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
        encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic,
        Raw.decodeBundledThreeLinFromRawBits?, dite_eq_left hcard, dite_eq_right hthin]
  · simp only [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
      encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic,
      Raw.decodeBundledThreeLinFromRawBits?, dite_eq_right hcard]

/-- The evaluator from raw source bits to the encoded BLC relation table; by definition it is
`encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect`. -/
noncomputable def encodedLocalCharacteristicBLCRelationTableFromRawBits
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) :=
  encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect n m ell k hell bits

@[simp] theorem encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic_encode
    (I : BundledThreeLin) (ell k : ℕ) (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic
        I.n I.m ell k hell
        (Raw.encodeSourceTable (Raw.sourceTableEncode I)) =
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩ := by
  simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic]

@[simp] theorem encodedLocalCharacteristicBLCRelationTableFromRawBits_encode
    (I : BundledThreeLin) (ell k : ℕ) (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableFromRawBits
        I.n I.m ell k hell
        (Raw.encodeSourceTable (Raw.sourceTableEncode I)) =
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩ := by
  rw [encodedLocalCharacteristicBLCRelationTableFromRawBits,
    encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_eq_rawBits]
  exact encodedLocalCharacteristicBLCRelationTableFromRawBitsSemantic_encode I ell k hell

end
end ComputationalEncoding
end UniqueGames.KMS
