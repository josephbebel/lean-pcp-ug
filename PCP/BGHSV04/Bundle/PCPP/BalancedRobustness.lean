import PCP.BGHSV04.Bundle.PCPP.WeightedRep
import PCP.BGHSV04.Bundle.PCPP.CompletenessRep
import PCP.BGHSV04.Binary.SlotDistance
import PCP.BGHSV04.Binary.CompositeCarrier

/-!
# The bundled PCPP verifier at the balanced (factorial-free) query count

This file builds the bundled §8.2–8.3 PCP of proximity (PCPP) verifier of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, at
the balanced query count `balancedQueryCount M L = M * L` instead of `factorialQueryCount M = M !`,
where `M = bundledPhysicalShortQueryCountRep rep F h` is the number of base query slots. The
balanced reindexing of `PCP.BGHSV04.Bundle.Physical.FullCarrierRep` provides

* the balanced verifier `bundledPhysicalShortBalancedQueryVerifierRep`, with its canonical-view and
  completeness lemmas, and
* `bundledPhysicalShortBalancedAccepts_distanceToAccept_abs_sub_leRep`, a two-sided `± 1 / L`
  bound in place of the exact identity `bundledPhysicalShortRepeatedAccepts_distanceToAccept_eqRep`
  of the factorial reindexing.

This file turns that `1 / L` into a robustness cost. Every distance bound of
`PCP.BGHSV04.Bundle.PCPP.WeightedRep` is an averaged lower bound on `binaryLocalDistToAccept … z r`;
replacing an exact reindexing identity by a `± 1/L` one weakens each such bound by at most `1/L`,
so the robustness threshold drops from `bundledPhysicalShortWeightedRobustThresholdValidRep …` to
that quantity minus `1/L`.

The subtraction is a separate definition,
`bundledPhysicalShortBalancedWeightedRobustThresholdValidRep`. The loss is controlled by the
choice of `L`: `L = ⌈3/ρ⌉` keeps `2ρ/3` of a target `ρ` at query count `O(M/ρ)`, within
Theorem 3.1's `poly(1/δ)` query bound, whereas `M !` is not.

The sections are: the balanced verifier with Boolean input and `bundleBits`-bit symbols (§1), the
threshold (§2), the balanced weighted binary verifier (§3), its completeness (§4), averaging (§5),
the pointwise `1/L` comparison (§6), the soundness bound in the Common case (§7) and the PCPP
verifier at a fixed circuit (§8).

The structural step is `bundledPhysicalShort_binaryLocalDistToAccept_blockwiseRep` in §6: the
accepting set of the composite weighted binary verifier decomposes, blockwise along the map from
interface queries to base slots, into per-slot block sets. It is proved by instantiating
`BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode`, which establishes that
decomposition for any verifier obtained by pulling back a base verifier along a slot map, at the two
slot maps used here. The quantitative comparison of the two slot maps is in
`PCP.BGHSV04.Binary.SlotDistance`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The balanced verifier with symbol-valued proofs

`symbolQueryLift` of `bundledPhysicalShortBalancedQueryVerifierRep`, in place of `symbolQueryLift`
of `bundledPhysicalShortQueryVerifierRep`. -/

/-- The balanced counterpart of `bundledPhysicalShortSymbolQueryVerifierRep`: the
`symbolQueryLift` of `bundledPhysicalShortBalancedQueryVerifierRep`, with Boolean implicit input
and `bundleBits`-bit proof symbols, making `M * L` queries. -/
noncomputable def bundledPhysicalShortBalancedSymbolQueryVerifierRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    MixedQueryPCPVerifier Unit K (bundledProofLength F 1) bundleBits
      (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)
      (AlgebraicTestRandom F Y l 0 h pivot) :=
  symbolQueryLift
    (bundledPhysicalShortBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint) hbits

theorem bundledPhysicalShortBalancedSymbolQueryVerifier_decodedLocalView_eqRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)) :
    mixedSymbolAnswer hbits
        ((bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint).localView
          () (binaryExtractInput z) (binaryDecodedProofNearest z) r q) =
      (bundledPhysicalShortBalancedQueryVerifierRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint).localView
        ()
        (Fin.append
          (fun i => boolSymbol hbits (binaryExtractInput z i))
          (fun i => Fin.ofBits (binaryDecodedProofNearest z i))) r q := by
  let V := bundledPhysicalShortBalancedQueryVerifierRep rep L
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  change mixedSymbolAnswer hbits
      ((symbolQueryLift V hbits).localView () (binaryExtractInput z)
        (binaryDecodedProofNearest z) r q) =
    V.localView ()
      (Fin.append
        (fun i => boolSymbol hbits (binaryExtractInput z i))
        (fun i => Fin.ofBits (binaryDecodedProofNearest z i))) r q
  exact congrFun (symbolQueryLift_localView_eq V hbits () (binaryExtractInput z)
    (binaryDecodedProofNearest z) r) q

/-! ### 2. The `1 / L` loss in the robustness threshold -/

/-- **The balanced robustness threshold: the exact one minus `1 / L`.**

`bundledPhysicalShortWeightedRobustThresholdValidRep` is the five-way minimum achieved at the
factorial query count, where the reindexing preserves the distance to the accepting set exactly.
At the balanced count the reindexing only preserves it up to `± 1/L`
(`bundledPhysicalShortBalancedAccepts_distanceToAccept_abs_sub_leRep`), and each of the five
branches is an averaged lower bound on that same distance, so each drops by at most `1/L`; hence so
does their minimum.

Taking `L = ⌈3/ρ⌉` retains `2ρ/3` of any target `ρ` at query count `O(M/ρ)`
(`le_bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_of_le`). -/
def bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep L : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} : ℝ :=
  bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (h := h) (bundleBits := bundleBits)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) -
    1 / (L : ℝ)

theorem bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_eq (rep L : ℕ)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} :
    bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep := rep) (F := F) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) =
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (h := h) (bundleBits := bundleBits)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) -
        1 / (L : ℝ) := rfl

/-- The balanced threshold is at most the exact one, since `1/L ≥ 0`. -/
theorem bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_le (rep : ℕ) {L : ℕ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ} :
    bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) := by
  rw [bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_eq]
  have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

/-- If `0 < ρ`, `0 < L` and `3/ρ ≤ L`, then `1/L ≤ ρ/3`; this is the arithmetic of `L = ⌈3/ρ⌉`. -/
theorem one_div_le_div_three_of_three_div_le {rho L : ℝ}
    (hrho : 0 < rho) (hL : 0 < L) (h : 3 / rho ≤ L) : 1 / L ≤ rho / 3 := by
  rw [div_le_iff₀ hrho] at h
  rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-- **How much of a target `ρ` survives at the balanced count.** If the exact threshold is at
least `ρ > 0` and `L ≥ 3/ρ`, then the balanced threshold is at least `2ρ/3`. The query count is then
`M * L = O(M / ρ)` rather than `M !`. -/
theorem le_bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_of_le (rep : ℕ) {L : ℕ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta rho : ℝ}
    (hrho : 0 < rho)
    (hL : 3 / rho ≤ (L : ℝ))
    (hthreshold : rho ≤
      bundledPhysicalShortWeightedRobustThresholdValidRep (rep := rep) (F := F)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (K := K) (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    2 / 3 * rho ≤
      bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := K) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) := by
  rw [bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_eq]
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL
  have hinv : 1 / (L : ℝ) ≤ rho / 3 :=
    one_div_le_div_three_of_three_div_le hrho hLpos hL
  linarith

/-! ### 3. The balanced weighted binary verifier

Counterparts of the last definitions of `PCP.BGHSV04.Bundle.PCPP.WeightedRep`: the same weighting
and binary encoding, applied to `bundledPhysicalShortBalancedSymbolQueryVerifierRep` instead of
`bundledPhysicalShortSymbolQueryVerifierRep`. Nothing here is quantitative; the `1/L` enters only
in §6. -/

/-- The balanced counterpart of `bundledPhysicalShortWeightedBinaryQueryVerifierRep`: the
§8.3 weighting (`inputRepeat`/`proofRepeat` blocks) and the binary encoding with Spielman's code,
applied to `bundledPhysicalShortBalancedSymbolQueryVerifierRep`. -/
noncomputable def bundledPhysicalShortBalancedWeightedBinaryQueryVerifierRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    QueryPCPVerifier Unit
      (K + binaryProofLength bundleBits (bundledProofLength F 1)) 1
      (binaryQueryCount bundleBits
        (weightedQueryCount
          (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)
          inputRepeat proofRepeat))
      (AlgebraicTestRandom F Y l 0 h pivot) := by
  let M := exactWeightedMixedQueryVerifier
    (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
    hK hProofLen hInput hProof
  let B := binaryProofQueryVerifier M hA
  exact
    { query := B.query
      acceptLocal := B.acceptLocal
      validProof := fun _ proof =>
        ∃ y : Fin K → Bool,
          ∃ π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool,
            proof = binaryAugmentedOracle y π }

theorem bundledPhysicalShortBalancedWeightedBinaryQueryVerifier_validProof_canonicalRep
    (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool) :
    (bundledPhysicalShortBalancedWeightedBinaryQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hA hK
      hProofLen hInput hProof nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ assignment constraint).validProof () (binaryAugmentedOracle y π) :=
  ⟨y, π, rfl⟩

theorem bundledPhysicalShortBalancedWeightedBinaryQueryVerifier_accepts_augmented_iffRep
    (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (π : Fin (bundledProofLength F 1) → Fin bundleBits → Bool)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (bundledPhysicalShortBalancedWeightedBinaryQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hA hK
      hProofLen hInput hProof nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ assignment constraint).accepts () (binaryAugmentedOracle y π) r ↔
      (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint).accepts () y π r := by
  let V := bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let M := exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof
  let B := binaryProofQueryVerifier M hA
  change B.accepts () (binaryAugmentedOracle y π) r ↔ V.accepts () y π r
  exact exactWeightedBinaryQueryVerifier_accepts_augmented_iff V hK hProofLen hInput hProof hA
    () y π r

/-! ### 4. Completeness of the balanced verifier

The canonical bundled proof is accepted by the balanced verifier for the same reason it is
accepted by the factorial one: `bundledPhysicalShortBalancedQueryVerifier_accepts_canonicalRep`
holds unconditionally, and `symbolQueryLift_accepts_iff` does not depend on the query count. -/

/-- The balanced counterpart of `bundledPhysicalShortSymbolQueryVerifier_accepts_canonicalRep`:
the balanced symbol verifier accepts the canonical bundled proof. -/
theorem bundledPhysicalShortBalancedSymbolQueryVerifier_accepts_canonicalRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (y : Fin K → Bool)
    (hfield : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge) r))
    (hprox : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      bundledPhysicalProximityAcceptsRep (rep := rep) basis hh4 hl assignmentPoint hbits
        degreeBound direction pivot r.lowLine
        (fun q => bundledPhysicalShortCanonicalViewRep (rep := rep) hcard nodes direction pivot
          assignment constraint assignmentPoint (fun i => boolSymbol hbits (y i)) r (Sum.inr q)))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).accepts () y
      (bundledPhysicalShortCanonicalBits hcard assignment constraint) r := by
  classical
  rw [bundledPhysicalShortBalancedSymbolQueryVerifierRep, symbolQueryLift_accepts_iff]
  have hcombine :
      Fin.append (fun i => boolSymbol hbits (y i))
          (fun q => Fin.ofBits
            (bundledPhysicalShortCanonicalBits hcard assignment constraint q)) =
        Fin.append (fun i => boolSymbol hbits (y i))
          (bundledPhysicalBinaryProof hcard 1 assignment constraint) := by
    funext q
    induction q using Fin.addCases with
    | left i => simp
    | right j => simp [bundledPhysicalShortCanonicalBits, ofBits_symbolBits]
  rw [hcombine]
  exact bundledPhysicalShortBalancedQueryVerifier_accepts_canonicalRep rep L basis hh4 hl
    assignmentPoint hinj hcard hbits nodes direction pivot nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁ assignment constraint (fun i => boolSymbol hbits (y i)) r
    (bundledPhysicalShortAccepts_canonicalRep (rep := rep) basis hh4 hl
      assignmentPoint hbits hcard nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      (fun i => boolSymbol hbits (y i)) r hfield (hprox r))

/-- The balanced counterpart of `bundledPhysicalShort_canonical_completenessRep`: perfect
completeness of the balanced bundled verifier at a satisfying assignment. -/
theorem bundledPhysicalShort_balanced_canonical_completenessRep (rep L : ℕ) (hrep : 0 < rep)
    {nNodes nVars : ℕ} (C : PCP.BGHSV04.TwoIndex.Circuit nNodes nVars)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * RouteDimension C) 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree)
    (assignment : Fin (5 * RouteDimension C) → (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension C) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y (5 * RouteDimension C) 0
      (Fintype.card (Fin (RouteDimension C) → ZMod 2)) pivot) :
    (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 (show 0 < 5 * RouteDimension C by omega)
      (twoIndexInputLocation C basis hh hNF)
      (twoIndexInputLocation_injective C basis hh hNF) hcard hbits
      (structuredHNodes basis hh) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
      (bundledPhysicalEdgeLineFlag (RouteDimension C)
        (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega))
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F)))
        (structuredGateInterpolants basis hh (canonicalConstantGateNodesOf hGateCard)
          (canonicalConstantGateTable C hN)))
      assignment constraint).accepts () σ
      (bundledPhysicalShortCanonicalBits hcard
        (bundledCanonicalAssignment C basis hh4 hh σ hN)
        (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN)) r :=
  bundledPhysicalShortBalancedSymbolQueryVerifier_accepts_canonicalRep rep L basis hh4
    (show 0 < 5 * RouteDimension C by omega)
    (twoIndexInputLocation C basis hh hNF)
    (twoIndexInputLocation_injective C basis hh hNF) hcard hbits
    (structuredHNodes basis hh) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j)
    (bundledPhysicalEdgeLineFlag (RouteDimension C)
      (fun j => wrappedDeBruijnLayerSuccessor (show 0 < 5 * RouteDimension C by omega) j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * RouteDimension C) basis hh (by omega))
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁
      (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := F)))
      (structuredGateInterpolants basis hh (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateTable C hN)))
    (bundledCanonicalAssignment C basis hh4 hh σ hN)
    (bundledCanonicalConstraint C basis hh4 hh hGateCard σ hN) σ
    (fun r' => bundledCanonical_algebraicTestFieldAccepts C basis hh4 hh hN σ houtput hGateCard
      direction pivot hassignment hconstraint r')
    (fun r' => bundledCanonical_proximityAcceptsRep (rep := rep) (hrep := hrep) C basis hh4 hh hNF
      hN σ hGateCard hcard hbits direction pivot hdegree r')
    r

/-! ### 5. Averaging a pointwise `1/L` loss -/

/-- Monotonicity of the finite average. -/
theorem avg_le_avg_of_le {α : Type*} [Fintype α] {u v : α → ℝ} (h : ∀ x, u x ≤ v x) :
    Probability.avg u ≤ Probability.avg v := by
  unfold Probability.avg
  gcongr with x
  exact h x

/-- Subtracting a constant pointwise subtracts it from the average. -/
theorem avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (u : α → ℝ) (c : ℝ) :
    Probability.avg (fun x => u x - c) = Probability.avg u - c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Probability.avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The averaged form of a pointwise `− c` transfer. -/
theorem avg_sub_const_le_avg_of_sub_le {α : Type*} [Fintype α] [Nonempty α]
    {u v : α → ℝ} {c : ℝ} (h : ∀ x, u x - c ≤ v x) :
    Probability.avg u - c ≤ Probability.avg v := by
  have := avg_le_avg_of_le (u := fun x => u x - c) (v := v) h
  rwa [avg_sub_const] at this

/-! ### 6. The pointwise `1 / L` comparison

Both weighted binary verifiers (factorial and balanced) are pullbacks of one base verifier along a
map `σ` from interface queries to the base slots `S = bundledPhysicalShortQuerySlotRep …`, and the
composite local predicate decomposes blockwise along that map. `PCP.BGHSV04.Binary.SlotDistance`
proves that a uniform slot map and a balanced one give distances within `1 / L` of each other,
together with the fibre sizes of the two maps used here, and `PCP.BGHSV04.Binary.CompositeCarrier`
proves the blockwise decomposition for an arbitrary pulled-back base verifier. This section
instantiates it as `bundledPhysicalShort_binaryLocalDistToAccept_blockwiseRep`: the two bundled
interface verifiers are pullbacks (`query = P ∘ σ` and
`acceptLocal view ↔ ∃ lv, accepting lv ∧ ∀ q, view q = lv (σ q)`) by definition, so both
hypotheses of the abstract theorem hold by `rfl`. -/

/-- The base slot addressed by the factorial interface query `q`.

This is the slot map implicit in `bundledPhysicalShortRepeatedViewRep` and
`bundledPhysicalShortRepeatedPositionRep`, named so that it can be compared with
`bundledPhysicalShortBalancedSlotRep`. -/
noncomputable def bundledPhysicalShortFactorialSlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))) :
    bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r :=
  (bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj).symm
    ((finProdFinEquiv.symm (Fin.cast
      (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r
        hinj).symm q)).1)

/-- The number of binary positions the weighting and the binary encoding attach to one interface
query: `inputRepeat + proofRepeat` copies of a `bundleBits`-bit symbol together with its Spielman
encoding. -/
abbrev bundledPhysicalShortBlockWidth (bundleBits inputRepeat proofRepeat : ℕ) : ℕ :=
  (inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits)

/-- **Blockwise decomposition of the weighted binary bundled verifier.**

There are block sets `E lv s` and observed blocks `Wb s`, indexed by the accepting base local views
`lv` and the base slots `s`, such that for both the factorial and the balanced slot map `σ`, the
local distance to acceptance of the weighted binary verifier
(`binaryProofQueryVerifier ∘ exactWeightedMixedQueryVerifier ∘ symbolQueryLift`) at `z` and `r`
equals the distance from the word `j ↦ Wb (σ j)` to the code of words `j ↦ e (σ j)` with
`e ∈ ∏ s, E lv s`. The data `E` and `Wb` depend only on the base verifier, `z` and `r`, not on the
slot map, which is what allows the two interfaces to be compared.

Some `E lv s` may be empty. At an input slot `s` the active copies of the weighting are Boolean, so
the block forces `mixedSymbolAnswer hbits (Sum.inl b) = boolSymbol hbits b ∈ {0, 1}`; an accepting
base view `lv` with `lv s ∉ {0, 1}` there has `E lv s = ∅`. Such an `lv` contributes no accepting
word to either interface, because both slot maps are surjective (every base slot is read at least
once), and `PCP.BGHSV04.BlockSlot.slotCode_distanceToCode_sub_le` needs only surjectivity, which
follows from the fibre sizes.

The witnesses are `BlockComposite.blockSet` and `BlockComposite.observedBlock`, and both halves
are `BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode` at the respective slot
map. -/
theorem bundledPhysicalShort_binaryLocalDistToAccept_blockwiseRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    ∃ (E : {lv : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
              Fin (2 ^ bundleBits) //
            bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r lv} →
            bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
            Finset (Fin (bundledPhysicalShortBlockWidth bundleBits inputRepeat proofRepeat) →
              Fin 2))
        (Wb : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
            (Fin (bundledPhysicalShortBlockWidth bundleBits inputRepeat proofRepeat) → Fin 2)),
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z r =
        PCP.RobustLTC.distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalShortFactorialSlotRep rep direction pivot assignmentPoint r hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalShortFactorialSlotRep rep direction pivot assignmentPoint r hinj)) ∧
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
              direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z r =
        PCP.RobustLTC.distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj)) := by
  classical
  refine ⟨BlockComposite.blockSet hK hProofLen hA hInput hProof hbits
      (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r)
      (bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r),
    BlockComposite.observedBlock hK hProofLen
      (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r)
      inputRepeat proofRepeat z, ?_, ?_⟩
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
      (bundledPhysicalShortQueryVerifierRep (rep := rep)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r)
      (bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r)
      (bundledPhysicalShortFactorialSlotRep rep direction pivot assignmentPoint r hinj) r
      (fun _ => rfl) (fun _ => Iff.rfl) z
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
      (bundledPhysicalShortBalancedQueryVerifierRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r)
      (bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r)
      (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj) r
      (fun _ => rfl) (fun _ => Iff.rfl) z

/-- The blockwise comparison at the two bundled slot maps: for any block sets `E` and observed
blocks `Wb`, the slot-code distance under the balanced map is at least the one under the factorial
map minus `1 / L`. The quantitative work is `PCP.BGHSV04.blockwise_factorial_sub_le_balanced`;
this supplies the `Fin N` presentation of the base slots and their size facts. -/
theorem bundledPhysicalShortBalanced_blockwise_sub_leRep (rep L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h Cw : ℕ}
    {direction : Y → (Fin 1 → F)} {pivot : Y → Fin 1}
    {assignmentPoint : Fin K → (Fin 1 → F)}
    (hinj : Function.Injective assignmentPoint)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [Fintype (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    [DecidableEq (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    {Λ : Type*}
    (E : Λ → bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      Finset (Fin Cw → Fin 2))
    (Wb : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      (Fin Cw → Fin 2))
    (hCw : 0 < Cw) :
    PCP.RobustLTC.distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalShortFactorialSlotRep rep direction pivot assignmentPoint r hinj))
        (BlockSlot.slotWord Wb
          (bundledPhysicalShortFactorialSlotRep rep direction pivot assignmentPoint r hinj)) -
      1 / (L : ℝ) ≤
    PCP.RobustLTC.distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj))
        (BlockSlot.slotWord Wb
          (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj)) := by
  classical
  exact blockwise_factorial_sub_le_balanced E Wb
    (bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj)
    (Nat.card_eq_fintype_card (α :=
      bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)).symm
    (bundledPhysicalShortQuerySlot_card_posRep rep direction pivot assignmentPoint r hinj)
    hCw (bundledPhysicalShortQueryCountRep_pos rep h) hL
    (bundledPhysicalShortQuerySlot_card_leRep rep direction pivot assignmentPoint r hinj)
    (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r hinj)

/-- **The `1 / L` loss, pointwise at each random string.**

The local distance to acceptance of the balanced weighted binary verifier is at least that of the
factorial one minus `1 / L`. Every bound of `PCP.BGHSV04.Bundle.PCPP.WeightedRep` is an averaged
lower bound on the factorial quantity, so this inequality transfers all of them at the cost of the
single subtraction in `bundledPhysicalShortBalancedWeightedRobustThresholdValidRep`. -/
theorem bundledPhysicalShortBalanced_binaryLocalDistToAccept_sub_leRep (rep L : ℕ)
    (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F 1)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
        hA () z r - 1 / (L : ℝ) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
            direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
        hA () z r := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) :=
    inferInstanceAs (Fintype (bundledPhysicalAlgebraicQuerySlot F h ⊕
      proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint))
  let : DecidableEq (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) :=
    Classical.decEq _
  obtain ⟨E, Wb, hfacEq, hbalEq⟩ :=
    bundledPhysicalShort_binaryLocalDistToAccept_blockwiseRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl assignmentPoint hinj hcard hbits hA hK hProofLen hInput hProof nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z r
  rw [hfacEq, hbalEq]
  exact bundledPhysicalShortBalanced_blockwise_sub_leRep rep L hL hinj r E Wb
    (Nat.mul_pos (by omega) (by omega))

/-! ### 7. The balanced soundness bound in the Common case

The balanced counterpart of `bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_commonRep`,
with the balanced symbol verifier and the balanced threshold; the proof is the factorial statement
plus the pointwise `1/L` comparison of §6, averaged. -/

set_option maxHeartbeats 4000000 in
/-- **Balanced soundness in the Common case.** For the weighted binary verifier built from
`bundledPhysicalShortBalancedSymbolQueryVerifierRep` at the circuit `X`, under the hypotheses of
`bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_commonRep` (the same list, plus
`0 < L`), the balanced threshold
`bundledPhysicalShortBalancedWeightedRobustThresholdValidRep` is at most the expected binary local
distance to acceptance on `z`. -/
theorem bundledPhysicalShort_validBalancedWeightedBinaryDistance_avg_ge_of_commonRep
    (rep : ℕ) (hrep : 0 < rep) (L : ℕ) (hL : 0 < L)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta)
    (hn : 0 < n)
    (z : Fin (n + binaryProofLength bundleBits (bundledProofLength F 1)) → Fin 2)
    (hinputZ : ∀ i, eccBoolToFinTwo (binaryExtractInput z i) = W i)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits) :
    let D := inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let V := bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
      (commonTwoIndexInputPoint_injective basis hBf hB X) hcard
      (by
        have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
        simpa using h1)
      (structuredHNodes basis hXf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
    let hProofLen : 0 < bundledProofLength F 1 := by
      rw [bundledProofLength_eq]
      simpa using (Fintype.card_pos : 0 < Fintype.card F)
    bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := n) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin hX → ZMod 2)) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
          hA () z r) := by
  classical
  dsimp only
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have : Nonempty (AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) :=
    algebraicTestRandom_zero_nonempty pivot hlX
  have hfac := bundledPhysicalShort_validWeightedBinaryDistance_avg_ge_of_commonRep
    (rep := rep) (hrep := hrep)
    (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
    (lambda := lambda) (repairDegree := repairDegree)
    (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    basis hh4 hBf hB hGateCardCommon X W hfar hn z hinputZ direction pivot
    hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair
    hassignRepair hparam hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hA
    hInput hProof hroot hcardEq
  simp only at hfac
  have hstep := avg_sub_const_le_avg_of_sub_le
    (u := fun r : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot =>
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := repairDegree) basis hh4 hlX
            (commonTwoIndexInputPoint basis hBf hB X)
            (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
            (structuredHNodes basis hXf) direction pivot
            (fun j => wrappedDeBruijnLayerSuccessor hlX j)
            (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
            (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
            (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
            (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hn hProofLen hInput hProof)
        hA () z r)
    (c := 1 / (L : ℝ))
    (fun r => bundledPhysicalShortBalanced_binaryLocalDistToAccept_sub_leRep rep L hL
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
      (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA hn hProofLen
      hInput hProof (structuredHNodes basis hXf) direction pivot
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
      (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
      (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
      (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint z r)
  rw [bundledPhysicalShortBalancedWeightedRobustThresholdValidRep_eq]
  exact (sub_le_sub_right hfac (1 / (L : ℝ))).trans hstep

/-! ### 8. The balanced PCPP verifier

Assembled like `exists_bundledPhysicalShort_weightedBinaryPCPPVerifierRep`, from the completeness
of §4 and the soundness bound of §7. -/

/-- **The balanced (factorial-free) bundled PCPP verifier, at a fixed circuit.**

The counterpart of `exists_bundledPhysicalShort_weightedBinaryPCPPVerifierRep` at the polynomial
interface query count `balancedQueryCount M L = M * L`: if `rho` is at most the balanced threshold
(the exact one minus `1/L`), there is a PCPP verifier for the circuit `X` with proximity parameter
`inputFarDelta`, soundness error `1 - rho` and robust soundness `rho`.

Together with `balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight` this gives the
`n^{1/m} · poly(log n, 1/δ)` query count that Theorem 3.1 states and that the composition in
`PCP.BGHSV05.Theorem26.Composition` iterates; at the factorial count the query count is too large
(`generalWindowBinaryQueryCount_ge_factorial`). -/
theorem exists_bundledPhysicalShort_balancedWeightedBinaryPCPPVerifierRep
    (rep : ℕ) (hrep : 0 < rep) (L : ℕ) (hL : 0 < L)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                  (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      (Fin 1 → F) → F)
    (constraint : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card
        (bundledProofAlphabet F (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1) = 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hrepairDegree : 1 * Fintype.card
      (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card
              (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        (j : ℕ) * (Fintype.card
          (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) - 1) ≤
        constraintDegree)
    (hthreshold : rho ≤
      bundledPhysicalShortBalancedWeightedRobustThresholdValidRep (rep := rep) (F := F) (K := n) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card
          (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
        (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F

              (Fintype.card
                (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) L)
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
          (Fintype.card
            (Fin (RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  classical
  set D := inputPaddedTranslatedCircuit X.2.1 X.1.2 with hD
  set hX := RouteDimension D with hXdef
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  have hN : 5 ≤ hX := commonTwoIndexRouteDimension_ge_five X
  have hNF : OneInputNodePerVar D := commonTwoIndexOneInputNodePerVar X
  have hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  have hbits : 2 ≤ 2 ^ bundleBits := by
    have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ bundleBits := Nat.pow_le_pow_right (by norm_num) hA
    simpa using h1
  have hProofLen : 0 < bundledProofLength F 1 := by
    rw [bundledProofLength_eq]
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have : Nonempty (AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot) :=
    algebraicTestRandom_zero_nonempty pivot hlX
  let MV := bundledPhysicalShortBalancedSymbolQueryVerifierRep rep L
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits
    (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  let WV := exactWeightedMixedQueryVerifier MV hn hProofLen hInput hProof
  let Q := bundledPhysicalShortBalancedWeightedBinaryQueryVerifierRep rep L
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := repairDegree) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA hn hProofLen
    hInput hProof (structuredHNodes basis hXf) direction pivot
    (fun j => wrappedDeBruijnLayerSuccessor hlX j)
    (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
    (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
    (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
  -- The expected-robustness bound, used for both `soundness` and `RobustSoundness`.
  have hdist : ∀ (W : ImplicitInput n 1),
      IsFarFromLanguage (circuitValueLanguage n) X W inputFarDelta →
      ∀ π : Fin (binaryProofLength bundleBits (bundledProofLength F 1)) → Fin (2 ^ 1),
      rho ≤ Probability.avg (fun r : AlgebraicTestRandom F Y (5 * hX) 0
          (Fintype.card (Fin hX → ZMod 2)) pivot =>
        binaryLocalDistToAccept WV hA () (combineProof W π) r) := by
    intro W hfar π
    have hinputZ : ∀ i : Fin n,
        eccBoolToFinTwo (binaryExtractInput (combineProof W π) i) = W i := by
      intro i
      unfold binaryExtractInput combineProof
      rw [Fin.append_left]
      simp
    have hbound := bundledPhysicalShort_validBalancedWeightedBinaryDistance_avg_ge_of_commonRep
      rep hrep L hL
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (lambda := lambda) (repairDegree := repairDegree)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hBf hB hGateCardCommon X W hfar hn (combineProof W π) hinputZ direction pivot
      hdir hsmall hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair
      hassignRepair hparam hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hA
      hInput hProof hroot hcardEq
    exact le_trans hthreshold (by simpa [MV, WV] using hbound)
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_⟩
  · intro _ W hW
    have hdec : ∀ j : Fin (2 ^ 1), eccFinTwoToBool j = decide (j = 1) := by decide
    have hsat : X.2.1.satByInput
        (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) := by
      refine cast (congrArg _ ?_) hW
      funext i
      exact (hdec (W (Fin.castLE X.1.2 i))).symm
    have hDval : D.eval (fun j => eccFinTwoToBool (W j)) D.output = true := by
      calc
        D.eval (fun j => eccFinTwoToBool (W j)) D.output =
            X.2.1.value
              (fun i => (fun j => eccFinTwoToBool (W j)) (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa [hD] using
            (inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2
              (fun j => eccFinTwoToBool (W j)))
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit D).eval (fun j => eccFinTwoToBool (W j))
        (fanoutCircuit D).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F 1)
      (bundledPhysicalShortCanonicalBits hcard
        (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
        (bundledCanonicalConstraint D basis hh4 hXf hGateCard
          (fun j => eccFinTwoToBool (W j)) hN)), ?_⟩
    intro R
    have hsymbol := bundledPhysicalShort_balanced_canonical_completenessRep rep L hrep D basis hh4
      hXf hNF hN (fun j => eccFinTwoToBool (W j)) houtput hGateCard hcard hbits direction pivot
      hassignmentDegree hrepairDegree hconstraintDegree assignment constraint R
    have hacc :=
      (bundledPhysicalShortBalancedWeightedBinaryQueryVerifier_accepts_augmented_iffRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := repairDegree) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        basis hh4 hlX (commonTwoIndexInputPoint basis hBf hB X)
        (commonTwoIndexInputPoint_injective basis hBf hB X) hcard hbits hA hn hProofLen
        hInput hProof (structuredHNodes basis hXf) direction pivot
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (bundledPhysicalEdgeLineFlag hX (fun j => wrappedDeBruijnLayerSuccessor hlX j))
        (bundledPhysicalEdgeBasisNudge (l := 5 * hX) basis hXf (by omega))
        (structuredEdgeRule₀ (l := 5 * hX) (m := 0 + 1) basis hh4)
        (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) assignment constraint
        (fun j => eccFinTwoToBool (W j))
        (bundledPhysicalShortCanonicalBits hcard
          (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
          (bundledCanonicalConstraint D basis hh4 hXf hGateCard
            (fun j => eccFinTwoToBool (W j)) hN)) R).2 hsymbol
    have horacle : binaryAugmentedOracle (fun j => eccFinTwoToBool (W j))
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN)) =
        combineProof W (augmentedBinaryProof bundleBits (bundledProofLength F 1)
          (bundledPhysicalShortCanonicalBits hcard
            (bundledCanonicalAssignment D basis hh4 hXf (fun j => eccFinTwoToBool (W j)) hN)
            (bundledCanonicalConstraint D basis hh4 hXf hGateCard
              (fun j => eccFinTwoToBool (W j)) hN))) := by
      funext q
      induction q using Fin.addCases with
      | left i => simp [binaryAugmentedOracle, combineProof]
      | right j => simp [binaryAugmentedOracle, combineProof]
    rw [horacle] at hacc
    exact hacc
  · rintro ⟨⟩ W hfar π
    exact binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
      (V := WV) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π

end

end
end PCP.BGHSV04
