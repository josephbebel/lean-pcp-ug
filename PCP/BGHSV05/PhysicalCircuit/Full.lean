import PCP.BGHSV05.PhysicalCircuit.TiledLinkage

/-!
# Decision circuit for the full bundled local predicate

This file conjoins the circuits for the parts of the full bundled ("physical") local predicate of
the Main Construct (§8.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*): the line, equality and interpolation family,
the edge-consistency test, and the tiled proximity linkage between the low-degree line and the
explicit input. The circuit reads every proof symbol in its structured encoding (coordinates in an
`F₂`-basis of `F`); `structuredPhysicalFullLegacyViewTiled` relabels such a word to the
`Fintype.equivFin` alphabet of the verifier's predicate `bundledPhysicalGeneralFullAcceptsTiled`.

The main result, `structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff_fullAcceptsTiled`,
says the circuit accepts a structured word iff the relabeled word satisfies that predicate.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04
open PCP.MRLowDegree

/-- The symbol relabeling at one full query slot: `structuredToLegacyBundleEquiv` on proof
queries and the identity on tiled input queries. -/
noncomputable def structuredPhysicalFullSymbolEquivTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)) ≃
        Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
  | Sum.inl _ => structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
  | Sum.inr (Sum.inl _) =>
      structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis
  | Sum.inr (Sum.inr _) => Equiv.refl _

/-- Relabel a word of structured symbols, indexed by `Fin` of the slot count, to the word indexed
by query slots that `bundledPhysicalGeneralFullAcceptsTiled` reads: bundle symbols go to the
`Fintype.equivFin` alphabet and binary input symbols are kept. -/
noncomputable def structuredPhysicalFullLegacyViewTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun q =>
  structuredPhysicalFullSymbolEquivTiled w basis q
    (view (Fintype.equivFin _ q))

theorem fieldSymbolDecode_structuredPhysicalFullLegacyViewTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (q : bundledPhysicalGeneralQuerySlot F h) :
    fieldSymbolDecode
        (structuredPhysicalFullLegacyViewTiled w basis view (Sum.inl q)) =
      some ((bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
        (view (Fintype.equivFin _ (Sum.inl q)))) := by
  exact fieldSymbolDecode_structuredToLegacyBundleEquiv
    (proofOracleSlot l (n + 1)) basis _

/-- If the structured word satisfies the line, equality and interpolation clauses and the
edge-consistency clause, then the relabeled word satisfies the binary algebraic part
`bundledPhysicalGeneralBinaryAccepts` of the predicate. -/
theorem bundledPhysicalGeneralBinaryAccepts_of_structuredPhysical
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    {pivot : Y → Fin (n + 1)}
    (R : GeneralTestRandom F Y l n h pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (hline : structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
      w basis hl assignmentDegree constraintDegree degreeBound nodes view)
    (hedge : structuredPhysicalEdgeConsistencyAcceptsTiled
      w basis hh4 shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1 view) :
    bundledPhysicalGeneralBinaryAccepts pivot shiftHeight assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R.1
      (fun q => structuredPhysicalFullLegacyViewTiled w basis view (Sum.inl q)) := by
  let bundleView : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1) := fun q =>
    (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
      (view (Fintype.equivFin _ (Sum.inl q)))
  have hzero := bundledPhysicalGeneralZeroPropagationAccepts_of_structuredPhysical
    w F basis hl assignmentDegree constraintDegree degreeBound nodes view hline
  rcases hline with ⟨⟨hlow, hterminal, _⟩, _⟩
  refine ⟨bundleView, ?_, ?_, ?_⟩
  · intro q
    exact fieldSymbolDecode_structuredPhysicalFullLegacyViewTiled w basis view q
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simpa [bundleView, bundledPhysicalGeneralFieldView,
        structuredFullLowDegreeLineSlotFin] using hlow.1 i
    · intro i j b
      simpa [bundleView, bundledPhysicalGeneralFieldView,
        structuredFullLowDegreeLineSlotFin] using hlow.2.1 i j b
    · simpa [bundleView] using
        (generalAlgebraicTestFieldAccepts_edge_of_structuredPhysical
          w basis hh4 shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge
          R.1 view hedge)
    · intro i t
      constructor
      · simpa [bundleView, bundledPhysicalGeneralFieldView] using
          hterminal i t (0 : Fin 2)
      · simpa [bundleView, bundledPhysicalGeneralFieldView] using
          hterminal i t (1 : Fin 2)
  · simpa [bundleView] using hzero

/-- The local decision circuit of the unbalanced bundled verifier: the conjunction of the line,
equality and interpolation circuit, the edge-consistency circuit and the tiled proximity-linkage
circuit, all reading one bit word. -/
noncomputable def structuredPhysicalFullLocalSharedCircuitTiled
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (parallel
      (structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
        w F basis hl assignmentDegree constraintDegree degreeBound nodes)
      (compose
        (parallel
          (structuredPhysicalEdgeConsistencySharedCircuitTiled w basis hh4 shiftHeight
            psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1)
          (structuredPhysicalTiledLinkageSharedCircuit
            w hh4 hl hK inputPoint hbits direction pivot R.1.lowLine))
        andGateSharedCircuit))
    andGateSharedCircuit

/-- Gate bound for `structuredPhysicalFullLocalSharedCircuitTiled`: the sum of the bounds of its
three parts plus `2`. -/
def structuredPhysicalFullLocalCircuitCost
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (psi1 : MvPolynomial (Fin 4) F) : ℕ :=
  structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h +
    (Fintype.card (Fin l × F) *
        structuredPhysicalEdgeUniformCircuitCost f basis hh4 psi1 +
      Fintype.card (Fin l × F) + 1) +
    (w * (2 * (Fintype.card (proofOracleSlot l (n + 1)) * f) + 6) + w + 1) + 2

/-- The unbalanced local circuit has at most `structuredPhysicalFullLocalCircuitCost` gates. -/
theorem structuredPhysicalFullLocalSharedCircuitTiled_size_le
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot) :
    (structuredPhysicalFullLocalSharedCircuitTiled (F := F) (Y := Y)
      (K := K) (n := n) (h := h) w basis hh4 hl hK inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge psi1 gatePolynomial R).size ≤
      structuredPhysicalFullLocalCircuitCost w (l := l) (n := n) (h := h)
        basis hh4 psi1 := by
  have hLine :=
    structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_size_le
      w F (n := n) (h := h) basis hl assignmentDegree constraintDegree degreeBound nodes
  have hEdge := structuredPhysicalEdgeConsistencySharedCircuitTiled_size_le
    w (Y := Y) (n := n) (h := h) basis hh4 shiftHeight psi1 gatePolynomial
    nextLayer edgeFlag edgeNudge R.1
  have hLink := structuredPhysicalTiledLinkageSharedCircuit_size_le
    w (F := F) (Y := Y) (K := K) (l := l) (n := n) (h := h)
    hh4 hl hK inputPoint hbits direction pivot R.1.lowLine
  change
    (compose
      (parallel
        (structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
          w F basis hl assignmentDegree constraintDegree degreeBound nodes)
        (compose
          (parallel
            (structuredPhysicalEdgeConsistencySharedCircuitTiled w basis hh4 shiftHeight
              psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1)
            (structuredPhysicalTiledLinkageSharedCircuit
              w hh4 hl hK inputPoint hbits direction pivot R.1.lowLine))
          andGateSharedCircuit))
      andGateSharedCircuit).size ≤ _
  simp only [compose_size, parallel_size, andGateSharedCircuit_size]
  unfold structuredPhysicalFullLocalCircuitCost
  omega

/-- The unbalanced local circuit accepts the encoded word iff it satisfies the line, equality and
interpolation clauses, the edge-consistency clause, and the proximity linkage (each tiled input
query whose point lies on the low-degree line carries the bit stored in basis coordinate `2` of the
proximity-line value at that point). -/
theorem structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
        shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
        nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
        (symbolWordBits view) 0 = true ↔
      structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
          w basis hl assignmentDegree constraintDegree degreeBound nodes view ∧
        structuredPhysicalEdgeConsistencyAcceptsTiled
          w basis hh4 shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1 view ∧
        (∀ (i : proximityInputSlotTiled w) (t : F),
          inputPoint
              (proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i) =
              canonicalLinePoint direction pivot R.1.lowLine t →
            ∃ b : Fin 2,
              structuredBasisCoordinateValue basis ⟨2, by omega⟩
                  (structuredPhysicalProximityLineValueTiled w basis hl view t) =
                binaryFieldValue (F := F) b ∧
              structuredPhysicalProximityInputValueTiled w F view i =
                binarySymbolEncode hbits b) := by
  rw [structuredPhysicalFullLocalSharedCircuitTiled,
    parallelDecisionAnd_eval_eq_true_iff,
    structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_eval_eq_true_iff
      w F basis hl assignmentDegree constraintDegree degreeBound nodes
      hAssignmentMargin hConstraintMargin hProximityMargin hh view,
    parallelDecisionAnd_eval_eq_true_iff,
    structuredPhysicalEdgeConsistencySharedCircuitTiled_eval_eq_true_iff
      w basis hh4 shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1 view,
    structuredPhysicalTiledLinkageSharedCircuit_eval_eq_true_iff
      w basis hh4 hl hK inputPoint hbits direction pivot R.1.lowLine hdir view]

/-- If the unbalanced local circuit accepts the structured word, the relabeled word satisfies the
tiled predicate `bundledPhysicalGeneralFullAcceptsTiled`. -/
theorem bundledPhysicalGeneralFullAcceptsTiled_of_structuredPhysicalCircuit
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (haccept :
      (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
        shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
        nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
        (symbolWordBits view) 0 = true) :
    bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
      (structuredPhysicalFullLegacyViewTiled w basis view) := by
  rcases (structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff
    w basis hh4 hl hK inputPoint hbits shiftHeight assignmentDegree constraintDegree
    degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
    hAssignmentMargin hConstraintMargin hProximityMargin hh hdir view).mp haccept with
    ⟨hline, hedge, hlink⟩
  constructor
  · exact bundledPhysicalGeneralBinaryAccepts_of_structuredPhysical
      w basis hh4 hl shiftHeight assignmentDegree constraintDegree degreeBound nodes
      nextLayer edgeFlag edgeNudge psi1 gatePolynomial R view hline hedge
  · change bundledPhysicalGeneralProximityAcceptsTiled w basis hh4 hl hK inputPoint hbits
      degreeBound direction pivot R.1.lowLine
      (structuredPhysicalProximityLegacyViewTiled w basis view)
    exact bundledPhysicalGeneralProximityAcceptsTiled_of_structuredPhysical
      w basis hh4 hl hK inputPoint hbits degreeBound direction pivot R.1.lowLine view
      hline.1.1.2.2.2 hlink

/-- Conversely, if the relabeled word satisfies `bundledPhysicalGeneralFullAcceptsTiled`, the
structured word satisfies each of the three clauses decided by the unbalanced local circuit. -/
theorem structuredPhysicalComponents_of_bundledPhysicalGeneralFullAcceptsTiled
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (haccept :
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
        (structuredPhysicalFullLegacyViewTiled w basis view)) :
    structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
        w basis hl assignmentDegree constraintDegree degreeBound nodes view ∧
      structuredPhysicalEdgeConsistencyAcceptsTiled
        w basis hh4 shiftHeight psi1 gatePolynomial nextLayer edgeFlag edgeNudge R.1 view ∧
      (∀ (i : proximityInputSlotTiled w) (t : F),
        inputPoint
            (proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i) =
            canonicalLinePoint direction pivot R.1.lowLine t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩
                (structuredPhysicalProximityLineValueTiled w basis hl view t) =
              binaryFieldValue (F := F) b ∧
            structuredPhysicalProximityInputValueTiled w F view i =
              binarySymbolEncode hbits b) := by
  rcases haccept with
    ⟨⟨bundleView, hdecode, hfield, hzero⟩, ⟨p, hpDegree, hpRead, hpLink⟩⟩
  have hbundle (q : bundledPhysicalGeneralQuerySlot F h) :
      bundleView q =
        (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
          (view (Fintype.equivFin _ (Sum.inl q))) := by
    have hq := hdecode q
    rw [fieldSymbolDecode_structuredPhysicalFullLegacyViewTiled] at hq
    exact (Option.some.inj hq).symm
  have hpValue (t : F) :
      structuredPhysicalProximityLineValueTiled w basis hl view t = p.eval t := by
    rcases hpRead t with ⟨bundle, hdecodeBundle, hvalue⟩
    change fieldSymbolDecode
        (structuredPhysicalProximityLegacyViewTiled w basis view (Sum.inl t)) =
      some bundle at hdecodeBundle
    rw [fieldSymbolDecode_structuredPhysicalProximityLegacyViewTiled] at hdecodeBundle
    exact (congrFun (Option.some.inj hdecodeBundle) (assignmentSlot ⟨0, hl⟩)).trans hvalue
  rcases hfield with ⟨hassignment, hconstraint, hedge, hterminal⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          simpa [bundledPhysicalGeneralFieldView, structuredFullLowDegreeLineSlotFin,
            hbundle] using hassignment i
        · intro i j b
          simpa [bundledPhysicalGeneralFieldView, structuredFullLowDegreeLineSlotFin,
            hbundle] using hconstraint i j b
        · intro i c b side
          have hz := hzero i c b
          rcases hz with ⟨hprevious, hcurrent, _, _⟩
          fin_cases side
          · simpa [structuredFullZeroLineSlotFin, bundledPhysicalZeroStage, hbundle] using
              hcurrent
          · simpa [structuredFullZeroLineSlotFin, bundledPhysicalZeroStage, hbundle] using
              hprevious
        · exact ⟨p, hpDegree, hpValue⟩
      · intro i t b
        fin_cases b
        · simpa [bundledPhysicalGeneralFieldView, hbundle] using (hterminal i t).1
        · simpa [bundledPhysicalGeneralFieldView, hbundle] using (hterminal i t).2
      · intro i c b k
        have hz := hzero i c b
        simpa [hbundle] using hz.2.2.2 k
    · intro i c b t
      have hz := hzero i c b
      simpa [structuredZeroCurrentValueTiled, structuredZeroNodeValueTiled,
        structuredFullZeroLineSlotFin, hbundle] using hz.2.2.1 t
  · intro i t
    change edgeConsistencyAccepts
      (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      (fun k =>
        (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
          (view (Fintype.equivFin _ (Sum.inl
            (Sum.inr (Sum.inl
              (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k))))))
          (bundledPhysicalAlgebraicEdgeSlot nextLayer i k))
      (i, rightCyclicShiftIterate ((i : ℕ) / shiftHeight + 1)
        (lastCoordinateFiberPoint R.1.edgeFiber t))
    simpa [bundledPhysicalGeneralFieldView, hbundle] using hedge i t
  · intro i t hpoint
    rcases hpLink i t hpoint with ⟨b, hb, hinput⟩
    refine ⟨b, ?_, ?_⟩
    · rw [hpValue t]
      exact hb
    · change structuredPhysicalProximityInputValueTiled w F view i =
        binarySymbolEncode hbits b at hinput
      exact hinput

/-- The unbalanced local circuit accepts the structured word `view` iff the relabeled word
`structuredPhysicalFullLegacyViewTiled w basis view` satisfies
`bundledPhysicalGeneralFullAcceptsTiled`, assuming `100 (d + 1) ≤ |F|` for the three degree
bounds, `h ≤ |F|`, and a low-degree line direction nonzero at its pivot. -/
theorem structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff_fullAcceptsTiled
    (w : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (shiftHeight assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (R : GeneralTestRandom F Y l n h pivot)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : direction R.1.lowLine.1 (pivot R.1.lowLine.1) ≠ 0)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalFullLocalSharedCircuitTiled w basis hh4 hl hK inputPoint hbits
        shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
        nextLayer edgeFlag edgeNudge psi1 gatePolynomial R).evalOutputs
        (symbolWordBits view) 0 = true ↔
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial) R
        (structuredPhysicalFullLegacyViewTiled w basis view) := by
  constructor
  · exact bundledPhysicalGeneralFullAcceptsTiled_of_structuredPhysicalCircuit
      w basis hh4 hl hK inputPoint hbits shiftHeight assignmentDegree constraintDegree
      degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
      hAssignmentMargin hConstraintMargin hProximityMargin hh hdir view
  · intro haccept
    exact (structuredPhysicalFullLocalSharedCircuitTiled_eval_eq_true_iff
      w basis hh4 hl hK inputPoint hbits shiftHeight assignmentDegree constraintDegree
      degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
      hAssignmentMargin hConstraintMargin hProximityMargin hh hdir view).mpr
      (structuredPhysicalComponents_of_bundledPhysicalGeneralFullAcceptsTiled
        w basis hh4 hl hK inputPoint hbits shiftHeight assignmentDegree constraintDegree
        degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial R
        view haccept)

end

end
end PCP.BGHSV05
