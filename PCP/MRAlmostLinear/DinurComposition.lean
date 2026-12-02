import PCP.MRAlmostLinear.HonestCompletenessFinal
import PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable

/-!
# An honest balanced-curve-reader oracle for an arbitrary proof table

Section 8.2 of Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of
almost-linear size*, simulates an initial verifier through the low-degree reader: the initial
verifier's proof table is low-degree encoded as a polynomial, its query positions are read
through the reader, and its local test is run on the decoded values.  The same pattern for the
Dinur two-query verifier `PCP.Dinur.ConstraintGraph.familyVerifier` composed with a space-point
low-degree test is formalized in the modules `PCP.MRLowDegree.SpacePoint.DinurComposition.*`
and `PCP.RazSafra.DinurComposition.*`.

This file proves the completeness half of the first step of that pattern for the balanced
curve reader of Section 7: for an arbitrary proof table `π`, there is a low-degree polynomial
`Q` that encodes `π` on a grid, and an oracle built from `Q` that is accepted on every sample
and decodes `π` on the designated tuple (`honestBalancedCurveReaderOracle_proofTable_spec`).
It combines the proof-table encoding `PCP.MRLowDegree.exists_proofTablePolynomial` with
`lemma72_balancedCurveReader_completeness`, which holds for any global polynomial.

The composed verifier itself, and its soundness, are not formalized here.

## Implementation notes

The space-point composition addresses its proof table by two point-valued components.  The
balanced curve reader's oracle `BalancedCurveReaderOracle` instead stores whole polynomials per
query (`LowDegreeManifoldLDTOracle.poly`, `PpcptoCurveOracle.poly`), nested as follows:

1. `pointOracle : PpcptoPoint F m → F`: **[A]**, point-valued.
2. `finalOracle.subspaceReader : ManifoldLDTView K F m → SmallDimensionReaderOracle K F 3 d 1`,
   whose `.largeOracle : LargeAnswerReaderOracle K F (3·d*) (3·d*) 1` has three further
   components, each indexed by the outer `view : ManifoldLDTView K F m`:
   - `.pointOracle : PpcptoPoint F (3·d*) → F`: **[B]**;
   - `.testerOracle.poly : ManifoldLDTView K F (3·d*) → MvPolynomial (Fin 3) F`: **[C]**;
   - `.curveOracle.poly : (Fin 2 → PpcptoPoint F (3·d*)) → MvPolynomial (Fin 1) F`: **[D]**.
3. `curveReader : (Fin (k+1) → PpcptoPoint F m) → SmallDimensionReaderOracle K F 1 (k·d) (k+1)`,
   whose `.largeOracle` gives three more components **[E]**, **[F]**, **[G]**, indexed by the
   outer node tuple and mirroring B/C/D.

The acceptance predicates evaluate each `.poly` field at one sample-determined point only, so a
raw-value proof table for a composed verifier would have seven finite components, with
C/D/F/G addressed by (outer index, inner view or tuple, evaluation point).  Its local test would
unfold `balancedCurveReaderAccepts → finalTesterAccepts → smallDimensionReaderAccepts →
largeAnswerReaderAccepts → manifoldNonzeroLDTAccepts` for both the `finalOracle` and the
`curveReader` component.
-/

namespace PCP.MRAlmostLinear
section
open DHK DHK.ReedMuller

noncomputable section

open scoped BigOperators

/-! ## Honest `BalancedCurveReaderOracle` for an arbitrary proof table -/

section HonestProofTableOracle

variable {p proofSize answerBits : ℕ} [Fact p.Prime]

/--
Given a grid `H` large enough to hold `proofSize` positions and a field `F` with an
`Algebra (ZMod p) F` structure, there are a grid embedding `E`, a polynomial `Q` whose value at
each grid point `E i` is the field-embedded symbol `π i`, and a `BalancedCurveReaderOracle` `O`
such that:

1. for every tuple/anchor family and every sample, `O` is accepted and its output is the
   evaluation of `Q` (mapped to `F`) at the tuple points
   (`lemma72_balancedCurveReader_completeness`);
2. on the designated tuple of all grid points `E i`, the output is `π` itself (field-embedded).

This is the analogue for the balanced curve reader of the space-point statement
`PCP.MRLowDegree.honestProofTableOracle_spec`.
-/
theorem honestBalancedCurveReaderOracle_proofTable_spec
    (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits)
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F]
    (testerScalars : Fin 2 → F) (htester : Function.Injective testerScalars)
    (curveScalars : Fin (proofSize + 1) → F) (hcurve : Function.Injective curveScalars)
    (curveReaderScalars : Fin (proofSize + 2) → F)
    (hreader : Function.Injective curveReaderScalars) :
    ∃ (E : Fin proofSize ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (O : BalancedCurveReaderOracle (ZMod p) F m (m * (H.card - 1)) proofSize
        testerScalars curveReaderScalars),
      (∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q =
        PCP.MRLowDegree.embedProofSymbol answerBits (π i)) ∧
      (∀ {N : ℕ} (tuplePoint : Fin N → Fin proofSize → PpcptoPoint F m)
        (anchorPoint : Fin N → PpcptoPoint F m)
        (sample : Fin N × BalancedCurveReaderRand (ZMod p) F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars (m * (H.card - 1))),
        balancedCurveReaderAccepts (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
            (k := proofSize) (N := N) curveScalars testerScalars curveReaderScalars O
            tuplePoint anchorPoint sample ∧
          balancedCurveReaderOutput (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
              (k := proofSize) (N := N) curveScalars testerScalars curveReaderScalars O
              tuplePoint anchorPoint sample =
            fun j => MvPolynomial.eval (tuplePoint sample.1 j)
              (MvPolynomial.map (algebraMap (ZMod p) F) Q)) ∧
      (∀ sample : Fin 1 × BalancedCurveReaderRand (ZMod p) F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars (m * (H.card - 1)),
        balancedCurveReaderOutput (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
            (k := proofSize) (N := 1) curveScalars testerScalars curveReaderScalars O
            (fun _ : Fin 1 => fun i : Fin proofSize =>
              ppcptoValToF p F (DHK.ReedMuller.LDE.GridPoint.val (E i)))
            (fun _ : Fin 1 => (fun _ : Fin m => (0 : F)))
            sample =
          fun i => algebraMap (ZMod p) F (PCP.MRLowDegree.embedProofSymbol answerBits (π i))) := by
  classical
  obtain ⟨E, Q, hQdeg, hQeval⟩ := PCP.MRLowDegree.exists_proofTablePolynomial H m hgrid π
  set Qf : MvPolynomial (Fin m) F := MvPolynomial.map (algebraMap (ZMod p) F) Q with hQf
  have hQfdeg : Qf.totalDegree ≤ m * (H.card - 1) := by
    have hmap : Qf.totalDegree ≤ Q.totalDegree := by
      rw [hQf]
      unfold MvPolynomial.totalDegree
      exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap (ZMod p) F) Q)
    exact hmap.trans hQdeg
  obtain ⟨O, hO⟩ :=
    lemma72_balancedCurveReader_completeness (K := ZMod p) (F := F) Qf hQfdeg
      testerScalars htester curveScalars hcurve curveReaderScalars hreader
  refine ⟨E, Q, O, hQeval, ?_, ?_⟩
  · intro N tuplePoint anchorPoint sample
    exact hO tuplePoint anchorPoint sample
  · intro sample
    have hout :=
      (hO (N := 1)
        (fun _ : Fin 1 => fun i : Fin proofSize =>
          ppcptoValToF p F (DHK.ReedMuller.LDE.GridPoint.val (E i)))
        (fun _ : Fin 1 => (fun _ : Fin m => (0 : F))) sample).2
    rw [hout]
    funext j
    rw [hQf]
    rw [ppcptoEval_map_algebraMap_comp Q (DHK.ReedMuller.LDE.GridPoint.val (E j))]
    congr 1
    exact hQeval j

end HonestProofTableOracle

end

end
end PCP.MRAlmostLinear
