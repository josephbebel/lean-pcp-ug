import PCP.MRTwoQuery.Section18.R2Geometry
import PCP.MRTwoQuery.Section9.BinaryDomain
import PCP.MRTwoQuery.Section9.GridAsymptotics
import PCP.MRTwoQuery.Statements.Producers
import PCP.MRTwoQuery.Theorem14.Envelopes

/-!
# Theorem 14: the almost-linear size bound

`theorem14_sizeCore` proves the almost-linear size bound of the construction of Theorem 14 of
Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*, at the grid exponent
`theorem14GridAlpha` of the expander family, under the eight size facts of
`PCP.MRTwoQuery.Theorem14.Envelopes`. The size constant `theorem14SizeConstant` and the
large-`n` threshold `theorem14SizeThreshold` of Theorem 14 are chosen from it.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-- The almost-linear size bound of the §9.6 construction at the grid exponent
`α = theorem14GridAlpha family = 1/(max Cκ (Q+1) + 2)`.

There are `sizeC > 0` and `sizeN₀` such that for every selected grid `selGrid` in the range
`section96ParameterRange α n k ε` with `n ≥ sizeN₀`, and every realized Lemma 9.5 input whose field,
dimension, subfield, `Δ` and tuple count `N` agree with `selGrid`, the eight size facts of
`PCP.MRTwoQuery.Theorem14.Envelopes` (with the family's envelope constants) imply that the output
algorithm has size at most `sizeC · (N + n) · max(n, 2) ^ theorem14Overhead n`.

This is `theorem14_almostLinearSize_core` specialized to the envelope constants
(`theorem14TargetDimEnvelopeConstant`, `theorem14FieldEnvelopeConstant`,
`theorem14SubfieldEnvelopeConstant`, `theorem14DeltaEnvelopeConstant`, …), the cap
`theorem14CapOuterConstant · (log n)^{theorem14CapOuterExponent}` of fact 1, `(P0,P5) := (2,2)`,
`B0 := 1 - α`, and `B5 := (Cκ+1)·α < 1` (`theorem14_b5exp_lt_one`).

The eight facts are hypotheses: they do not hold for an arbitrary
`Section96SelectedGridParametersFor`, and are proved for the grid used in
`theorem14InstanceData_of_chain`. -/
theorem theorem14_sizeCore (family : BipartiteExpanderFamily) :
    ∃ sizeC : ℝ, ∃ sizeN₀ : ℕ, 0 < sizeC ∧
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile (theorem14GridAlpha family) n k N ε),
        section96ParameterRange (theorem14GridAlpha family) n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input),
          let data := lemma95_r2ProducerData_balanced_def family input externals
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          (6 + 6 * ((4 * Nat.clog 2
                ((externals.section96.outer.selected.tupleArity + 1) *
                  externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
              ((data.innerInput.tupleArity : ℝ) + 6))
            ≤ theorem14CapOuterConstant family *
              (Real.log n) ^ theorem14CapOuterExponent family →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ theorem14FieldEnvelopeConstant family * Real.log (Real.log n) +
                (Real.log n) ^ theorem14GridAlpha family →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤
            theorem14SubfieldEnvelopeConstant family * Real.log (Real.log n) →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤
            theorem14DeltaEnvelopeConstant family * Real.log (Real.log n) →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤
            (theorem14GridCkappa family + 1000) *
              (Real.log n) ^ (1 - theorem14GridAlpha family) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ theorem14TargetDimEnvelopeConstant family * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - theorem14GridAlpha family) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) (theorem14GridAlpha family) + 6) *
              Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ theorem14B0EnvelopeConstant family *
                (Real.log (Real.log n)) ^ (2 : ℕ) *
                (Real.log n) ^ (1 - theorem14GridAlpha family) →
          (2 *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ theorem14B5EnvelopeConstant family *
                (Real.log (Real.log n)) ^ (2 : ℕ) *
                (Real.log n) ^
                  ((theorem14GridCkappa family + 1) * theorem14GridAlpha family) →
          (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
            sizeC * (((N + n : ℕ) : ℝ)) *
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) := by
  exact theorem14_almostLinearSize_core family
    (theorem14GridAlpha_pos family)
    (lt_trans (theorem14GridAlpha_lt_half family) (by norm_num))
    (theorem14TargetDimEnvelopeConstant family) (theorem14FieldEnvelopeConstant family)
    (theorem14SubfieldEnvelopeConstant family) (theorem14DeltaEnvelopeConstant family)
    (theorem14GridCkappa family + 1000)
    (theorem14TargetDimEnvelopeConstant_nonneg family)
    (theorem14FieldEnvelopeConstant_nonneg family)
    (theorem14SubfieldEnvelopeConstant_nonneg family)
    (theorem14DeltaEnvelopeConstant_nonneg family)
    (by have := theorem14GridCkappa_pos family; linarith)
    (theorem14CapOuterConstant family) (theorem14CapOuterExponent family)
    (theorem14CapOuterConstant_nonneg family)
    (theorem14CapOuterExponent_nonneg family)
    (theorem14CapOuterExponent_sum family)
    2 (theorem14B0EnvelopeConstant family) (1 - theorem14GridAlpha family)
    (theorem14B0EnvelopeConstant_nonneg family)
    (by have := theorem14GridAlpha_pos family; linarith)
    2 (theorem14B5EnvelopeConstant family)
    ((theorem14GridCkappa family + 1) * theorem14GridAlpha family)
    (theorem14B5EnvelopeConstant_nonneg family)
    (theorem14_b5exp_lt_one family)

/-- The almost-linear size constant of Theorem 14 (the constant `size_C` of
`theorem14_bipartiteLDRC_construction`), chosen from `theorem14_sizeCore`. -/
noncomputable def theorem14SizeConstant (family : BipartiteExpanderFamily) : ℝ :=
  (theorem14_sizeCore family).choose

/-- The large-`n` threshold `n₀` of the almost-linear size bound of Theorem 14: the threshold of
`theorem14_sizeCore`, raised to at least `65536 = 2^16`, which the §9.6 `loglog n` facts 2, 3, 4
and 6 need (e.g. `section96_errorLog_le_loglog`, `section96_loglog_ge_one_nat`, and
`section96_logb2_gridDim_le`). Raising the threshold keeps the size bound valid. -/
noncomputable def theorem14SizeThreshold (family : BipartiteExpanderFamily) : ℕ :=
  max ((theorem14_sizeCore family).choose_spec.choose) 65536

theorem theorem14SizeConstant_pos (family : BipartiteExpanderFamily) :
    0 < theorem14SizeConstant family :=
  (theorem14_sizeCore family).choose_spec.choose_spec.1

end

end
end PCP.MRTwoQuery
