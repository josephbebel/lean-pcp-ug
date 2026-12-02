import PCP.BGHSV05.Spec.ECC

/-!
# The fixed input proximity of the Theorem 2.6 base verifier

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. `exists_theorem26_basicVerifierData` asks for a constant
proximity parameter `δ` at every input length, whereas the common-prefix construction delivers
`prefixHatProximity L m`, which shrinks with `m`. Instead of weakening from a value that sometimes
exceeds `δ`, the base verifier is built at a single fixed value that never does:

  `inputProximity δ := min (δ / 8) (bghsv2EccPaddedDistanceConstant / 4)`

This is the formula of `prefixHatProximity` with the shrinking `prefixProximity L m` replaced by
the fixed `δ`, so it does not depend on `m`.

This module proves the inequalities this choice satisfies. They are used in
`exists_proximityComposition`, which composes the base verifier with the hat-frame transport, the
repeated-input transport and a final proximity weakening `pcppVerifierWeakenProximity`.

The formula has two terms because `bghsv2EccPaddedDistanceConstant` is at most `1/16` by
definition, independently of `δ`, so `δ / 8` alone fails `inputProximity_hatFrame_le` once `δ` is
not small: at `δ = 1` it gives `1/8 > 1/16`. The `min` makes that inequality hold for every `δ`, at
the cost of a proximity weakening from `8 * inputProximity δ` up to `δ` at the end.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped Classical

/-- The fixed input proximity `min (δ / 8) (bghsv2EccPaddedDistanceConstant / 4)` at which the base
verifier is built, for a target proximity `δ`. -/
noncomputable def inputProximity (δ : ℝ) : ℝ :=
  min (δ / 8) (bghsv2EccPaddedDistanceConstant / 4)

theorem inputProximity_pos {δ : ℝ} (hδ : 0 < δ) : 0 < inputProximity δ :=
  lt_min (by linarith) (by linarith [bghsv2EccPaddedDistanceConstant_pos])

theorem inputProximity_le_div_eight (δ : ℝ) : inputProximity δ ≤ δ / 8 :=
  min_le_left _ _

theorem inputProximity_le_constant_div_four (δ : ℝ) :
    inputProximity δ ≤ bghsv2EccPaddedDistanceConstant / 4 :=
  min_le_right _ _

/-- **The precondition of the hat-frame transport**, in the form in which
`bghsv2HatMachine_isFar_of_isFar` states it (`2 * δ < bghsv2EccPaddedDistanceConstant`). The
margin is a factor of two: the cap gives `2 * inputProximity δ ≤
bghsv2EccPaddedDistanceConstant / 2`. It holds for every `δ`; with `δ / 8` alone it would need a
hypothesis on `δ`. -/
theorem inputProximity_hatFrame_le (δ : ℝ) :
    2 * inputProximity δ < bghsv2EccPaddedDistanceConstant := by
  have hcap := inputProximity_le_constant_div_four δ
  have hpos := bghsv2EccPaddedDistanceConstant_pos
  linarith

/-- **The composed proximity is at most `δ`.** The hat-frame transport scales proximity by `4`
and the repeated-input transport by `2`, so the composed verifier has proximity
`8 * inputProximity δ`, which is at most `δ` by the first term of the `min`. -/
theorem inputProximity_composed_le (δ : ℝ) : 8 * inputProximity δ ≤ δ := by
  have h := inputProximity_le_div_eight δ
  linarith

/-- The composed proximity is positive, so the `weakenProximity` step is applied to a
nondegenerate proximity parameter. -/
theorem inputProximity_composed_pos {δ : ℝ} (hδ : 0 < δ) : 0 < 8 * inputProximity δ := by
  have := inputProximity_pos hδ
  linarith

end

end
end PCP.BGHSV05
