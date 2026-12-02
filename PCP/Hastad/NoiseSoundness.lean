import PCP.Hastad.Soundness

/-!
# Fixed-edge soundness of Håstad's verifier from a noise estimate

For one edge `(u, v)` of the projection game, this file bounds the verifier's advantage by the
probability that Fourier decoding satisfies the edge:
`ρ · fixedEdgeAdvantage² ≤ fixedEdgeDecodedSatisfaction` for folded long codes.  The scalar
estimate `|(1 - 2ρ)^k| ≤ 2 / sqrt(ρ k)` for odd `k` is taken as the hypothesis `hnoise`
(`PCP.Hastad.NoiseDecay` proves it for `0 < ρ ≤ 1/2`).  With it, the odd Fourier expansion of the
advantage is bounded by `2/√ρ` times the sum `fixedEdgeFourierCauchySum`, and Cauchy–Schwarz
bounds the square of that sum by the decoding probability.
-/

namespace PCP.Hastad

open scoped BigOperators

noncomputable section

section

open Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- The sum `fixedEdgeFourierCauchySum` (over odd `S`, of `f̂_v(S)² · |ĝ_u(π(S))| / √|S|`) is
nonnegative. -/
theorem fixedEdgeFourierCauchySum_nonneg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) :
    0 ≤ fixedEdgeFourierCauchySum G P u v := by
  classical
  unfold fixedEdgeFourierCauchySum
  refine Finset.sum_nonneg ?_
  intro S _hS
  by_cases hodd : Odd S.card
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (S.card : ℝ) := Real.sqrt_nonneg _
    have hdiv_nonneg :
        0 ≤ |Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
          Real.sqrt (S.card : ℝ) := by
      exact div_nonneg (abs_nonneg _) hsqrt_nonneg
    simp only [hodd, ↓reduceIte]
    exact mul_nonneg (sq_nonneg _) hdiv_nonneg
  · simp [hodd]

/-- Assuming the scalar noise estimate `hnoise` for odd `|S|`, the odd Fourier sum of the edge
advantage satisfies `|fixedEdgeFourierOddSum| ≤ (2/√ρ) · fixedEdgeFourierCauchySum`. -/
theorem fixedEdgeFourierOddSum_abs_le_noiseCauchy
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal)
    (u : X) (v : Y)
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    |fixedEdgeFourierOddSum G P ρ u v| ≤
      (2 / Real.sqrt (ρ : ℝ)) * fixedEdgeFourierCauchySum G P u v := by
  classical
  let K : ℝ := 2 / Real.sqrt (ρ : ℝ)
  unfold fixedEdgeFourierOddSum fixedEdgeFourierCauchySum
  calc
    |∑ S : Finset B,
        if Odd S.card then
          Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
            Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
              (1 - 2 * (ρ : ℝ)) ^ S.card
        else 0|
        ≤ ∑ S : Finset B,
            |if Odd S.card then
              Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
                Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
                  (1 - 2 * (ρ : ℝ)) ^ S.card
            else 0| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset B,
          K *
            (if Odd S.card then
              Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
                (|Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
                  Real.sqrt (S.card : ℝ))
            else 0) := by
          refine Finset.sum_le_sum ?_
          intro S _hS
          by_cases hodd : Odd S.card
          · let R : ℝ := Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S
            let L : ℝ :=
              Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)
            let N : ℝ := (1 - 2 * (ρ : ℝ)) ^ S.card
            have hcoef_nonneg : 0 ≤ R ^ 2 * |L| := by
              exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
            have hnoiseS : |N| ≤ K * (1 / Real.sqrt (S.card : ℝ)) := by
              simpa [K, N] using hnoise S hodd
            simp only [hodd, ↓reduceIte]
            calc
              |R ^ 2 * L * N| = R ^ 2 * |L| * |N| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R)]
              _ ≤ R ^ 2 * |L| * (K * (1 / Real.sqrt (S.card : ℝ))) := by
                exact mul_le_mul_of_nonneg_left hnoiseS hcoef_nonneg
              _ = K * (R ^ 2 * (|L| / Real.sqrt (S.card : ℝ))) := by
                ring
          · simp [hodd, K]
    _ =
        K * ∑ S : Finset B,
          if Odd S.card then
            Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
              (|Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
                Real.sqrt (S.card : ℝ))
          else 0 := by
          rw [Finset.mul_sum]
    _ =
        (2 / Real.sqrt (ρ : ℝ)) * ∑ S : Finset B,
          if Odd S.card then
            Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
              (|Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
                Real.sqrt (S.card : ℝ))
          else 0 := by
          rfl

/-- If the right long code is folded and `hnoise` holds,
`|2 · fixedEdgeAdvantage| ≤ (2/√ρ) · fixedEdgeFourierCauchySum`. -/
theorem two_mul_fixedEdgeAdvantage_abs_le_noiseCauchy_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    |2 * fixedEdgeAdvantage G P ρ hρ u v| ≤
      (2 / Real.sqrt (ρ : ℝ)) * fixedEdgeFourierCauchySum G P u v := by
  rw [two_mul_fixedEdgeAdvantage_eq_fourierOddSum_of_right_folded G P ρ hρ u v hfold]
  exact fixedEdgeFourierOddSum_abs_le_noiseCauchy G P ρ u v hnoise

/-- If the right long code is folded, `0 < ρ` and `hnoise` holds, then
`ρ · fixedEdgeAdvantage² ≤ fixedEdgeDecodingOddLowerBound`, the sum over odd `S` of
`f̂_v(S)² ĝ_u(π(S))² / |S|`. -/
theorem rho_mul_fixedEdgeAdvantage_sq_le_decodingOddLowerBound_of_right_folded_of_noise
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * fixedEdgeAdvantage G P ρ hρ u v ^ 2 ≤
      fixedEdgeDecodingOddLowerBound G P u v := by
  classical
  let a : ℝ := fixedEdgeAdvantage G P ρ hρ u v
  let C : ℝ := fixedEdgeFourierCauchySum G P u v
  let D : ℝ := fixedEdgeDecodingOddLowerBound G P u v
  let K : ℝ := 2 / Real.sqrt (ρ : ℝ)
  have hC_nonneg : 0 ≤ C := by
    simpa [C] using fixedEdgeFourierCauchySum_nonneg G P u v
  have hK_nonneg : 0 ≤ K := by
    exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hKC_nonneg : 0 ≤ K * C := mul_nonneg hK_nonneg hC_nonneg
  have habs :
      |2 * a| ≤ K * C := by
    simpa [a, C, K] using
      two_mul_fixedEdgeAdvantage_abs_le_noiseCauchy_of_right_folded
        G P ρ hρ u v hfold hnoise
  have hsq : (2 * a) ^ 2 ≤ (K * C) ^ 2 := by
    calc
      (2 * a) ^ 2 = |2 * a| ^ 2 := by
        rw [sq_abs]
      _ ≤ (K * C) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hKC_nonneg).mpr habs
  have hKsq : K ^ 2 = 4 / (ρ : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (ρ : ℝ) := Real.sqrt_pos.mpr hρpos
    have hρne : (ρ : ℝ) ≠ 0 := ne_of_gt hρpos
    have hsqrt_ne : Real.sqrt (ρ : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    dsimp [K]
    rw [div_pow, Real.sq_sqrt hρpos.le]
    field_simp [hρne, hsqrt_ne]
    ring
  have hC_sq_le_D : C ^ 2 ≤ D := by
    simpa [C, D] using fixedEdgeFourierCauchySum_sq_le_decodingOddLowerBound G P u v
  have hscaled :
      4 * a ^ 2 ≤ (4 / (ρ : ℝ)) * D := by
    calc
      4 * a ^ 2 = (2 * a) ^ 2 := by
        ring
      _ ≤ (K * C) ^ 2 := hsq
      _ = K ^ 2 * C ^ 2 := by
        ring
      _ = (4 / (ρ : ℝ)) * C ^ 2 := by
        rw [hKsq]
      _ ≤ (4 / (ρ : ℝ)) * D := by
        have hfactor_nonneg : 0 ≤ 4 / (ρ : ℝ) := div_nonneg (by norm_num) hρpos.le
        exact mul_le_mul_of_nonneg_left hC_sq_le_D hfactor_nonneg
  have hscale_nonneg : 0 ≤ (ρ : ℝ) / 4 := div_nonneg hρpos.le (by norm_num)
  have hscaled' := mul_le_mul_of_nonneg_left hscaled hscale_nonneg
  calc
    (ρ : ℝ) * a ^ 2 = ((ρ : ℝ) / 4) * (4 * a ^ 2) := by
      field_simp [ne_of_gt hρpos]
    _ ≤ ((ρ : ℝ) / 4) * ((4 / (ρ : ℝ)) * D) := hscaled'
    _ = D := by
      field_simp [ne_of_gt hρpos]

/-- Fixed-edge soundness: if both long codes are folded, `0 < ρ` and `hnoise` holds, then
`ρ · fixedEdgeAdvantage² ≤ fixedEdgeDecodedSatisfaction`. -/
theorem rho_mul_fixedEdgeAdvantage_sq_le_decodedSatisfaction_of_folded_of_noise
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * fixedEdgeAdvantage G P ρ hρ u v ^ 2 ≤
      fixedEdgeDecodedSatisfaction G P u v hleft hright := by
  exact
    (rho_mul_fixedEdgeAdvantage_sq_le_decodingOddLowerBound_of_right_folded_of_noise
      G P ρ hρ u v hright hρpos hnoise).trans
      (fixedEdgeDecodedSatisfaction_ge_decodingOddLowerBound G P u v hleft hright)

end

end

end PCP.Hastad
