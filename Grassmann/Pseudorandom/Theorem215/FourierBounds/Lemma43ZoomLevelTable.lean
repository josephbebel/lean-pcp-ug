import Grassmann.Pseudorandom.Theorem215.Boundary.LevelCorrelationReduction
import Grassmann.Pseudorandom.Basis26.SecondRow.Form18Coordinates

/-!
# Lemma 4.3 for the zoom-level table, and the final Cauchy–Schwarz step of Theorem 2.15

Results from the proof of Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006):

* Lemma 4.3, `‖f_{=i}‖₂² ≤ 2^{i²} ‖F_{=i}‖₂² / 2^{iℓ}`, for the zoom-level table
  `theorem213ZoomLevelTable` of Theorem 2.13 composed with a full-row-rank linear map, and for
  the single factors of the four-wise correlation (`generatedSpanFactor`, `commonAmbientFactor`);
* the final step of Theorem 2.15: bounds on the two pair-square masses for the pairs `(M₁, M₃)`
  and `(M₄, M₂)` (the paper's `Term₁` and `Term₂`), together with the dimension identity
  `d₁₃ + i + d₄₂ + i = 2d` of Lemma 7.4, give the bound `2^{7r³} η ε / 2^{dℓ}` on the
  four-wise correlation, by Cauchy–Schwarz;
* the range `i ≤ d ≤ 3i` of the dimension `d` of the span of the four rowspaces when each
  rowspace lies in the span of the other three (the situation after Lemma 5.1);
* the expansion of a pair-square mass as a sum over four frequencies of the zoom-level table.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
Lemma 4.3 of TR18-006 after a full-row-rank map `C`: the mean square of the zoom-level table
composed with `C` is at most `2^{i²} ‖F_{=i}‖₂² / 2^{iℓ}`, where `i = idx` and `F` is
basis-invariant.
-/
theorem MainTheorem.FourierBounds.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : FullRowRankMap (Fin idx.1) (Fin d)) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) /
        (2 : ℝ) ^ (idx.1 * l)) := by
  rw [MainTheorem.Boundary.theorem213ZoomLevelTable_tupleLinearMapAction_sq_avg_eq
    F idx C]
  exact MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    B hB hBasis idx

/--
Lemma 4.3 of TR18-006 for the factor `generatedSpanFactor F idx A s` of the four-wise
correlation: its mean square is at most `2^{i²} ‖F_{=i}‖₂² / 2^{iℓ}`.
-/
theorem MainTheorem.Boundary.generatedSpanFactor_sq_avg_le_pow_mul_fourierLevel_sq_div
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
        (MainTheorem.Boundary.generatedSpanFactor F idx A s y) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) /
        (2 : ℝ) ^ (idx.1 * l)) := by
  rw [MainTheorem.Boundary.generatedSpanFactor_sq_avg_eq F idx A s]
  exact MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    B hB hBasis idx

/--
Lemma 4.3 of TR18-006 for the factor `commonAmbientFactor F idx C s` of the four-wise
correlation in a common ambient space `Fin d`: its mean square is at most
`2^{i²} ‖F_{=i}‖₂² / 2^{iℓ}`.
-/
theorem CommonAmbient.Factor.commonAmbientFactor_sq_avg_le_pow_mul_fourierLevel_sq_div
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) :
    Probability.avg (fun y : HVertex (Fin d) V =>
        (CommonAmbient.Factor.commonAmbientFactor F idx C s y) ^ 2) ≤
      (((2 : ℝ) ^ (idx.1 * idx.1) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)) /
        (2 : ℝ) ^ (idx.1 * l)) := by
  rw [MainTheorem.Boundary.commonAmbientFactor_sq_avg_eq F idx C s]
  exact MainTheorem.Boundary.theorem213ZoomLevelTable_sq_avg_le_pow_mul_avg_fourierLevel_sq_div
    B hB hBasis idx

/--
The final bound of Theorem 2.15 of TR18-006 in a common ambient space. If the pair-square masses
of the pairs `(1,3)` and `(4,2)` are at most `pairTermBound i d₁₃ l η ε` and
`pairTermBound i d₄₂ l η ε`, with `η, ε ≥ 0`, `d₁₃ + i + (d₄₂ + i) = 2d` and `i ≤ r`, then the
four-wise correlation has absolute value at most `2^{7r³} η ε / 2^{dl}`
(`FourWiseScalar.finalBound`). The proof is Cauchy–Schwarz followed by arithmetic.
-/
theorem MainTheorem.Boundary.commonAmbientCorrelation_abs_le_finalBound_of_pairSqMass_bounds
    {l d r d13 d42 : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (h13 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C 0 2 ≤
        MainTheorem.Boundary.pairTermBound idx.1 d13 l eta eps)
    (h42 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C 3 1 ≤
        MainTheorem.Boundary.pairTermBound idx.1 d42 l eta eps)
    (hdim : d13 + idx.1 + (d42 + idx.1) = 2 * d)
    (hir : idx.1 ≤ r) :
    |MainTheorem.Boundary.commonAmbientCorrelation F idx C| ≤
      FourWiseScalar.finalBound (7 * r ^ 3) d l eta eps := by
  have hcauchy :=
    MainTheorem.Boundary.commonAmbientCorrelation_abs_le_pairL2 F idx C
  have hfinal :
      Real.sqrt (MainTheorem.Boundary.commonAmbientPairSqMass F idx C 0 2) *
          Real.sqrt (MainTheorem.Boundary.commonAmbientPairSqMass F idx C 3 1) ≤
        FourWiseScalar.finalBound (7 * r ^ 3) d l eta eps := by
    dsimp [MainTheorem.Boundary.pairTermBound] at h13 h42
    exact FourWiseScalar.sqrt_term_product_le_paper_finalBound
      (d1 := d13) (d2 := d42) (i := idx.1) (d := d)
      heta heps h13 h42 hdim hir
  exact hcauchy.trans hfinal

/--
The final bound of Theorem 2.15 of TR18-006 for the four-wise correlation
`generatedSpanCorrelation`, with `d` the dimension of the span of the four rowspaces: bounds
on the two pair-square masses of the pairs `(1,3)` and `(4,2)`, the identity
`d₁₃ + i + (d₄₂ + i) = 2d` and `i ≤ r` give `|correlation| ≤ 2^{7r³} η ε / 2^{dl}`.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_abs_le_finalBound_of_pairSqMass_bounds
    {l r d13 d42 : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (h13 :
      MainTheorem.Boundary.generatedSpanPair13SqMass F idx A ≤
        MainTheorem.Boundary.pairTermBound idx.1 d13 l eta eps)
    (h42 :
      MainTheorem.Boundary.generatedSpanPair42SqMass F idx A ≤
        MainTheorem.Boundary.pairTermBound idx.1 d42 l eta eps)
    (hdim : d13 + idx.1 + (d42 + idx.1) =
      2 * FullRowRankMap.fourRowSpaceDim A)
    (hir : idx.1 ≤ r) :
    |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤
      MainTheorem.Boundary.generatedSpanFinalBound r A eta eps := by
  have hcauchy :=
    MainTheorem.Boundary.generatedSpanCorrelation_abs_le_pairL2 F idx A
  have hfinal :
      Real.sqrt (MainTheorem.Boundary.generatedSpanPairSqMass F idx A 0 2) *
          Real.sqrt (MainTheorem.Boundary.generatedSpanPairSqMass F idx A 3 1) ≤
        MainTheorem.Boundary.generatedSpanFinalBound r A eta eps := by
    dsimp [MainTheorem.Boundary.generatedSpanPair13SqMass,
      MainTheorem.Boundary.generatedSpanPair42SqMass,
      MainTheorem.Boundary.pairTermBound,
      MainTheorem.Boundary.generatedSpanFinalBound] at h13 h42 ⊢
    exact FourWiseScalar.sqrt_term_product_le_paper_finalBound
      (d1 := d13) (d2 := d42) (i := idx.1)
      (d := FullRowRankMap.fourRowSpaceDim A)
      heta heps h13 h42 hdim hir
  exact hcauchy.trans hfinal

/--
The bound of `generatedSpanCorrelation_abs_le_finalBound_of_pairSqMass_bounds`, with the
pair-square bounds assumed for maps `C s` into the span of the four rowspaces that have the same
rowspaces as the factor maps (`hrow`), as provided by the normal form of Section 5.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_abs_le_finalBound_of_commonAmbient_pairSqMass_bounds
    {l r d13 d42 : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hrow : ∀ s : Fin 4,
      (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace)
    (h13 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C 0 2 ≤
        MainTheorem.Boundary.pairTermBound idx.1 d13 l eta eps)
    (h42 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C 3 1 ≤
        MainTheorem.Boundary.pairTermBound idx.1 d42 l eta eps)
    (hdim : d13 + idx.1 + (d42 + idx.1) =
      2 * FullRowRankMap.fourRowSpaceDim A)
    (hir : idx.1 ≤ r) :
    |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤
      MainTheorem.Boundary.generatedSpanFinalBound r A eta eps := by
  apply MainTheorem.Boundary.generatedSpanCorrelation_bound_of_commonAmbient_bound
    hBasis idx A C hrow
  dsimp [MainTheorem.Boundary.generatedSpanFinalBound]
  exact MainTheorem.Boundary.commonAmbientCorrelation_abs_le_finalBound_of_pairSqMass_bounds
    F idx C heta heps h13 h42 hdim hir

/--
If the rowspace of each of the four maps lies in the span of the other three, then the dimension
`d` of the span of all four rowspaces satisfies `i ≤ d ≤ 3i`. The lower bound holds because
each map has full row rank; the upper bound because the span equals the span of the other three
rowspaces of any one map.
-/
theorem MainTheorem.FourierBounds.positiveNormal_fourRowSpaceDim_range
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    i ≤ FullRowRankMap.fourRowSpaceDim A ∧
      FullRowRankMap.fourRowSpaceDim A ≤ 3 * i := by
  exact ⟨FullRowRankMap.le_fourRowSpaceDim A,
    FullRowRankMap.fourRowSpaceDim_le_three_mul_of_forall_le A hnormal⟩

/-- Under the hypothesis of `positiveNormal_fourRowSpaceDim_range`, the bound `d ≤ 4i` used in
the statement of Theorem 2.15 holds. -/
theorem MainTheorem.FourierBounds.positiveNormal_fourRowSpaceDim_le_four_mul
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    FullRowRankMap.fourRowSpaceDim A ≤ 4 * i := by
  have hle := (MainTheorem.FourierBounds.positiveNormal_fourRowSpaceDim_range A hnormal).2
  nlinarith

/--
Bounds on the two pair-square masses with the dimensions of Lemmas 7.2 and 7.3
(`FourWiseGeneral.termOneDim`, `FourWiseGeneral.termTwoDim`) give the same bounds with the
dimensions `H.d13` and `H.d42` stored in the normal form `H`.
-/
theorem NormalForm.Positive.commonAmbientPairSqMass_bounds_of_blockTerm_bounds
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (idx : Fin (l + 1))
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (H : NormalForm.Positive A)
    {eta eps : ℝ}
    (h13 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 0 2 ≤
        MainTheorem.Boundary.pairTermBound idx.1
          (FourWiseGeneral.termOneDim H.r13 H.deltaTail H.omega1 H.omega2 H.v
            H.gammaBar H.sigma1 H.sigma2 H.d0Right H.psi7a H.delta1 H.phi5
            H.phi6)
          l eta eps)
    (h42 :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 3 1 ≤
        MainTheorem.Boundary.pairTermBound idx.1
          (FourWiseGeneral.termTwoDim H.r24 H.deltaTail H.omega1 H.omega2
            H.gamma H.psi7b H.sigma1 H.sigma3 H.phi5 H.psi7a H.sigma2
            H.sigma4 H.phi6 H.delta1)
          l eta eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 0 2 ≤
        MainTheorem.Boundary.pairTermBound idx.1 H.d13 l eta eps ∧
      MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 3 1 ≤
        MainTheorem.Boundary.pairTermBound idx.1 H.d42 l eta eps := by
  constructor
  · rw [H.d13_eq]
    exact h13
  · rw [H.d42_eq]
    exact h42

/--
Bounds by `pairTermBound²` on the two fourth-moment products `commonAmbientFourthMomentProduct`
of the pairs `(1,3)` and `(4,2)` give the pair-square bounds with dimensions `H.d13` and
`H.d42`, by Cauchy–Schwarz (`η, ε ≥ 0`).
-/
theorem NormalForm.Positive.commonAmbientPairSqMass_bounds_of_blockFourthMomentProduct_bounds
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (idx : Fin (l + 1))
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (H : NormalForm.Positive A)
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (h13 :
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx H.C 0 2 ≤
        (MainTheorem.Boundary.pairTermBound idx.1
          (FourWiseGeneral.termOneDim H.r13 H.deltaTail H.omega1 H.omega2 H.v
            H.gammaBar H.sigma1 H.sigma2 H.d0Right H.psi7a H.delta1 H.phi5
            H.phi6)
          l eta eps) ^ 2)
    (h42 :
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx H.C 3 1 ≤
        (MainTheorem.Boundary.pairTermBound idx.1
          (FourWiseGeneral.termTwoDim H.r24 H.deltaTail H.omega1 H.omega2
            H.gamma H.psi7b H.sigma1 H.sigma3 H.phi5 H.psi7a H.sigma2
            H.sigma4 H.phi6 H.delta1)
          l eta eps) ^ 2) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 0 2 ≤
        MainTheorem.Boundary.pairTermBound idx.1 H.d13 l eta eps ∧
      MainTheorem.Boundary.commonAmbientPairSqMass F idx H.C 3 1 ≤
        MainTheorem.Boundary.pairTermBound idx.1 H.d42 l eta eps := by
  apply H.commonAmbientPairSqMass_bounds_of_blockTerm_bounds idx
  · exact MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_of_fourth_moments_mul_le
      F idx H.C 0 2 heta heps h13
  · exact MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_of_fourth_moments_mul_le
      F idx H.C 3 1 heta heps h42

/--
Fourier expansion of a pair-square mass `E_y[(φ_s(y) φ_t(y))²]` in a common ambient space: it
equals the sum over `T₁, …, T₄` of the product of the four Fourier coefficients of the
zoom-level table times the average of the character at the frequency
`C_s T₁ + C_t T₂ + C_s T₃ + C_t T₄` (each `T` pushed forward by `dualFrequencyAction`).
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_sourceFourFreq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            Probability.avg (fun y : HVertex (Fin d) V =>
              hCharacter B
                (fun i =>
                  dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T1 i +
                    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T2 i +
                      dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T3 i +
                        dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T4 i)
                y) := by
  let coeff : (Fin idx.1 → V) → ℝ := fun T =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) T
  let freqS : (Fin idx.1 → V) → Fin d → V := fun T =>
    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T
  let freqT : (Fin idx.1 → V) → Fin d → V := fun T =>
    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T
  have hfactorS :
      ∀ y : HVertex (Fin d) V,
        hCharacterCombination B coeff freqS y =
          CommonAmbient.Factor.commonAmbientFactor F idx C s y := by
    intro y
    unfold CommonAmbient.Factor.commonAmbientFactor
    have hinv :
        hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) =
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := by
      simpa [coeff] using congrFun
        (hCharacterCombination_fourierCoeff_eq B hB (theorem213ZoomLevelTable F idx))
        (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y)
    calc
      hCharacterCombination B coeff freqS y =
          hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := by
            rw [hCharacterCombination_tupleLinearMapAction B
              (MainTheorem.Boundary.commonAmbientCoeffMap C s) coeff
              (fun T : Fin idx.1 → V => T) y]
      _ = theorem213ZoomLevelTable F idx
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) := hinv
  have hfactorT :
      ∀ y : HVertex (Fin d) V,
        hCharacterCombination B coeff freqT y =
          CommonAmbient.Factor.commonAmbientFactor F idx C t y := by
    intro y
    unfold CommonAmbient.Factor.commonAmbientFactor
    have hinv :
        hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y) =
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y) := by
      simpa [coeff] using congrFun
        (hCharacterCombination_fourierCoeff_eq B hB (theorem213ZoomLevelTable F idx))
        (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y)
    calc
      hCharacterCombination B coeff freqT y =
          hCharacterCombination B coeff (fun T : Fin idx.1 → V => T)
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y) := by
            rw [hCharacterCombination_tupleLinearMapAction B
              (MainTheorem.Boundary.commonAmbientCoeffMap C t) coeff
              (fun T : Fin idx.1 → V => T) y]
      _ = theorem213ZoomLevelTable F idx
            (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y) := hinv
  rw [show MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
        Probability.avg (fun y : HVertex (Fin d) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y *
              CommonAmbient.Factor.commonAmbientFactor F idx C t y *
              CommonAmbient.Factor.commonAmbientFactor F idx C s y *
            CommonAmbient.Factor.commonAmbientFactor F idx C t y) from by
      unfold MainTheorem.Boundary.commonAmbientPairSqMass
      exact Probability.avg_eq_of_const (fun y => by ring)]
  rw [show
      (fun y : HVertex (Fin d) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y *
              CommonAmbient.Factor.commonAmbientFactor F idx C t y *
              CommonAmbient.Factor.commonAmbientFactor F idx C s y *
            CommonAmbient.Factor.commonAmbientFactor F idx C t y) =
        fun y : HVertex (Fin d) V =>
          ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
            ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
              coeff T1 * coeff T2 * coeff T3 * coeff T4 *
                hCharacter B
                  (fun i => freqS T1 i + freqT T2 i + freqS T3 i + freqT T4 i) y from by
      funext y
      rw [← hfactorS y, ← hfactorT y]
      exact hCharacterCombination_mul_four B coeff coeff coeff coeff freqS freqT freqS
        freqT y]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T4 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T3 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T2 _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro T1 _
  rw [Probability.avg_mul_left]

/--
The expansion of `commonAmbientPairSqMass_eq_sum_sourceFourFreq` for the maps `C s` composed
with a relabeling `e : Fin d ≃ Fin d'` of the ambient coordinates: the frequencies are the
pushed-forward frequencies precomposed with `e.symm`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_codomainEquivAction_eq_sum_sourceFourFreq
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (e : Fin d ≃ Fin d') (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (fun u => FullRowRankMap.codomainEquivAction e (C u)) s t =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            Probability.avg (fun y : HVertex (Fin d') V =>
              hCharacter B
                (fun i =>
                  dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T1
                      (e.symm i) +
                    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T2
                        (e.symm i) +
                      dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T3
                          (e.symm i) +
                        dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T4
                          (e.symm i))
                y) := by
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_sourceFourFreq B hB F idx
    (fun u => FullRowRankMap.codomainEquivAction e (C u)) s t]
  apply Finset.sum_congr rfl
  intro T4 _
  apply Finset.sum_congr rfl
  intro T3 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  congr 5

/--
The pair-square mass of `C` equals the expansion of
`commonAmbientPairSqMass_codomainEquivAction_eq_sum_sourceFourFreq` for any relabeling
`e : Fin d ≃ Fin d'` of the ambient coordinates, since the pair-square mass is invariant under
such a relabeling. It is used with the relabeling `ambientIndexEquiv` of Section 5.5.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction_sourceFourFreq
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (e : Fin d ≃ Fin d') (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T4 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        ∑ T2 : Fin idx.1 → V, ∑ T1 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            Probability.avg (fun y : HVertex (Fin d') V =>
              hCharacter B
                (fun i =>
                  dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T1
                      (e.symm i) +
                    dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T2
                        (e.symm i) +
                      dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) T3
                          (e.symm i) +
                        dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) T4
                          (e.symm i))
                y) := by
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction F idx C s t e]
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_codomainEquivAction_eq_sum_sourceFourFreq
    B hB F idx C e s t]


end Grassmann.Pseudorandom
