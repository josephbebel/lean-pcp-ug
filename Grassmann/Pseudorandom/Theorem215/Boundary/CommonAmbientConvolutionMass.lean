import Grassmann.Pseudorandom.Theorem215.TermTwo.RankLayoutShift

/-!
# Convolution form of the common-ambient pair-square mass

The convolution and autocorrelation forms of a common-ambient pair-square mass after
Parseval, its transported-frequency and direct-sum collapse forms, the Cauchy-Schwarz
control by fourth moments, and the pair-square bounds of TR18-006 Theorem 2.15 obtained from
the Lemma 7.2/7.3 shared-product dominations.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
Convolution form of a common-ambient pair-square mass: after Parseval, the
coefficient of the product of two local factors is the convolution of their
individual Fourier coefficients.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_convolution_sq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T : Fin d → V,
        (∑ S : Fin d → V,
          fourierCoeff B
              (fun y : HVertex (Fin d) V =>
                CommonAmbient.Factor.commonAmbientFactor F idx C s y) S *
            fourierCoeff B
              (fun y : HVertex (Fin d) V =>
                CommonAmbient.Factor.commonAmbientFactor F idx C t y)
              (fun i => T i + S i)) ^ 2 := by
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_fourierCoeff_sq B hB]
  apply Finset.sum_congr rfl
  intro T _
  rw [fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB]

/--
Autocorrelation form of a common-ambient pair-square mass.  Instead of
expanding the coefficient of the product and squaring it, this keeps the two
row factors separate: each square contributes a shifted self-convolution of
its Fourier coefficients, and Parseval pairs the two square coefficients at
the same common ambient frequency.

This is the sum-level Fourier form used in TR18-006 Lemma 7.2/7.3 before
the shared/right role disintegration.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_autocorrelation_convolution
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T : Fin d → V,
        (∑ S : Fin d → V,
          fourierCoeff B
              (fun y : HVertex (Fin d) V =>
                CommonAmbient.Factor.commonAmbientFactor F idx C s y) S *
            fourierCoeff B
              (fun y : HVertex (Fin d) V =>
                CommonAmbient.Factor.commonAmbientFactor F idx C s y)
              (fun i => T i + S i)) *
          (∑ U : Fin d → V,
            fourierCoeff B
                (fun y : HVertex (Fin d) V =>
                  CommonAmbient.Factor.commonAmbientFactor F idx C t y) U *
              fourierCoeff B
                (fun y : HVertex (Fin d) V =>
                  CommonAmbient.Factor.commonAmbientFactor F idx C t y)
                (fun i => T i + U i)) := by
  let Fs : HVertex (Fin d) V → ℝ :=
    fun y => CommonAmbient.Factor.commonAmbientFactor F idx C s y
  let Ft : HVertex (Fin d) V → ℝ :=
    fun y => CommonAmbient.Factor.commonAmbientFactor F idx C t y
  calc
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
        Probability.avg (fun y : HVertex (Fin d) V => Fs y ^ 2 * Ft y ^ 2) := by
          unfold MainTheorem.Boundary.commonAmbientPairSqMass
          apply Probability.avg_eq_of_const
          intro y
          change (Fs y * Ft y) ^ 2 = Fs y ^ 2 * Ft y ^ 2
          ring
    _ =
        ∑ T : Fin d → V,
          (∑ S : Fin d → V,
            fourierCoeff B Fs S * fourierCoeff B Fs (fun i => T i + S i)) *
            (∑ U : Fin d → V,
              fourierCoeff B Ft U * fourierCoeff B Ft (fun i => T i + U i)) :=
          (sum_autocorrelation_convolution_mul_eq_avg_sq_mul_sq B hB Fs Ft).symm

/--
Exact transported-frequency formula for a common-ambient factor after the
Section 5.5 ambient carrier has been relabeled by an equivalence.

The only change from `CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if`
is that the ambient target frequency is precomposed with `e.symm`.  This is the
coefficient-side normalization needed before grouping the four transported
frequencies into the Section 7 Eq. (29) variables.
-/
theorem MainTheorem.Boundary.commonAmbientFactor_fourierCoeff_codomainEquivAction_eq_sum_if
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (e : Fin d ≃ Fin d') (S : Fin d' → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (fun u => FullRowRankMap.codomainEquivAction e (C u)) s) S =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if (fun i : Fin d' =>
                dualFrequencyAction
                  ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                    (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm i)) = S
            then 1 else 0) := by
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if
    B hB F idx (fun u => FullRowRankMap.codomainEquivAction e (C u)) s S]
  apply Finset.sum_congr rfl
  intro T _
  rw [FullRowRankMap.dualFrequencyAction_codomainEquivAction]

/--
Common-ambient Theorem 2.15 factors have no Fourier coefficient outside the
dual image of their full-row-rank coordinate map.
-/
theorem MainTheorem.Boundary.commonAmbientFactor_fourierCoeff_eq_zero_of_not_exists_dualFrequencyAction
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (S : Fin d → V)
    (hS : ¬ ∃ T : Fin idx.1 → V,
      dualFrequencyAction
          ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T = S) :
    fourierCoeff B
        (fun y : HVertex (Fin d) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y) S = 0 := by
  unfold CommonAmbient.Factor.commonAmbientFactor
  exact fourierCoeff_tupleLinearMapAction_eq_zero_of_not_exists_dualFrequencyAction
    B hB
    (((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)))
    (theorem213ZoomLevelTable F idx) S hS

/--
Common-ambient pair-square mass as a transported source-frequency pair sum.
This is the character-collapse form to which the Section 6/7 block decomposition of the
positive-normal representative is applied.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_transportPair_sq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T : Fin d → V,
        (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
          fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) p.2 *
            (if (fun i =>
                  dualFrequencyAction
                      ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                        (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) p.1 i +
                    dualFrequencyAction
                      ((C t : FullRowRankMap (Fin idx.1) (Fin d)) :
                        (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) p.2 i) = T
              then 1 else 0)) ^ 2 := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  exact avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_sq B hB
    (((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)))
    (((C t : FullRowRankMap (Fin idx.1) (Fin d)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)))
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)

/--
Common-ambient pair-square mass after the outer target-frequency fiber sum has
been expanded.  This is the exact double-source-frequency equality constraint
that the Section 5 normal form must decompose into the Section 6/7 block
variables.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_transportPair_sameFrequency
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ q : ((Fin idx.1 → V) × (Fin idx.1 → V)) ×
          ((Fin idx.1 → V) × (Fin idx.1 → V)),
        transportedPairCoeff B
            (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx) q.1 *
          transportedPairCoeff B
            (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx) q.2 *
          (if transportedPairFrequency
                (MainTheorem.Boundary.commonAmbientCoeffMap C s)
                (MainTheorem.Boundary.commonAmbientCoeffMap C t) q.1 =
              transportedPairFrequency
                (MainTheorem.Boundary.commonAmbientCoeffMap C s)
                (MainTheorem.Boundary.commonAmbientCoeffMap C t) q.2
            then 1 else 0) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  exact avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_same_frequency B hB
    (MainTheorem.Boundary.commonAmbientCoeffMap C s)
    (MainTheorem.Boundary.commonAmbientCoeffMap C t)
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)

/--
Common-ambient pair-square mass with the transported-pair equality rewritten
as `dual C_s (S + S') = dual C_t (U + U')`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_transportPair_addEq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ q : ((Fin idx.1 → V) × (Fin idx.1 → V)) ×
          ((Fin idx.1 → V) × (Fin idx.1 → V)),
        transportedPairCoeff B
            (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx) q.1 *
          transportedPairCoeff B
            (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx) q.2 *
          (if dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C s)
                (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction (MainTheorem.Boundary.commonAmbientCoeffMap C t)
                (fun k => q.1.2 k + q.2.2 k)
            then 1 else 0) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  exact avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_transport_add_eq B hB
    (MainTheorem.Boundary.commonAmbientCoeffMap C s)
    (MainTheorem.Boundary.commonAmbientCoeffMap C t)
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)

/--
Common-ambient direct-sum pair-square collapse: the generic projection diagonalization,
stated for a Section 5 normal-form pair of factors.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_transportPairCoeff_sq_of_projections
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (L : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = LinearMap.id) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        (transportedPairCoeff B
          (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx) p) ^ 2 := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  exact avg_mul_tupleLinearMapAction_sq_eq_sum_transportedPairCoeff_sq_of_projections
    B hB
    (MainTheorem.Boundary.commonAmbientCoeffMap C s)
    (MainTheorem.Boundary.commonAmbientCoeffMap C t)
    L R
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
    hLA hLC hRA hRC

/--
Common-ambient direct-sum pair-square collapse in source-Parseval form.  This
is the separated-block specialization most directly usable in the Section 5
normal-form representative.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_zoomLevel_sq_avg_sq_of_projections
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (L : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin d → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.commonAmbientCoeffMap C t) = LinearMap.id) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2)) ^ 2 := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  change
    Probability.avg (fun y : HVertex (Fin d) V =>
      (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C s) y) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction (MainTheorem.Boundary.commonAmbientCoeffMap C t) y)) ^ 2) =
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2)) ^ 2
  rw [avg_mul_tupleLinearMapAction_sq_eq_avg_sq_mul_avg_sq_of_projections
    B hB
    (MainTheorem.Boundary.commonAmbientCoeffMap C s)
    (MainTheorem.Boundary.commonAmbientCoeffMap C t)
    L R
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
    hLA hLC hRA hRC]
  ring

/--
Cauchy-Schwarz for a common-ambient pair-square mass: the square of the pair
mass is bounded by the product of the two single-factor fourth moments.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_sq_le_fourth_moments
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    (MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t) ^ 2 ≤
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t := by
  let f : HVertex (Fin d) V → ℝ :=
    fun y => (CommonAmbient.Factor.commonAmbientFactor F idx C s y) ^ 2
  let g : HVertex (Fin d) V → ℝ :=
    fun y => (CommonAmbient.Factor.commonAmbientFactor F idx C t y) ^ 2
  have hcs := avg_mul_sq_le_avg_sq_mul_avg_sq f g
  have hpair :
      Probability.avg (fun y : HVertex (Fin d) V => f y * g y) =
        MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t := by
    unfold MainTheorem.Boundary.commonAmbientPairSqMass
    apply Probability.avg_eq_of_const
    intro y
    dsimp [f, g]
    ring
  have hsf :
      Probability.avg (fun y : HVertex (Fin d) V => f y ^ 2) =
        MainTheorem.Boundary.commonAmbientFourthMoment F idx C s := by
    apply Probability.avg_eq_of_const
    intro y
    dsimp [f]
    ring
  have htg :
      Probability.avg (fun y : HVertex (Fin d) V => g y ^ 2) =
        MainTheorem.Boundary.commonAmbientFourthMoment F idx C t := by
    apply Probability.avg_eq_of_const
    intro y
    dsimp [g]
    ring
  rw [hpair, hsf, htg] at hcs
  exact hcs

/--
Square-root form of the common-ambient fourth-moment control for one
pair-square mass.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_sqrt_fourth_moments
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      Real.sqrt (MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t) := by
  exact Real.le_sqrt_of_sq_le
    (MainTheorem.Boundary.commonAmbientPairSqMass_sq_le_fourth_moments F idx C s t)

/-- The `(1,3)` generated-coordinate pair mass in zero-based `Fin 4` indexing. -/
def MainTheorem.Boundary.generatedSpanPair13SqMass
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) : ℝ :=
  MainTheorem.Boundary.generatedSpanPairSqMass F idx A 0 2

/-- The `(4,2)` generated-coordinate pair mass in zero-based `Fin 4` indexing. -/
def MainTheorem.Boundary.generatedSpanPair42SqMass
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) : ℝ :=
  MainTheorem.Boundary.generatedSpanPairSqMass F idx A 3 1

/-- The paper's bound `2^(7 i³) · η · ε / 2^((d + i) ℓ)` for one generated-coordinate pair
term (`FourWiseScalar.termBound` with exponent `7 * i ^ 3`). -/
def MainTheorem.Boundary.pairTermBound
    (i d l : ℕ) (eta eps : ℝ) : ℝ :=
  FourWiseScalar.termBound (7 * i ^ 3) d i l eta eps

/-- The final bound `2^(7 r³) · η · ε / 2^(d ℓ)` of the generated-coordinate form of
Theorem 2.15, where `d` is the generated dimension of the four rowspaces of `A`
(`FourWiseScalar.finalBound` with exponent `7 * r ^ 3`). -/
def MainTheorem.Boundary.generatedSpanFinalBound
    {i l : ℕ}
    (r : ℕ) (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (eta eps : ℝ) : ℝ :=
  FourWiseScalar.finalBound (7 * r ^ 3) (FullRowRankMap.fourRowSpaceDim A) l eta eps

/-- The scalar paper `Term` bound is nonnegative for nonnegative masses. -/
theorem MainTheorem.Boundary.pairTermBound_nonneg
    {i d l : ℕ} {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    0 ≤ MainTheorem.Boundary.pairTermBound i d l eta eps := by
  exact FourWiseScalar.termBound_nonneg heta heps

/-- The generated-coordinate final scalar bound is nonnegative for nonnegative masses. -/
theorem MainTheorem.Boundary.generatedSpanFinalBound_nonneg
    {i l r : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    0 ≤ MainTheorem.Boundary.generatedSpanFinalBound r A eta eps := by
  exact FourWiseScalar.finalBound_nonneg heta heps

/-- The level-square mass `η = ||F_=i||₂²` used in Theorem 2.15. -/
def MainTheorem.Boundary.fourierLevelSqMass
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1)) : ℝ :=
  Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)

/-- The level-square mass `η = ||F_=i||₂²` is nonnegative. -/
theorem MainTheorem.Boundary.fourierLevelSqMass_nonneg
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1)) :
    0 ≤ MainTheorem.Boundary.fourierLevelSqMass B F idx := by
  unfold MainTheorem.Boundary.fourierLevelSqMass
  apply Probability.avg_nonneg
  intro x
  exact sq_nonneg _

/--
For a Boolean pseudorandom table, the named Theorem 2.15 Fourier-level mass is
bounded by the pseudorandomness density parameter.
-/
theorem MainTheorem.Boundary.fourierLevelSqMass_le_eps_of_pseudorandom
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) {eps : ℝ} (hpr : HPseudorandom F r eps) :
    MainTheorem.Boundary.fourierLevelSqMass B F idx ≤ eps := by
  calc
    MainTheorem.Boundary.fourierLevelSqMass B F idx
        = Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := rfl
    _ ≤ Probability.avg (fun x : HVertex (Fin l) V => F x ^ 2) :=
          avg_fourierLevel_sq_le_avg_sq B hB F
            ⟨idx.1, by simpa using idx.2⟩
    _ = Probability.avg F := avg_sq_eq_avg_of_forall_eq_zero_or_one F h01
    _ ≤ eps := hpr.avg_le_eps

/--
Common-ambient pair-square bound from a Lemma 7.2 shared-product
domination, with the right factor already identified as the Theorem 2.13
zoom-square table.

Given the displayed shared-product domination of the `(1,3)` pair mass and the
Lemma 3.20 left-fiber bound, the scalar Theorem 2.15 pair bound follows.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProduct_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (lam : Left → Shared → ℝ)
    {eta eps : ℝ}
    {r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
          lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
            sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        l eta eps := by
  exact Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam heps hFourierEta
    hlam_nonneg hterm hbase

/--
Common-ambient pair-square bound from a Lemma 7.3 shared-product
domination, with the right factor already identified as the Theorem 2.13
zoom-square table.

This is the `(4,2)` analogue of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProduct_rightZoomSq`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_sharedProduct_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (lam : Left → Shared → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
          lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
            sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        l eta eps := by
  exact Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam heps hFourierEta
    hlam_nonneg hterm hbase


end Grassmann.Pseudorandom
