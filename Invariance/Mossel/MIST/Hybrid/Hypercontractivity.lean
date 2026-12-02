import Invariance.Mossel.MIST.Hybrid.Parseval
import Invariance.Mossel.MIST.Replacement.GaussianHypercontractivity
import Invariance.Mossel.Hypercontractivity.BonamiPrefix
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Mixed finite/Gaussian `(2,3)` hypercontractivity

In the hybrid argument for Mossel's invariance principle (Mossel, *Gaussian bounds for noise
correlation of functions*), coordinates are replaced one at a time, so at step `t` a
multilinear polynomial is evaluated with Gaussian inputs on the first coordinates and finite
inputs on the rest (`orderedMixedScalarEval`). This file proves the third-moment bound for such
mixed evaluations of degree at most `d`:
`E|Q|³ ≤ propBddCjAlphaFactor α d · (E Q²)^(3/2)`, where `α` is a lower bound on the nonzero atom
masses of the finite spaces.

The proof applies noise `η = propBddEta3 α` to both sides and tensorizes the two noisy
`L² → L³` contractions with the mixed-norm Minkowski inequality
`‖F‖_{L³_z L²_x} ≤ ‖F‖_{L²_x L³_z}` (finite outer space, Gaussian inner space). On the Gaussian
side the contraction is Gaussian hypercontractivity, valid since `η ≤ 1/√2`; on the finite side
it is the Bonami contraction from the bounded-moment proposition of Mossel–O'Donnell–Oleszkiewicz
(MOO). Inverting the noise on degree-`≤ d` coefficients gives the factor
`propBddCjAlphaFactor α d = η^(-3d)`. The final results apply this to the part of `Q` active in
coordinate `i` (`orderedMixedScalarActiveMoment3`), bounding its third moment by
`propBddCjAlphaFactor α d · I_i √I_i`, where `I_i` is the degree-`d` influence of coordinate `i`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory
open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Mixed-norm Minkowski inequality for a finite outer probability space and the standard Gaussian
inner space, at the exponents used in the proof of Theorem 6.3:
`‖F‖_{L³_z L²_x} ≤ ‖F‖_{L²_x L³_z}`, that is,
`(∫ (E_x |F(x,z)|²)^(3/2) dz)^(2/3) ≤ E_x (∫ |F(x,z)|³ dz)^(2/3)`.
-/
theorem gaussian_avg_sq_rpow_three_halves_rpow_two_thirds_le_avg_gaussian_abs_cube_rpow
    (prob : FiniteProbabilityMass Ω) (N : ℕ)
    (F : Ω → (Fin N → ℝ) → ℝ)
    (hmem : ∀ x : Ω,
      MemLp (fun z : Fin N → ℝ => |F x z| ^ (2 : ℕ))
        (((3 : NNReal) / 2 : NNReal) : ENNReal) (gaussianPi N)) :
    (∫ z : Fin N → ℝ,
        (prob.avg fun x : Ω => |F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
      ∂ gaussianPi N) ^ (2 / 3 : ℝ)
      ≤
    prob.avg
      (fun x : Ω =>
        (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂ gaussianPi N) ^ (2 / 3 : ℝ)) := by
  classical
  let p : NNReal := ((3 : NNReal) / 2 : NNReal)
  let μ := gaussianPi N
  let G : Ω → (Fin N → ℝ) → ℝ :=
    fun x z => prob.weight x * |F x z| ^ (2 : ℕ)
  have hp_ne : p ≠ 0 := by
    norm_num [p]
  have hp_one : (1 : ENNReal) ≤ (p : ENNReal) := by
    have hreal : (1 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
    exact_mod_cast hreal
  have hmemG :
      ∀ x ∈ (Finset.univ : Finset Ω), MemLp (G x) (p : ENNReal) μ := by
    intro x _hx
    exact (hmem x).const_mul (prob.weight x)
  have hsum :=
    MeasureTheory.lpNorm_sum_le
      (μ := μ) (p := (p : ENNReal)) (s := (Finset.univ : Finset Ω))
      (f := G) hmemG hp_one
  have hsum_eq :
      (∑ x ∈ (Finset.univ : Finset Ω), G x)
        =
      fun z : Fin N → ℝ => prob.avg fun x : Ω => |F x z| ^ (2 : ℕ) := by
    funext z
    simp [G, FiniteProbabilityMass.avg]
  have hleft_norm :
      MeasureTheory.lpNorm (∑ x ∈ (Finset.univ : Finset Ω), G x) (p : ENNReal) μ
        =
      (∫ z : Fin N → ℝ,
          (prob.avg fun x : Ω => |F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
        ∂ gaussianPi N) ^ (2 / 3 : ℝ) := by
    rw [hsum_eq]
    have hsm :
        AEStronglyMeasurable
          (fun z : Fin N → ℝ => prob.avg fun x : Ω => |F x z| ^ (2 : ℕ)) μ := by
      rw [← hsum_eq]
      refine Finset.aestronglyMeasurable_sum _ ?_
      intro x _hx
      exact ((hmem x).aestronglyMeasurable.const_mul (prob.weight x))
    rw [MeasureTheory.lpNorm_nnreal_eq_integral_norm_rpow (μ := μ) (p := p) hp_ne hsm]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards with z
      have hnonneg : 0 ≤ prob.avg (fun x : Ω => (F x z) ^ (2 : ℕ)) := by
        exact prob.avg_nonneg fun x => by positivity
      simp [p, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    · norm_num [p]
  have hright_norm :
      (∑ x ∈ (Finset.univ : Finset Ω), MeasureTheory.lpNorm (G x) (p : ENNReal) μ)
        =
      prob.avg
        (fun x : Ω =>
          (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂ gaussianPi N) ^ (2 / 3 : ℝ)) := by
    unfold FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro x _hx
    have hsm : AEStronglyMeasurable (G x) μ := (hmemG x (Finset.mem_univ x)).aestronglyMeasurable
    rw [MeasureTheory.lpNorm_nnreal_eq_integral_norm_rpow (μ := μ) (p := p) hp_ne hsm]
    have hweight_nonneg : 0 ≤ prob.weight x := prob.nonneg x
    have hpoint :
        (fun z : Fin N → ℝ => ‖G x z‖ ^ (p : ℝ)) =
          fun z : Fin N → ℝ => prob.weight x ^ (3 / 2 : ℝ) * |F x z| ^ (3 : ℕ) := by
      funext z
      have hFx_nonneg : 0 ≤ |F x z| ^ (2 : ℕ) := by positivity
      calc
        ‖G x z‖ ^ (p : ℝ)
            = |prob.weight x * |F x z| ^ (2 : ℕ)| ^ (3 / 2 : ℝ) := by
                simp [G, p, Real.norm_eq_abs]
        _ = (prob.weight x * |F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
                rw [abs_of_nonneg (mul_nonneg hweight_nonneg hFx_nonneg)]
        _ = prob.weight x ^ (3 / 2 : ℝ) *
              (|F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
                rw [Real.mul_rpow hweight_nonneg hFx_nonneg]
        _ = prob.weight x ^ (3 / 2 : ℝ) * |F x z| ^ (3 : ℕ) := by
                have hFabs : 0 ≤ |F x z| := abs_nonneg _
                have hpow :
                    (|F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
                      =
                    |F x z| ^ (3 : ℕ) := by
                  calc
                    (|F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
                        = (|F x z| ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
                            simp
                    _ = |F x z| ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
                            rw [Real.rpow_mul hFabs]
                    _ = |F x z| ^ (3 : ℝ) := by norm_num
                    _ = |F x z| ^ (3 : ℕ) := by
                            simp
                rw [hpow]
    rw [hpoint]
    rw [integral_const_mul]
    have hroot_weight :
        (prob.weight x ^ (3 / 2 : ℝ) *
            ∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
          (p : ℝ)⁻¹
          =
        prob.weight x *
          (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
            (2 / 3 : ℝ) := by
      have hint_nonneg :
          0 ≤ ∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N := by
        exact integral_nonneg fun z => by positivity
      have hpow_weight_nonneg : 0 ≤ prob.weight x ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg hweight_nonneg _
      calc
        (prob.weight x ^ (3 / 2 : ℝ) *
            ∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
          (p : ℝ)⁻¹
            =
        (prob.weight x ^ (3 / 2 : ℝ) *
            ∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
          (2 / 3 : ℝ) := by
            norm_num [p]
        _ =
        (prob.weight x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
          (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
            (2 / 3 : ℝ) := by
            rw [Real.mul_rpow hpow_weight_nonneg hint_nonneg]
        _ =
        prob.weight x *
          (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂gaussianPi N) ^
            (2 / 3 : ℝ) := by
            have hweight :
                (prob.weight x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = prob.weight x := by
              calc
                (prob.weight x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
                    = prob.weight x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) := by
                        rw [Real.rpow_mul hweight_nonneg]
                _ = prob.weight x := by norm_num
            rw [hweight]
    exact hroot_weight
  calc
    (∫ z : Fin N → ℝ,
        (prob.avg fun x : Ω => |F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
      ∂ gaussianPi N) ^ (2 / 3 : ℝ)
        =
      MeasureTheory.lpNorm (∑ x ∈ (Finset.univ : Finset Ω), G x) (p : ENNReal) μ := by
        rw [hleft_norm]
    _ ≤ ∑ x ∈ (Finset.univ : Finset Ω), MeasureTheory.lpNorm (G x) (p : ENNReal) μ := hsum
    _ =
      prob.avg
        (fun x : Ω =>
          (∫ z : Fin N → ℝ, |F x z| ^ (3 : ℕ) ∂ gaussianPi N) ^ (2 / 3 : ℝ)) := hright_norm

/-- If each `|F x ·|²` is in `L^{3/2}` of the Gaussian measure, then
`z ↦ (E_x |F(x,z)|²)^(3/2)` is Gaussian-integrable. -/
theorem integrable_gaussian_avg_sq_rpow_three_halves
    (prob : FiniteProbabilityMass Ω) (N : ℕ)
    (F : Ω → (Fin N → ℝ) → ℝ)
    (hmem : ∀ x : Ω,
      MemLp (fun z : Fin N → ℝ => |F x z| ^ (2 : ℕ))
        (((3 : NNReal) / 2 : NNReal) : ENNReal) (gaussianPi N)) :
    Integrable
      (fun z : Fin N → ℝ =>
        (prob.avg fun x : Ω => |F x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ))
      (gaussianPi N) := by
  classical
  let p : ENNReal := (((3 : NNReal) / 2 : NNReal) : ENNReal)
  have hmem_avg :
      MemLp
        (fun z : Fin N → ℝ =>
          prob.avg fun x : Ω => |F x z| ^ (2 : ℕ))
        p (gaussianPi N) := by
    unfold FiniteProbabilityMass.avg
    refine MeasureTheory.memLp_finsetSum (Finset.univ : Finset Ω) ?_
    intro x _hx
    exact (hmem x).const_mul (prob.weight x)
  have hint :=
    hmem_avg.integrable_norm_rpow (by norm_num [p]) (by
      dsimp [p]
      exact ENNReal.coe_ne_top)
  convert hint using 1
  funext z
  have hnonneg_sq : 0 ≤ prob.avg (fun x : Ω => (F x z) ^ (2 : ℕ)) :=
    prob.avg_nonneg fun x => by positivity
  simp [p, Real.norm_eq_abs, abs_of_nonneg hnonneg_sq]

/--
Tensorized finite/Gaussian `L² → L³` estimate. Here `source` is the original function,
`afterGaussian` is obtained from it by the Gaussian-side noise and `target` by the further
finite-side noise. If for every `x` the Gaussian-side contraction
`(∫ |afterGaussian x|³)^(2/3) ≤ ∫ |source x|²` holds, and the finite-side contraction holds after
integrating over `z` (`E_z E_x |target|³ ≤ ∫ (E_x |afterGaussian|²)^(3/2) dz`), then
`E_z E_x |target|³ ≤ (E_z E_x |source|²)^(3/2)`.
-/
theorem gaussian_avg_abs_cube_le_mixed_second_rpow_of_fiber_contractions
    (prob : FiniteProbabilityMass Ω) (N : ℕ)
    (source afterGaussian target : Ω → (Fin N → ℝ) → ℝ)
    (hfiniteIntegrated :
      gaussianMean N
          (fun z : Fin N → ℝ =>
            prob.avg (fun x : Ω => |target x z| ^ (3 : ℕ)))
        ≤
      ∫ z : Fin N → ℝ,
        (prob.avg fun x : Ω => |afterGaussian x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
      ∂ gaussianPi N)
    (hmem : ∀ x : Ω,
      MemLp (fun z : Fin N → ℝ => |afterGaussian x z| ^ (2 : ℕ))
        (((3 : NNReal) / 2 : NNReal) : ENNReal) (gaussianPi N))
    (hgaussian :
      ∀ x : Ω,
        (∫ z : Fin N → ℝ, |afterGaussian x z| ^ (3 : ℕ) ∂ gaussianPi N) ^
            (2 / 3 : ℝ)
          ≤
        ∫ z : Fin N → ℝ, |source x z| ^ (2 : ℕ) ∂ gaussianPi N)
    (hsourceIntegrable :
      ∀ x : Ω,
        Integrable (fun z : Fin N → ℝ => |source x z| ^ (2 : ℕ)) (gaussianPi N)) :
    gaussianMean N
        (fun z : Fin N → ℝ =>
          prob.avg (fun x : Ω => |target x z| ^ (3 : ℕ)))
      ≤
    (gaussianMean N
      (fun z : Fin N → ℝ =>
        prob.avg (fun x : Ω => |source x z| ^ (2 : ℕ)))) ^ (3 / 2 : ℝ) := by
  classical
  let A : ℝ :=
    ∫ z : Fin N → ℝ,
      (prob.avg fun x : Ω => |afterGaussian x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
    ∂ gaussianPi N
  let B : ℝ :=
    prob.avg
      (fun x : Ω =>
        (∫ z : Fin N → ℝ, |afterGaussian x z| ^ (3 : ℕ) ∂ gaussianPi N) ^
          (2 / 3 : ℝ))
  let C : ℝ :=
    gaussianMean N
      (fun z : Fin N → ℝ =>
        prob.avg (fun x : Ω => |source x z| ^ (2 : ℕ)))
  have hswap : A ^ (2 / 3 : ℝ) ≤ B := by
    simpa [A, B] using
      FiniteProbabilityMass.gaussian_avg_sq_rpow_three_halves_rpow_two_thirds_le_avg_gaussian_abs_cube_rpow
        prob N afterGaussian hmem
  have hB_le_C : B ≤ C := by
    unfold B C gaussianMean
    calc
      prob.avg
        (fun x : Ω =>
          (∫ z : Fin N → ℝ, |afterGaussian x z| ^ (3 : ℕ) ∂gaussianPi N) ^
            (2 / 3 : ℝ))
          ≤
        prob.avg
          (fun x : Ω =>
            ∫ z : Fin N → ℝ, |source x z| ^ (2 : ℕ) ∂gaussianPi N) := by
          exact prob.avg_le_of_pointwise fun x => hgaussian x
      _ =
        ∫ z : Fin N → ℝ,
          prob.avg (fun x : Ω => |source x z| ^ (2 : ℕ)) ∂gaussianPi N := by
          unfold FiniteProbabilityMass.avg
          have hint_sum :
              ∀ x ∈ (Finset.univ : Finset Ω),
                Integrable
                  (fun z : Fin N → ℝ =>
                    prob.weight x * |source x z| ^ (2 : ℕ))
                  (gaussianPi N) := by
            intro x _hx
            exact (hsourceIntegrable x).const_mul (prob.weight x)
          symm
          calc
            ∫ z : Fin N → ℝ,
                ∑ x : Ω, prob.weight x * |source x z| ^ (2 : ℕ) ∂gaussianPi N
                =
              ∫ z : Fin N → ℝ,
                ∑ x ∈ (Finset.univ : Finset Ω),
                  prob.weight x * |source x z| ^ (2 : ℕ) ∂gaussianPi N := by
                simp
            _ =
              ∑ x ∈ (Finset.univ : Finset Ω),
                ∫ z : Fin N → ℝ,
                  prob.weight x * |source x z| ^ (2 : ℕ) ∂gaussianPi N := by
                exact integral_finsetSum (s := (Finset.univ : Finset Ω)) hint_sum
            _ =
              ∑ x : Ω,
                prob.weight x *
                  ∫ z : Fin N → ℝ, |source x z| ^ (2 : ℕ) ∂gaussianPi N := by
                simp [integral_const_mul]
  have hA_nonneg : 0 ≤ A := by
    unfold A
    exact integral_nonneg fun z =>
      Real.rpow_nonneg (prob.avg_nonneg fun x => by positivity) _
  have hC_nonneg : 0 ≤ C := by
    unfold C gaussianMean
    exact integral_nonneg fun z => prob.avg_nonneg fun x => by positivity
  have hA_le_Cpow : A ≤ C ^ (3 / 2 : ℝ) := by
    have hA_pow_le_C : A ^ (2 / 3 : ℝ) ≤ C := hswap.trans hB_le_C
    calc
      A = (A ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
            calc
              A = A ^ (1 : ℝ) := by simp
              _ = A ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by norm_num
              _ = (A ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
                    rw [Real.rpow_mul hA_nonneg]
      _ ≤ C ^ (3 / 2 : ℝ) := by
            exact Real.rpow_le_rpow (Real.rpow_nonneg hA_nonneg _) hA_pow_le_C
              (by norm_num)
  exact hfiniteIntegrated.trans (by simpa [A, C] using hA_le_Cpow)

/--
Variant of `gaussian_avg_abs_cube_le_mixed_second_rpow_of_fiber_contractions` with the finite-side
contraction assumed pointwise in the Gaussian variable `z`:
`E_x |target x z|³ ≤ (E_x |afterGaussian x z|²)^(3/2)` for every `z`.
-/
theorem gaussian_avg_abs_cube_le_mixed_second_rpow_of_pointwise_fiber_contractions
    (prob : FiniteProbabilityMass Ω) (N : ℕ)
    (source afterGaussian target : Ω → (Fin N → ℝ) → ℝ)
    (hfinite :
      ∀ z : Fin N → ℝ,
        prob.avg (fun x : Ω => |target x z| ^ (3 : ℕ))
          ≤
        (prob.avg fun x : Ω => |afterGaussian x z| ^ (2 : ℕ)) ^
          (3 / 2 : ℝ))
    (hmem : ∀ x : Ω,
      MemLp (fun z : Fin N → ℝ => |afterGaussian x z| ^ (2 : ℕ))
        (((3 : NNReal) / 2 : NNReal) : ENNReal) (gaussianPi N))
    (hgaussian :
      ∀ x : Ω,
        (∫ z : Fin N → ℝ, |afterGaussian x z| ^ (3 : ℕ) ∂ gaussianPi N) ^
            (2 / 3 : ℝ)
          ≤
        ∫ z : Fin N → ℝ, |source x z| ^ (2 : ℕ) ∂ gaussianPi N)
    (hsourceIntegrable :
      ∀ x : Ω,
        Integrable (fun z : Fin N → ℝ => |source x z| ^ (2 : ℕ)) (gaussianPi N)) :
    gaussianMean N
        (fun z : Fin N → ℝ =>
          prob.avg (fun x : Ω => |target x z| ^ (3 : ℕ)))
      ≤
    (gaussianMean N
      (fun z : Fin N → ℝ =>
        prob.avg (fun x : Ω => |source x z| ^ (2 : ℕ)))) ^ (3 / 2 : ℝ) := by
  have hint_rhs :=
    FiniteProbabilityMass.integrable_gaussian_avg_sq_rpow_three_halves
      prob N afterGaussian hmem
  have hfiniteIntegrated :
      gaussianMean N
          (fun z : Fin N → ℝ =>
            prob.avg (fun x : Ω => |target x z| ^ (3 : ℕ)))
        ≤
      ∫ z : Fin N → ℝ,
        (prob.avg fun x : Ω => |afterGaussian x z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
      ∂ gaussianPi N := by
    unfold gaussianMean
    refine MeasureTheory.integral_mono_of_nonneg ?_ hint_rhs ?_
    · filter_upwards with z
      exact prob.avg_nonneg fun x => by positivity
    · filter_upwards with z
      exact hfinite z
  exact
    FiniteProbabilityMass.gaussian_avg_abs_cube_le_mixed_second_rpow_of_fiber_contractions
      prob N source afterGaussian target hfiniteIntegrated hmem hgaussian hsourceIntegrable

/--
The norm inequality `‖F‖₃ ≤ ‖G‖₂` on a finite probability space, restated without roots as
`E|F|³ ≤ (E G²)^(3/2)`.
-/
theorem avg_abs_pow_three_le_second_rpow_of_lpNormReal_three_le_two
    (prob : FiniteProbabilityMass Ω) (F G : Ω → ℝ)
    (h :
      Invariance.MOO.lpNormReal prob 3 F
        ≤ Invariance.MOO.lpNormReal prob 2 G) :
    prob.avg (fun x : Ω => |F x| ^ (3 : ℕ))
      ≤
    (prob.avg (fun x : Ω => |G x| ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have hF0 : 0 ≤ Invariance.MOO.lpNormReal prob 3 F :=
    Invariance.MOO.lpNormReal_nonneg prob 3 F
  have hG0 : 0 ≤ Invariance.MOO.lpNormReal prob 2 G :=
    Invariance.MOO.lpNormReal_nonneg prob 2 G
  have hpow :
      (Invariance.MOO.lpNormReal prob 3 F) ^ (3 : ℝ)
        ≤
      (Invariance.MOO.lpNormReal prob 2 G) ^ (3 : ℝ) :=
    Real.rpow_le_rpow hF0 h (by norm_num)
  rw [lpNormReal_rpow_eq_moment prob (by norm_num) F] at hpow
  have hright :
      (Invariance.MOO.lpNormReal prob 2 G) ^ (3 : ℝ)
        =
      (Invariance.MOO.lpMomentReal prob 2 G) ^ (3 / 2 : ℝ) := by
    calc
      (Invariance.MOO.lpNormReal prob 2 G) ^ (3 : ℝ)
          =
        (Invariance.MOO.lpNormReal prob 2 G) ^
          ((2 : ℝ) * (3 / 2 : ℝ)) := by norm_num
      _ =
        ((Invariance.MOO.lpNormReal prob 2 G) ^ (2 : ℝ)) ^
          (3 / 2 : ℝ) := by
          rw [Real.rpow_mul hG0]
      _ =
        (Invariance.MOO.lpMomentReal prob 2 G) ^ (3 / 2 : ℝ) := by
          rw [lpNormReal_rpow_eq_moment prob (by norm_num) G]
  rw [hright] at hpow
  simpa [Invariance.MOO.lpMomentReal, Real.rpow_ofNat] using hpow

end FiniteProbabilityMass

theorem propBddEta3_le_inv_sqrtTwo_of_nonzeroAtomMassAtLeast
    {Ω : Type*} [Fintype Ω] (prob : FiniteProbabilityMass Ω)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast prob α) :
    Invariance.MOO.propBddEta3 α ≤ 1 / Real.sqrt 2 := by
  have hα1 : α ≤ 1 :=
    Invariance.MOO.nonzeroAtomMassAtLeast_le_one hatom
  have hinv_one : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  have hsqrt_one : 1 ≤ Real.sqrt (α⁻¹) := by
    have hsqrt_sq : (Real.sqrt (α⁻¹)) ^ (2 : ℕ) = α⁻¹ := by
      rw [pow_two, ← sq, Real.sq_sqrt (inv_nonneg.mpr hα0.le)]
    nlinarith [Real.sqrt_nonneg (α⁻¹)]
  have hK_one : 1 ≤ (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hsqrt_one (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hden :
      Real.sqrt 2
        ≤ 2 * Real.sqrt 2 * (Real.sqrt (α⁻¹)) ^ (1 / 3 : ℝ) := by
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  unfold Invariance.MOO.propBddEta3
  simpa [one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)) hden

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

theorem degree_orderedMixedScalarGaussianHeadIndex_le
    (Q : MultilinearCoefficientModel (n + 1) m)
    (t : ℕ) (σ : MultiIndex (n + 1) m) :
    Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ)
      ≤ Q.degree σ := by
  unfold degree support
  refine Finset.card_le_card ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  unfold orderedMixedScalarGaussianHeadIndex at hj
  by_cases hjt : (j : ℕ) < t
  · simpa [hjt] using hj
  · simp [hjt] at hj

theorem degree_orderedMixedScalarFiniteTailIndex_le
    (Q : MultilinearCoefficientModel (n + 1) m)
    (t : ℕ) (σ : MultiIndex (n + 1) m) :
    Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)
      ≤ Q.degree σ := by
  unfold degree support
  refine Finset.card_le_card ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  unfold orderedMixedScalarFiniteTailIndex at hj
  by_cases hjt : (j : ℕ) < t
  · simp [hjt] at hj
  · simpa [hjt] using hj

theorem degree_orderedMixedScalarGaussianHeadIndex_add_finiteTailIndex
    (Q : MultilinearCoefficientModel (n + 1) m)
    (t : ℕ) (σ : MultiIndex (n + 1) m) :
    Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) +
        Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)
      =
    Q.degree σ := by
  rw [degree_eq_sum_indicator, degree_eq_sum_indicator, degree_eq_sum_indicator]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hjt : (j : ℕ) < t
  · by_cases hσ : σ j = 0 <;>
      simp [orderedMixedScalarGaussianHeadIndex, orderedMixedScalarFiniteTailIndex,
        hjt, hσ]
  · by_cases hσ : σ j = 0 <;>
      simp [orderedMixedScalarGaussianHeadIndex, orderedMixedScalarFiniteTailIndex,
        hjt, hσ]

/-- The coefficient model `Q` with each coefficient `Q_σ` multiplied by `η^deg(σ_head)`, the
noise acting only on the Gaussian coordinates (indices below `t`) of the ordered mixed step `t`. -/
def orderedMixedScalarGaussianHeadNoise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) :
    MultilinearCoefficientModel (n + 1) m where
  coeff σ :=
    η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
      Q.coeff σ

/-- The coefficient model `Q` with each coefficient `Q_σ` multiplied by `η^deg(σ_tail)`, the
noise acting only on the finite coordinates (indices from `t` on) of the ordered mixed step `t`. -/
def orderedMixedScalarFiniteTailNoise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) :
    MultilinearCoefficientModel (n + 1) m where
  coeff σ :=
    η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
      Q.coeff σ

theorem degree_orderedMixedScalarGaussianHeadNoise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) (σ : MultiIndex (n + 1) m) :
    (Q.orderedMixedScalarGaussianHeadNoise η t).degree σ = Q.degree σ := rfl

theorem degree_orderedMixedScalarFiniteTailNoise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) (σ : MultiIndex (n + 1) m) :
    (Q.orderedMixedScalarFiniteTailNoise η t).degree σ = Q.degree σ := rfl

theorem orderedMixedScalarFiniteTailNoise_gaussianHeadNoise_eq_noise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) :
    (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarFiniteTailNoise η t =
      Q.noise η := by
  apply ext_coeff
  intro σ
  unfold orderedMixedScalarGaussianHeadNoise orderedMixedScalarFiniteTailNoise noise
  change
    η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
        (η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
          Q.coeff σ)
      =
    η ^ Q.degree σ * Q.coeff σ
  calc
    η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
        (η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
          Q.coeff σ)
        =
      η ^ (Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) +
            Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ)) *
        Q.coeff σ := by
        rw [← mul_assoc, ← pow_add]
    _ =
      η ^ (Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) +
            Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)) *
        Q.coeff σ := by
        rw [Nat.add_comm]
    _ = η ^ Q.degree σ * Q.coeff σ := by
        rw [Q.degree_orderedMixedScalarGaussianHeadIndex_add_finiteTailIndex t σ]

theorem orderedMixedScalarGaussianHeadNoise_finiteTailNoise_eq_noise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ) :
    (Q.orderedMixedScalarFiniteTailNoise η t).orderedMixedScalarGaussianHeadNoise η t =
      Q.noise η := by
  apply ext_coeff
  intro σ
  unfold orderedMixedScalarGaussianHeadNoise orderedMixedScalarFiniteTailNoise noise
  change
    η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
        (η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
          Q.coeff σ)
      =
    η ^ Q.degree σ * Q.coeff σ
  calc
    η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
        (η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
          Q.coeff σ)
        =
      η ^ (Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) +
            Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ)) *
        Q.coeff σ := by
        rw [← mul_assoc, ← pow_add]
    _ = η ^ Q.degree σ * Q.coeff σ := by
        rw [Q.degree_orderedMixedScalarGaussianHeadIndex_add_finiteTailIndex t σ]

theorem orderedMixedScalarAbsSecondMoment_eq_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ)))
      =
    Q.secondMomentCoeff := by
  calc
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ)))
        =
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              (Q.orderedMixedScalarEval probSeq E t z x) ^ (2 : ℕ))) := by
        congr 2
        funext z
        congr 1
        funext x
        exact sq_abs (Q.orderedMixedScalarEval probSeq E t z x)
    _ = Q.secondMomentCoeff :=
        Q.orderedMixedScalarSecondMoment_eq_secondMomentCoeff probSeq E t

theorem secondMomentCoeff_noise_le
    (Q : MultilinearCoefficientModel n m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (Q.noise ρ).secondMomentCoeff ≤ Q.secondMomentCoeff := by
  unfold secondMomentCoeff
  exact Finset.sum_le_sum fun σ _hσ => Q.coeffSq_noise_le hρ0 hρ1 σ

theorem gaussianMean_abs_gaussianTargetEval_noise_sqrtTwo_pow_three_le
    (Q : MultilinearCoefficientModel n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.noise (1 / Real.sqrt 2)).gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  classical
  let N := gaussianCoeffTargetDim n m
  let s : Finset (MultiIndex n m) := Finset.univ
  let α : MultiIndex n m → Fin N → ℕ :=
    GaussianCoordinateReplacement.gaussianHermiteIndexOfMultiIndex
  let c : MultiIndex n m → ℝ := Q.coeff
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
      (n := N) (s := s) (α := α) (c := c)
  have hρ :
      0 ≤ (1 / Real.sqrt 2 : ℝ) ∧ (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    constructor
    · positivity
    · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 :=
        (Real.one_le_sqrt).2 (by norm_num)
      field_simp [hsqrt2_pos.ne']
      exact hsqrt2_ge_one
  have hleft :
      Gaussian.gaussianMean N
          (fun z : Fin N → ℝ =>
            |Gaussian.gaussianNoiseOp N (1 / Real.sqrt 2)
              (mooFiniteHermiteSum (n := N) s α c) z| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean N
          (fun z : Fin N → ℝ =>
            |mooFiniteHermiteSum (n := N) s α
              (fun σ =>
                ((1 / Real.sqrt 2 : ℝ) ^ Gaussian.multiDegree (n := N) (α σ)) *
                  c σ) z| ^ (3 : ℕ)) := by
    congr 1
    funext z
    rw [← noiseOp_eq_gaussianNoiseOp
      (n := N) (ρ := (1 / Real.sqrt 2 : ℝ))
      (f := mooFiniteHermiteSum (n := N) s α c)]
    rw [noiseOp_mooFiniteHermiteSum
      (n := N) (ι := MultiIndex n m)
      (ρ := (1 / Real.sqrt 2 : ℝ)) hρ s α c z]
  rw [hleft] at hmain
  have hcoeffNoise :
      (fun σ : MultiIndex n m =>
        ((1 / Real.sqrt 2 : ℝ) ^ Gaussian.multiDegree (n := N) (α σ)) * c σ)
        =
      (Q.noise (1 / Real.sqrt 2)).coeff := by
    funext σ
    simp [α, c, noise,
      GaussianCoordinateReplacement.multiDegree_gaussianHermiteIndexOfMultiIndex_eq_degree
        Q σ]
  rw [hcoeffNoise] at hmain
  convert hmain using 3
  · rw [(Q.noise (1 / Real.sqrt 2)).gaussianTargetEval_eq_mooFiniteHermiteSum]
  · funext z
    rw [Q.gaussianTargetEval_eq_mooFiniteHermiteSum z]

theorem gaussianMean_abs_gaussianTargetEval_noise_pow_three_le_of_le_sqrtTwo
    (Q : MultilinearCoefficientModel n m)
    {η : ℝ} (hη0 : 0 ≤ η) (hηsqrt : η ≤ 1 / Real.sqrt 2) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |(Q.noise η).gaussianTargetEval z| ^ (3 : ℕ))
      ≤
    (gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (Q.gaussianTargetEval z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let ρ : ℝ := 1 / Real.sqrt 2
  let θ : ℝ := η / ρ
  have hρ0 : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hθ0 : 0 ≤ θ := div_nonneg hη0 hρ0.le
  have hθ1 : θ ≤ 1 := by
    dsimp [θ, ρ]
    exact (div_le_one hρ0).2 hηsqrt
  have hcomp : (Q.noise θ).noise ρ = Q.noise η := by
    rw [Q.noise_noise]
    congr 1
    dsimp [θ]
    field_simp [ne_of_gt hρ0]
  have hbase :=
    (Q.noise θ).gaussianMean_abs_gaussianTargetEval_noise_sqrtTwo_pow_three_le
  have hleft :
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |(Q.noise η).gaussianTargetEval z| ^ (3 : ℕ))
        =
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |((Q.noise θ).noise ρ).gaussianTargetEval z| ^ (3 : ℕ)) := by
    rw [hcomp]
  rw [hleft]
  rw [(Q.noise θ).gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff] at hbase
  rw [Q.gaussianMean_gaussianTargetEval_sq_eq_secondMomentCoeff]
  have hsecond_le : (Q.noise θ).secondMomentCoeff ≤ Q.secondMomentCoeff :=
    Q.secondMomentCoeff_noise_le hθ0 hθ1
  have hsecond_nonneg : 0 ≤ (Q.noise θ).secondMomentCoeff :=
    (Q.noise θ).secondMomentCoeff_nonneg
  have hpow :
      ((Q.noise θ).secondMomentCoeff) ^ (3 / 2 : ℝ)
        ≤ Q.secondMomentCoeff ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hsecond_nonneg hsecond_le (by norm_num)
  exact hbase.trans hpow

theorem integrable_abs_gaussianMonomialEval_pow_three
    (σ : MultiIndex n m) :
    Integrable
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |gaussianMonomialEval σ z| ^ (3 : ℕ))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  classical
  let N := gaussianCoeffTargetDim n m
  let S := gaussianMultiIndexSupport σ
  have hprod :
      Integrable
        (fun z : Fin N → ℝ =>
          ∏ r : Fin N, if r ∈ S then |z r| ^ (3 : ℕ) else 1)
        (gaussianPi N) := by
    have h :
        Integrable
          (fun z : Fin N → ℝ =>
            ∏ r : Fin N, (fun y : ℝ => if r ∈ S then |y| ^ (3 : ℕ) else 1) (z r))
          (Measure.pi (fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)) := by
      exact MeasureTheory.Integrable.fintype_prod
        (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)
        (f := fun r y => if r ∈ S then |y| ^ (3 : ℕ) else 1)
        (fun r => by
          by_cases hr : r ∈ S
          · simpa [hr, Real.rpow_natCast] using
              Gaussian.integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by norm_num)
          · simp [hr])
    simpa [gaussianPi] using h
  exact hprod.congr (ae_of_all _ fun z => by
    calc
      (∏ r : Fin N, if r ∈ S then |z r| ^ (3 : ℕ) else 1)
          =
        ∏ r ∈ S, |z r| ^ (3 : ℕ) := by
          simp [S, N]
      _ =
        (∏ r ∈ S, |z r|) ^ (3 : ℕ) := by
          rw [Finset.prod_pow]
      _ =
        |∏ r ∈ S, z r| ^ (3 : ℕ) := by
          rw [Finset.abs_prod]
      _ =
        |gaussianMonomialEval σ z| ^ (3 : ℕ) := by
          rw [gaussianMonomialEval_eq_supportProd σ z])

theorem memLp_gaussianMonomialEval_three
    (σ : MultiIndex n m) :
    MemLp
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianMonomialEval σ z)
      (3 : ENNReal) (gaussianPi (gaussianCoeffTargetDim n m)) := by
  have hsm :
      AEStronglyMeasurable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMonomialEval σ z)
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    (measurable_gaussianMonomialEval σ).aestronglyMeasurable
  rw [← MeasureTheory.integrable_norm_rpow_iff hsm (by norm_num) (by simp)]
  convert integrable_abs_gaussianMonomialEval_pow_three (n := n) (m := m) σ using 1
  funext z
  simp [Real.norm_eq_abs]

theorem memLp_gaussianTargetEval_three
    (Q : MultilinearCoefficientModel n m) :
    MemLp
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval z)
      (3 : ENNReal) (gaussianPi (gaussianCoeffTargetDim n m)) := by
  classical
  unfold gaussianTargetEval
  refine MeasureTheory.memLp_finsetSum (Finset.univ : Finset (MultiIndex n m)) ?_
  intro σ _hσ
  exact (memLp_gaussianMonomialEval_three (n := n) (m := m) σ).const_mul (Q.coeff σ)

theorem memLp_abs_gaussianTargetEval_sq_three_halves
    (Q : MultilinearCoefficientModel n m) :
    MemLp
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |Q.gaussianTargetEval z| ^ (2 : ℕ))
      (((3 : NNReal) / 2 : NNReal) : ENNReal)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let p : ENNReal := (((3 : NNReal) / 2 : NNReal) : ENNReal)
  have htarget : MemLp
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval z)
      (3 : ENNReal) (gaussianPi (gaussianCoeffTargetDim n m)) :=
    Q.memLp_gaussianTargetEval_three
  have hint :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ‖Q.gaussianTargetEval z‖ ^ ((3 : ENNReal).toReal))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    htarget.integrable_norm_rpow (by norm_num) (by simp)
  have hsm :
      AEStronglyMeasurable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |Q.gaussianTargetEval z| ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    ((Q.measurable_gaussianTargetEval.abs.pow_const 2).aestronglyMeasurable)
  have hp_ne_zero : p ≠ 0 := by norm_num [p]
  have hp_ne_top : p ≠ ⊤ := by
    dsimp [p]
    exact ENNReal.coe_ne_top
  rw [← MeasureTheory.integrable_norm_rpow_iff hsm hp_ne_zero hp_ne_top]
  convert hint using 1
  funext z
  have hz : 0 ≤ |Q.gaussianTargetEval z| := abs_nonneg _
  calc
    ‖|Q.gaussianTargetEval z| ^ (2 : ℕ)‖ ^ p.toReal
        =
      (|Q.gaussianTargetEval z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
        simp [p, Real.norm_eq_abs]
    _ = |Q.gaussianTargetEval z| ^ (3 : ℕ) := by
        calc
          (|Q.gaussianTargetEval z| ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
              =
            (|Q.gaussianTargetEval z| ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by simp
          _ = |Q.gaussianTargetEval z| ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
              rw [Real.rpow_mul hz]
          _ = |Q.gaussianTargetEval z| ^ (3 : ℕ) := by
              norm_num
    _ = ‖Q.gaussianTargetEval z‖ ^ ((3 : ENNReal).toReal) := by
        simp [Real.norm_eq_abs]

theorem orderedMixedScalarGaussianFiberModel_headNoise_eq_noise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (η : ℝ) (t : ℕ) (x : NonemptyTensorPowerType Ω n) :
    (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarGaussianFiberModel
        probSeq E t x
      =
    (Q.orderedMixedScalarGaussianFiberModel probSeq E t x).noise η := by
  classical
  apply ext_coeff
  intro τ
  unfold orderedMixedScalarGaussianFiberModel orderedMixedScalarGaussianHeadNoise noise
  change
    (∑ σ : MultiIndex (n + 1) m,
      if orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ = τ then
        (η ^ Q.degree (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) *
            Q.coeff σ) *
          orderedMixedScalarFiniteTailFactor probSeq E t x σ
      else
        0)
      =
    η ^ Q.degree τ *
      ∑ σ : MultiIndex (n + 1) m,
        if orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ = τ then
          Q.coeff σ * orderedMixedScalarFiniteTailFactor probSeq E t x σ
        else
          0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hhead :
      orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ = τ
  · rw [ite_eq_left hhead, ite_eq_left hhead, hhead]
    ring
  · rw [ite_eq_right hhead, ite_eq_right hhead]
    ring

theorem orderedMixedScalarGaussianHeadNoise_eval_eq_fiber_noise_gaussianTargetEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (η : ℝ) (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
        probSeq E t z x
      =
    ((Q.orderedMixedScalarGaussianFiberModel probSeq E t x).noise η).gaussianTargetEval
        z := by
  rw [← (Q.orderedMixedScalarGaussianHeadNoise η t)
    |>.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t z x]
  rw [Q.orderedMixedScalarGaussianFiberModel_headNoise_eq_noise probSeq E η t x]

theorem gaussianMean_abs_orderedMixedScalarGaussianHeadNoise_eval_pow_three_le
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    {η : ℝ} (hη0 : 0 ≤ η) (hηsqrt : η ≤ 1 / Real.sqrt 2)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |(Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
            probSeq E t z x| ^ (3 : ℕ))
      ≤
    (gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let fiber := Q.orderedMixedScalarGaussianFiberModel probSeq E t x
  have hmain :=
    fiber.gaussianMean_abs_gaussianTargetEval_noise_pow_three_le_of_le_sqrtTwo
      hη0 hηsqrt
  have hsource :
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
          (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ))
        =
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
          (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            (fiber.gaussianTargetEval z) ^ (2 : ℕ)) := by
    congr 1
    funext z
    rw [← Q.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t z x]
    exact sq_abs (fiber.gaussianTargetEval z)
  rw [hsource]
  calc
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |(Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
            probSeq E t z x| ^ (3 : ℕ))
        =
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |(fiber.noise η).gaussianTargetEval z| ^ (3 : ℕ)) := by
        congr 1
        funext z
        rw [Q.orderedMixedScalarGaussianHeadNoise_eval_eq_fiber_noise_gaussianTargetEval
          probSeq E η t z x]
    _ ≤
      (gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (fiber.gaussianTargetEval z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := hmain

theorem gaussianMean_abs_orderedMixedScalarGaussianHeadNoise_eval_pow_three_rpow_two_thirds_le
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    {η : ℝ} (hη0 : 0 ≤ η) (hηsqrt : η ≤ 1 / Real.sqrt 2)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n) :
    (gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |(Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
            probSeq E t z x| ^ (3 : ℕ))) ^ (2 / 3 : ℝ)
      ≤
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ)) := by
  let A : ℝ :=
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        |(Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
          probSeq E t z x| ^ (3 : ℕ))
  let B : ℝ :=
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
      (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        |Q.orderedMixedScalarEval probSeq E t z x| ^ (2 : ℕ))
  have hmain : A ≤ B ^ (3 / 2 : ℝ) := by
    simpa [A, B] using
      Q.gaussianMean_abs_orderedMixedScalarGaussianHeadNoise_eval_pow_three_le
        probSeq E hη0 hηsqrt t x
  have hA_nonneg : 0 ≤ A := by
    unfold A gaussianMean
    exact integral_nonneg fun z => by positivity
  have hB_nonneg : 0 ≤ B := by
    unfold B gaussianMean
    exact integral_nonneg fun z => by positivity
  calc
    A ^ (2 / 3 : ℝ)
        ≤ (B ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          exact Real.rpow_le_rpow hA_nonneg hmain (by norm_num)
    _ = B := by
        calc
          (B ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
              = B ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) := by
                  rw [Real.rpow_mul hB_nonneg]
          _ = B := by norm_num

theorem orderedMixedScalarGaussianFiberModel_supportedDegreeLE
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    (Q.orderedMixedScalarGaussianFiberModel probSeq E t x).supportedDegreeLE d := by
  classical
  intro τ hτ
  have hτQ : d < Q.degree τ := by
    simpa [degree, support] using hτ
  unfold orderedMixedScalarGaussianFiberModel
  refine Finset.sum_eq_zero ?_
  intro σ _hσ
  by_cases hhead :
      orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ = τ
  · have hheadDeg : d < Q.degree
        (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) := by
      rwa [hhead]
    have hσdeg : d < Q.degree σ :=
      lt_of_lt_of_le hheadDeg
        (Q.degree_orderedMixedScalarGaussianHeadIndex_le t σ)
    simp [hhead, hsupp σ hσdeg]
  · simp [hhead]

theorem gaussianMean_abs_orderedMixedScalarEval_pow_three_le_of_supportedDegreeLE
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ) (x : NonemptyTensorPowerType Ω n)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          |Q.orderedMixedScalarEval probSeq E t z x| ^ (3 : ℕ))
      ≤
    (2 * Real.sqrt 2) ^ d *
      (gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (Q.orderedMixedScalarEval probSeq E t z x) ^ (2 : ℕ))) ^
        (3 / 2 : ℝ) := by
  have hfiber :
      (Q.orderedMixedScalarGaussianFiberModel probSeq E t x).supportedDegreeLE d :=
    Q.orderedMixedScalarGaussianFiberModel_supportedDegreeLE probSeq E t x hsupp
  have hmain :=
    (Q.orderedMixedScalarGaussianFiberModel probSeq E t x)
      |>.gaussianMean_abs_gaussianTargetEval_pow_three_le_of_supportedDegreeLE hfiber
  simpa [Q.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t]
    using hmain

/--
For fixed Gaussian coordinates `z`, the finite-coordinate coefficient model of the ordered mixed
evaluation at step `t`: the coefficient of a finite tail `υ` is the sum of `Q_σ` times the
Gaussian monomial of the head of `σ` at `z`, over all `σ` with tail `υ`. This is the analogue of
`orderedMixedScalarGaussianFiberModel` with the roles of the two sides exchanged.
-/
def orderedMixedScalarFiniteTailFiberModel
    (Q : MultilinearCoefficientModel (n + 1) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) :
    MultilinearCoefficientModel (n + 1) m where
  coeff υ :=
    ∑ σ : MultiIndex (n + 1) m,
      if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ then
        Q.coeff σ *
          gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
      else
        0

theorem orderedMixedScalarFiniteTailFiberModel_tensorPrefixEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.orderedMixedScalarFiniteTailFiberModel t z).tensorPrefixEval
        probSeq E x
      =
    Q.orderedMixedScalarEval probSeq E t z x := by
  classical
  unfold orderedMixedScalarFiniteTailFiberModel tensorPrefixEval
    FiniteOrthonormalEnsemble.tensorPrefixLinearEval tensorCoeff
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  change
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        (∑ σ : MultiIndex (n + 1) m,
          if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = e a then
            Q.coeff σ *
              gaussianMonomialEval
                (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
          else
            0) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n a x)
      =
    Q.orderedMixedScalarEval probSeq E t z x
  have hbasisReindex :
      (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          (∑ σ : MultiIndex (n + 1) m,
            if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = e a then
              Q.coeff σ *
                gaussianMonomialEval
                  (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
            else
              0) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n a x)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
          (∑ σ : MultiIndex (n + 1) m,
            if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = e a then
              Q.coeff σ *
                gaussianMonomialEval
                  (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
            else
              0) *
            FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n (e.symm (e a)) x := by
    refine Finset.sum_congr rfl ?_
    intro a _ha
    simp
  rw [hbasisReindex]
  rw [e.sum_comp
    (fun υ : MultiIndex (n + 1) m =>
      (∑ σ : MultiIndex (n + 1) m,
        if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ then
          Q.coeff σ *
            gaussianMonomialEval
              (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
        else
          0) *
        FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n (e.symm υ) x)]
  rw [sum_fiberwise_mul
    (φ := orderedMixedScalarFiniteTailIndex (n := n) (m := m) t)
    (A := fun σ : MultiIndex (n + 1) m =>
      Q.coeff σ *
        gaussianMonomialEval
          (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z)
    (G := fun υ : MultiIndex (n + 1) m =>
      FiniteOrthonormalEnsemble.tensorPrefixBasis probSeq E n (e.symm υ) x)]
  rw [Q.orderedMixedScalarEval_eq_sum_orderedMixedScalarMonomial probSeq E t z x]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  rw [← orderedMixedScalarFiniteTailFactor_eq_tensorPrefixBasis probSeq E t x σ]
  unfold orderedMixedScalarMonomial
  rw [← gaussianMonomialEval_headIndex_mul_finiteTailFactor probSeq E t z x σ]
  ring

theorem orderedMixedScalarFiniteTailFiberModel_supportedDegreeLE
    (Q : MultilinearCoefficientModel (n + 1) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    (Q.orderedMixedScalarFiniteTailFiberModel t z).supportedDegreeLE d := by
  classical
  intro υ hυ
  have hυQ : d < Q.degree υ := by
    simpa [degree, support] using hυ
  unfold orderedMixedScalarFiniteTailFiberModel
  refine Finset.sum_eq_zero ?_
  intro σ _hσ
  by_cases htail :
      orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ
  · have htailDeg : d < Q.degree
        (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) := by
      rwa [htail]
    have hσdeg : d < Q.degree σ :=
      lt_of_lt_of_le htailDeg
        (Q.degree_orderedMixedScalarFiniteTailIndex_le t σ)
    simp [htail, hsupp σ hσdeg]
  · simp [htail]

theorem orderedMixedScalarFiniteTailFiberModel_tailNoise_eq_noise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (η : ℝ) (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) :
    (Q.orderedMixedScalarFiniteTailNoise η t).orderedMixedScalarFiniteTailFiberModel
        t z
      =
    (Q.orderedMixedScalarFiniteTailFiberModel t z).noise η := by
  classical
  apply ext_coeff
  intro υ
  unfold orderedMixedScalarFiniteTailFiberModel orderedMixedScalarFiniteTailNoise noise
  change
    (∑ σ : MultiIndex (n + 1) m,
      if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ then
        (η ^ Q.degree (orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ) *
            Q.coeff σ) *
          gaussianMonomialEval
            (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
      else
        0)
      =
    η ^ Q.degree υ *
      ∑ σ : MultiIndex (n + 1) m,
        if orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ then
          Q.coeff σ *
            gaussianMonomialEval
              (orderedMixedScalarGaussianHeadIndex (n := n) (m := m) t σ) z
        else
          0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases htail :
      orderedMixedScalarFiniteTailIndex (n := n) (m := m) t σ = υ
  · rw [ite_eq_left htail, ite_eq_left htail, htail]
    ring
  · rw [ite_eq_right htail, ite_eq_right htail]
    ring

theorem orderedMixedScalarFiniteTailNoise_eval_eq_fiber_noise_tensorPrefixEval
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (η : ℝ) (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.orderedMixedScalarFiniteTailNoise η t).orderedMixedScalarEval
        probSeq E t z x
      =
    ((Q.orderedMixedScalarFiniteTailFiberModel t z).noise η).tensorPrefixEval
        probSeq E x := by
  rw [← (Q.orderedMixedScalarFiniteTailNoise η t)
    |>.orderedMixedScalarFiniteTailFiberModel_tensorPrefixEval probSeq E t z x]
  rw [Q.orderedMixedScalarFiniteTailFiberModel_tailNoise_eq_noise η t z]

theorem lpNormReal_three_orderedMixedScalarFiniteTailNoise_eval_le_l2
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq i) α) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) 3
        (fun x : NonemptyTensorPowerType Ω n =>
          (Q.orderedMixedScalarFiniteTailNoise
            (Invariance.MOO.propBddEta3 α) t).orderedMixedScalarEval
              probSeq E t z x)
      ≤
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) 2
        (fun x : NonemptyTensorPowerType Ω n =>
          Q.orderedMixedScalarEval probSeq E t z x) := by
  let η := Invariance.MOO.propBddEta3 α
  have hHC :=
    FiniteOrthonormalEnsemble.tensorPrefixHypercontractive_propBddEta3_of_nonzeroAtomMassAtLeast
      probSeq E hα0 hatom
  have hmain := hHC n (Q.orderedMixedScalarFiniteTailFiberModel t z)
  have hleft :
      ((Q.orderedMixedScalarFiniteTailFiberModel t z).noise η).tensorPrefixEval
          probSeq E
        =
      fun x : NonemptyTensorPowerType Ω n =>
        (Q.orderedMixedScalarFiniteTailNoise η t).orderedMixedScalarEval
          probSeq E t z x := by
    funext x
    rw [Q.orderedMixedScalarFiniteTailNoise_eval_eq_fiber_noise_tensorPrefixEval
      probSeq E η t z x]
  have hright :
      (Q.orderedMixedScalarFiniteTailFiberModel t z).tensorPrefixEval probSeq E
        =
      fun x : NonemptyTensorPowerType Ω n =>
        Q.orderedMixedScalarEval probSeq E t z x := by
    funext x
    exact Q.orderedMixedScalarFiniteTailFiberModel_tensorPrefixEval probSeq E t z x
  simpa [η, hleft, hright] using hmain

theorem gaussianMean_avg_abs_orderedMixedScalarEval_noise_propBddEta3_pow_three_le_secondMomentCoeff_rpow
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq i) α)
    (t : ℕ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |(Q.noise (Invariance.MOO.propBddEta3 α)).orderedMixedScalarEval
                probSeq E t z x| ^ (3 : ℕ)))
      ≤
    Q.secondMomentCoeff ^ (3 / 2 : ℝ) := by
  let η := Invariance.MOO.propBddEta3 α
  let prob := FiniteProbabilityMass.tensorPrefixMass probSeq n
  let N := gaussianCoeffTargetDim (n + 1) m
  have hη0 : 0 ≤ η := (Invariance.MOO.propBddEta3_pos hα0).le
  have hηsqrt : η ≤ 1 / Real.sqrt 2 :=
    propBddEta3_le_inv_sqrtTwo_of_nonzeroAtomMassAtLeast
      (probSeq t) hα0 (hatom t)
  have hmixed :=
    FiniteProbabilityMass.gaussian_avg_abs_cube_le_mixed_second_rpow_of_pointwise_fiber_contractions
      prob N
      (fun x z => Q.orderedMixedScalarEval probSeq E t z x)
      (fun x z =>
        (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
          probSeq E t z x)
      (fun x z => (Q.noise η).orderedMixedScalarEval probSeq E t z x)
      ?hfinite ?hmem ?hgaussian ?hsource
  · have hsecond := Q.orderedMixedScalarAbsSecondMoment_eq_secondMomentCoeff probSeq E t
    rw [hsecond] at hmixed
    simpa [η, prob, N] using hmixed
  · intro z
    have htail :
        Invariance.MOO.lpNormReal prob 3
            (fun x : NonemptyTensorPowerType Ω n =>
              (Q.noise η).orderedMixedScalarEval probSeq E t z x)
          ≤
        Invariance.MOO.lpNormReal prob 2
            (fun x : NonemptyTensorPowerType Ω n =>
              (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
                probSeq E t z x) := by
      have hbase :=
        (Q.orderedMixedScalarGaussianHeadNoise η t)
          |>.lpNormReal_three_orderedMixedScalarFiniteTailNoise_eval_le_l2
            probSeq E t z hα0 hatom
      simpa [prob, η, Q.orderedMixedScalarFiniteTailNoise_gaussianHeadNoise_eq_noise η t]
        using hbase
    exact
      FiniteProbabilityMass.avg_abs_pow_three_le_second_rpow_of_lpNormReal_three_le_two
        prob
        (fun x : NonemptyTensorPowerType Ω n =>
          (Q.noise η).orderedMixedScalarEval probSeq E t z x)
        (fun x : NonemptyTensorPowerType Ω n =>
          (Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarEval
            probSeq E t z x)
        htail
  · intro x
    have hmemFiber :=
      ((Q.orderedMixedScalarGaussianHeadNoise η t).orderedMixedScalarGaussianFiberModel
        probSeq E t x).memLp_abs_gaussianTargetEval_sq_three_halves
    convert hmemFiber using 1
    funext z
    rw [← (Q.orderedMixedScalarGaussianHeadNoise η t)
      |>.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t z x]
  · intro x
    simpa [gaussianMean] using
      Q.gaussianMean_abs_orderedMixedScalarGaussianHeadNoise_eval_pow_three_rpow_two_thirds_le
        probSeq E hη0 hηsqrt t x
  · intro x
    have hsourceFiber :=
      (Q.orderedMixedScalarGaussianFiberModel probSeq E t x).integrable_gaussianTargetEval_sq
    convert hsourceFiber using 1
    funext z
    rw [← Q.orderedMixedScalarGaussianFiberModel_gaussianTargetEval probSeq E t z x]
    exact sq_abs ((Q.orderedMixedScalarGaussianFiberModel probSeq E t x).gaussianTargetEval z)

theorem lpNormReal_three_orderedMixedScalarEval_finiteFiber_le_propBddEta3_inv_pow_mul_l2
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    (t : ℕ)
    (z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq i) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) 3
        (fun x : NonemptyTensorPowerType Ω n =>
          Q.orderedMixedScalarEval probSeq E t z x)
      ≤
    (Invariance.MOO.propBddEta3 α)⁻¹ ^ d *
      Invariance.MOO.lpNormReal
        (FiniteProbabilityMass.tensorPrefixMass probSeq n) 2
        (fun x : NonemptyTensorPowerType Ω n =>
          Q.orderedMixedScalarEval probSeq E t z x) := by
  have hmodel :
      (Q.orderedMixedScalarFiniteTailFiberModel t z).supportedDegreeLE d :=
    Q.orderedMixedScalarFiniteTailFiberModel_supportedDegreeLE t z hsupp
  have hmain :=
    (Q.orderedMixedScalarFiniteTailFiberModel t z)
      |>.lpNormReal_three_tensorPrefixEval_le_propBddEta3_inv_pow_mul_l2
        probSeq E hα0 hatom hmodel
  have heval :
      (Q.orderedMixedScalarFiniteTailFiberModel t z).tensorPrefixEval
          probSeq E
        =
      fun x : NonemptyTensorPowerType Ω n =>
        Q.orderedMixedScalarEval probSeq E t z x := by
    funext x
    exact Q.orderedMixedScalarFiniteTailFiberModel_tensorPrefixEval probSeq E t z x
  rw [heval] at hmain
  exact hmain

end MultilinearCoefficientModel

namespace Hypercontractivity

/--
Degree-`d` consequence of a noisy `(2,3)` inequality, at the level of real coefficient vectors.
Suppose `0 < η ≤ 1`, `moment3 (η^deg · a) ≤ (moment2 a)^(3/2)` for all `a`, and `moment2` is the
sum of squares over the support `s`. Then every `c` whose degrees on `s` are at most `d`
satisfies `moment3 c ≤ η^(-3d) (moment2 c)^(3/2)`.
-/
theorem cubicMomentReal_le_of_noisy23
    {ι : Type*} [Fintype ι]
    (s : Finset ι) (deg : ι → ℕ) (d : ℕ)
    (moment3 moment2 : (ι → ℝ) → ℝ)
    (η : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hnoise :
      ∀ a : ι → ℝ,
        moment3 (fun i => (η ^ deg i : ℝ) * a i)
          ≤ (moment2 a) ^ (3 / 2 : ℝ))
    (hdiag :
      ∀ a : ι → ℝ,
        moment2 a = Finset.sum s (fun i => (a i) ^ (2 : ℕ)))
    (c : ι → ℝ)
    (hdeg : ∀ i ∈ s, deg i ≤ d) :
    moment3 c
      ≤
    ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
  let a : ι → ℝ := fun i => (η ^ deg i)⁻¹ * c i
  have hscale : (fun i => (η ^ deg i : ℝ) * a i) = c := by
    funext i
    dsimp [a]
    have hpow_ne : (η ^ deg i : ℝ) ≠ 0 := pow_ne_zero _ (ne_of_gt hη0)
    field_simp [hpow_ne]
  have hηinv_ge_one : 1 ≤ (η⁻¹ : ℝ) := by
    exact (one_le_inv₀ hη0).2 hη1
  have hterm_bound :
      ∀ i ∈ s,
        (a i) ^ (2 : ℕ)
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * (c i) ^ (2 : ℕ) := by
    intro i hi
    have hdeg_le : deg i ≤ d := hdeg i hi
    have hsquare_le :
        (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ))
          ≤
        ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
      calc
        (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ))
            = ((η⁻¹ : ℝ) ^ (2 * deg i : ℕ)) := by
                rw [inv_pow, ← pow_mul, Nat.mul_comm, ← inv_pow]
        _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
              exact pow_le_pow_right₀ hηinv_ge_one (Nat.mul_le_mul_left 2 hdeg_le)
    calc
      (a i) ^ (2 : ℕ)
          = (((η ^ deg i)⁻¹ : ℝ) ^ (2 : ℕ)) * (c i) ^ (2 : ℕ) := by
              dsimp [a]
              ring
      _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * (c i) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hsquare_le (sq_nonneg (c i))
  have hmoment2_nonneg :
      0 ≤ moment2 c := by
    rw [hdiag c]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  have hmoment2_a_le :
      moment2 a
        ≤
      ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by
    rw [hdiag a]
    calc
      Finset.sum s (fun i => (a i) ^ (2 : ℕ))
          ≤
      Finset.sum s (fun i => ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * (c i) ^ (2 : ℕ)) := by
            exact Finset.sum_le_sum fun i hi => hterm_bound i hi
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Finset.sum s (fun i => (c i) ^ (2 : ℕ)) := by
            rw [Finset.mul_sum]
      _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by rw [hdiag c]
  have hmoment2_a_nonneg : 0 ≤ moment2 a := by
    rw [hdiag a]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hpow_eval :
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
        =
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
    have hηinv_nonneg : 0 ≤ (η⁻¹ : ℝ) := inv_nonneg.2 (le_of_lt hη0)
    calc
      ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
          =
      (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ)) *
        (moment2 c) ^ (3 / 2 : ℝ) := by
            rw [Real.mul_rpow (pow_nonneg hηinv_nonneg _) hmoment2_nonneg]
      _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
            congr 1
            calc
              (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ))
                  =
                ((η⁻¹ : ℝ) ^ ((2 * d : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
                    rw [← Real.rpow_natCast]
              _ = (η⁻¹ : ℝ) ^ (((2 * d : ℕ) : ℝ) * (3 / 2 : ℝ)) := by
                    rw [← Real.rpow_mul hηinv_nonneg]
              _ = (η⁻¹ : ℝ) ^ ((3 * d : ℕ) : ℝ) := by
                    congr 1
                    norm_num [Nat.cast_mul]
                    ring
              _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) := by
                    rw [Real.rpow_natCast]
  calc
    moment3 c
        = moment3 (fun i => (η ^ deg i : ℝ) * a i) := by rw [hscale]
    _ ≤ (moment2 a) ^ (3 / 2 : ℝ) := hnoise a
    _ ≤ ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ)) := by
          exact Real.rpow_le_rpow hmoment2_a_nonneg hmoment2_a_le (by positivity)
    _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hpow_eval

/--
The case `η = propBddEta3 α` of `cubicMomentReal_le_of_noisy23`: the constant `η^(-3d)` equals
`propBddCjAlphaFactor α d`.
-/
theorem cubicMomentReal_le_propBddCjAlphaFactor_of_propBdd_noisy23
    {ι : Type*} [Fintype ι]
    (s : Finset ι) (deg : ι → ℕ) (d : ℕ)
    (moment3 moment2 : (ι → ℝ) → ℝ)
    {α : ℝ}
    (hα0 : 0 < α)
    (hη1 : Invariance.MOO.propBddEta3 α ≤ 1)
    (hnoise :
      ∀ a : ι → ℝ,
        moment3 (fun i => (Invariance.MOO.propBddEta3 α ^ deg i : ℝ) * a i)
          ≤ (moment2 a) ^ (3 / 2 : ℝ))
    (hdiag :
      ∀ a : ι → ℝ,
        moment2 a = Finset.sum s (fun i => (a i) ^ (2 : ℕ)))
    (c : ι → ℝ)
    (hdeg : ∀ i ∈ s, deg i ≤ d) :
    moment3 c
      ≤
    propBddCjAlphaFactor α d * (moment2 c) ^ (3 / 2 : ℝ) := by
  let η := Invariance.MOO.propBddEta3 α
  have hη0 : 0 < η := Invariance.MOO.propBddEta3_pos hα0
  have hbase :=
    cubicMomentReal_le_of_noisy23
      s deg d moment3 moment2 η hη0 hη1 hnoise hdiag c hdeg
  have hconst :
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) = propBddCjAlphaFactor α d := by
    calc
      ((η⁻¹ : ℝ) ^ (3 * d : ℕ))
          = 1 / η ^ (3 * d) := by
              rw [one_div, inv_pow]
      _ = propBddCjAlphaFactor α d := by
              simpa [η] using inv_propBddEta3_pow_eq_alphaFactor hα0 d
  simpa [hconst] using hbase

end Hypercontractivity

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- Third-moment bound for the ordered mixed evaluation at step `t` of a coefficient model `Q` of
degree at most `d`, when all finite spaces have nonzero atom masses at least `α > 0`:
`E_z E_x |Q|³ ≤ propBddCjAlphaFactor α d · (∑_σ Q_σ²)^(3/2)`. -/
theorem gaussianMean_avg_abs_orderedMixedScalarEval_pow_three_le_propBddCjAlphaFactor_secondMomentCoeff
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (probSeq i) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq i) α)
    (t : ℕ) {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |Q.orderedMixedScalarEval probSeq E t z x| ^ (3 : ℕ)))
      ≤
    propBddCjAlphaFactor α d * Q.secondMomentCoeff ^ (3 / 2 : ℝ) := by
  classical
  let η := Invariance.MOO.propBddEta3 α
  let supportSet : Finset (MultiIndex (n + 1) m) :=
    Finset.univ.filter fun σ => Q.degree σ ≤ d
  let model : (MultiIndex (n + 1) m → ℝ) → MultilinearCoefficientModel (n + 1) m :=
    fun a => { coeff := fun σ => if Q.degree σ ≤ d then a σ else 0 }
  let moment3 : (MultiIndex (n + 1) m → ℝ) → ℝ :=
    fun a =>
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          (FiniteProbabilityMass.tensorPrefixMass probSeq n).avg
            (fun x : NonemptyTensorPowerType Ω n =>
              |(model a).orderedMixedScalarEval probSeq E t z x| ^ (3 : ℕ)))
  let moment2 : (MultiIndex (n + 1) m → ℝ) → ℝ :=
    fun a => (model a).secondMomentCoeff
  have hη1 : η ≤ 1 :=
    Invariance.MOO.propBddEta3_le_one_of_nonzeroAtomMassAtLeast
      (probSeq t) hα0 (hatom t)
  have hnoise :
      ∀ a : MultiIndex (n + 1) m → ℝ,
        moment3 (fun σ => (η ^ Q.degree σ : ℝ) * a σ)
          ≤ (moment2 a) ^ (3 / 2 : ℝ) := by
    intro a
    have hmodel_noise :
        model (fun σ => (η ^ Q.degree σ : ℝ) * a σ) = (model a).noise η := by
      apply ext_coeff
      intro σ
      have hdeg_model : (model a).degree σ = Q.degree σ := rfl
      by_cases hσ : Q.degree σ ≤ d
      · simp [model, noise, hσ, hdeg_model]
      · simp [model, noise, hσ]
    have hbase :=
      (model a)
        |>.gaussianMean_avg_abs_orderedMixedScalarEval_noise_propBddEta3_pow_three_le_secondMomentCoeff_rpow
          probSeq E hα0 hatom t
    simpa [moment3, moment2, η, hmodel_noise] using hbase
  have hdiag :
      ∀ a : MultiIndex (n + 1) m → ℝ,
        moment2 a = Finset.sum supportSet (fun σ => (a σ) ^ (2 : ℕ)) := by
    intro a
    dsimp [moment2, supportSet, model]
    unfold secondMomentCoeff coeffSq
    calc
      ∑ σ : MultiIndex (n + 1) m,
          (if Q.degree σ ≤ d then a σ else 0) ^ (2 : ℕ)
          =
        ∑ σ : MultiIndex (n + 1) m,
          if Q.degree σ ≤ d then (a σ) ^ (2 : ℕ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          by_cases hσ : Q.degree σ ≤ d <;> simp [hσ]
      _ =
        ∑ σ ∈ Finset.univ.filter (fun σ => Q.degree σ ≤ d),
          (a σ) ^ (2 : ℕ) := by
          rw [Finset.sum_filter]
  have hdeg :
      ∀ σ ∈ supportSet, Q.degree σ ≤ d := by
    intro σ hσ
    simpa [supportSet] using hσ
  have hmodelQ : model Q.coeff = Q := by
    apply ext_coeff
    intro σ
    by_cases hσ : Q.degree σ ≤ d
    · simp [model, hσ]
    · have hzero : Q.coeff σ = 0 := hsupp σ (Nat.lt_of_not_ge hσ)
      simp [model, hσ, hzero]
  have hbase :=
    Mossel.Hypercontractivity.cubicMomentReal_le_propBddCjAlphaFactor_of_propBdd_noisy23
      supportSet (fun σ : MultiIndex (n + 1) m => Q.degree σ) d
      moment3 moment2 hα0 hη1 hnoise hdiag Q.coeff hdeg
  simpa [moment3, moment2, hmodelQ] using hbase

theorem orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_activeSecond_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Q.orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.orderedMixedScalarActiveSecondMoment probSeq E i) ^ (3 / 2 : ℝ) := by
  have hsuppActive : (Q.coordinateActivePart i).supportedDegreeLE d :=
    Q.coordinateActivePart_supportedDegreeLE i hsupp
  have hbase :=
    (Q.coordinateActivePart i)
      |>.gaussianMean_avg_abs_orderedMixedScalarEval_pow_three_le_propBddCjAlphaFactor_secondMomentCoeff
        probSeq E hα0 hatom (i : ℕ) hsuppActive
  have hsecond :
      (Q.coordinateActivePart i).secondMomentCoeff =
        Q.orderedMixedScalarActiveSecondMoment probSeq E i := by
    rw [secondMomentCoeff_coordinateActivePart_eq_influence]
    rw [Q.orderedMixedScalarActiveSecondMoment_eq_influence probSeq E i]
  simpa [orderedMixedScalarActiveMoment3, hsecond] using hbase

/-- For `Q` of degree at most `d`, the third moment of the part of the ordered mixed evaluation
active in coordinate `i` is at most `propBddCjAlphaFactor α d · I_i √I_i`, where `I_i` is the
degree-`d` influence of coordinate `i`. -/
theorem orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    Q.orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  have hmixed :=
    Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_activeSecond_hypercontractive
      probSeq E i hα0 hatom hsupp
  exact
    Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_of_supportedDegreeLE
      probSeq E i α hsupp hmixed

theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_le_propBddCjAlphaFactor_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            (Q.orderedMixedScalarStepCoeff probSeq E i) z)
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  rw [Q.mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    probSeq E i]
  exact
    Q.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_hypercontractive
      probSeq E i hα0 hatom hsupp

theorem orderedMixedScalarActiveMoment3_lowDegreePart_le_propBddCjAlphaFactor_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    (d : ℕ) :
    (Q.lowDegreePart d).orderedMixedScalarActiveMoment3 probSeq E i
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  have hbase :=
    (Q.lowDegreePart d)
      |>.orderedMixedScalarActiveMoment3_le_propBddCjAlphaFactor_hypercontractive
        probSeq E i hα0 hatom (Q.lowDegreePart_supportedDegreeLE d)
  rwa [Q.lowDegreeInfluence_lowDegreePart_eq d i] at hbase

/-- For the degree-`≤ d` part of any coefficient model `Q`, the Gaussian mean of the finite-side
cubic term `mixedFiniteGaussianSourceCubic` of the ordered mixed step `i` is at most
`propBddCjAlphaFactor α d · I_i √I_i`, where `I_i` is the degree-`d` influence of `Q` at
coordinate `i`. -/
theorem mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_lowDegreePart_le_propBddCjAlphaFactor_hypercontractive
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (i : Fin (n + 1)) {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probSeq t) α)
    (d : ℕ) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          FiniteProbabilityMass.mixedFiniteGaussianSourceCubic
            (FiniteProbabilityMass.tensorPrefixMass probSeq n)
            (probSeq i) (E i)
            ((Q.lowDegreePart d).orderedMixedScalarStepCoeff probSeq E i) z)
      ≤
    propBddCjAlphaFactor α d *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  rw [(Q.lowDegreePart d).mixedFiniteGaussianSourceCubic_orderedMixedScalarStep_eq_activeMoment3
    probSeq E i]
  exact
    Q.orderedMixedScalarActiveMoment3_lowDegreePart_le_propBddCjAlphaFactor_hypercontractive
      probSeq E i hα0 hatom d

end MultilinearCoefficientModel

end

end Invariance.Mossel
