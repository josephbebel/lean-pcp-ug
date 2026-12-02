import Slice.SymmetricGroup.PBiased.Lift
import Boolean.PBiased.Hypercontractivity
import Boolean.PBiased.CubeTensorization
import Invariance.MOO.Bernoulli
import Boolean.Cube.Parseval
import Boolean.Noise.ConditionalExpectation
import Boolean.Hypercontractivity.Bonami

/-!
# The one-coordinate replacement step and Fourier derivatives of Keevash–Lifshitz–Long–Minzer

The local fourth-moment statement quoted in §6 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group* (Theorem 6.9), uses a normalization that does not
match the orthonormal `p`-biased characters used here.  The replacement argument of
Keevash–Lifshitz–Long–Minzer (KLLM, arXiv:1906.05568, §3) instead uses the Fourier derivative

`D_S g = ∑_{T ⊇ S} ĝ(T) χ_{T \ S}`

and the rescaled influence `σ^(-2|S|) ‖D_S g‖₂²`, where `σ² = p(1-p)`.  This file proves the
one-coordinate replacement inequality of KLLM Lemma 3.1 (the scalar moment bound
`kllm_scalar_replacement_moment_bound` and its form with the remaining coordinates kept,
`kllm_head_switch_moment_bound`), Parseval for the derivative `kllmFourierDerivative`, the uniform
fourth-moment bound of KLLM Proposition 3.3, and the comparison of the weights in KLLM Theorem 3.4.
The un-noised bound with weights `(3p)^|S|` is false and is not stated.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators


open Boolean.PBiasedHypercontractivity
open Boolean.PBiasedCubeTensorization
open Boolean.FriedgutApproximation
open Invariance.MOO
open Invariance.MOO

noncomputable section

open Gaussian
open Probability Boolean.MultilinearPoly Boolean

/-! ### The one-coordinate KLLM replacement -/

/-- The fourth moment of the normalized p-biased coordinate. -/
def kllmLambda (p : ℝ) : ℝ :=
  ((1 - p) ^ (3 : ℕ) + p ^ (3 : ℕ)) / (p * (1 - p))

/-- KLLM's fourth-moment parameter is bounded by the inverse coordinate variance. -/
theorem kllmLambda_le_inv_variance
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    kllmLambda p ≤ (p * (1 - p))⁻¹ := by
  unfold kllmLambda
  have hden : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hnum : (1 - p) ^ (3 : ℕ) + p ^ (3 : ℕ) ≤ 1 := by
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]
  calc
    ((1 - p) ^ (3 : ℕ) + p ^ (3 : ℕ)) / (p * (1 - p)) ≤
        1 / (p * (1 - p)) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = (p * (1 - p))⁻¹ := by rw [one_div]

/--
The scalar inequality used after conditioning in KLLM Lemma 3.1: if `χ_p` has mean `0`, second
moment `1` and fourth moment `λ` under `massP`, and `χ_u` has mean `0`, second moment `1`, third
moment `0` and fourth moment `1` under `massQ`, then
`E_p[(ρ d χ_p + e)⁴] ≤ E_u[(2ρ d χ_u + e)⁴] + 3λ (ρ d)⁴`.

The two masses and coordinates are kept abstract; the hypotheses are exactly the moments used by
the paper's one-coordinate calculation.
-/
theorem kllm_scalar_replacement_moment_bound
    {massP massQ : FiniteProbabilityMass Bool} {χp χu : Bool → ℝ}
    {lam ρ d e : ℝ}
    (hmeanp : massP.avg χp = 0)
    (hsecondp : massP.secondMoment χp = 1)
    (hfourthp : massP.avg (fun b => χp b ^ (4 : ℕ)) = lam)
    (hmeanu : massQ.avg χu = 0)
    (hsecondu : massQ.secondMoment χu = 1)
    (hthirdu : massQ.avg (fun b => χu b ^ (3 : ℕ)) = 0)
    (hfourthu : massQ.avg (fun b => χu b ^ (4 : ℕ)) = 1) :
    massP.avg (fun b => (ρ * d * χp b + e) ^ (4 : ℕ)) ≤
      massQ.avg (fun b => (2 * ρ * d * χu b + e) ^ (4 : ℕ)) +
        3 * lam * (ρ * d) ^ (4 : ℕ) := by
  have havg_mul_const (R : FiniteProbabilityMass Bool) (c : ℝ) (f : Bool → ℝ) :
      R.avg (fun b => c * f b) = c * R.avg f := by
    unfold FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have hthird_abs :
      |massP.avg (fun b => χp b ^ (3 : ℕ))| ≤ Real.sqrt lam := by
    have hcs :=
      massP.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        (fun b => χp b) (fun b => χp b ^ (2 : ℕ))
    have hsecond_sq :
        massP.secondMoment (fun b => χp b ^ (2 : ℕ)) = lam := by
      calc
        massP.secondMoment (fun b => χp b ^ (2 : ℕ)) =
            massP.avg (fun b => χp b ^ (4 : ℕ)) := by
          unfold FiniteProbabilityMass.secondMoment
          apply congrArg (fun f => massP.avg f)
          funext b
          ring
        _ = lam := hfourthp
    have hleft :
        massP.avg (fun b => χp b * χp b ^ (2 : ℕ)) =
          massP.avg (fun b => χp b ^ (3 : ℕ)) := by
      apply congrArg (fun f => massP.avg f)
      funext b
      ring
    rw [hleft, hsecondp, hsecond_sq] at hcs
    simpa using hcs
  have hlam : 0 ≤ lam := by
    have hnonneg : 0 ≤ massP.avg (fun b => χp b ^ (4 : ℕ)) := by
      apply massP.avg_nonneg
      intro b
      positivity
    linarith [hfourthp]
  have hsecondp' : massP.avg (fun b => χp b ^ (2 : ℕ)) = 1 := by
    simpa [FiniteProbabilityMass.secondMoment] using hsecondp
  have hsecondu' : massQ.avg (fun b => χu b ^ (2 : ℕ)) = 1 := by
    simpa [FiniteProbabilityMass.secondMoment] using hsecondu
  have hthird_upper : massP.avg (fun b => χp b ^ (3 : ℕ)) ≤ Real.sqrt lam :=
    le_trans (le_abs_self _) hthird_abs
  have hthird_lower : -Real.sqrt lam ≤ massP.avg (fun b => χp b ^ (3 : ℕ)) := by
    have := neg_le_of_abs_le hthird_abs
    linarith
  have hleft_expand :
      massP.avg (fun b => (ρ * d * χp b + e) ^ (4 : ℕ)) =
        lam * (ρ * d) ^ (4 : ℕ) +
          4 * e * (ρ * d) ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) +
            6 * e ^ (2 : ℕ) * (ρ * d) ^ (2 : ℕ) + e ^ (4 : ℕ) := by
    let a : ℝ := ρ * d
    have hpoly : ∀ b : Bool,
        (a * χp b + e) ^ (4 : ℕ) =
          a ^ (4 : ℕ) * χp b ^ (4 : ℕ) +
            4 * e * a ^ (3 : ℕ) * χp b ^ (3 : ℕ) +
              6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χp b ^ (2 : ℕ) +
                4 * a * e ^ (3 : ℕ) * χp b + e ^ (4 : ℕ) := by
      intro b
      ring
    calc
      massP.avg (fun b => (ρ * d * χp b + e) ^ (4 : ℕ)) =
          massP.avg (fun b =>
            a ^ (4 : ℕ) * χp b ^ (4 : ℕ) +
              4 * e * a ^ (3 : ℕ) * χp b ^ (3 : ℕ) +
                6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χp b ^ (2 : ℕ) +
                  4 * a * e ^ (3 : ℕ) * χp b + e ^ (4 : ℕ)) := by
        apply congrArg (fun f => massP.avg f)
        funext b
        simpa [a] using hpoly b
      _ = massP.avg (fun b => a ^ (4 : ℕ) * χp b ^ (4 : ℕ)) +
            massP.avg (fun b => 4 * e * a ^ (3 : ℕ) * χp b ^ (3 : ℕ)) +
              massP.avg (fun b => 6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χp b ^ (2 : ℕ)) +
                massP.avg (fun b => 4 * a * e ^ (3 : ℕ) * χp b) +
                  massP.avg (fun _ : Bool => e ^ (4 : ℕ)) := by
        rw [massP.avg_add, massP.avg_add, massP.avg_add, massP.avg_add]
      _ = lam * a ^ (4 : ℕ) +
            4 * e * a ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) +
              6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) + e ^ (4 : ℕ) := by
        rw [havg_mul_const, hfourthp, havg_mul_const, havg_mul_const,
          hsecondp', havg_mul_const, hmeanp,
          FiniteProbabilityMass.avg_const]
        ring
      _ = lam * (ρ * d) ^ (4 : ℕ) +
            4 * e * (ρ * d) ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) +
              6 * e ^ (2 : ℕ) * (ρ * d) ^ (2 : ℕ) + e ^ (4 : ℕ) := by
        simp [a]
  have hright_expand :
      massQ.avg (fun b => (2 * ρ * d * χu b + e) ^ (4 : ℕ)) =
        (2 * ρ * d) ^ (4 : ℕ) +
          6 * e ^ (2 : ℕ) * (2 * ρ * d) ^ (2 : ℕ) + e ^ (4 : ℕ) := by
    let a : ℝ := 2 * ρ * d
    have hpoly : ∀ b : Bool,
        (a * χu b + e) ^ (4 : ℕ) =
          a ^ (4 : ℕ) * χu b ^ (4 : ℕ) +
            4 * e * a ^ (3 : ℕ) * χu b ^ (3 : ℕ) +
              6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χu b ^ (2 : ℕ) +
                4 * a * e ^ (3 : ℕ) * χu b + e ^ (4 : ℕ) := by
      intro b
      ring
    calc
      massQ.avg (fun b => (2 * ρ * d * χu b + e) ^ (4 : ℕ)) =
          massQ.avg (fun b =>
            a ^ (4 : ℕ) * χu b ^ (4 : ℕ) +
              4 * e * a ^ (3 : ℕ) * χu b ^ (3 : ℕ) +
                6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χu b ^ (2 : ℕ) +
                  4 * a * e ^ (3 : ℕ) * χu b + e ^ (4 : ℕ)) := by
        apply congrArg (fun f => massQ.avg f)
        funext b
        simpa [a] using hpoly b
      _ = massQ.avg (fun b => a ^ (4 : ℕ) * χu b ^ (4 : ℕ)) +
            massQ.avg (fun b => 4 * e * a ^ (3 : ℕ) * χu b ^ (3 : ℕ)) +
              massQ.avg (fun b => 6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) * χu b ^ (2 : ℕ)) +
                massQ.avg (fun b => 4 * a * e ^ (3 : ℕ) * χu b) +
                  massQ.avg (fun _ : Bool => e ^ (4 : ℕ)) := by
        rw [massQ.avg_add, massQ.avg_add, massQ.avg_add, massQ.avg_add]
      _ = a ^ (4 : ℕ) + 6 * e ^ (2 : ℕ) * a ^ (2 : ℕ) + e ^ (4 : ℕ) := by
        rw [havg_mul_const, hfourthu, havg_mul_const, hthirdu,
          havg_mul_const, hsecondu', havg_mul_const, hmeanu,
          FiniteProbabilityMass.avg_const]
        ring
      _ = (2 * ρ * d) ^ (4 : ℕ) +
            6 * e ^ (2 : ℕ) * (2 * ρ * d) ^ (2 : ℕ) + e ^ (4 : ℕ) := by
        simp [a]
  rw [hleft_expand, hright_expand]
  have hcross :
      4 * e * (ρ * d) ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) ≤
        2 * lam * (ρ * d) ^ (4 : ℕ) + 2 * (ρ * d * e) ^ (2 : ℕ) := by
    have ham (u v : ℝ) : 4 * u * v ≤ 2 * u ^ (2 : ℕ) + 2 * v ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (u - v)]
    have hsqrt_sq : (Real.sqrt lam) ^ (2 : ℕ) = lam := Real.sq_sqrt hlam
    by_cases hcoef : 0 ≤ 4 * e * (ρ * d) ^ (3 : ℕ)
    · have hmul := mul_le_mul_of_nonneg_left hthird_upper hcoef
      calc
        4 * e * (ρ * d) ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) ≤
            4 * e * (ρ * d) ^ (3 : ℕ) * Real.sqrt lam := hmul
        _ = 4 * (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) * (ρ * d * e) := by ring
        _ ≤ 2 * (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) ^ (2 : ℕ) +
              2 * (ρ * d * e) ^ (2 : ℕ) := ham _ _
        _ = 2 * lam * (ρ * d) ^ (4 : ℕ) + 2 * (ρ * d * e) ^ (2 : ℕ) := by
          rw [show (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) ^ (2 : ℕ) =
            (Real.sqrt lam) ^ (2 : ℕ) * (ρ * d) ^ (4 : ℕ) by ring, hsqrt_sq]
          ring
    · have hcoef' : 4 * e * (ρ * d) ^ (3 : ℕ) ≤ 0 := by
        exact le_of_lt (lt_of_not_ge hcoef)
      have hmul := mul_le_mul_of_nonpos_left hthird_lower hcoef'
      calc
        4 * e * (ρ * d) ^ (3 : ℕ) * massP.avg (fun b => χp b ^ (3 : ℕ)) ≤
            4 * e * (ρ * d) ^ (3 : ℕ) * (-Real.sqrt lam) := hmul
        _ = 4 * (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) * (-(ρ * d * e)) := by ring
        _ ≤ 2 * (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) ^ (2 : ℕ) +
              2 * (-(ρ * d * e)) ^ (2 : ℕ) := ham _ _
        _ = 2 * lam * (ρ * d) ^ (4 : ℕ) + 2 * (ρ * d * e) ^ (2 : ℕ) := by
          rw [show (Real.sqrt lam * (ρ * d) ^ (2 : ℕ)) ^ (2 : ℕ) =
            (Real.sqrt lam) ^ (2 : ℕ) * (ρ * d) ^ (4 : ℕ) by ring, hsqrt_sq]
          ring
  nlinarith [sq_nonneg ((ρ * d) ^ (2 : ℕ)), sq_nonneg (ρ * d * e)]

/-- `kllm_scalar_replacement_moment_bound` for the normalized `p`-biased coordinate against a
uniform `±1` coordinate, with `λ = kllmLambda p`. -/
theorem kllm_pBiased_scalar_replacement_moment_bound
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ρ d e : ℝ} :
    (pBiasedBoolMass p hp0.le hp1.le).avg
        (fun b =>
          (ρ * d * pBiasedNormalizedCenteredBool p b + e) ^ (4 : ℕ)) ≤
      uniformBoolMass.avg
          (fun b => (2 * ρ * d * rademacher b + e) ^ (4 : ℕ)) +
        3 * kllmLambda p * (ρ * d) ^ (4 : ℕ) := by
  apply kllm_scalar_replacement_moment_bound
  · exact pBiasedNormalizedCenteredBool_mean p hp0 hp1
  · exact pBiasedNormalizedCenteredBool_secondMoment p hp0 hp1
  · rw [pBiasedBoolMass_avg]
    simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool]
    unfold kllmLambda
    have hprod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hsqrt : Real.sqrt (p * (1 - p)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hprod
    have hsq : Real.sqrt (p * (1 - p)) ^ (2 : ℕ) = p * (1 - p) :=
      Real.sq_sqrt hprod.le
    have hfour : Real.sqrt (p * (1 - p)) ^ (4 : ℕ) =
        (p * (1 - p)) ^ (2 : ℕ) := by
      rw [show Real.sqrt (p * (1 - p)) ^ (4 : ℕ) =
        (Real.sqrt (p * (1 - p)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring, hsq]
    field_simp [hsqrt, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
    rw [hfour]
    ring
  · rw [uniformBoolMass_avg]
    norm_num [rademacher]
  · exact uniformBoolMass_secondMoment_rademacher
  · rw [uniformBoolMass_avg]
    norm_num [rademacher]
  · rw [uniformBoolMass_avg]
    norm_num [rademacher]

/-! The scalar replacement after conditioning on all other coordinates. -/

/-- `kllm_scalar_replacement_moment_bound` with `d` and `e` depending on the remaining
coordinates `z`, averaged over `z`. -/
theorem kllm_conditioned_scalar_replacement_moment_bound
    {Ω : Type*} [Fintype Ω]
    (massR : FiniteProbabilityMass Ω)
    {massP massQ : FiniteProbabilityMass Bool} {χp χu : Bool → ℝ}
    {lam ρ : ℝ}
    (hmeanp : massP.avg χp = 0)
    (hsecondp : massP.secondMoment χp = 1)
    (hfourthp : massP.avg (fun b => χp b ^ (4 : ℕ)) = lam)
    (hmeanu : massQ.avg χu = 0)
    (hsecondu : massQ.secondMoment χu = 1)
    (hthirdu : massQ.avg (fun b => χu b ^ (3 : ℕ)) = 0)
    (hfourthu : massQ.avg (fun b => χu b ^ (4 : ℕ)) = 1)
    (d e : Ω → ℝ) :
    massR.avg (fun z =>
      massP.avg (fun b => (ρ * d z * χp b + e z) ^ (4 : ℕ))) ≤
      massR.avg (fun z =>
        massQ.avg (fun b => (2 * ρ * d z * χu b + e z) ^ (4 : ℕ)) +
          3 * lam * (ρ * d z) ^ (4 : ℕ)) := by
  apply massR.avg_le_of_pointwise
  intro z
  exact kllm_scalar_replacement_moment_bound
    hmeanp hsecondp hfourthp hmeanu hsecondu hthirdu hfourthu

/-! ### KLLM's head/tail hybrid step -/

/-- The function `x ↦ χ_p(x₀) · g(x_tail) + h(x_tail)` on `n + 1` coordinates, where `χ_p` is the
normalized `p`-biased coordinate. -/
def kllmPHeadSplit {n : ℕ} (p : ℝ)
    (g h : (Fin n → Bool) → ℝ) : (Fin (n + 1) → Bool) → ℝ :=
  fun x => pBiasedNormalizedCenteredBool p (x 0) * g (Fin.tail x) + h (Fin.tail x)

/-- The function `x ↦ r(x₀) · g(x_tail) + h(x_tail)` on `n + 1` coordinates, where `r` is the
uniform `±1` coordinate (`rademacher`). -/
def kllmUniformHeadSplit {n : ℕ}
    (g h : (Fin n → Bool) → ℝ) : (Fin (n + 1) → Bool) → ℝ :=
  fun x => rademacher (x 0) * g (Fin.tail x) + h (Fin.tail x)

/-- Fourier noise preserves an affine combination of two tail functions. -/
lemma kllm_biasedNoiseOperator_affine
    {n : ℕ} (p ρ a : ℝ) (g h : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    biasedNoiseOperator n p ρ (fun x => a * g x + h x) y =
      a * biasedNoiseOperator n p ρ g y + biasedNoiseOperator n p ρ h y := by
  unfold biasedNoiseOperator
  simp_rw [cubeFourierCoeff_add, cubeFourierCoeff_smul]
  calc
    (∑ S : Finset (Fin n),
        ρ ^ S.card * (a * cubeFourierCoeff n p g S +
          cubeFourierCoeff n p h S) * cubeCharacter n p S y) =
        ∑ S : Finset (Fin n),
          (a * (ρ ^ S.card * cubeFourierCoeff n p g S * cubeCharacter n p S y) +
            ρ ^ S.card * cubeFourierCoeff n p h S * cubeCharacter n p S y) := by
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = a * (∑ S : Finset (Fin n),
          ρ ^ S.card * cubeFourierCoeff n p g S * cubeCharacter n p S y) +
        ∑ S : Finset (Fin n),
          ρ ^ S.card * cubeFourierCoeff n p h S * cubeCharacter n p S y := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Tail noise acts on the two components of the p-biased head split separately. -/
lemma kllm_pBiasedTailNoiseOperator_headSplit
    {n : ℕ} (p ρ : ℝ) (g h : (Fin n → Bool) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    pBiasedTailNoiseOperator n p ρ (kllmPHeadSplit p g h) (Fin.cons b y) =
      pBiasedNormalizedCenteredBool p b * biasedNoiseOperator n p ρ g y +
        biasedNoiseOperator n p ρ h y := by
  unfold pBiasedTailNoiseOperator
  simp only [Fin.cons_zero, Fin.tail_cons]
  change biasedNoiseOperator n p ρ
      (fun z => pBiasedNormalizedCenteredBool p b * g z + h z) y = _
  exact kllm_biasedNoiseOperator_affine p ρ
    (pBiasedNormalizedCenteredBool p b) g h y

/-- The `p`-biased noise on the first coordinate maps `kllmPHeadSplit p g h` at `(b, y)` to
`ρ g(y) χ_p(b) + h(y)`, the scalar of KLLM Lemma 3.1. -/
lemma kllm_pBiasedHeadNoiseOperator_headSplit
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g h : (Fin n → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    pBiasedHeadNoiseOperator n p hp0.le hp1.le ρ
        (kllmPHeadSplit p g h) (Fin.cons b y) =
      ρ * g y * pBiasedNormalizedCenteredBool p b + h y := by
  have havg_const_mul (c : ℝ) (f : Bool → ℝ) :
      (pBiasedBoolMass p hp0.le hp1.le).avg (fun z => c * f z) =
        c * (pBiasedBoolMass p hp0.le hp1.le).avg f := by
    unfold FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  have hmean :
      (pBiasedBoolMass p hp0.le hp1.le).avg
          (pBiasedNormalizedCenteredBool p) = 0 :=
    pBiasedNormalizedCenteredBool_mean p hp0 hp1
  have hsecond :
      (pBiasedBoolMass p hp0.le hp1.le).avg
          (fun z => pBiasedNormalizedCenteredBool p z ^ (2 : ℕ)) = 1 := by
    simpa [FiniteProbabilityMass.secondMoment] using
      (pBiasedNormalizedCenteredBool_secondMoment p hp0 hp1)
  rw [pBiasedHeadNoiseOperator_eq_affine (q := p) hp0 hp1]
  simp only [Fin.cons_zero, Fin.tail_cons, kllmPHeadSplit]
  have hfirst :
      (pBiasedBoolMass p hp0.le hp1.le).avg
          (fun c => pBiasedNormalizedCenteredBool p c * g y + h y) = h y := by
    rw [FiniteProbabilityMass.avg_add]
    rw [show (fun c : Bool => pBiasedNormalizedCenteredBool p c * g y) =
      (fun c => g y * pBiasedNormalizedCenteredBool p c) by
        funext c
        ring]
    rw [havg_const_mul, hmean, FiniteProbabilityMass.avg_const]
    ring
  have hsecond_term :
      (pBiasedBoolMass p hp0.le hp1.le).avg
          (fun c =>
            (pBiasedNormalizedCenteredBool p c * g y + h y) *
              pBiasedNormalizedCenteredBool p c) = g y := by
    calc
      (pBiasedBoolMass p hp0.le hp1.le).avg
          (fun c =>
            (pBiasedNormalizedCenteredBool p c * g y + h y) *
              pBiasedNormalizedCenteredBool p c) =
          (pBiasedBoolMass p hp0.le hp1.le).avg
            (fun c => g y * pBiasedNormalizedCenteredBool p c ^ (2 : ℕ)) +
            (pBiasedBoolMass p hp0.le hp1.le).avg
              (fun c => h y * pBiasedNormalizedCenteredBool p c) := by
        rw [show (fun c : Bool =>
          (pBiasedNormalizedCenteredBool p c * g y + h y) *
            pBiasedNormalizedCenteredBool p c) =
          (fun c => g y * pBiasedNormalizedCenteredBool p c ^ (2 : ℕ) +
            h y * pBiasedNormalizedCenteredBool p c) by
              funext c
              ring]
        rw [FiniteProbabilityMass.avg_add]
      _ = g y *
            (pBiasedBoolMass p hp0.le hp1.le).avg
              (fun c => pBiasedNormalizedCenteredBool p c ^ (2 : ℕ)) +
          h y * (pBiasedBoolMass p hp0.le hp1.le).avg
            (pBiasedNormalizedCenteredBool p) := by
        rw [havg_const_mul, havg_const_mul]
      _ = g y := by rw [hsecond, hmean]; ring
  rw [hfirst, hsecond_term]
  ring

/-- Applying the tail and then the head `p`-biased noise operators to `kllmPHeadSplit p g h` gives,
at `(b, y)`, `ρ (T_ρ g)(y) χ_p(b) + (T_ρ h)(y)`. -/
lemma kllm_pBiasedHeadTailNoiseOperator_headSplit
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g h : (Fin n → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    pBiasedHeadNoiseOperator n p hp0.le hp1.le ρ
        (pBiasedTailNoiseOperator n p ρ (kllmPHeadSplit p g h))
        (Fin.cons b y) =
      ρ * biasedNoiseOperator n p ρ g y *
          pBiasedNormalizedCenteredBool p b +
        biasedNoiseOperator n p ρ h y := by
  have htail :
      pBiasedTailNoiseOperator n p ρ (kllmPHeadSplit p g h) =
        kllmPHeadSplit p (biasedNoiseOperator n p ρ g)
          (biasedNoiseOperator n p ρ h) := by
    funext x
    simpa [kllmPHeadSplit] using
      (kllm_pBiasedTailNoiseOperator_headSplit p ρ g h (x 0) (Fin.tail x))
  rw [htail]
  exact kllm_pBiasedHeadNoiseOperator_headSplit hp0 hp1
    (biasedNoiseOperator n p ρ g) (biasedNoiseOperator n p ρ h) b y

/-- The uniform noise `T_{2ρ}` on the first coordinate maps `kllmUniformHeadSplit g h` at `(b, y)`
to `2ρ g(y) r(b) + h(y)`. -/
lemma kllm_uniformHeadNoiseOperator_headSplit
    {n : ℕ} (ρ : ℝ) (g h : (Fin n → Bool) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    Cube.Tρ_coord (2 * ρ) (0 : Fin (n + 1))
        (kllmUniformHeadSplit g h) (Fin.cons b y) =
      2 * ρ * g y * rademacher b + h y := by
  unfold Cube.Tρ_coord kllmUniformHeadSplit
  cases b <;> simp [Cube.flipAt, rademacher] <;> ring

/-- KLLM Lemma 3.1, the one-coordinate replacement: for `f = χ_p(x₀) g + h`, the `p`-biased fourth
moment of the noised `f` is at most the average over the remaining coordinates `y` of the fourth
moment of `T_{2ρ}` applied, in the first coordinate only, to the uniform split of `T_ρ g, T_ρ h`,
plus `3 λ_p (ρ T_ρ g(y))⁴`. -/
theorem kllm_head_switch_moment_bound
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g h : (Fin n → Bool) → ℝ) :
    (pBiasedCubeMass (n + 1) p hp0.le hp1.le).avg
        (fun x =>
          (pBiasedHeadNoiseOperator n p hp0.le hp1.le ρ
            (pBiasedTailNoiseOperator n p ρ (kllmPHeadSplit p g h)) x) ^ (4 : ℕ)) ≤
      (pBiasedCubeMass n p hp0.le hp1.le).avg
        (fun y =>
          uniformBoolMass.avg
              (fun b =>
                (Cube.Tρ_coord (2 * ρ) (0 : Fin (n + 1))
                  (kllmUniformHeadSplit
                    (biasedNoiseOperator n p ρ g)
                    (biasedNoiseOperator n p ρ h)) (Fin.cons b y)) ^ (4 : ℕ)) +
            3 * kllmLambda p *
              (ρ * biasedNoiseOperator n p ρ g y) ^ (4 : ℕ)) := by
  rw [pBiasedCubeMass_succ_avg_eq_head_tail p hp0.le hp1.le]
  rw [pBiasedCubeMass_head_tail_avg_swap]
  have hscalar :=
    kllm_conditioned_scalar_replacement_moment_bound
      (massR := pBiasedCubeMass n p hp0.le hp1.le)
      (massP := pBiasedBoolMass p hp0.le hp1.le)
      (massQ := uniformBoolMass)
      (χp := pBiasedNormalizedCenteredBool p)
      (χu := rademacher)
      (lam := kllmLambda p) (ρ := ρ)
      (pBiasedNormalizedCenteredBool_mean p hp0 hp1)
      (pBiasedNormalizedCenteredBool_secondMoment p hp0 hp1)
      (by
        rw [pBiasedBoolMass_avg]
        simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool]
        unfold kllmLambda
        have hprod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
        have hsqrt : Real.sqrt (p * (1 - p)) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr hprod
        have hsq : Real.sqrt (p * (1 - p)) ^ (2 : ℕ) = p * (1 - p) :=
          Real.sq_sqrt hprod.le
        have hfour : Real.sqrt (p * (1 - p)) ^ (4 : ℕ) =
            (p * (1 - p)) ^ (2 : ℕ) := by
          rw [show Real.sqrt (p * (1 - p)) ^ (4 : ℕ) =
            (Real.sqrt (p * (1 - p)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring, hsq]
        field_simp [hsqrt, ne_of_gt hp0, ne_of_gt (sub_pos.mpr hp1)]
        rw [hfour]
        ring)
      (by
        rw [uniformBoolMass_avg]
        norm_num [rademacher])
      uniformBoolMass_secondMoment_rademacher
      (by
        rw [uniformBoolMass_avg]
        norm_num [rademacher])
      (by
        rw [uniformBoolMass_avg]
        norm_num [rademacher])
      (biasedNoiseOperator n p ρ g) (biasedNoiseOperator n p ρ h)
  simp_rw [kllm_pBiasedHeadTailNoiseOperator_headSplit hp0 hp1 g h]
  simp_rw [kllm_uniformHeadNoiseOperator_headSplit]
  exact hscalar

/-! ### The finite reindex in KLLM Lemma 3.2 -/

/-- Splitting a weighted powerset sum `∑_S a^{|S|} A(S)` according to whether `i ∈ S`, as when the
hybrid induction of KLLM Lemma 3.2 inserts the next coordinate. -/
lemma kllm_weighted_powerset_insert
    {n : ℕ} (i : Fin n) (a : ℝ) (A : Finset (Fin n) → ℝ) :
    (∑ S ∈ ((Finset.univ.erase i).powerset),
        a ^ S.card * A S) +
        a * (∑ S ∈ ((Finset.univ.erase i).powerset),
          a ^ S.card * A (insert i S)) =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset),
        a ^ S.card * A S := by
  classical
  let U : Finset (Fin n) := Finset.univ.erase i
  have hiU : i ∉ U := by
    simp [U]
  have hdisj : Disjoint U.powerset (U.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro S hS hSim
    obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp hSim
    have hiS : i ∉ S := by
      intro hiS
      exact hiU ((Finset.mem_powerset.mp hS) hiS)
    apply hiS
    rw [← hTS]
    simp
  have himage :
      (∑ S ∈ (U.powerset.image (insert i)), a ^ S.card * A S) =
        ∑ S ∈ (U.powerset), a ^ (insert i S).card * A (insert i S) := by
    calc
      (∑ S ∈ (U.powerset.image (insert i)), a ^ S.card * A S) =
          ∑ S ∈ (U.powerset),
            (a ^ (insert i S).card * A (insert i S)) := by
        apply Finset.sum_image
        intro S hS T hT hEq
        have hiS : i ∉ S := by
          intro hiS
          exact hiU ((Finset.mem_powerset.mp hS) hiS)
        have hiT : i ∉ T := by
          intro hiT
          exact hiU ((Finset.mem_powerset.mp hT) hiT)
        have hEq' := congrArg (fun V : Finset (Fin n) => V.erase i) hEq
        simpa [Finset.erase_insert hiS, Finset.erase_insert hiT] using hEq'
      _ = ∑ S ∈ (U.powerset), a ^ (insert i S).card * A (insert i S) := rfl
  have hsplit :
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powerset),
          a ^ S.card * A S) =
        (∑ S ∈ (U.powerset), a ^ S.card * A S) +
          ∑ S ∈ (U.powerset.image (insert i)), a ^ S.card * A S := by
    have hunion : insert i U = (Finset.univ : Finset (Fin n)) := by
      exact Finset.insert_erase (Finset.mem_univ i)
    rw [← hunion, Finset.powerset_insert, Finset.sum_union hdisj]
  have hfactor :
      a * (∑ S ∈ (U.powerset), a ^ S.card * A (insert i S)) =
        ∑ S ∈ (U.powerset.image (insert i)), a ^ S.card * A S := by
    rw [himage, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hiS : i ∉ S := by
      intro hiS
      exact hiU ((Finset.mem_powerset.mp hS) hiS)
    rw [Finset.card_insert_of_notMem hiS, pow_succ]
    ring
  change
    (∑ S ∈ U.powerset, a ^ S.card * A S) +
        a * (∑ S ∈ U.powerset, a ^ S.card * A (insert i S)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, a ^ S.card * A S
  rw [hfactor]
  exact hsplit.symm

/-! ### KLLM Fourier derivatives -/

/-- The `p`-biased Fourier derivative `D_S g = ∑_{U disjoint from S} ĝ(S ∪ U) χ_U`.

The sum is written over the disjoint tail `U = T \ S`, so the characters are distinct; this is
the form used in the replacement argument. -/
def kllmFourierDerivative {n : ℕ} (p : ℝ)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
  fun x => ∑ U : Finset (Fin n),
    (if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0) *
      cubeCharacter n p U x

/-- The derivative mass is the squared coefficient mass over disjoint tails. -/
lemma kllmFourierDerivative_l2_eq_disjoint_tail_mass
    {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeL2Sq n p (kllmFourierDerivative p g S) =
      ∑ U : Finset (Fin n),
        (if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0) ^ 2 := by
  have hfun : kllmFourierDerivative p g S =
      (fun x => ∑ U : Finset (Fin n),
        (if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0) *
          cubeCharacter n p U x) := by
    funext x
    unfold kllmFourierDerivative
    apply Finset.sum_congr rfl
    intro U hU
    by_cases h : Disjoint S U <;> simp [h]
  rw [hfun]
  simpa [mul_ite] using
    (cubeL2Sq_sum_cubeCharacter (n := n) (p := p) hp0 hp1
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (c := fun U : Finset (Fin n) =>
        if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0))

/-! ### Tail/superset reindex -/

/-- Reindexing the disjoint tail recovers the supersets of `S`. -/
lemma kllmFourierDerivative_disjoint_tail_mass_eq_superset_mass
    {n : ℕ} (g : (Fin n → Bool) → ℝ) (p : ℝ) (S : Finset (Fin n)) :
    (∑ U : Finset (Fin n),
        (if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0) ^ 2) =
      ∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2 := by
  let s : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun U : Finset (Fin n) => Disjoint S U)
  let t : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T)
  have hbij :
      (∑ U ∈ s, (cubeFourierCoeff n p g (S ∪ U)) ^ 2) =
        ∑ T ∈ t, (cubeFourierCoeff n p g T) ^ 2 := by
    apply Finset.sum_bij (i := fun U _ => S ∪ U)
    · intro U hU
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hD₁ : Disjoint S U₁ := (Finset.mem_filter.mp hU₁).2
      have hD₂ : Disjoint S U₂ := (Finset.mem_filter.mp hU₂).2
      ext x
      by_cases hxS : x ∈ S
      · have hxU₁ : x ∉ U₁ := (Finset.disjoint_left.mp hD₁) hxS
        have hxU₂ : x ∉ U₂ := (Finset.disjoint_left.mp hD₂) hxS
        simp [hxU₁, hxU₂]
      · have hx₁ : x ∈ U₁ ↔ x ∈ S ∪ U₁ := by simp [hxS]
        have hx₂ : x ∈ U₂ ↔ x ∈ S ∪ U₂ := by simp [hxS]
        rw [hx₁, hx₂, hEq]
    · intro T hT
      have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ S, ?_, ?_⟩
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.disjoint_sdiff
      · rw [Finset.union_comm, Finset.sdiff_union_of_subset hST]
    · intro U hU
      rfl
  have hsource :
      (∑ U : Finset (Fin n),
        (if Disjoint S U then cubeFourierCoeff n p g (S ∪ U) else 0) ^ 2) =
        ∑ U ∈ s, (cubeFourierCoeff n p g (S ∪ U)) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U hU
    by_cases h : Disjoint S U <;> simp [h]
  have htarget :
      (∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2) =
        ∑ T ∈ t, (cubeFourierCoeff n p g T) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T hT
    by_cases h : S ⊆ T <;> simp [h]
  rw [hsource, hbij, ← htarget]

/-- The KLLM derivative has exactly the Fourier mass over supersets of `S`. -/
theorem kllmFourierDerivative_l2_eq_superset_mass
    {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeL2Sq n p (kllmFourierDerivative p g S) =
      ∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2 := by
  rw [kllmFourierDerivative_l2_eq_disjoint_tail_mass hp0 hp1 g S]
  exact kllmFourierDerivative_disjoint_tail_mass_eq_superset_mass g p S

/-! ### KLLM Proposition 3.3: the uniform fourth-moment bound for derivatives -/

/-- The function `∑_{T ⊇ S} ĝ(T) χ_T` with the `p`-biased Fourier coefficients of `g` but the
uniform Walsh characters `Cube.χ`: the uniform-basis version of KLLM's `D_S g` that appears at the
end of the hybrid induction. -/
noncomputable def kllmUniformSupersetDerivative {n : ℕ} (p : ℝ)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
  fun x => ∑ T : Finset (Fin n),
    (if S ⊆ T then cubeFourierCoeff n p g T else 0) * Cube.χ T x

/-- Uniform Parseval for `kllmUniformSupersetDerivative`: its squared `L²` norm is
`∑_{T ⊇ S} ĝ(T)²`. -/
lemma kllmUniformSupersetDerivative_parseval
    {n : ℕ} (p : ℝ) (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    (Cube.avg (fun x =>
      (kllmUniformSupersetDerivative p g S x) ^ (2 : ℕ))) ^ (2 : ℕ) =
      (∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2) ^ 2 := by
  let c : Finset (Fin n) → ℝ := fun T =>
    if S ⊆ T then cubeFourierCoeff n p g T else 0
  have hparseval := Cube.parseval_rhs_squared (ι := Fin n) c
  simpa [c, kllmUniformSupersetDerivative] using hparseval.symm

/-- KLLM Proposition 3.3, uniform form: if `3 (2ρ)² ≤ 1`, the fourth moment of
`T_{2ρ}` applied to `kllmUniformSupersetDerivative p g S` is at most `(∑_{T ⊇ S} ĝ(T)²)²`. -/
theorem kllm_uniform_superset_derivative_fourth_moment_le
    {n : ℕ} {p ρ : ℝ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1) :
    Cube.avg (fun x =>
      |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
      (∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2) ^ 2 := by
  have hhc := Cube.hypercontractive_2_4 (ι := Fin n) (2 * ρ) hρ
    (kllmUniformSupersetDerivative p g S)
  have hparseval := kllmUniformSupersetDerivative_parseval p g S
  calc
    Cube.avg (fun x =>
        |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
        (Cube.avg (fun x =>
          (|kllmUniformSupersetDerivative p g S x|) ^ (2 : ℕ))) ^ 2 := hhc
    _ = (Cube.avg (fun x =>
          (kllmUniformSupersetDerivative p g S x) ^ (2 : ℕ))) ^ 2 := by
      congr 1
      apply congrArg
      funext x
      rw [sq_abs]
    _ = (∑ T : Finset (Fin n),
        (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2) ^ 2 := hparseval

/-- KLLM Proposition 3.3 with the right side written as `‖D_S g‖₂⁴`, the squared `p`-biased
`L²` mass of `kllmFourierDerivative p g S`. -/
theorem kllm_uniform_superset_derivative_fourth_moment_le_l2
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1) :
    Cube.avg (fun x =>
      |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
      (cubeL2Sq n p (kllmFourierDerivative p g S)) ^ 2 := by
  calc
    Cube.avg (fun x =>
        |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
        (∑ T : Finset (Fin n),
          (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2) ^ 2 :=
      kllm_uniform_superset_derivative_fourth_moment_le g S hρ
    _ = (cubeL2Sq n p (kllmFourierDerivative p g S)) ^ 2 := by
      rw [kllmFourierDerivative_l2_eq_superset_mass hp0 hp1 g S]

/-! ### Rescaled influence -/

/-- KLLM's rescaled p-biased influence, with `σ² = p(1-p)`. -/
def kllmRescaledInfluence {n : ℕ} (p : ℝ)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((p * (1 - p)) ^ S.card)⁻¹ * cubeL2Sq n p (kllmFourierDerivative p g S)

/-- The rescaled influence unfolds to the paper's normalized superset coefficient mass. -/
theorem kllmRescaledInfluence_eq_normalized_superset_mass
    {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    kllmRescaledInfluence p g S =
      ((p * (1 - p)) ^ S.card)⁻¹ *
        ∑ T : Finset (Fin n),
          (if S ⊆ T then cubeFourierCoeff n p g T else 0) ^ 2 := by
  rw [kllmRescaledInfluence, kllmFourierDerivative_l2_eq_superset_mass hp0 hp1 g S]

/-- The inverse normalization from KLLM's rescaled influence to derivative mass. -/
lemma kllmFourierDerivative_l2_eq_variance_pow_mul_rescaledInfluence
    {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeL2Sq n p (kllmFourierDerivative p g S) =
      (p * (1 - p)) ^ S.card * kllmRescaledInfluence p g S := by
  rw [kllmRescaledInfluence]
  have hvar : p * (1 - p) ≠ 0 := by
    exact ne_of_gt (mul_pos hp0 (sub_pos.mpr hp1))
  have hpow : (p * (1 - p)) ^ S.card ≠ 0 := pow_ne_zero _ hvar
  field_simp [hpow]

/-- KLLM Proposition 3.3 with the right side written through the rescaled influence:
`σ^{4|S|} · kllmRescaledInfluence p g S ²`, where `σ² = p(1-p)`. -/
theorem kllm_uniform_superset_derivative_fourth_moment_le_rescaled_influence
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (hρ : 3 * (2 * ρ) ^ 2 ≤ 1) :
    Cube.avg (fun x =>
      |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
      (p * (1 - p)) ^ (2 * S.card) *
        (kllmRescaledInfluence p g S) ^ 2 := by
  calc
    Cube.avg (fun x =>
        |Cube.Tρ (2 * ρ) (kllmUniformSupersetDerivative p g S) x| ^ (4 : ℕ)) ≤
        (cubeL2Sq n p (kllmFourierDerivative p g S)) ^ 2 :=
      kllm_uniform_superset_derivative_fourth_moment_le_l2 hp0 hp1 g S hρ
    _ = ((p * (1 - p)) ^ S.card * kllmRescaledInfluence p g S) ^ 2 := by
      rw [kllmFourierDerivative_l2_eq_variance_pow_mul_rescaledInfluence hp0 hp1 g S]
    _ = (p * (1 - p)) ^ (2 * S.card) *
        (kllmRescaledInfluence p g S) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm]

/-- `(3 λ_p ρ⁴)^k σ^{4k} ≤ (3 σ² ρ⁴)^k` with `σ² = p(1-p)`, a consequence of `λ_p ≤ σ⁻²`
(`kllmLambda_le_inv_variance`). -/
lemma kllm_variance_weighted_base_le
    {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (3 * kllmLambda p * ρ ^ 4) ^ k * (p * (1 - p)) ^ (2 * k) ≤
      (3 * p * (1 - p) * ρ ^ 4) ^ k := by
  let a : ℝ := p * (1 - p)
  let b : ℝ := 3 * kllmLambda p * ρ ^ 4
  let c : ℝ := 3 * a * ρ ^ 4
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hlam := kllmLambda_le_inv_variance hp0 hp1
  have hlam_nonneg : 0 ≤ kllmLambda p := by
    unfold kllmLambda
    positivity
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hfactor : 0 ≤ 3 * ρ ^ 4 * a ^ 2 := by positivity
  have hscaled : kllmLambda p * (3 * ρ ^ 4 * a ^ 2) ≤
      a⁻¹ * (3 * ρ ^ 4 * a ^ 2) :=
    mul_le_mul_of_nonneg_right hlam hfactor
  have hbase : b * a ^ 2 ≤ c := by
    dsimp [b, c]
    calc
      3 * kllmLambda p * ρ ^ 4 * a ^ 2 =
          kllmLambda p * (3 * ρ ^ 4 * a ^ 2) := by ring
      _ ≤ a⁻¹ * (3 * ρ ^ 4 * a ^ 2) := hscaled
      _ = 3 * a * ρ ^ 4 := by
        field_simp [ne_of_gt ha]
  have hpow : (b * a ^ 2) ^ k ≤ c ^ k :=
    pow_le_pow_left₀ (mul_nonneg hb (sq_nonneg _)) hbase k
  calc
    (3 * kllmLambda p * ρ ^ 4) ^ k * (p * (1 - p)) ^ (2 * k) =
        (b * a ^ 2) ^ k := by
          rw [pow_mul, ← mul_pow]
    _ ≤ c ^ k := hpow
    _ = (3 * p * (1 - p) * ρ ^ 4) ^ k := by
      have hc : c = 3 * p * (1 - p) * ρ ^ 4 := by
        dsimp [c, a]
        ring
      rw [hc]

/-- The summand comparison in KLLM Theorem 3.4: `kllm_variance_weighted_base_le` multiplied by the
squared rescaled influence at `S`. -/
lemma kllm_variance_weighted_influence_summand_le
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    (3 * kllmLambda p * ρ ^ 4) ^ S.card *
        ((p * (1 - p)) ^ (2 * S.card) *
          (kllmRescaledInfluence p g S) ^ 2) ≤
      (3 * p * (1 - p) * ρ ^ 4) ^ S.card *
        (kllmRescaledInfluence p g S) ^ 2 := by
  have hbase := kllm_variance_weighted_base_le (p := p) (ρ := ρ) hp0 hp1 S.card
  calc
    (3 * kllmLambda p * ρ ^ 4) ^ S.card *
          ((p * (1 - p)) ^ (2 * S.card) *
            (kllmRescaledInfluence p g S) ^ 2) =
        ((3 * kllmLambda p * ρ ^ 4) ^ S.card *
          (p * (1 - p)) ^ (2 * S.card)) *
            (kllmRescaledInfluence p g S) ^ 2 := by ring
    _ ≤ (3 * p * (1 - p) * ρ ^ 4) ^ S.card *
          (kllmRescaledInfluence p g S) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hbase (sq_nonneg _)

/-- `kllm_variance_weighted_influence_summand_le` summed over all subsets `S`. -/
lemma kllm_variance_weighted_influence_sum_le
    {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (3 * kllmLambda p * ρ ^ 4) ^ S.card *
          ((p * (1 - p)) ^ (2 * S.card) *
            (kllmRescaledInfluence p g S) ^ 2)) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (3 * p * (1 - p) * ρ ^ 4) ^ S.card *
          (kllmRescaledInfluence p g S) ^ 2 := by
  apply Finset.sum_le_sum
  intro S hS
  exact kllm_variance_weighted_influence_summand_le hp0 hp1 g S

end
end Slice.SymmetricGroup
