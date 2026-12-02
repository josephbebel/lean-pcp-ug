import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Probability.FiniteMass.Basic

/-!
# Weak finite Wolff `2 → 4` hypercontractivity

A version, weaker by constants, of Wolff's `q = 4` hypercontractivity theorem for simple random
variables: a random variable with mean `0` and variance `1` on a finite probability space whose
nonzero atoms all have probability at least `α` is `(2, 4, η)`-hypercontractive for `η ≤ α^{1/4}/2` with `6η² ≤ 1`
(`weakWolff24_fourthMoment_contraction_of_nonzeroAtomMassAtLeast`). The theorems are stated in
fourth-moment form,

`E |a + η X|⁴ ≤ (E |a + X|²)²`,

which is the norm contraction `‖a + η X‖_4 ≤ ‖a + X‖_2` after taking fourth roots. The file also
proves the moment-bound forms (`weakWolff24_fourthMoment_contraction_of_momentBounds`,
`weakWolff24_fourthMoment_contraction_of_scaledMomentBounds`) and the finite-atom bound
`E |X|^q ≤ α^{-(q-2)/2}` for normalized `X`.
-/

namespace Invariance.MOO

open scoped BigOperators
open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The fourth power of a real is unchanged by absolute value. -/
lemma real_abs_pow_four (x : ℝ) :
    |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
  rw [show |x| ^ (4 : ℕ) = (|x| ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
  rw [sq_abs]
  ring

/-- Weighted averages commute with multiplying the integrand by a scalar. -/
lemma weightedAvg_const_mul (P : FiniteProbabilityMass Ω) (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => c * f ω) = c * P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (c * f ω))
        = ∑ ω : Ω, c * (P.weight ω * f ω) := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring
    _ = c * ∑ ω : Ω, P.weight ω * f ω := by
          rw [Finset.mul_sum]

/-- Triangle inequality for finite weighted expectations. -/
lemma abs_weightedAvg_le_weightedAvg_abs
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    |P.avg f| ≤ P.avg (fun ω : Ω => |f ω|) := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    |∑ ω : Ω, P.weight ω * f ω|
        ≤ ∑ ω : Ω, |P.weight ω * f ω| :=
          Finset.abs_sum_le_sum_abs (fun ω : Ω => P.weight ω * f ω) Finset.univ
    _ = ∑ ω : Ω, P.weight ω * |f ω| := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          rw [abs_mul, abs_of_nonneg (P.nonneg ω)]

/-- The signed cubic moment is controlled by the third absolute moment. -/
lemma abs_weightedAvg_cube_le_thirdAbsMoment
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    |P.avg (fun ω : Ω => X ω ^ (3 : ℕ))| ≤ P.thirdAbsMoment X := by
  calc
    |P.avg (fun ω : Ω => X ω ^ (3 : ℕ))|
        ≤ P.avg (fun ω : Ω => |X ω ^ (3 : ℕ)|) :=
          abs_weightedAvg_le_weightedAvg_abs P (fun ω : Ω => X ω ^ (3 : ℕ))
    _ = P.thirdAbsMoment X := by
          unfold Probability.FiniteProbabilityMass.thirdAbsMoment
          refine congrArg (Probability.FiniteProbabilityMass.avg P) ?_
          funext ω
          rw [abs_pow]

/--
Exact fourth-moment expansion for a centered finite random variable.

This is the binomial expansion of `E (a + η X)⁴`, with the linear term killed by `E X = 0`.
-/
lemma fourthAbsMoment_affine_centered_expansion
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a η : ℝ)
    (hmean : P.avg X = 0) :
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
      =
    a ^ (4 : ℕ)
      + 6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * P.secondMoment X
      + 4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
      + η ^ (4 : ℕ) * P.fourthAbsMoment X := by
  have hpoint :
      (fun ω : Ω => |a + η * X ω| ^ (4 : ℕ))
        =
      fun ω : Ω =>
        a ^ (4 : ℕ)
          + 4 * a ^ (3 : ℕ) * η * X ω
          + 6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * X ω ^ (2 : ℕ)
          + 4 * a * η ^ (3 : ℕ) * X ω ^ (3 : ℕ)
          + η ^ (4 : ℕ) * X ω ^ (4 : ℕ) := by
    funext ω
    simp [real_abs_pow_four]
    ring
  have hfourth_avg :
      P.avg (fun ω : Ω => X ω ^ (4 : ℕ))
        =
      P.avg (fun ω : Ω => |X ω| ^ (4 : ℕ)) := by
    refine congrArg (Probability.FiniteProbabilityMass.avg P) ?_
    funext ω
    rw [real_abs_pow_four]
  unfold Probability.FiniteProbabilityMass.fourthAbsMoment
  rw [hpoint]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_const]
  rw [weightedAvg_const_mul]
  rw [weightedAvg_const_mul]
  rw [weightedAvg_const_mul]
  rw [weightedAvg_const_mul]
  rw [hmean]
  rw [hfourth_avg]
  unfold Probability.FiniteProbabilityMass.secondMoment
  ring

/-- The second moment of `a + X` is `a^2 + E X^2` for centered `X`. -/
lemma secondMoment_const_add_eq_sq_add_secondMoment
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a : ℝ)
    (hmean : P.avg X = 0) :
    P.secondMoment (fun ω : Ω => a + X ω) = a ^ (2 : ℕ) + P.secondMoment X := by
  have hpoint :
      (fun ω : Ω => (a + X ω) ^ (2 : ℕ))
        =
      fun ω : Ω => a ^ (2 : ℕ) + 2 * a * X ω + X ω ^ (2 : ℕ) := by
    funext ω
    ring
  unfold Probability.FiniteProbabilityMass.secondMoment
  rw [hpoint]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [Probability.FiniteProbabilityMass.avg_const]
  rw [weightedAvg_const_mul]
  rw [hmean]
  rw [← Probability.FiniteProbabilityMass.secondMoment]
  ring

/-- The second moment of `a + X` is `a^2 + 1` for centered normalized `X`. -/
lemma secondMoment_const_add_eq_sq_add_one
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a : ℝ)
    (hmean : P.avg X = 0)
    (hsecond : P.secondMoment X = 1) :
    P.secondMoment (fun ω : Ω => a + X ω) = a ^ (2 : ℕ) + 1 := by
  rw [secondMoment_const_add_eq_sq_add_secondMoment P X a hmean]
  rw [hsecond]

lemma four_mul_pow_six_add_pow_four_le_one_of_nonneg_le_half
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    4 * t ^ (6 : ℕ) + t ^ (4 : ℕ) ≤ 1 := by
  have ht4 : t ^ (4 : ℕ) ≤ (1 / 2 : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ ht0 ht 4
  have ht6 : t ^ (6 : ℕ) ≤ (1 / 2 : ℝ) ^ (6 : ℕ) :=
    pow_le_pow_left₀ ht0 ht 6
  norm_num at ht4 ht6 ⊢
  nlinarith

lemma cubic_cross_term_le_sq_add_sixth (a η M : ℝ) :
    4 * |a| * η ^ (3 : ℕ) * M ^ (3 : ℕ)
      ≤ a ^ (2 : ℕ) + 4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) := by
  have hsq : 0 ≤ (|a| - 2 * η ^ (3 : ℕ) * M ^ (3 : ℕ)) ^ (2 : ℕ) := sq_nonneg _
  have habs_sq : |a| ^ (2 : ℕ) = a ^ (2 : ℕ) := sq_abs a
  nlinarith

lemma cubic_cross_term_scaled_le (a η M s : ℝ) (hs : 0 ≤ s) :
    4 * |a| * η ^ (3 : ℕ) * M ^ (3 : ℕ) * s * Real.sqrt s
      ≤ a ^ (2 : ℕ) * s + 4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) * s ^ (2 : ℕ) := by
  have hsq :
      0 ≤ (|a| * Real.sqrt s - 2 * η ^ (3 : ℕ) * M ^ (3 : ℕ) * s) ^
        (2 : ℕ) := sq_nonneg _
  have habs_sq : |a| ^ (2 : ℕ) = a ^ (2 : ℕ) := sq_abs a
  have hsqrt_sq : (Real.sqrt s) ^ (2 : ℕ) = s := by
    rw [pow_two, ← sq, Real.sq_sqrt hs]
  nlinarith

/-- Every atom of `P` with nonzero probability has probability at least `α`. -/
def nonzeroAtomMassAtLeast (P : FiniteProbabilityMass Ω) (α : ℝ) : Prop :=
  ∀ ω : Ω, P.weight ω ≠ 0 → α ≤ P.weight ω

/-- The fourth-moment growth parameter `M₄(α) = α^{-1/4}` attached to an atom lower bound `α`. -/
def weakWolffAtomM4 (α : ℝ) : ℝ :=
  (α⁻¹) ^ (1 / 4 : ℝ)

lemma exists_nonzero_weight (P : FiniteProbabilityMass Ω) :
    ∃ ω : Ω, P.weight ω ≠ 0 := by
  classical
  by_contra hnone
  have hzero : (∑ ω : Ω, P.weight ω) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ω _hω
    exact of_not_not ((not_exists.mp hnone) ω)
  linarith [P.total]

lemma weight_le_one (P : FiniteProbabilityMass Ω) (ω : Ω) :
    P.weight ω ≤ 1 := by
  have hsingle :
      P.weight ω ≤ ∑ ν : Ω, P.weight ν :=
    Finset.single_le_sum (fun ν _hν => P.nonneg ν) (Finset.mem_univ ω)
  simpa [P.total] using hsingle

lemma nonzeroAtomMassAtLeast_le_one
    {P : FiniteProbabilityMass Ω} {α : ℝ}
    (hatom : nonzeroAtomMassAtLeast P α) :
    α ≤ 1 := by
  rcases exists_nonzero_weight P with ⟨ω, hω⟩
  exact (hatom ω hω).trans (weight_le_one P ω)

lemma fourthAbsMoment_le_inv_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : nonzeroAtomMassAtLeast P α)
    (hsecond : P.secondMoment X = 1) :
    P.fourthAbsMoment X ≤ α⁻¹ := by
  have hpoint :
      ∀ ω : Ω,
        P.weight ω * |X ω| ^ (4 : ℕ)
          ≤ α⁻¹ * (P.weight ω * X ω ^ (2 : ℕ)) := by
    intro ω
    by_cases hzero : P.weight ω = 0
    · simp [hzero]
    · have hsingle :
          P.weight ω * X ω ^ (2 : ℕ) ≤ 1 := by
        have hle :
            P.weight ω * X ω ^ (2 : ℕ)
              ≤ ∑ ν : Ω, P.weight ν * X ν ^ (2 : ℕ) :=
          Finset.single_le_sum
            (fun ν _hν => mul_nonneg (P.nonneg ν) (sq_nonneg (X ν)))
            (Finset.mem_univ ω)
        have hsum :
            (∑ ν : Ω, P.weight ν * X ν ^ (2 : ℕ)) = 1 := by
          simpa [Probability.FiniteProbabilityMass.secondMoment,
            Probability.FiniteProbabilityMass.avg] using hsecond
        exact hle.trans_eq hsum
      have hαx2 : α * X ω ^ (2 : ℕ) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_right (hatom ω hzero) (sq_nonneg (X ω))).trans hsingle
      have hx2_le_inv : X ω ^ (2 : ℕ) ≤ α⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hα0]
        nlinarith
      have hx4 :
          |X ω| ^ (4 : ℕ) ≤ α⁻¹ * X ω ^ (2 : ℕ) := by
        rw [real_abs_pow_four]
        nlinarith [sq_nonneg (X ω), hx2_le_inv]
      calc
        P.weight ω * |X ω| ^ (4 : ℕ)
            ≤ P.weight ω * (α⁻¹ * X ω ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_left hx4 (P.nonneg ω)
        _ = α⁻¹ * (P.weight ω * X ω ^ (2 : ℕ)) := by ring
  have hsecond_sum :
      (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) = 1 := by
    simpa [Probability.FiniteProbabilityMass.secondMoment,
      Probability.FiniteProbabilityMass.avg] using hsecond
  unfold Probability.FiniteProbabilityMass.fourthAbsMoment
    Probability.FiniteProbabilityMass.avg
  calc
    ∑ ω : Ω, P.weight ω * |X ω| ^ (4 : ℕ)
        ≤ ∑ ω : Ω, α⁻¹ * (P.weight ω * X ω ^ (2 : ℕ)) :=
          Finset.sum_le_sum fun ω _hω => hpoint ω
    _ = α⁻¹ * ∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
    _ = α⁻¹ := by
          rw [hsecond_sum]
          ring

/--
Finite-atom moment bound for natural `q ≥ 2`, normalized to `E X² = 1`: if every nonzero atom has
probability at least `α > 0`, then `|X| ≤ α^{-1/2}` on the support and hence
`E |X|^q ≤ (α^{-1/2})^{q-2}`.
-/
theorem natAbsMoment_le_sqrtInvAtom_pow_sub_two_of_normalized
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ} (q : ℕ)
    (hq : 2 ≤ q)
    (hα0 : 0 < α)
    (hatom : nonzeroAtomMassAtLeast P α)
    (hsecond : P.secondMoment X = 1) :
    P.avg (fun ω : Ω => |X ω| ^ q) ≤ (Real.sqrt (α⁻¹)) ^ (q - 2) := by
  have hsecond_sum :
      (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) = 1 := by
    simpa [Probability.FiniteProbabilityMass.secondMoment,
      Probability.FiniteProbabilityMass.avg] using hsecond
  have hpoint :
      ∀ ω : Ω,
        P.weight ω * |X ω| ^ q
          ≤ (Real.sqrt (α⁻¹)) ^ (q - 2) *
            (P.weight ω * X ω ^ (2 : ℕ)) := by
    intro ω
    by_cases hzero : P.weight ω = 0
    · simp [hzero]
    · have hsingle :
          P.weight ω * X ω ^ (2 : ℕ) ≤ 1 := by
        have hle :
            P.weight ω * X ω ^ (2 : ℕ)
              ≤ ∑ ν : Ω, P.weight ν * X ν ^ (2 : ℕ) :=
          Finset.single_le_sum
            (fun ν _hν => mul_nonneg (P.nonneg ν) (sq_nonneg (X ν)))
            (Finset.mem_univ ω)
        exact hle.trans_eq hsecond_sum
      have hx2_le_inv : X ω ^ (2 : ℕ) ≤ α⁻¹ := by
        have hαx2 : α * X ω ^ (2 : ℕ) ≤ 1 := by
          exact (mul_le_mul_of_nonneg_right (hatom ω hzero) (sq_nonneg (X ω))).trans
            hsingle
        rw [inv_eq_one_div, le_div_iff₀ hα0]
        nlinarith
      have hsq_sqrt : (Real.sqrt (α⁻¹)) ^ (2 : ℕ) = α⁻¹ := by
        rw [pow_two, ← sq, Real.sq_sqrt (inv_nonneg.mpr hα0.le)]
      have habs_le : |X ω| ≤ Real.sqrt (α⁻¹) := by
        have hsq :
            |X ω| ^ (2 : ℕ) ≤ (Real.sqrt (α⁻¹)) ^ (2 : ℕ) := by
          calc
            |X ω| ^ (2 : ℕ) = X ω ^ (2 : ℕ) := sq_abs (X ω)
            _ ≤ α⁻¹ := hx2_le_inv
            _ = (Real.sqrt (α⁻¹)) ^ (2 : ℕ) := hsq_sqrt.symm
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hsq
      have htail :
          |X ω| ^ (q - 2) ≤ (Real.sqrt (α⁻¹)) ^ (q - 2) :=
        pow_le_pow_left₀ (abs_nonneg (X ω)) habs_le (q - 2)
      have hdecomp :
          |X ω| ^ q = |X ω| ^ (2 : ℕ) * |X ω| ^ (q - 2) := by
        have hq_eq : q = 2 + (q - 2) := by omega
        conv_lhs => rw [hq_eq]
        rw [pow_add]
      calc
        P.weight ω * |X ω| ^ q
            = P.weight ω * (|X ω| ^ (2 : ℕ) * |X ω| ^ (q - 2)) := by
              rw [hdecomp]
        _ ≤ P.weight ω *
            (|X ω| ^ (2 : ℕ) * (Real.sqrt (α⁻¹)) ^ (q - 2)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htail (pow_nonneg (abs_nonneg (X ω)) 2))
                (P.nonneg ω)
        _ = (Real.sqrt (α⁻¹)) ^ (q - 2) *
            (P.weight ω * X ω ^ (2 : ℕ)) := by
              rw [sq_abs]
              ring
  unfold Probability.FiniteProbabilityMass.avg
  calc
    ∑ ω : Ω, P.weight ω * |X ω| ^ q
        ≤ ∑ ω : Ω,
            (Real.sqrt (α⁻¹)) ^ (q - 2) * (P.weight ω * X ω ^ (2 : ℕ)) :=
          Finset.sum_le_sum fun ω _hω => hpoint ω
    _ = (Real.sqrt (α⁻¹)) ^ (q - 2) *
        ∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
    _ = (Real.sqrt (α⁻¹)) ^ (q - 2) := by
          rw [hsecond_sum]
          ring

/--
The `L^q`-norm form of `natAbsMoment_le_sqrtInvAtom_pow_sub_two_of_normalized`, for natural `q ≥ 2`:
`(E |X|^q)^{1/q} ≤ ((α^{-1/2})^{q-2})^{1/q}`, which equals `α^{1/q - 1/2}`.
-/
theorem natLqNorm_le_sqrtInvAtomPowRoot_of_normalized
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ} (q : ℕ)
    (hq : 2 ≤ q)
    (hα0 : 0 < α)
    (hatom : nonzeroAtomMassAtLeast P α)
    (hsecond : P.secondMoment X = 1) :
    (P.avg (fun ω : Ω => |X ω| ^ q)) ^ ((1 : ℝ) / (q : ℝ))
      ≤ ((Real.sqrt (α⁻¹)) ^ (q - 2)) ^ ((1 : ℝ) / (q : ℝ)) := by
  have hmoment :=
    natAbsMoment_le_sqrtInvAtom_pow_sub_two_of_normalized
      P X q hq hα0 hatom hsecond
  have hmoment_nonneg :
      0 ≤ P.avg (fun ω : Ω => |X ω| ^ q) :=
    P.avg_nonneg fun ω : Ω => pow_nonneg (abs_nonneg (X ω)) q
  exact Real.rpow_le_rpow hmoment_nonneg hmoment
    (by positivity : 0 ≤ ((1 : ℝ) / (q : ℝ)))

lemma weakWolffAtomM4_nonneg {α : ℝ} (hα0 : 0 < α) :
    0 ≤ weakWolffAtomM4 α := by
  unfold weakWolffAtomM4
  exact Real.rpow_nonneg (inv_nonneg.mpr hα0.le) _

lemma weakWolffAtomM4_pow_four {α : ℝ} (hα0 : 0 < α) :
    weakWolffAtomM4 α ^ (4 : ℕ) = α⁻¹ := by
  unfold weakWolffAtomM4
  simpa [one_div, Real.rpow_natCast] using
    (Real.rpow_inv_rpow (x := α⁻¹) (inv_nonneg.mpr hα0.le)
      (by norm_num : (4 : ℝ) ≠ 0))

lemma weakWolffAtomM4_pow_three_eq {α : ℝ} (hα0 : 0 < α) :
    weakWolffAtomM4 α ^ (3 : ℕ) = (α⁻¹) ^ (3 / 4 : ℝ) := by
  unfold weakWolffAtomM4
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (inv_nonneg.mpr hα0.le)]
  norm_num

lemma sqrt_inv_le_weakWolffAtomM4_pow_three
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.sqrt (α⁻¹) ≤ weakWolffAtomM4 α ^ (3 : ℕ) := by
  have hbase : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  have hpow :
      (α⁻¹) ^ (1 / 2 : ℝ) ≤ (α⁻¹) ^ (3 / 4 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  rw [Real.sqrt_eq_rpow]
  simpa [weakWolffAtomM4_pow_three_eq hα0] using hpow

lemma thirdAbsMoment_le_weakWolffAtomM4_pow_three_of_atom
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : nonzeroAtomMassAtLeast P α)
    (hsecond : P.secondMoment X = 1) :
    P.thirdAbsMoment X ≤ weakWolffAtomM4 α ^ (3 : ℕ) := by
  have hthird_sqrt :
      P.thirdAbsMoment X ≤ Real.sqrt (P.fourthAbsMoment X) := by
    have h := Probability.FiniteProbabilityMass.thirdAbsMoment_le_of_sqrtFourthMomentBound
      (P := P) (f := X) (α := 1) (K := Real.sqrt (P.fourthAbsMoment X))
      hsecond
      (by simp)
    simpa using h
  have hfourth := fourthAbsMoment_le_inv_of_nonzeroAtomMassAtLeast
    P X hα0 hatom hsecond
  have hsqrt_fourth :
      Real.sqrt (P.fourthAbsMoment X) ≤ Real.sqrt (α⁻¹) :=
    Real.sqrt_le_sqrt hfourth
  have hα1 : α ≤ 1 := nonzeroAtomMassAtLeast_le_one hatom
  exact hthird_sqrt.trans
    (hsqrt_fourth.trans (sqrt_inv_le_weakWolffAtomM4_pow_three hα0 hα1))

/--
Weak Wolff `2 → 4` theorem under explicit moment bounds:
`E |a + η X|⁴ ≤ (a² + 1)²` for every `a`, assuming `E X = 0`, `E X² = 1`, `E |X|³ ≤ M³`,
`E |X|⁴ ≤ M⁴`, `η, M ≥ 0`, `6 η² ≤ 1`, and `η M ≤ 1/2`.
-/
theorem weakWolff24_fourthMoment_le_sq_add_one_of_momentBounds
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a η M : ℝ)
    (hmean : P.avg X = 0)
    (hsecond : P.secondMoment X = 1)
    (hthird : P.thirdAbsMoment X ≤ M ^ (3 : ℕ))
    (hfourth : P.fourthAbsMoment X ≤ M ^ (4 : ℕ))
    (hη0 : 0 ≤ η)
    (hM0 : 0 ≤ M)
    (hη2 : 6 * η ^ (2 : ℕ) ≤ 1)
    (hηM : η * M ≤ 1 / 2) :
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
      ≤ (a ^ (2 : ℕ) + 1) ^ (2 : ℕ) := by
  have hη3_nonneg : 0 ≤ η ^ (3 : ℕ) := pow_nonneg hη0 3
  have hη4_nonneg : 0 ≤ η ^ (4 : ℕ) := pow_nonneg hη0 4
  have hcube_abs := abs_weightedAvg_cube_le_thirdAbsMoment P X
  have hcube_term :
      4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
        ≤ 4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X := by
    calc
      4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
          ≤ |4 * a * η ^ (3 : ℕ) *
              P.avg (fun ω : Ω => X ω ^ (3 : ℕ))| := by
            exact le_abs_self _
      _ = 4 * |a| * η ^ (3 : ℕ) *
            |P.avg (fun ω : Ω => X ω ^ (3 : ℕ))| := by
            rw [abs_mul, abs_mul, abs_mul]
            simp [abs_of_nonneg hη3_nonneg]
      _ ≤ 4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X := by
            exact mul_le_mul_of_nonneg_left hcube_abs
              (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg a)) hη3_nonneg)
  have hcube_term_M :
      4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X
        ≤ 4 * |a| * η ^ (3 : ℕ) * M ^ (3 : ℕ) := by
    exact mul_le_mul_of_nonneg_left hthird
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg a)) hη3_nonneg)
  have hfourth_term :
      η ^ (4 : ℕ) * P.fourthAbsMoment X ≤ η ^ (4 : ℕ) * M ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_left hfourth hη4_nonneg
  have hsmall_tail :
      4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) + η ^ (4 : ℕ) * M ^ (4 : ℕ) ≤ 1 := by
    have ht0 : 0 ≤ η * M := mul_nonneg hη0 hM0
    have hsmall := four_mul_pow_six_add_pow_four_le_one_of_nonneg_le_half ht0 hηM
    have hrewrite :
        4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) + η ^ (4 : ℕ) * M ^ (4 : ℕ)
          = 4 * (η * M) ^ (6 : ℕ) + (η * M) ^ (4 : ℕ) := by
      ring
    simpa [hrewrite] using hsmall
  have hsecond_term :
      6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) ≤ a ^ (2 : ℕ) := by
    have ha2 : 0 ≤ a ^ (2 : ℕ) := sq_nonneg a
    calc
      6 * a ^ (2 : ℕ) * η ^ (2 : ℕ)
          = (6 * η ^ (2 : ℕ)) * a ^ (2 : ℕ) := by ring
      _ ≤ 1 * a ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hη2 ha2
      _ = a ^ (2 : ℕ) := by ring
  have hexpand := fourthAbsMoment_affine_centered_expansion P X a η hmean
  rw [hsecond] at hexpand
  calc
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
        =
      a ^ (4 : ℕ)
        + 6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * 1
        + 4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
        + η ^ (4 : ℕ) * P.fourthAbsMoment X := hexpand
    _ ≤
      a ^ (4 : ℕ)
        + a ^ (2 : ℕ)
        + 4 * |a| * η ^ (3 : ℕ) * M ^ (3 : ℕ)
        + η ^ (4 : ℕ) * M ^ (4 : ℕ) := by
        linarith
    _ ≤
      a ^ (4 : ℕ)
        + a ^ (2 : ℕ)
        + (a ^ (2 : ℕ) + 4 * η ^ (6 : ℕ) * M ^ (6 : ℕ))
        + η ^ (4 : ℕ) * M ^ (4 : ℕ) := by
        linarith [cubic_cross_term_le_sq_add_sixth a η M]
    _ ≤ a ^ (4 : ℕ) + 2 * a ^ (2 : ℕ) + 1 := by
        linarith
    _ = (a ^ (2 : ℕ) + 1) ^ (2 : ℕ) := by
        ring

/--
The weak Wolff theorem in contraction form: under the hypotheses of
`weakWolff24_fourthMoment_le_sq_add_one_of_momentBounds`, `E |a + η X|⁴ ≤ (E (a + X)²)²`.
-/
theorem weakWolff24_fourthMoment_contraction_of_momentBounds
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a η M : ℝ)
    (hmean : P.avg X = 0)
    (hsecond : P.secondMoment X = 1)
    (hthird : P.thirdAbsMoment X ≤ M ^ (3 : ℕ))
    (hfourth : P.fourthAbsMoment X ≤ M ^ (4 : ℕ))
    (hη0 : 0 ≤ η)
    (hM0 : 0 ≤ M)
    (hη2 : 6 * η ^ (2 : ℕ) ≤ 1)
    (hηM : η * M ≤ 1 / 2) :
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
      ≤ (P.secondMoment (fun ω : Ω => a + X ω)) ^ (2 : ℕ) := by
  rw [secondMoment_const_add_eq_sq_add_one P X a hmean hsecond]
  exact weakWolff24_fourthMoment_le_sq_add_one_of_momentBounds
    P X a η M hmean hsecond hthird hfourth hη0 hM0 hη2 hηM

/--
Homogeneous, non-normalized `M_4` form of the weak Wolff theorem.

This is the `M_4 = ‖X‖_4 / ‖X‖_2` formulation, stated without roots. The hypotheses
say that the third and fourth absolute moments grow like a variable with
`L4/L2` ratio at most `M`.
-/
theorem weakWolff24_fourthMoment_contraction_of_scaledMomentBounds
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a η M : ℝ)
    (hmean : P.avg X = 0)
    (hthird :
      P.thirdAbsMoment X ≤
        M ^ (3 : ℕ) * P.secondMoment X * Real.sqrt (P.secondMoment X))
    (hfourth :
      P.fourthAbsMoment X ≤ M ^ (4 : ℕ) * (P.secondMoment X) ^ (2 : ℕ))
    (hη0 : 0 ≤ η)
    (hM0 : 0 ≤ M)
    (hη2 : 6 * η ^ (2 : ℕ) ≤ 1)
    (hηM : η * M ≤ 1 / 2) :
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
      ≤ (P.secondMoment (fun ω : Ω => a + X ω)) ^ (2 : ℕ) := by
  let s : ℝ := P.secondMoment X
  have hs : 0 ≤ s := by
    simpa [s] using Probability.FiniteProbabilityMass.secondMoment_nonneg P X
  have hη3_nonneg : 0 ≤ η ^ (3 : ℕ) := pow_nonneg hη0 3
  have hη4_nonneg : 0 ≤ η ^ (4 : ℕ) := pow_nonneg hη0 4
  have hcube_abs := abs_weightedAvg_cube_le_thirdAbsMoment P X
  have hcube_term :
      4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
        ≤ 4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X := by
    calc
      4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
          ≤ |4 * a * η ^ (3 : ℕ) *
              P.avg (fun ω : Ω => X ω ^ (3 : ℕ))| := by
            exact le_abs_self _
      _ = 4 * |a| * η ^ (3 : ℕ) *
            |P.avg (fun ω : Ω => X ω ^ (3 : ℕ))| := by
            rw [abs_mul, abs_mul, abs_mul]
            simp [abs_of_nonneg hη3_nonneg]
      _ ≤ 4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X := by
            exact mul_le_mul_of_nonneg_left hcube_abs
              (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg a)) hη3_nonneg)
  have hcube_term_M :
      4 * |a| * η ^ (3 : ℕ) * P.thirdAbsMoment X
        ≤ 4 * |a| * η ^ (3 : ℕ) *
          (M ^ (3 : ℕ) * s * Real.sqrt s) := by
    exact mul_le_mul_of_nonneg_left (by simpa [s] using hthird)
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg a)) hη3_nonneg)
  have hfourth_term :
      η ^ (4 : ℕ) * P.fourthAbsMoment X
        ≤ η ^ (4 : ℕ) * (M ^ (4 : ℕ) * s ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left (by simpa [s] using hfourth) hη4_nonneg
  have hsmall_tail :
      4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) + η ^ (4 : ℕ) * M ^ (4 : ℕ) ≤ 1 := by
    have ht0 : 0 ≤ η * M := mul_nonneg hη0 hM0
    have hsmall := four_mul_pow_six_add_pow_four_le_one_of_nonneg_le_half ht0 hηM
    have hrewrite :
        4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) + η ^ (4 : ℕ) * M ^ (4 : ℕ)
          = 4 * (η * M) ^ (6 : ℕ) + (η * M) ^ (4 : ℕ) := by
      ring
    simpa [hrewrite] using hsmall
  have hsecond_term :
      6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * s ≤ a ^ (2 : ℕ) * s := by
    have ha2s : 0 ≤ a ^ (2 : ℕ) * s := mul_nonneg (sq_nonneg a) hs
    calc
      6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * s
          = (6 * η ^ (2 : ℕ)) * (a ^ (2 : ℕ) * s) := by ring
      _ ≤ 1 * (a ^ (2 : ℕ) * s) := mul_le_mul_of_nonneg_right hη2 ha2s
      _ = a ^ (2 : ℕ) * s := by ring
  have htail_scaled :
      4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) * s ^ (2 : ℕ)
          + η ^ (4 : ℕ) * M ^ (4 : ℕ) * s ^ (2 : ℕ)
        ≤ s ^ (2 : ℕ) := by
    have hs2 : 0 ≤ s ^ (2 : ℕ) := sq_nonneg s
    have hmul := mul_le_mul_of_nonneg_right hsmall_tail hs2
    nlinarith
  have hexpand := fourthAbsMoment_affine_centered_expansion P X a η hmean
  have hsecond_affine :
      P.secondMoment (fun ω : Ω => a + X ω) = a ^ (2 : ℕ) + s := by
    simpa [s] using secondMoment_const_add_eq_sq_add_secondMoment P X a hmean
  rw [hsecond_affine]
  calc
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
        =
      a ^ (4 : ℕ)
        + 6 * a ^ (2 : ℕ) * η ^ (2 : ℕ) * s
        + 4 * a * η ^ (3 : ℕ) * P.avg (fun ω : Ω => X ω ^ (3 : ℕ))
        + η ^ (4 : ℕ) * P.fourthAbsMoment X := by
          simpa [s] using hexpand
    _ ≤
      a ^ (4 : ℕ)
        + a ^ (2 : ℕ) * s
        + 4 * |a| * η ^ (3 : ℕ) * M ^ (3 : ℕ) * s * Real.sqrt s
        + η ^ (4 : ℕ) * M ^ (4 : ℕ) * s ^ (2 : ℕ) := by
        nlinarith
    _ ≤
      a ^ (4 : ℕ)
        + a ^ (2 : ℕ) * s
        + (a ^ (2 : ℕ) * s + 4 * η ^ (6 : ℕ) * M ^ (6 : ℕ) * s ^ (2 : ℕ))
        + η ^ (4 : ℕ) * M ^ (4 : ℕ) * s ^ (2 : ℕ) := by
        linarith [cubic_cross_term_scaled_le a η M s hs]
    _ ≤ a ^ (4 : ℕ) + 2 * a ^ (2 : ℕ) * s + s ^ (2 : ℕ) := by
        linarith
    _ = (a ^ (2 : ℕ) + s) ^ (2 : ℕ) := by
        ring

/--
The weak Wolff `2 → 4` theorem from an atom lower bound: if every nonzero atom has probability at
least `α > 0`, `E X = 0`, `E X² = 1`, `η ≥ 0`, `6 η² ≤ 1` and `η α^{-1/4} ≤ 1/2`, then
`E |a + η X|⁴ ≤ (E (a + X)²)²`. The atom bound gives `E |X|³, E |X|⁴` at most `M³, M⁴` with
`M = weakWolffAtomM4 α`, so the moment-bound theorem applies.
-/
theorem weakWolff24_fourthMoment_contraction_of_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a η α : ℝ)
    (hα0 : 0 < α)
    (hatom : nonzeroAtomMassAtLeast P α)
    (hmean : P.avg X = 0)
    (hsecond : P.secondMoment X = 1)
    (hη0 : 0 ≤ η)
    (hη2 : 6 * η ^ (2 : ℕ) ≤ 1)
    (hηα : η * weakWolffAtomM4 α ≤ 1 / 2) :
    P.fourthAbsMoment (fun ω : Ω => a + η * X ω)
      ≤ (P.secondMoment (fun ω : Ω => a + X ω)) ^ (2 : ℕ) := by
  have hthird :
      P.thirdAbsMoment X ≤ weakWolffAtomM4 α ^ (3 : ℕ) :=
    thirdAbsMoment_le_weakWolffAtomM4_pow_three_of_atom
      P X hα0 hatom hsecond
  have hfourth_atom :
      P.fourthAbsMoment X ≤ α⁻¹ :=
    fourthAbsMoment_le_inv_of_nonzeroAtomMassAtLeast
      P X hα0 hatom hsecond
  have hfourth :
      P.fourthAbsMoment X ≤ weakWolffAtomM4 α ^ (4 : ℕ) := by
    simpa [weakWolffAtomM4_pow_four hα0] using hfourth_atom
  exact weakWolff24_fourthMoment_contraction_of_momentBounds
    P X a η (weakWolffAtomM4 α) hmean hsecond hthird hfourth hη0
    (weakWolffAtomM4_nonneg hα0) hη2 hηα

end

end Invariance.MOO
