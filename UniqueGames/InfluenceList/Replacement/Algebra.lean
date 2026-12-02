import UniqueGames.InfluenceList.Replacement.Tensorization
import Probability.FiniteMass.Basic
import Probability.Average.Basic

/-!
# Algebra of the one-coordinate replacement step

This file proves the real-variable algebra of the one-coordinate `J`-replacement proof.  The
analytic input is a Taylor (mixed second-difference) estimate for the comparison function `J`;
around it, the Borell Hessian inequality cancels the quadratic covariance term, and the remaining
mixed third moments are controlled by the common-influence error
`commonInfluenceError α β = √(min α β) (α + β)`.  The final theorem
`oneCoordinateReplacement_le_of_taylorAlternatives` combines the comparable-variance case with the
two separated-variance cases.
-/

namespace UniqueGames
section
open Probability

noncomputable section

/-- Pointwise common-influence error `√(min α β) * (α + β)` for one coordinate with endpoint
variances `α` and `β`. -/
def commonInfluenceError (α β : ℝ) : ℝ :=
  Real.sqrt (min α β) * (α + β)

/--
Taylor remainder scale in the comparable-variance case: pure cubic remainders
plus the mixed second-difference remainder.
-/
def comparableVarianceRemainder (α β : ℝ) : ℝ :=
  α * Real.sqrt α + β * Real.sqrt β + mixedMomentError α β

/-- Uniform second moment of a finite real-valued variable. -/
def secondMomentAverage {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) : ℝ :=
  Probability.avg (fun ω : Ω => A ω ^ (2 : ℕ))

/-- Uniform fourth absolute moment of a finite real-valued variable. -/
def fourthAbsMomentAverage {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) : ℝ :=
  Probability.avg (fun ω : Ω => |A ω| ^ (4 : ℕ))

/-- Mixed second difference of a two-variable comparison functional. -/
def mixedSecondDifference (J : ℝ → ℝ → ℝ) (x y a b : ℝ) : ℝ :=
  J (x + a) (y + b) - J (x + a) y - J x (y + b) + J x y

/--
Decomposition of a joint increment into the two pure coordinate movements and the mixed second
difference.
-/
theorem jointIncrement_eq_pure_add_pure_add_mixedSecondDifference
    (J : ℝ → ℝ → ℝ) (x y a b : ℝ) :
    J (x + a) (y + b) - J x y =
      (J (x + a) y - J x y) +
      (J x (y + b) - J x y) +
      mixedSecondDifference J x y a b := by
  unfold mixedSecondDifference
  ring

/--
Quantitative pure-coordinate Jensen step from a pointwise strong-concavity
quadratic upper bound.

This is the formal version of
`E[J(x + A, y) - J(x, y)] ≤ -(c₀ / 2) E[A²]` once the one-dimensional
Taylor/concavity estimate has been supplied pointwise.
-/
theorem pureCoordinateMovement_le_of_quadraticUpper
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : ℝ → ℝ) (x : ℝ) (A : Ω → ℝ) {slope c α : ℝ}
    (hmean : Probability.avg A = 0)
    (hA2 : secondMomentAverage A = α)
    (hpoint :
      ∀ ω : Ω, φ (x + A ω) - φ x ≤ slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) :
    Probability.avg (fun ω : Ω => φ (x + A ω) - φ x) ≤ -(c / 2) * α := by
  classical
  have havgPoint :
      Probability.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤ Probability.avg (fun ω : Ω => slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ω _ => hpoint ω) (Nat.cast_nonneg _)
  have hright :
      Probability.avg (fun ω : Ω => slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) =
        slope * Probability.avg A - (c / 2) * secondMomentAverage A := by
    unfold secondMomentAverage
    unfold Probability.avg
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  calc
    Probability.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤ Probability.avg (fun ω : Ω => slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) :=
          havgPoint
    _ = -(c / 2) * α := by
          rw [hright, hmean, hA2]
          ring

theorem commonInfluenceError_nonneg
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ commonInfluenceError α β := by
  unfold commonInfluenceError
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hα hβ)

theorem commonInfluenceError_comm (α β : ℝ) :
    commonInfluenceError α β = commonInfluenceError β α := by
  unfold commonInfluenceError
  rw [min_comm]
  ring

theorem alpha_mul_sqrt_le_beta_mul_sqrt_of_le
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α ≤ β) :
    α * Real.sqrt β ≤ β * Real.sqrt α := by
  have hsqrt : Real.sqrt α ≤ Real.sqrt β := Real.sqrt_le_sqrt hαβ
  have hsqrtα_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsqrtβ_nonneg : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hmid :
      Real.sqrt α * (Real.sqrt α * Real.sqrt β)
        ≤
      Real.sqrt α * (Real.sqrt β * Real.sqrt β) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsqrt hsqrtβ_nonneg) hsqrtα_nonneg
  have hαeq : α = Real.sqrt α * Real.sqrt α := by
    rw [← pow_two, Real.sq_sqrt hα]
  have hβeq : β = Real.sqrt β * Real.sqrt β := by
    rw [← pow_two, Real.sq_sqrt hβ]
  calc
    α * Real.sqrt β
        = Real.sqrt α * (Real.sqrt α * Real.sqrt β) := by
          conv_lhs => rw [hαeq]
          ring
    _ ≤ Real.sqrt α * (Real.sqrt β * Real.sqrt β) := hmid
    _ = β * Real.sqrt α := by
          conv_rhs => rw [hβeq]
          ring

/--
The mixed third-moment scale is controlled by the common-influence scale:
`α√β + √α β ≤ 2 √(min α β) (α + β)`.
-/
theorem mixedMomentError_le_two_commonInfluenceError
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    mixedMomentError α β ≤ 2 * commonInfluenceError α β := by
  unfold mixedMomentError commonInfluenceError
  by_cases hαβ : α ≤ β
  · have hterm : α * Real.sqrt β ≤ β * Real.sqrt α :=
      alpha_mul_sqrt_le_beta_mul_sqrt_of_le hα hβ hαβ
    have hsum :
        α * Real.sqrt β + Real.sqrt α * β ≤
          β * Real.sqrt α + Real.sqrt α * β := by
      linarith
    have hnonneg : 0 ≤ Real.sqrt α * α :=
      mul_nonneg (Real.sqrt_nonneg α) hα
    have hmin : min α β = α := min_eq_left hαβ
    rw [hmin]
    calc
      α * Real.sqrt β + Real.sqrt α * β
          ≤ β * Real.sqrt α + Real.sqrt α * β := hsum
      _ = 2 * Real.sqrt α * β := by ring
      _ ≤ 2 * (Real.sqrt α * (α + β)) := by nlinarith
  · have hβα : β ≤ α := le_of_not_ge hαβ
    have hterm : β * Real.sqrt α ≤ α * Real.sqrt β :=
      alpha_mul_sqrt_le_beta_mul_sqrt_of_le hβ hα hβα
    have hsum :
        α * Real.sqrt β + Real.sqrt α * β ≤
          α * Real.sqrt β + α * Real.sqrt β := by
      linarith
    have hnonneg : 0 ≤ Real.sqrt β * β :=
      mul_nonneg (Real.sqrt_nonneg β) hβ
    have hmin : min α β = β := min_eq_right hβα
    rw [hmin]
    calc
      α * Real.sqrt β + Real.sqrt α * β
          ≤ α * Real.sqrt β + α * Real.sqrt β := hsum
      _ = 2 * Real.sqrt β * α := by ring
      _ ≤ 2 * (Real.sqrt β * (α + β)) := by nlinarith

/--
In the comparable-variance case, the pure cubic Taylor remainders are controlled by the mixed
third-moment scale.

The comparison `β / 2 ≤ α ≤ 2β` is written as `α ≤ 2β` and `β ≤ 2α`.
-/
theorem pureThreeHalves_le_two_mixedMomentError_of_comparable
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α ≤ 2 * β) (hβα : β ≤ 2 * α) :
    α * Real.sqrt α + β * Real.sqrt β ≤ 2 * mixedMomentError α β := by
  have hsqrtα_le : Real.sqrt α ≤ 2 * Real.sqrt β := by
    have hα4β : α ≤ 4 * β := by nlinarith
    have hsqrt : Real.sqrt α ≤ Real.sqrt (4 * β) :=
      Real.sqrt_le_sqrt hα4β
    have hsqrt4const : Real.sqrt (4 : ℝ) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    have hsqrt4 : Real.sqrt (4 * β) = 2 * Real.sqrt β := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (4 : ℝ)), hsqrt4const]
    linarith
  have hsqrtβ_le : Real.sqrt β ≤ 2 * Real.sqrt α := by
    have hβ4α : β ≤ 4 * α := by nlinarith
    have hsqrt : Real.sqrt β ≤ Real.sqrt (4 * α) :=
      Real.sqrt_le_sqrt hβ4α
    have hsqrt4const : Real.sqrt (4 : ℝ) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    have hsqrt4 : Real.sqrt (4 * α) = 2 * Real.sqrt α := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (4 : ℝ)), hsqrt4const]
    linarith
  have hA : α * Real.sqrt α ≤ 2 * (α * Real.sqrt β) := by
    calc
      α * Real.sqrt α ≤ α * (2 * Real.sqrt β) :=
        mul_le_mul_of_nonneg_left hsqrtα_le hα
      _ = 2 * (α * Real.sqrt β) := by ring
  have hB : β * Real.sqrt β ≤ 2 * (Real.sqrt α * β) := by
    calc
      β * Real.sqrt β ≤ β * (2 * Real.sqrt α) :=
        mul_le_mul_of_nonneg_left hsqrtβ_le hβ
      _ = 2 * (Real.sqrt α * β) := by ring
  unfold mixedMomentError
  linarith

/--
Comparable-variance Taylor remainders are controlled by the common-influence
scale.
-/
theorem comparableVarianceRemainder_le_six_commonInfluenceError
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α ≤ 2 * β) (hβα : β ≤ 2 * α) :
    comparableVarianceRemainder α β ≤ 6 * commonInfluenceError α β := by
  have hpure :
      α * Real.sqrt α + β * Real.sqrt β ≤ 2 * mixedMomentError α β :=
    pureThreeHalves_le_two_mixedMomentError_of_comparable hα hβ hαβ hβα
  have hmixed :
      mixedMomentError α β ≤ 2 * commonInfluenceError α β :=
    mixedMomentError_le_two_commonInfluenceError hα hβ
  unfold comparableVarianceRemainder
  nlinarith

/--
Comparable-variance control with an arbitrary comparison constant.

The hypotheses `α ≤ L^2 β` and `β ≤ L^2 α` are the exact form needed after the
unabsorbed separated case has forced the smaller variance to be a fixed
fraction of the larger one.
-/
theorem pureThreeHalves_le_L_mul_mixedMomentError_of_sqComparable
    {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hαβ : α ≤ L ^ (2 : ℕ) * β) (hβα : β ≤ L ^ (2 : ℕ) * α) :
    α * Real.sqrt α + β * Real.sqrt β ≤ L * mixedMomentError α β := by
  have hsqrtα_le : Real.sqrt α ≤ L * Real.sqrt β := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg hL (Real.sqrt_nonneg β)
    · calc
        α ≤ L ^ (2 : ℕ) * β := hαβ
        _ = (L * Real.sqrt β) ^ (2 : ℕ) := by
              rw [mul_pow, Real.sq_sqrt hβ]
  have hsqrtβ_le : Real.sqrt β ≤ L * Real.sqrt α := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg hL (Real.sqrt_nonneg α)
    · calc
        β ≤ L ^ (2 : ℕ) * α := hβα
        _ = (L * Real.sqrt α) ^ (2 : ℕ) := by
              rw [mul_pow, Real.sq_sqrt hα]
  have hA : α * Real.sqrt α ≤ L * (α * Real.sqrt β) := by
    calc
      α * Real.sqrt α ≤ α * (L * Real.sqrt β) :=
        mul_le_mul_of_nonneg_left hsqrtα_le hα
      _ = L * (α * Real.sqrt β) := by ring
  have hB : β * Real.sqrt β ≤ L * (Real.sqrt α * β) := by
    calc
      β * Real.sqrt β ≤ β * (L * Real.sqrt α) :=
        mul_le_mul_of_nonneg_left hsqrtβ_le hβ
      _ = L * (Real.sqrt α * β) := by ring
  unfold mixedMomentError
  nlinarith

/--
The comparable-variance Taylor remainder is controlled by common influence
with an arbitrary comparison constant.
-/
theorem comparableVarianceRemainder_le_of_sqComparable
    {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hαβ : α ≤ L ^ (2 : ℕ) * β) (hβα : β ≤ L ^ (2 : ℕ) * α) :
    comparableVarianceRemainder α β ≤ 2 * (L + 1) * commonInfluenceError α β := by
  have hpure :
      α * Real.sqrt α + β * Real.sqrt β ≤ L * mixedMomentError α β :=
    pureThreeHalves_le_L_mul_mixedMomentError_of_sqComparable hα hβ hL hαβ hβα
  have hmixed :
      mixedMomentError α β ≤ 2 * commonInfluenceError α β :=
    mixedMomentError_le_two_commonInfluenceError hα hβ
  have hL1 : 0 ≤ L + 1 := by linarith
  have htotal :
      comparableVarianceRemainder α β ≤ (L + 1) * mixedMomentError α β := by
    unfold comparableVarianceRemainder
    nlinarith
  calc
    comparableVarianceRemainder α β
        ≤ (L + 1) * mixedMomentError α β := htotal
    _ ≤ (L + 1) * (2 * commonInfluenceError α β) :=
          mul_le_mul_of_nonneg_left hmixed hL1
    _ = 2 * (L + 1) * commonInfluenceError α β := by ring

/--
Every pair of nonnegative variances is either comparable at factor `2`, or one
of the two separated cases holds with the larger variance positive.

The positivity clauses keep later separated-case lemmas away from the degenerate
zero-variance case, where both variances are already comparable.
-/
theorem variance_comparable_or_leftSeparated_or_rightSeparated
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α ≤ 2 * β ∧ β ≤ 2 * α) ∨
      (0 < α ∧ β ≤ (1 / 2) * α) ∨
      (0 < β ∧ α ≤ (1 / 2) * β) := by
  by_cases hleft : β ≤ (1 / 2) * α
  · by_cases hαpos : 0 < α
    · exact Or.inr (Or.inl ⟨hαpos, hleft⟩)
    · have hαzero : α = 0 := le_antisymm (le_of_not_gt hαpos) hα
      have hβzero : β = 0 := by
        have : β ≤ 0 := by nlinarith
        exact le_antisymm this hβ
      left
      rw [hαzero, hβzero]
      constructor <;> norm_num
  · by_cases hright : α ≤ (1 / 2) * β
    · by_cases hβpos : 0 < β
      · exact Or.inr (Or.inr ⟨hβpos, hright⟩)
      · have hβzero : β = 0 := le_antisymm (le_of_not_gt hβpos) hβ
        have hαzero : α = 0 := by
          have : α ≤ 0 := by nlinarith
          exact le_antisymm this hα
        left
        rw [hαzero, hβzero]
        constructor <;> norm_num
    · left
      constructor <;> linarith

/--
Quadratic cancellation in the one-coordinate replacement proof.

The Borell Hessian inequality applied to `s = sqrt α`, `t = sqrt β`, together
with maximal correlation and `Jxy ≥ 0`, makes the whole second-order Taylor
contribution nonpositive.
-/
theorem borellQuadraticContribution_nonpos
    {Jxx Jxy Jyy ρ α β cov : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0) :
    (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 := by
  have hm := hmatrix (Real.sqrt α) (Real.sqrt β)
  have hma : (Real.sqrt α) ^ (2 : ℕ) = α := by
    exact Real.sq_sqrt hα
  have hmb : (Real.sqrt β) ^ (2 : ℕ) = β := by
    exact Real.sq_sqrt hβ
  have hm' :
      Jxx * α + 2 * ρ * Jxy * (Real.sqrt α * Real.sqrt β) +
        Jyy * β ≤ 0 := by
    simpa [hma, hmb] using hm
  have hcov_mul :
      Jxy * cov ≤ Jxy * (ρ * (Real.sqrt α * Real.sqrt β)) :=
    mul_le_mul_of_nonneg_left hcov hJxy
  have hcov_mul' :
      Jxy * cov ≤ ρ * Jxy * (Real.sqrt α * Real.sqrt β) := by
    calc
      Jxy * cov ≤ Jxy * (ρ * (Real.sqrt α * Real.sqrt β)) := hcov_mul
      _ = ρ * Jxy * (Real.sqrt α * Real.sqrt β) := by ring
  nlinarith

/--
The averaged one-coordinate replacement reduction, given the analytic Taylor estimate.

The hypothesis `hTaylor` is the analytic input: after expanding the regularized Borell functional
in one coordinate and bounding the mixed third-order remainder, the increase is at most the
quadratic Taylor form plus `C * mixedMomentError α β`.  This theorem performs the Borell-matrix
cancellation of the quadratic form and converts the mixed third-moment scale into the
common-influence scale.
-/
theorem oneCoordinateReplacement_le_of_averagedTaylorBound
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C * mixedMomentError α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 2 * C * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hmixed :
      mixedMomentError α β ≤ 2 * commonInfluenceError α β :=
    mixedMomentError_le_two_commonInfluenceError hα hβ
  have hmixedC :
      C * mixedMomentError α β ≤ C * (2 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hmixed hC
  have hinc :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ 2 * C * commonInfluenceError α β := by
    calc
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C * mixedMomentError α β := hTaylor
      _ ≤ 0 + C * (2 * commonInfluenceError α β) :=
            add_le_add hquad hmixedC
      _ = 2 * C * commonInfluenceError α β := by ring
  linarith

/--
Mixed third-moment average appearing in the Taylor remainder of the
one-coordinate replacement lemma.
-/
def mixedThirdMomentAverage {Ω : Type*} [Fintype Ω] (A B : Ω → ℝ) : ℝ :=
  Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ) * |B ω| + |A ω| * |B ω| ^ (2 : ℕ))

/-- Finite-average Cauchy-Schwarz in the form used for mixed moments. -/
theorem avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    Probability.avg (fun ω : Ω => f ω * g ω)
      ≤ Real.sqrt (Probability.avg (fun ω : Ω => f ω ^ (2 : ℕ))) *
        Real.sqrt (Probability.avg (fun ω : Ω => g ω ^ (2 : ℕ))) := by
  classical
  unfold Probability.avg
  have hcs :
      (∑ ω : Ω, f ω * g ω)
        ≤ Real.sqrt (∑ ω : Ω, f ω ^ (2 : ℕ)) *
          Real.sqrt (∑ ω : Ω, g ω ^ (2 : ℕ)) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset Ω)) f g
  have hcard_pos : (0 : ℝ) < Fintype.card Ω :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hf_nonneg : 0 ≤ ∑ ω : Ω, f ω ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_nonneg : 0 ≤ ∑ ω : Ω, g ω ^ (2 : ℕ) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (∑ ω : Ω, f ω * g ω) / (Fintype.card Ω : ℝ)
        ≤ (Real.sqrt (∑ ω : Ω, f ω ^ (2 : ℕ)) *
            Real.sqrt (∑ ω : Ω, g ω ^ (2 : ℕ))) /
          (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right hcs hcard_pos.le
    _ = Real.sqrt ((∑ ω : Ω, f ω ^ (2 : ℕ)) / (Fintype.card Ω : ℝ)) *
        Real.sqrt ((∑ ω : Ω, g ω ^ (2 : ℕ)) / (Fintype.card Ω : ℝ)) := by
          rw [Real.sqrt_div hf_nonneg, Real.sqrt_div hg_nonneg]
          rw [div_mul_div_comm]
          congr 1
          rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
          rw [← sq, Real.sqrt_sq hcard_pos.le]

/--
Cauchy-Schwarz turns fourth-moment bounds for the two one-coordinate
increments into the mixed third-moment bound required by the replacement
lemma.
-/
theorem mixedThirdMomentAverage_le_of_sqrtFourthMomentBounds
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A B : Ω → ℝ)
    {α β K : ℝ}
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hA4 : Real.sqrt (fourthAbsMomentAverage A) ≤ K * α)
    (hB4 : Real.sqrt (fourthAbsMomentAverage B) ≤ K * β) :
    mixedThirdMomentAverage A B ≤ K * mixedMomentError α β := by
  have hA2_plain :
      Probability.avg (fun ω : Ω => A ω ^ (2 : ℕ)) = α := by
    simpa [secondMomentAverage] using hA2
  have hB2_plain :
      Probability.avg (fun ω : Ω => B ω ^ (2 : ℕ)) = β := by
    simpa [secondMomentAverage] using hB2
  have hA2_abs :
      Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ)) = α := by
    rw [← hA2_plain]
    refine Probability.avg_eq_of_const ?_
    intro ω
    exact sq_abs (A ω)
  have hB2_abs :
      Probability.avg (fun ω : Ω => |B ω| ^ (2 : ℕ)) = β := by
    rw [← hB2_plain]
    refine Probability.avg_eq_of_const ?_
    intro ω
    exact sq_abs (B ω)
  have hA4_plain :
      Probability.avg (fun ω : Ω => (A ω ^ (2 : ℕ)) ^ (2 : ℕ)) =
        fourthAbsMomentAverage A := by
    unfold fourthAbsMomentAverage
    refine Probability.avg_eq_of_const ?_
    intro ω
    conv_lhs => rw [← sq_abs (A ω)]
    ring
  have hB4_plain :
      Probability.avg (fun ω : Ω => (B ω ^ (2 : ℕ)) ^ (2 : ℕ)) =
        fourthAbsMomentAverage B := by
    unfold fourthAbsMomentAverage
    refine Probability.avg_eq_of_const ?_
    intro ω
    conv_lhs => rw [← sq_abs (B ω)]
    ring
  have htermAB :
      Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ) * |B ω|)
        ≤ K * α * Real.sqrt β := by
    have hcs :=
      avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := Ω) (fun ω : Ω => |A ω| ^ (2 : ℕ)) (fun ω : Ω => |B ω|)
    have hcs' :
        Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ) * |B ω|)
          ≤ Real.sqrt (fourthAbsMomentAverage A) * Real.sqrt β := by
      simpa [hA4_plain, hB2_plain, sq_abs] using hcs
    calc
      Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ) * |B ω|)
          ≤ Real.sqrt (fourthAbsMomentAverage A) * Real.sqrt β := hcs'
      _ ≤ (K * α) * Real.sqrt β :=
            mul_le_mul_of_nonneg_right hA4 (Real.sqrt_nonneg β)
      _ = K * α * Real.sqrt β := by ring
  have htermBA :
      Probability.avg (fun ω : Ω => |A ω| * |B ω| ^ (2 : ℕ))
        ≤ Real.sqrt α * (K * β) := by
    have hcs :=
      avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := Ω) (fun ω : Ω => |A ω|) (fun ω : Ω => |B ω| ^ (2 : ℕ))
    have hcs' :
        Probability.avg (fun ω : Ω => |A ω| * |B ω| ^ (2 : ℕ))
          ≤ Real.sqrt α * Real.sqrt (fourthAbsMomentAverage B) := by
      simpa [hA2_plain, hB4_plain, sq_abs] using hcs
    calc
      Probability.avg (fun ω : Ω => |A ω| * |B ω| ^ (2 : ℕ))
          ≤ Real.sqrt α * Real.sqrt (fourthAbsMomentAverage B) := hcs'
      _ ≤ Real.sqrt α * (K * β) :=
            mul_le_mul_of_nonneg_left hB4 (Real.sqrt_nonneg α)
  have hsplit :
      mixedThirdMomentAverage A B =
        Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ) * |B ω|) +
        Probability.avg (fun ω : Ω => |A ω| * |B ω| ^ (2 : ℕ)) := by
    unfold mixedThirdMomentAverage Probability.avg
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplit]
  unfold mixedMomentError
  nlinarith

/--
Convert a fourth-moment growth bound into the square-root fourth-moment bound
used by Cauchy-Schwarz.
-/
theorem sqrt_fourthAbsMomentAverage_le_of_fourthAbsMomentAverage_le_sq
    {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) {α K : ℝ}
    (hα : 0 ≤ α) (hK : 0 ≤ K)
    (h4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ)) :
    Real.sqrt (fourthAbsMomentAverage A) ≤ K * α := by
  rw [Real.sqrt_le_iff]
  exact ⟨mul_nonneg hK hα, h4⟩

/--
Mixed third moments from the standard fourth-moment growth form
`E|A|^4 ≤ (K E[A^2])^2`.
-/
theorem mixedThirdMomentAverage_le_of_fourthMomentBounds
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A B : Ω → ℝ)
    {α β K : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ)) :
    mixedThirdMomentAverage A B ≤ K * mixedMomentError α β := by
  exact mixedThirdMomentAverage_le_of_sqrtFourthMomentBounds
    (A := A) (B := B) (α := α) (β := β) (K := K)
    hA2 hB2
    (sqrt_fourthAbsMomentAverage_le_of_fourthAbsMomentAverage_le_sq
      (A := A) hα hK hA4)
    (sqrt_fourthAbsMomentAverage_le_of_fourthAbsMomentAverage_le_sq
      (A := B) hβ hK hB4)

/--
One-coordinate replacement from a concrete mixed-third-moment Taylor remainder.

Compared with `oneCoordinateReplacement_le_of_averagedTaylorBound`, the Taylor remainder is still
expressed as an average of `|A|^2 |B| + |A| |B|^2`, and `hMoment` is the finite-coordinate or
hypercontractive estimate converting it to `K * (α √β + √α β)`.
-/
theorem oneCoordinateReplacement_le_of_mixedThirdMomentBound
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C₃ K : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C₃ * mixedThirdMomentAverage A B)
    (hMoment :
      mixedThirdMomentAverage A B ≤ K * mixedMomentError α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 2 * (C₃ * K) * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hrem :
      C₃ * mixedThirdMomentAverage A B ≤ C₃ * (K * mixedMomentError α β) :=
    mul_le_mul_of_nonneg_left hMoment hC₃
  have hrem' :
      C₃ * mixedThirdMomentAverage A B ≤ (C₃ * K) * mixedMomentError α β := by
    calc
      C₃ * mixedThirdMomentAverage A B
          ≤ C₃ * (K * mixedMomentError α β) := hrem
      _ = (C₃ * K) * mixedMomentError α β := by ring
  have hcoeff : 0 ≤ C₃ * K := mul_nonneg hC₃ hK
  have hmixed :
      mixedMomentError α β ≤ 2 * commonInfluenceError α β :=
    mixedMomentError_le_two_commonInfluenceError hα hβ
  have hmixedC :
      (C₃ * K) * mixedMomentError α β
        ≤ (C₃ * K) * (2 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hmixed hcoeff
  have hinc :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ 2 * (C₃ * K) * commonInfluenceError α β := by
    calc
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C₃ * mixedThirdMomentAverage A B := hTaylor
      _ ≤ 0 + (C₃ * K) * mixedMomentError α β :=
            add_le_add hquad hrem'
      _ ≤ 0 + (C₃ * K) * (2 * commonInfluenceError α β) :=
            by simpa [zero_add] using hmixedC
      _ = 2 * (C₃ * K) * commonInfluenceError α β := by ring
  linarith

/--
The comparable-variance case of the one-coordinate replacement proof.

Here the analytic Taylor input may still contain the pure cubic remainders `α√α + β√β`;
comparability of the endpoint variances converts those terms to the common-influence scale after
the Borell quadratic cancellation.
-/
theorem oneCoordinateReplacement_le_of_comparableTaylorRemainder
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hαβ : α ≤ 2 * β) (hβα : β ≤ 2 * α)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 6 * C * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hrem :
      comparableVarianceRemainder α β ≤ 6 * commonInfluenceError α β :=
    comparableVarianceRemainder_le_six_commonInfluenceError hα hβ hαβ hβα
  have hremC :
      C * comparableVarianceRemainder α β
        ≤ C * (6 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hrem hC
  have hinc :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ 6 * C * commonInfluenceError α β := by
    calc
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C * comparableVarianceRemainder α β := hTaylor
      _ ≤ 0 + C * (6 * commonInfluenceError α β) :=
            add_le_add hquad hremC
      _ = 6 * C * commonInfluenceError α β := by ring
  linarith

/--
The comparable-variance case with an arbitrary comparison constant.

This is used in the separated-variance case: once failed absorption shows that `α` and `β` are
comparable with some constant depending on `J`, the same Taylor/Borell cancellation gives a
common-influence bound with that enlarged constant.
-/
theorem oneCoordinateReplacement_le_of_sqComparableTaylorRemainder
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hαβ : α ≤ L ^ (2 : ℕ) * β) (hβα : β ≤ L ^ (2 : ℕ) * α)
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hquad :
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β ≤ 0 :=
    borellQuadraticContribution_nonpos hα hβ hJxy hcov hmatrix
  have hrem :
      comparableVarianceRemainder α β ≤
        2 * (L + 1) * commonInfluenceError α β :=
    comparableVarianceRemainder_le_of_sqComparable hα hβ hL hαβ hβα
  have hremC :
      C * comparableVarianceRemainder α β
        ≤ C * (2 * (L + 1) * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hrem hC
  have hinc :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ 2 * (L + 1) * C * commonInfluenceError α β := by
    calc
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
          ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
              C * comparableVarianceRemainder α β := hTaylor
      _ ≤ 0 + C * (2 * (L + 1) * commonInfluenceError α β) :=
            add_le_add hquad hremC
      _ = 2 * (L + 1) * C * commonInfluenceError α β := by ring
  linarith

/--
Separated-variance absorption arithmetic.

In the separated case, strong concavity contributes `-(c₀ / 2) * α`.  If the leading mixed
covariance term is at most `(c₀ / 4) * α`, then one quarter of the concavity margin remains.
-/
theorem covarianceTerm_absorbed_by_strongConcavity
    {α β c₀ C₁ : ℝ}
    (hcov : C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * α) :
    -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β)
      ≤ -(c₀ / 4) * α := by
  linarith

/--
The absorbed separated-variance case of the one-coordinate replacement proof.

After strong concavity absorbs the leading mixed covariance term, only the mixed third-moment
error remains, and it is converted to the common-influence scale.
-/
theorem separatedAbsorbedIncrement_le_commonInfluenceError
    {E base α β c₀ C₁ C₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc₀ : 0 ≤ c₀) (hC₂ : 0 ≤ C₂)
    (habsorb : C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * α)
    (hinc :
      E - base ≤
        -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
          C₂ * mixedMomentError α β) :
    E ≤ base + 2 * C₂ * commonInfluenceError α β := by
  have hpureCov :
      -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β)
        ≤ -(c₀ / 4) * α :=
    covarianceTerm_absorbed_by_strongConcavity habsorb
  have hnegative : -(c₀ / 4) * α ≤ 0 := by nlinarith
  have hmixed :
      mixedMomentError α β ≤ 2 * commonInfluenceError α β :=
    mixedMomentError_le_two_commonInfluenceError hα hβ
  have hmixedC :
      C₂ * mixedMomentError α β ≤ C₂ * (2 * commonInfluenceError α β) :=
    mul_le_mul_of_nonneg_left hmixed hC₂
  have hdelta : E - base ≤ 2 * C₂ * commonInfluenceError α β := by
    calc
      E - base
          ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
              C₂ * mixedMomentError α β := hinc
      _ ≤ -(c₀ / 4) * α + C₂ * mixedMomentError α β :=
            by linarith
      _ ≤ 0 + C₂ * mixedMomentError α β :=
            by linarith
      _ ≤ 0 + C₂ * (2 * commonInfluenceError α β) :=
            by simpa [zero_add] using hmixedC
      _ = 2 * C₂ * commonInfluenceError α β := by ring
  linarith

/--
If the mixed covariance term is not absorbed in the separated-variance
argument, then the smaller variance is still comparable to the larger one,
with a constant depending only on the analytic derivative bounds.

This formalizes the separated-variance quantitative step:
from `(c₀ / 4) α < C₁ sqrt α sqrt β`, derive
`((c₀ / (4 C₁))^2) α < β`.
-/
theorem variance_lower_bound_of_covariance_not_absorbed
    {α β c₀ C₁ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hunabsorbed :
      (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β)) :
    (c₀ / (4 * C₁)) ^ (2 : ℕ) * α < β := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos_of_pos hα
  have hαsq : Real.sqrt α * Real.sqrt α = α :=
    Real.mul_self_sqrt hα.le
  have hunabsorbed' :
      (c₀ / 4) * (Real.sqrt α * Real.sqrt α)
        < C₁ * (Real.sqrt α * Real.sqrt β) := by
    calc
      (c₀ / 4) * (Real.sqrt α * Real.sqrt α)
          = (c₀ / 4) * α := by rw [hαsq]
      _ < C₁ * (Real.sqrt α * Real.sqrt β) := hunabsorbed
  have hafterSqrt :
      (c₀ / 4) * Real.sqrt α < C₁ * Real.sqrt β := by
    have hmul :
        Real.sqrt α * ((c₀ / 4) * Real.sqrt α)
          < Real.sqrt α * (C₁ * Real.sqrt β) := by
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hsα.le
  have hafterC₁ :
      ((c₀ / 4) * Real.sqrt α) / C₁ < Real.sqrt β := by
    exact (div_lt_iff₀ hC₁).2 (by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hafterSqrt)
  have hsbound :
      (c₀ / (4 * C₁)) * Real.sqrt α < Real.sqrt β := by
    calc
      (c₀ / (4 * C₁)) * Real.sqrt α
          = ((c₀ / 4) * Real.sqrt α) / C₁ := by
              field_simp [ne_of_gt hC₁]
      _ < Real.sqrt β := hafterC₁
  have hcoef_nonneg : 0 ≤ c₀ / (4 * C₁) := by positivity
  have hleft_nonneg : 0 ≤ (c₀ / (4 * C₁)) * Real.sqrt α :=
    mul_nonneg hcoef_nonneg (Real.sqrt_nonneg α)
  have hsquares :
      ((c₀ / (4 * C₁)) * Real.sqrt α) ^ (2 : ℕ)
        < (Real.sqrt β) ^ (2 : ℕ) :=
    (sq_lt_sq₀ hleft_nonneg (Real.sqrt_nonneg β)).2 hsbound
  have hleft_eq :
      ((c₀ / (4 * C₁)) * Real.sqrt α) ^ (2 : ℕ)
        = (c₀ / (4 * C₁)) ^ (2 : ℕ) * α := by
    rw [mul_pow, Real.sq_sqrt hα.le]
  have hright_eq : (Real.sqrt β) ^ (2 : ℕ) = β :=
    Real.sq_sqrt hβ
  nlinarith

/--
Failed absorption in the separated case produces the comparability hypotheses of the
arbitrary-constant comparable-variance case.

The assumptions on `L` say that it is chosen large enough for both sources of comparison: the
lower bound forced by failed absorption and the separation hypothesis `β ≤ α / 2`.
-/
theorem sqComparable_of_covariance_not_absorbed
    {α β c₀ C₁ L : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hsep : β ≤ (1 / 2) * α)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β)) :
    α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α := by
  have hlower :
      (c₀ / (4 * C₁)) ^ (2 : ℕ) * α < β :=
    variance_lower_bound_of_covariance_not_absorbed hα hβ hc₀ hC₁ hunabsorbed
  constructor
  · have hscale :
        α ≤ (L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ)) * α := by
      calc
        α = 1 * α := by ring
        _ ≤ (L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ)) * α :=
              mul_le_mul_of_nonneg_right hL_absorb hα.le
    have hlower_le :
        (c₀ / (4 * C₁)) ^ (2 : ℕ) * α ≤ β :=
      le_of_lt hlower
    calc
      α ≤ (L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ)) * α := hscale
      _ = L ^ (2 : ℕ) * ((c₀ / (4 * C₁)) ^ (2 : ℕ) * α) := by ring
      _ ≤ L ^ (2 : ℕ) * β :=
            mul_le_mul_of_nonneg_left hlower_le (sq_nonneg L)
  · calc
      β ≤ (1 / 2) * α := hsep
      _ ≤ L ^ (2 : ℕ) * α :=
            mul_le_mul_of_nonneg_right hL_sep hα.le

/--
The unabsorbed separated-variance case of the one-coordinate replacement proof.

Failed absorption forces square-comparability with an enlarged constant `L`, and the proof
reduces to the comparable-variance Taylor/Borell case.
-/
theorem oneCoordinateReplacement_le_of_unabsorbedSeparatedTaylorRemainder
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C c₀ C₁ L : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : β ≤ (1 / 2) * α)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hcomp :
      α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α :=
    sqComparable_of_covariance_not_absorbed
      hα hβ hc₀ hC₁ hsep hL_absorb hL_sep hunabsorbed
  exact oneCoordinateReplacement_le_of_sqComparableTaylorRemainder
    (J := J) (x := x) (y := y) (A := A) (B := B)
    (hα := hα.le) (hβ := hβ) (hC := hC) (hL := hL)
    (hαβ := hcomp.1) (hβα := hcomp.2) hJxy hcov hmatrix hTaylor

/--
Symmetric form of `sqComparable_of_covariance_not_absorbed`, for the separated
case `α ≤ β / 2`.
-/
theorem sqComparable_of_covariance_not_absorbed_symm
    {α β c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hsep : α ≤ (1 / 2) * β)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β)) :
    α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α := by
  have hunabsorbed' :
      (c₀ / 4) * β < C₁ * (Real.sqrt β * Real.sqrt α) := by
    calc
      (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β) := hunabsorbed
      _ = C₁ * (Real.sqrt β * Real.sqrt α) := by ring
  have hcomp :
      β ≤ L ^ (2 : ℕ) * α ∧ α ≤ L ^ (2 : ℕ) * β :=
    sqComparable_of_covariance_not_absorbed
      (α := β) (β := α) (c₀ := c₀) (C₁ := C₁) (L := L)
      hβ hα hc₀ hC₁ hsep hL_absorb hL_sep hunabsorbed'
  exact ⟨hcomp.2, hcomp.1⟩

/--
Symmetric unabsorbed separated case, used when `α` is the smaller variance.
-/
theorem oneCoordinateReplacement_le_of_unabsorbedSeparatedTaylorRemainder_symm
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov C c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : α ≤ (1 / 2) * β)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hunabsorbed :
      (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          C * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + 2 * (L + 1) * C * commonInfluenceError α β := by
  have hcomp :
      α ≤ L ^ (2 : ℕ) * β ∧ β ≤ L ^ (2 : ℕ) * α :=
    sqComparable_of_covariance_not_absorbed_symm
      hα hβ hc₀ hC₁ hsep hL_absorb hL_sep hunabsorbed
  exact oneCoordinateReplacement_le_of_sqComparableTaylorRemainder
    (J := J) (x := x) (y := y) (A := A) (B := B)
    (hα := hα) (hβ := hβ.le) (hC := hC) (hL := hL)
    (hαβ := hcomp.1) (hβα := hcomp.2) hJxy hcov hmatrix hTaylor

/--
The full left-separated case: either strong concavity absorbs the leading covariance, or failed
absorption reduces the proof to the comparable-variance case with an enlarged constant.
-/
theorem oneCoordinateReplacement_le_of_leftSeparatedTaylorAlternatives
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : β ≤ (1 / 2) * α)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (habsorbedIncrement :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
          Csep * mixedMomentError α β)
    (hcomparableTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          Ccomp * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        max (2 * Csep) (2 * (L + 1) * Ccomp) * commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα.le hβ
  by_cases habsorb :
      C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * α
  · have hbranch :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 2 * Csep * commonInfluenceError α β :=
      separatedAbsorbedIncrement_le_commonInfluenceError
        (E := Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)))
        (base := J x y) (α := α) (β := β) (c₀ := c₀) (C₁ := C₁)
        (C₂ := Csep) hα.le hβ hc₀.le hCsep habsorb habsorbedIncrement
    have hconst : 2 * Csep ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_left _ _
    have hscale :
        2 * Csep * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · have hunabsorbed :
        (c₀ / 4) * α < C₁ * (Real.sqrt α * Real.sqrt β) :=
      lt_of_not_ge habsorb
    have hbranch :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 2 * (L + 1) * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacement_le_of_unabsorbedSeparatedTaylorRemainder
        (J := J) (x := x) (y := y) (A := A) (B := B)
        (hα := hα) (hβ := hβ) (hC := hCcomp) (hc₀ := hc₀)
        (hC₁ := hC₁) (hL := hL) (hsep := hsep)
        (hL_absorb := hL_absorb) (hL_sep := hL_sep)
        (hunabsorbed := hunabsorbed) hJxy hcov hmatrix hcomparableTaylor
    have hconst :
        2 * (L + 1) * Ccomp ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_right _ _
    have hscale :
        2 * (L + 1) * Ccomp * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith

/--
The full right-separated case: the symmetric counterpart of
`oneCoordinateReplacement_le_of_leftSeparatedTaylorAlternatives`.
-/
theorem oneCoordinateReplacement_le_of_rightSeparatedTaylorAlternatives
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hsep : α ≤ (1 / 2) * β)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (habsorbedIncrement :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
          Csep * mixedMomentError α β)
    (hcomparableTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          Ccomp * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        max (2 * Csep) (2 * (L + 1) * Ccomp) * commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα hβ.le
  by_cases habsorb :
      C₁ * (Real.sqrt α * Real.sqrt β) ≤ (c₀ / 4) * β
  · have habsorbSwap :
        C₁ * (Real.sqrt β * Real.sqrt α) ≤ (c₀ / 4) * β := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using habsorb
    have hincSwap :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt β * Real.sqrt α) +
          Csep * mixedMomentError β α := by
      simpa [mixedMomentError_comm, mul_comm, mul_left_comm, mul_assoc] using
        habsorbedIncrement
    have hbranchSwap :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 2 * Csep * commonInfluenceError β α :=
      separatedAbsorbedIncrement_le_commonInfluenceError
        (E := Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)))
        (base := J x y) (α := β) (β := α) (c₀ := c₀) (C₁ := C₁)
        (C₂ := Csep) hβ.le hα hc₀.le hCsep habsorbSwap hincSwap
    have hbranch :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 2 * Csep * commonInfluenceError α β := by
      simpa [commonInfluenceError_comm] using hbranchSwap
    have hconst : 2 * Csep ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_left _ _
    have hscale :
        2 * Csep * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · have hunabsorbed :
        (c₀ / 4) * β < C₁ * (Real.sqrt α * Real.sqrt β) :=
      lt_of_not_ge habsorb
    have hbranch :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 2 * (L + 1) * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacement_le_of_unabsorbedSeparatedTaylorRemainder_symm
        (J := J) (x := x) (y := y) (A := A) (B := B)
        (hα := hα) (hβ := hβ) (hC := hCcomp) (hc₀ := hc₀)
        (hC₁ := hC₁) (hL := hL) (hsep := hsep)
        (hL_absorb := hL_absorb) (hL_sep := hL_sep)
        (hunabsorbed := hunabsorbed) hJxy hcov hmatrix hcomparableTaylor
    have hconst :
        2 * (L + 1) * Ccomp ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) :=
      le_max_right _ _
    have hscale :
        2 * (L + 1) * Ccomp * commonInfluenceError α β
          ≤ max (2 * Csep) (2 * (L + 1) * Ccomp) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith

/--
Full case split for the one-coordinate replacement lemma.

This theorem combines the comparable-variance case and the two separated-variance cases.  Its
remaining hypotheses are the analytic Taylor estimates for the comparison function in the
comparable and separated regimes.
-/
theorem oneCoordinateReplacement_le_of_taylorAlternatives
    {Ω : Type*} [Fintype Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxx Jxy Jyy ρ α β cov Csep Ccomp c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCsep : 0 ≤ Csep) (hCcomp : 0 ≤ Ccomp)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hJxy : 0 ≤ Jxy)
    (hcov : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hleftAbsorbedIncrement :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
          Csep * mixedMomentError α β)
    (hrightAbsorbedIncrement :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
          Csep * mixedMomentError α β)
    (hcomparableTaylor :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          Ccomp * comparableVarianceRemainder α β) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
          commonInfluenceError α β := by
  have hcommon :
      0 ≤ commonInfluenceError α β :=
    commonInfluenceError_nonneg hα hβ
  rcases variance_comparable_or_leftSeparated_or_rightSeparated hα hβ with
    hcomp | hsepCases
  · have hbranch :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
        ≤ J x y + 6 * Ccomp * commonInfluenceError α β :=
      oneCoordinateReplacement_le_of_comparableTaylorRemainder
        (J := J) (x := x) (y := y) (A := A) (B := B)
        (hα := hα) (hβ := hβ) (hC := hCcomp)
        (hαβ := hcomp.1) (hβα := hcomp.2) hJxy hcov hmatrix
        hcomparableTaylor
    have hconst :
        6 * Ccomp ≤
          max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
      le_max_left _ _
    have hscale :
        6 * Ccomp * commonInfluenceError α β
          ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
            commonInfluenceError α β :=
      mul_le_mul_of_nonneg_right hconst hcommon
    linarith
  · rcases hsepCases with hleft | hright
    · have hbranch :
        Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
          ≤ J x y +
            max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β :=
        oneCoordinateReplacement_le_of_leftSeparatedTaylorAlternatives
          (J := J) (x := x) (y := y) (A := A) (B := B)
          (hα := hleft.1) (hβ := hβ) (hCsep := hCsep)
          (hCcomp := hCcomp) (hc₀ := hc₀) (hC₁ := hC₁)
          (hL := hL) (hsep := hleft.2)
          (hL_absorb := hL_absorb) (hL_sep := hL_sep)
          hJxy hcov hmatrix hleftAbsorbedIncrement hcomparableTaylor
      have hconst :
          max (2 * Csep) (2 * (L + 1) * Ccomp)
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
        le_max_right _ _
      have hscale :
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
              commonInfluenceError α β :=
        mul_le_mul_of_nonneg_right hconst hcommon
      linarith
    · have hbranch :
        Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
          ≤ J x y +
            max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β :=
        oneCoordinateReplacement_le_of_rightSeparatedTaylorAlternatives
          (J := J) (x := x) (y := y) (A := A) (B := B)
          (hα := hα) (hβ := hright.1) (hCsep := hCsep)
          (hCcomp := hCcomp) (hc₀ := hc₀) (hC₁ := hC₁)
          (hL := hL) (hsep := hright.2)
          (hL_absorb := hL_absorb) (hL_sep := hL_sep)
          hJxy hcov hmatrix hrightAbsorbedIncrement hcomparableTaylor
      have hconst :
          max (2 * Csep) (2 * (L + 1) * Ccomp)
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) :=
        le_max_right _ _
      have hscale :
          max (2 * Csep) (2 * (L + 1) * Ccomp) *
              commonInfluenceError α β
            ≤ max (6 * Ccomp) (max (2 * Csep) (2 * (L + 1) * Ccomp)) *
              commonInfluenceError α β :=
        mul_le_mul_of_nonneg_right hconst hcommon
      linarith

end

end
end UniqueGames
