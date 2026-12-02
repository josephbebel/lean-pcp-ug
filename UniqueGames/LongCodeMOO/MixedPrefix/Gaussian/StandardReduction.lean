import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.HypercontractiveReduction

/-!
# From the constant `(2√2)^d` to `(8√q)^d`

The finite-Hermite cubic bound for the Gaussian last-coordinate block with the standard
constant `(2√2)^d` implies the same bound with the weaker `q`-ary constant `(8√q)^d`, since
`2√2 ≤ 8√q` for `q ≥ 1` and the block mass is nonnegative.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian

noncomputable section

/-- The finite-Hermite cubic bound for the Gaussian last-coordinate block with the standard
constant, asserted uniformly over `R`, `d`, `i` and `h`:
`E|P|³ ≤ (2√2)^d · (longCodeCanonicalGaussianLastCoordBlockMass d i h)^{3/2}`. -/
def MooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R], ∀ d : ℕ, ∀ i : Fin R, ∀ h : LongCodeRealFunc q R,
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ 3)
      ≤
    (2 * Real.sqrt 2) ^ d *
      (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ)

lemma mooGaussianFiniteHermiteStandard_const_le_qary
    (q : ℕ) [NeZero q] (D : ℕ) :
    (2 * Real.sqrt 2 : ℝ) ^ D ≤ (8 * Real.sqrt q) ^ D := by
  have hq1_nat : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast hq1_nat
  have hsqrtq : (1 : ℝ) ≤ Real.sqrt q := by
    have hq_nonneg : (0 : ℝ) ≤ q := by positivity
    have hsqrtq_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hq_nonneg, hq1]
  have hsqrt2_le : Real.sqrt (2 : ℝ) ≤ 2 := by
    have hsqrt2_nonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hbase :
      (2 * Real.sqrt 2 : ℝ) ≤ 8 * Real.sqrt q := by
    nlinarith
  have hbase_nonneg : 0 ≤ (2 * Real.sqrt 2 : ℝ) := by positivity
  exact pow_le_pow_left₀ hbase_nonneg hbase D

/-- The cubic bound with constant `(2√2)^d` implies the bound with constant `(8√q)^d`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_standard
    {q : ℕ} [NeZero q]
    (hstd : MooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive q) :
    MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q := by
  intro R _ d i h
  change
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
      ≤
    (8 * Real.sqrt q) ^ d *
      (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ)
  have hconst :
      (2 * Real.sqrt 2) ^ d *
          (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ)
        ≤
      (8 * Real.sqrt q) ^ d *
          (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
    have hmass_base_nonneg :
        0 ≤ longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h := by
      unfold longCodeCanonicalGaussianLastCoordBlockMass
      exact Finset.sum_nonneg fun α hα => by
        exact Complex.normSq_nonneg _
    have hmass_nonneg :
        0 ≤ (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
      exact Real.rpow_nonneg hmass_base_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mooGaussianFiniteHermiteStandard_const_le_qary q d) hmass_nonneg
  calc
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z =>
        |longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h z| ^ (3 : ℕ))
      ≤
      (2 * Real.sqrt 2) ^ d *
        (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
        exact hstd d i h
    _ ≤ (8 * Real.sqrt q) ^ d *
        (longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h) ^ (3 / 2 : ℝ) := by
        exact hconst

end

end
end UniqueGames
