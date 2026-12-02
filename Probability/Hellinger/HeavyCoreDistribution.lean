import Probability.Hellinger.HeavyCore

/-!
# Short-supported heavy-core distributions

The lemmas of `Probability.Hellinger.HeavyCore` restated for `ShortSupportedDistribution`, a
probability distribution with support of size at most `M`:

* the `κ`-heavy core of such a distribution, its size and nonemptiness, and the mass outside it;
* one-sided and two-sided heavy-core cover failure for a relation `R`: some heavy atom on one side
  has no `R`-compatible heavy atom on the other;
* the bound of the cover-failure indicator by the two correlation deficits `1 - relCorr`, divided
  by `κ (1 - M κ)`.
-/

open scoped BigOperators

noncomputable section

namespace Probability

/-- A probability distribution on a finite type whose support has size at most `M`. -/
structure ShortSupportedDistribution (A : Type*) [Fintype A] [DecidableEq A] (M : ℕ) where
  /-- The support, a finset outside which the weight vanishes. -/
  support : Finset A
  /-- The probability weight of each point. -/
  weight : A → ℝ
  /-- Pointwise nonnegativity. -/
  nonneg : ∀ a, 0 ≤ weight a
  /-- No mass outside the declared support. -/
  support_zero : ∀ a, a ∉ support → weight a = 0
  /-- Total mass on the declared support is one. -/
  total : ∑ a ∈ support, weight a = 1
  /-- The support has at most `M` elements. -/
  card_le : support.card ≤ M

namespace ShortSupportedDistribution

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {M : ℕ}

/-- The `κ`-heavy core: the points of the support with weight at least `κ`. -/
def heavyCore (μ : ShortSupportedDistribution A M) (κ : ℝ) : Finset A :=
  μ.support.filter (fun a => κ ≤ μ.weight a)

@[simp]
theorem mem_heavyCore (μ : ShortSupportedDistribution A M) (κ : ℝ) (a : A) :
    a ∈ μ.heavyCore κ ↔ a ∈ μ.support ∧ κ ≤ μ.weight a := by
  simp [heavyCore]

/-- The heavy core has at most `M` elements. -/
theorem heavyCore_card_le (μ : ShortSupportedDistribution A M) (κ : ℝ) :
    (μ.heavyCore κ).card ≤ M :=
  heavy_core_card_le μ.support μ.weight κ M μ.card_le

/-- If `κ ≤ 1 / M` and `M > 0`, the heavy core is nonempty. -/
theorem heavyCore_nonempty (μ : ShortSupportedDistribution A M) (κ : ℝ)
    (hMpos : 0 < M) (hκ : κ ≤ 1 / M) :
    (μ.heavyCore κ).Nonempty := by
  simpa [heavyCore] using
    heavy_core_nonempty μ.support μ.weight κ M hMpos hκ μ.card_le μ.total

/-- A single atom of a short-supported distribution has mass at most one. -/
theorem atom_le_one (μ : ShortSupportedDistribution A M) (a : A) :
    μ.weight a ≤ 1 :=
  Probability.atom_le_one μ.support μ.weight μ.nonneg μ.support_zero μ.total a

/-- The low-mass part of the support carries at most `M * κ` total mass. -/
theorem lowMass_le (μ : ShortSupportedDistribution A M) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    ∑ a ∈ (μ.support \ μ.heavyCore κ), μ.weight a ≤ M * κ := by
  simpa [heavyCore] using Probability.lowMass_le μ.support μ.weight κ M hκ μ.card_le

/-- The correlation of `μ` and `ν` along `R`: the probability that independent samples
`a ∼ μ`, `b ∼ ν` satisfy `R a b` (`corrRel` on the two supports). -/
def relCorr (μ : ShortSupportedDistribution A M) (ν : ShortSupportedDistribution B M)
    (R : A → B → Prop) [DecidableRel R] : ℝ :=
  corrRel μ.support ν.support μ.weight ν.weight R

/-- Relational correlation is nonnegative. -/
theorem relCorr_nonneg (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (R : A → B → Prop) [DecidableRel R] :
    0 ≤ μ.relCorr ν R := by
  classical
  unfold relCorr corrRel
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (μ.nonneg a) (Finset.sum_nonneg fun b _ => ν.nonneg b)

/-- Relational correlation is at most one. -/
theorem relCorr_le_one (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (R : A → B → Prop) [DecidableRel R] :
    μ.relCorr ν R ≤ 1 := by
  classical
  unfold relCorr corrRel
  have hinner_le_one :
      ∀ a, ∑ b ∈ ν.support.filter (fun b => R a b), ν.weight b ≤ 1 := by
    intro a
    calc
      ∑ b ∈ ν.support.filter (fun b => R a b), ν.weight b
          ≤ ∑ b ∈ ν.support, ν.weight b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun b _ _ => ν.nonneg b)
      _ = 1 := ν.total
  have hle :
      ∑ a ∈ μ.support,
          μ.weight a * (∑ b ∈ ν.support.filter (fun b => R a b), ν.weight b)
        ≤ ∑ a ∈ μ.support, μ.weight a * 1 := by
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (hinner_le_one a) (μ.nonneg a)
  simpa [mul_one, μ.total] using hle

/-- Left cover failure: some heavy atom of `μ` has no `R`-compatible heavy atom of `ν`. -/
def leftCoverFails (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : Prop :=
  ∃ a ∈ μ.heavyCore κ, ∀ b ∈ ν.heavyCore κ, ¬ R a b

/-- Right cover failure: some heavy atom of `ν` has no `R`-compatible heavy atom of `μ`. -/
def rightCoverFails (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : Prop :=
  ∃ b ∈ ν.heavyCore κ, ∀ a ∈ μ.heavyCore κ, ¬ R a b

/-- Two-sided cover failure: left or right cover failure. -/
def coverFails (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : Prop :=
  μ.leftCoverFails ν κ R ∨ μ.rightCoverFails ν κ R

/-- The `0/1` indicator of `leftCoverFails`. -/
def leftCoverFailsIndicator (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : ℝ := by
  classical
  exact if μ.leftCoverFails ν κ R then 1 else 0

/-- The `0/1` indicator of `rightCoverFails`. -/
def rightCoverFailsIndicator (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : ℝ := by
  classical
  exact if μ.rightCoverFails ν κ R then 1 else 0

/-- The `0/1` indicator of `coverFails`. -/
def coverFailsIndicator (μ : ShortSupportedDistribution A M)
    (ν : ShortSupportedDistribution B M) (κ : ℝ) (R : A → B → Prop) : ℝ := by
  classical
  exact if μ.coverFails ν κ R then 1 else 0

/-- The denominator `κ (1 - M κ)` in the cover-failure bounds. -/
def coverDeficitDenom (M : ℕ) (κ : ℝ) : ℝ :=
  κ * (1 - (M : ℝ) * κ)

theorem coverDeficitDenom_pos {κ : ℝ} (hκ : 0 < κ)
    (hMκ : (M : ℝ) * κ < 1) :
    0 < coverDeficitDenom M κ := by
  unfold coverDeficitDenom
  exact mul_pos hκ (by linarith)

/--
For `0 < κ` and `M κ < 1`, the indicator of left cover failure is at most
`(1 - μ.relCorr ν R) / (κ (1 - M κ))`.
-/
theorem leftCoverFails_indicator_le_deficit_div
    (μ : ShortSupportedDistribution A M) (ν : ShortSupportedDistribution B M)
    (κ : ℝ) (R : A → B → Prop) [DecidableRel R]
    (hκ : 0 < κ) (hMκ : (M : ℝ) * κ < 1) :
    μ.leftCoverFailsIndicator ν κ R
      ≤ (1 - μ.relCorr ν R) / coverDeficitDenom M κ := by
  classical
  unfold leftCoverFailsIndicator
  have hden : 0 < coverDeficitDenom M κ := coverDeficitDenom_pos hκ hMκ
  by_cases hfail : μ.leftCoverFails ν κ R
  · rw [ite_eq_left hfail]
    have hfail' :
        ∃ a₀ ∈ μ.support.filter (fun a => κ ≤ μ.weight a),
          ∀ b ∈ ν.support.filter (fun b => κ ≤ ν.weight b), ¬ R a₀ b := by
      simpa [leftCoverFails, heavyCore] using hfail
    have hdef := leftCoverFailure_le_correlationDeficit
      μ.support ν.support μ.weight ν.weight κ M R
      (le_of_lt hκ) hMκ μ.nonneg μ.total ν.nonneg ν.total ν.card_le hfail'
    rw [le_div_iff₀ hden]
    simpa [relCorr, coverDeficitDenom] using hdef
  · rw [ite_eq_right hfail]
    exact div_nonneg (by linarith [relCorr_le_one μ ν R]) (le_of_lt hden)

/--
For `0 < κ` and `M κ < 1`, the indicator of right cover failure is at most
`(1 - ν.relCorr μ R⁻¹) / (κ (1 - M κ))`, where `R⁻¹ b a = R a b`.
-/
theorem rightCoverFails_indicator_le_deficit_div
    (μ : ShortSupportedDistribution A M) (ν : ShortSupportedDistribution B M)
    (κ : ℝ) (R : A → B → Prop) [DecidableRel R]
    (hκ : 0 < κ) (hMκ : (M : ℝ) * κ < 1) :
    μ.rightCoverFailsIndicator ν κ R
      ≤ (1 - ν.relCorr μ (fun b a => R a b)) / coverDeficitDenom M κ := by
  classical
  unfold rightCoverFailsIndicator
  simpa [rightCoverFails, leftCoverFails, leftCoverFailsIndicator, relCorr] using
    leftCoverFails_indicator_le_deficit_div
      (μ := ν) (ν := μ) κ (fun b a => R a b) hκ hMκ

/--
For `0 < κ` and `M κ < 1`, the indicator of two-sided cover failure is at most the sum of the
left and right correlation deficits, each divided by `κ (1 - M κ)`.
-/
theorem coverFails_indicator_le_twoSidedDeficit_div
    (μ : ShortSupportedDistribution A M) (ν : ShortSupportedDistribution B M)
    (κ : ℝ) (R : A → B → Prop) [DecidableRel R]
    (hκ : 0 < κ) (hMκ : (M : ℝ) * κ < 1) :
    μ.coverFailsIndicator ν κ R
      ≤ (1 - μ.relCorr ν R) / coverDeficitDenom M κ
        + (1 - ν.relCorr μ (fun b a => R a b)) / coverDeficitDenom M κ := by
  classical
  unfold coverFailsIndicator
  simpa [coverFails, leftCoverFails, rightCoverFails, heavyCore, relCorr, coverDeficitDenom] using
    coverFailure_le_two_correlationDeficit
      μ.support ν.support μ.weight ν.weight κ M R
      hκ hMκ μ.nonneg μ.total μ.card_le ν.nonneg ν.total ν.card_le
      (μ.leftCoverFails ν κ R) (by
        simp [leftCoverFails, heavyCore])
      (μ.rightCoverFails ν κ R) (by
        simp [rightCoverFails, heavyCore])

/--
The bound of `coverFails_indicator_le_twoSidedDeficit_div` multiplied out: the cover-failure
indicator times `κ (1 - M κ)` is at most `(1 - μ.relCorr ν R) + (1 - ν.relCorr μ R⁻¹)`.
-/
theorem coverFails_indicator_mul_denom_le_twoSidedDeficit
    (μ : ShortSupportedDistribution A M) (ν : ShortSupportedDistribution B M)
    (κ : ℝ) (R : A → B → Prop) [DecidableRel R]
    (hκ : 0 < κ) (hMκ : (M : ℝ) * κ < 1) :
    μ.coverFailsIndicator ν κ R * coverDeficitDenom M κ
      ≤ (1 - μ.relCorr ν R) + (1 - ν.relCorr μ (fun b a => R a b)) := by
  classical
  have hden : 0 < coverDeficitDenom M κ := coverDeficitDenom_pos hκ hMκ
  have h := coverFails_indicator_le_twoSidedDeficit_div μ ν κ R hκ hMκ
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hden)
  calc
    (if μ.coverFails ν κ R then (1 : ℝ) else 0) * coverDeficitDenom M κ
        ≤ ((1 - μ.relCorr ν R) / coverDeficitDenom M κ
            + (1 - ν.relCorr μ (fun b a => R a b)) / coverDeficitDenom M κ)
            * coverDeficitDenom M κ := hmul
    _ = (1 - μ.relCorr ν R) + (1 - ν.relCorr μ (fun b a => R a b)) := by
        field_simp [ne_of_gt hden]

end ShortSupportedDistribution

end Probability

end
