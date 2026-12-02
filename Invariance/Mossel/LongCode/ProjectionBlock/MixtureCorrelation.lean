import Invariance.Mossel.LongCode.ProjectionBlock.MixtureParameters
import Invariance.Mossel.LongCode.PaddedProjection.TensorCoordinates

/-!
# Mixture maximal-correlation bound for projection blocks

For a projection fiber of size `m`, the joint law of the left block and the right coordinate
contains an independent component of mass `(1 - ρ)^m` (all `m` coordinates refreshed), so every
atom has mass at least `(1 - ρ)^m / q^(m+1)`. Subtracting this component leaves a residual weight
whose right-side mass is `1 - (1 - ρ)^m`, and Cauchy-Schwarz against the residual bounds the
maximal correlation of the block by

`sqrt (1 - (1 - ρ)^m) ≤ sqrt (1 - (1 - ρ)^D)` for `m ≤ D`

(`projectionBlockJointMass_pairMaximalCorrelationAtMost_mixture`). Unlike the correlation bound
derived from the atom size by a Cheeger-type argument (`projectionBlockMistCorrelationBound`),
this bound does not depend on the alphabet size `q`. The file also shows that independent padding
preserves it.
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

namespace FiniteProbabilityMass

section WeightedCauchy

variable {Ω : Type*} [Fintype Ω]

omit [Fintype Ω] in
private theorem sqrt_weight_mul_sqrt_weight_of_nonneg
    (w : Ω → ℝ) (hw : ∀ ω : Ω, 0 ≤ w ω) (ω : Ω) :
    Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := by
  rw [← sq]
  exact Real.sq_sqrt (hw ω)

/--
Cauchy-Schwarz upper bound for an arbitrary nonnegative finite weight, without
requiring the weight to have total mass one.
-/
theorem sum_weight_mul_le_sqrt_sum_weight_sq_mul_sqrt_sum_weight_sq
    (w : Ω → ℝ) (hw : ∀ ω : Ω, 0 ≤ w ω) (f g : Ω → ℝ) :
    ∑ ω : Ω, w ω * (f ω * g ω)
      ≤
    Real.sqrt (∑ ω : Ω, w ω * f ω ^ (2 : ℕ)) *
      Real.sqrt (∑ ω : Ω, w ω * g ω ^ (2 : ℕ)) := by
  classical
  let F : Ω → ℝ := fun ω => Real.sqrt (w ω) * f ω
  let G : Ω → ℝ := fun ω => Real.sqrt (w ω) * g ω
  have hcs :
      (∑ ω : Ω, F ω * G ω)
        ≤ Real.sqrt (∑ ω : Ω, F ω ^ (2 : ℕ)) *
          Real.sqrt (∑ ω : Ω, G ω ^ (2 : ℕ)) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset Ω)) F G
  have hfg :
      (∑ ω : Ω, F ω * G ω)
        = ∑ ω : Ω, w ω * (f ω * g ω) := by
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      F ω * G ω
          =
        (Real.sqrt (w ω) * Real.sqrt (w ω)) *
          (f ω * g ω) := by
            simp [F, G]
            ring
      _ = w ω * (f ω * g ω) := by
            rw [sqrt_weight_mul_sqrt_weight_of_nonneg w hw ω]
  have hf2 :
      (∑ ω : Ω, F ω ^ (2 : ℕ))
        = ∑ ω : Ω, w ω * f ω ^ (2 : ℕ) := by
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      F ω ^ (2 : ℕ)
          =
        (Real.sqrt (w ω) * Real.sqrt (w ω)) *
          f ω ^ (2 : ℕ) := by
            simp [F]
            ring
      _ = w ω * f ω ^ (2 : ℕ) := by
            rw [sqrt_weight_mul_sqrt_weight_of_nonneg w hw ω]
  have hg2 :
      (∑ ω : Ω, G ω ^ (2 : ℕ))
        = ∑ ω : Ω, w ω * g ω ^ (2 : ℕ) := by
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      G ω ^ (2 : ℕ)
          =
        (Real.sqrt (w ω) * Real.sqrt (w ω)) *
          g ω ^ (2 : ℕ) := by
            simp [G]
            ring
      _ = w ω * g ω ^ (2 : ℕ) := by
            rw [sqrt_weight_mul_sqrt_weight_of_nonneg w hw ω]
  simpa [hfg, hf2, hg2] using hcs

/--
Cauchy-Schwarz for an arbitrary nonnegative finite weight, without requiring
the weight to have total mass one.
-/
theorem abs_sum_weight_mul_le_sqrt_sum_weight_sq_mul_sqrt_sum_weight_sq
    (w : Ω → ℝ) (hw : ∀ ω : Ω, 0 ≤ w ω) (f g : Ω → ℝ) :
    |∑ ω : Ω, w ω * (f ω * g ω)|
      ≤
    Real.sqrt (∑ ω : Ω, w ω * f ω ^ (2 : ℕ)) *
      Real.sqrt (∑ ω : Ω, w ω * g ω ^ (2 : ℕ)) := by
  classical
  have hupper :=
    sum_weight_mul_le_sqrt_sum_weight_sq_mul_sqrt_sum_weight_sq w hw f g
  have hnegUpper :
      -∑ ω : Ω, w ω * (f ω * g ω)
        ≤
      Real.sqrt (∑ ω : Ω, w ω * f ω ^ (2 : ℕ)) *
        Real.sqrt (∑ ω : Ω, w ω * g ω ^ (2 : ℕ)) := by
    have hcs :=
      sum_weight_mul_le_sqrt_sum_weight_sq_mul_sqrt_sum_weight_sq
        w hw (fun ω => -f ω) g
    have hleft :
        ∑ ω : Ω, w ω * ((-f ω) * g ω)
          =
        -∑ ω : Ω, w ω * (f ω * g ω) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    have hf2 :
        (∑ ω : Ω, w ω * (-f ω) ^ (2 : ℕ))
          =
        ∑ ω : Ω, w ω * f ω ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    simpa [hleft, hf2] using hcs
  rw [abs_le]
  constructor
  · linarith
  · exact hupper

end WeightedCauchy

/--
Residual weight of a projection block after removing the independent all-refresh component:
`μ(x, y) - projectionBlockAtomLower q m ρ`.
-/
def projectionBlockResidualWeight
    (q m : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (xy : LongCodePoint q m × LongCodeValue q) : ℝ :=
  (projectionBlockJointMass q m ρ hρ).weight xy - projectionBlockAtomLower q m ρ

theorem projectionBlockResidualWeight_nonneg
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (xy : LongCodePoint q m × LongCodeValue q) :
    0 ≤ projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy := by
  unfold projectionBlockResidualWeight
  exact sub_nonneg.mpr
    (projectionBlockJointMass_atomMassAtLeast
      (q := q) (m := m) hρ0 hρ1 xy)

theorem projectionBlockResidualWeight_le_weight
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (xy : LongCodePoint q m × LongCodeValue q) :
    projectionBlockResidualWeight q m ρ hρ xy
      ≤ (projectionBlockJointMass q m ρ hρ).weight xy := by
  unfold projectionBlockResidualWeight
  have hα_nonneg : 0 ≤ projectionBlockAtomLower q m ρ := by
    unfold projectionBlockAtomLower
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    exact mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hρ.2) (le_of_lt hq_pos)) m)
  linarith

theorem projectionBlockResidual_pairProductAvg_eq
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {A : LongCodePoint q m → ℝ} {B : LongCodeValue q → ℝ}
    (hB : (projectionBlockJointMass q m ρ hρ).rightAvg B = 0) :
    (projectionBlockJointMass q m ρ hρ).pairProductAvg A B
      =
  ∑ xy : LongCodePoint q m × LongCodeValue q,
      projectionBlockResidualWeight q m ρ hρ xy * (A xy.1 * B xy.2) := by
  classical
  have huniform :
      (uniformMass (LongCodeValue q)).avg B = 0 := by
    calc
      (uniformMass (LongCodeValue q)).avg B
          =
        (marginalRight (projectionBlockJointMass q m ρ hρ)).avg B := by
          exact (projectionBlockJointMass_rightMarginal_avg_eq_uniform
            (q := q) (m := m) hρ B).symm
      _ = (projectionBlockJointMass q m ρ hρ).rightAvg B := by
          exact marginalRight_avg (projectionBlockJointMass q m ρ hρ) B
      _ = 0 := hB
  have hsumB : ∑ y : LongCodeValue q, B y = 0 := by
    unfold uniformMass Probability.FiniteProbabilityMass.avg at huniform
    have hcard_pos : (0 : ℝ) < Fintype.card (LongCodeValue q) := by
      exact_mod_cast Fintype.card_pos
    have hcard_ne : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hsum_const :
        (∑ y : LongCodeValue q,
            (Fintype.card (LongCodeValue q) : ℝ)⁻¹ * B y)
          =
        (Fintype.card (LongCodeValue q) : ℝ)⁻¹ *
          ∑ y : LongCodeValue q, B y := by
      rw [Finset.mul_sum]
    rw [hsum_const] at huniform
    exact (mul_eq_zero.mp huniform).resolve_left (inv_ne_zero hcard_ne)
  unfold Probability.FiniteProbabilityMass.pairProductAvg
    Probability.FiniteProbabilityMass.avg
    projectionBlockResidualWeight
  have hconst :
      ∑ xy : LongCodePoint q m × LongCodeValue q,
        projectionBlockAtomLower q m ρ * (A xy.1 * B xy.2)
        =
      0 := by
    calc
      ∑ xy : LongCodePoint q m × LongCodeValue q,
          projectionBlockAtomLower q m ρ * (A xy.1 * B xy.2)
          =
        ∑ x : LongCodePoint q m, ∑ y : LongCodeValue q,
          projectionBlockAtomLower q m ρ * (A x * B y) := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ x : LongCodePoint q m,
          projectionBlockAtomLower q m ρ * A x *
            ∑ y : LongCodeValue q, B y := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          calc
            ∑ y : LongCodeValue q,
                projectionBlockAtomLower q m ρ * (A x * B y)
                =
              ∑ y : LongCodeValue q,
                (projectionBlockAtomLower q m ρ * A x) * B y := by
                refine Finset.sum_congr rfl ?_
                intro y _hy
                ring
            _ =
              projectionBlockAtomLower q m ρ * A x *
                ∑ y : LongCodeValue q, B y := by
                rw [Finset.mul_sum]
      _ = 0 := by
          rw [hsumB]
          simp
  calc
    ∑ xy : LongCodePoint q m × LongCodeValue q,
        (projectionBlockJointMass q m ρ hρ).weight xy * (A xy.1 * B xy.2)
        =
      ∑ xy : LongCodePoint q m × LongCodeValue q,
        ((projectionBlockJointMass q m ρ hρ).weight xy -
            projectionBlockAtomLower q m ρ) *
          (A xy.1 * B xy.2) +
        ∑ xy : LongCodePoint q m × LongCodeValue q,
          projectionBlockAtomLower q m ρ * (A xy.1 * B xy.2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro xy _hxy
          ring
    _ =
      ∑ xy : LongCodePoint q m × LongCodeValue q,
        ((projectionBlockJointMass q m ρ hρ).weight xy -
            projectionBlockAtomLower q m ρ) *
          (A xy.1 * B xy.2) := by
          rw [hconst]
          ring

theorem projectionBlockAtomLower_mul_leftCard_eq_refresh_rightCardInv
    {q m : ℕ} [NeZero q] (ρ : ℝ) :
    projectionBlockAtomLower q m ρ *
        (Fintype.card (LongCodePoint q m) : ℝ)
      =
    (1 - ρ) ^ m * (Fintype.card (LongCodeValue q) : ℝ)⁻¹ := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  have hqpow : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq
  simp [projectionBlockAtomLower, LongCodePoint, LongCodeValue, ZMod.card]
  rw [div_pow]
  field_simp [hq, hqpow]

theorem projectionBlockJointMass_rightSecondMoment_eq_uniform
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeValue q → ℝ) :
    (projectionBlockJointMass q m ρ hρ).rightSecondMoment B =
      (uniformMass (LongCodeValue q)).secondMoment B := by
  calc
    (projectionBlockJointMass q m ρ hρ).rightSecondMoment B
        =
      (marginalRight (projectionBlockJointMass q m ρ hρ)).avg
        (fun y : LongCodeValue q => B y ^ (2 : ℕ)) := by
        exact (marginalRight_avg
          (projectionBlockJointMass q m ρ hρ)
          (fun y : LongCodeValue q => B y ^ (2 : ℕ))).symm
    _ =
      (uniformMass (LongCodeValue q)).avg
        (fun y : LongCodeValue q => B y ^ (2 : ℕ)) := by
        exact projectionBlockJointMass_rightMarginal_avg_eq_uniform
          (q := q) (m := m) hρ
          (fun y : LongCodeValue q => B y ^ (2 : ℕ))
    _ = (uniformMass (LongCodeValue q)).secondMoment B := by
        rfl

theorem projectionBlockResidual_left_square_sum_le
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodePoint q m → ℝ) :
    ∑ xy : LongCodePoint q m × LongCodeValue q,
      projectionBlockResidualWeight q m ρ hρ xy * A xy.1 ^ (2 : ℕ)
      ≤
    (projectionBlockJointMass q m ρ hρ).leftSecondMoment A := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  exact Finset.sum_le_sum fun xy _hxy =>
    mul_le_mul_of_nonneg_right
      (projectionBlockResidualWeight_le_weight (q := q) (m := m)
        (ρ := ρ) hρ xy)
      (sq_nonneg (A xy.1))

theorem projectionBlockResidual_right_square_sum_eq
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeValue q → ℝ) :
    ∑ xy : LongCodePoint q m × LongCodeValue q,
      projectionBlockResidualWeight q m ρ hρ xy * B xy.2 ^ (2 : ℕ)
      =
    (1 - (1 - ρ) ^ m) *
      (projectionBlockJointMass q m ρ hρ).rightSecondMoment B := by
  classical
  have hrightUniform :
      (projectionBlockJointMass q m ρ hρ).rightSecondMoment B =
        (uniformMass (LongCodeValue q)).secondMoment B := by
    exact projectionBlockJointMass_rightSecondMoment_eq_uniform
      (q := q) (m := m) hρ B
  have huniform_second :
      (uniformMass (LongCodeValue q)).secondMoment B =
        (Fintype.card (LongCodeValue q) : ℝ)⁻¹ *
          ∑ y : LongCodeValue q, B y ^ (2 : ℕ) := by
    unfold uniformMass Probability.FiniteProbabilityMass.secondMoment
      Probability.FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
  have hconst :
      ∑ xy : LongCodePoint q m × LongCodeValue q,
        projectionBlockAtomLower q m ρ * B xy.2 ^ (2 : ℕ)
        =
      (1 - ρ) ^ m *
        (projectionBlockJointMass q m ρ hρ).rightSecondMoment B := by
    calc
      ∑ xy : LongCodePoint q m × LongCodeValue q,
          projectionBlockAtomLower q m ρ * B xy.2 ^ (2 : ℕ)
          =
        ∑ x : LongCodePoint q m, ∑ y : LongCodeValue q,
          projectionBlockAtomLower q m ρ * B y ^ (2 : ℕ) := by
          rw [Fintype.sum_prod_type]
      _ =
        (Fintype.card (LongCodePoint q m) : ℝ) *
          (projectionBlockAtomLower q m ρ *
            ∑ y : LongCodeValue q, B y ^ (2 : ℕ)) := by
          rw [Finset.sum_const]
          simp [nsmul_eq_mul, Finset.mul_sum]
      _ =
        (projectionBlockAtomLower q m ρ *
            (Fintype.card (LongCodePoint q m) : ℝ)) *
          ∑ y : LongCodeValue q, B y ^ (2 : ℕ) := by
          ring
      _ =
        ((1 - ρ) ^ m * (Fintype.card (LongCodeValue q) : ℝ)⁻¹) *
          ∑ y : LongCodeValue q, B y ^ (2 : ℕ) := by
          rw [projectionBlockAtomLower_mul_leftCard_eq_refresh_rightCardInv
            (q := q) (m := m) ρ]
      _ =
        (1 - ρ) ^ m *
          (projectionBlockJointMass q m ρ hρ).rightSecondMoment B := by
          rw [hrightUniform, huniform_second]
          ring
  unfold projectionBlockResidualWeight
  calc
    ∑ xy : LongCodePoint q m × LongCodeValue q,
        ((projectionBlockJointMass q m ρ hρ).weight xy -
            projectionBlockAtomLower q m ρ) *
          B xy.2 ^ (2 : ℕ)
        =
      (projectionBlockJointMass q m ρ hρ).rightSecondMoment B -
        ∑ xy : LongCodePoint q m × LongCodeValue q,
          projectionBlockAtomLower q m ρ * B xy.2 ^ (2 : ℕ) := by
          unfold Probability.FiniteProbabilityMass.rightSecondMoment
            Probability.FiniteProbabilityMass.secondMoment
            Probability.FiniteProbabilityMass.avg
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro xy _hxy
          ring
    _ =
      (1 - (1 - ρ) ^ m) *
        (projectionBlockJointMass q m ρ hρ).rightSecondMoment B := by
          rw [hconst]
          ring

/--
For `0 ≤ ρ ≤ 1`, the size-`m` projection block law has weighted maximal correlation at most
`sqrt (1 - (1 - ρ)^m)`.
-/
theorem projectionBlockJointMass_pairMaximalCorrelationAtMost_mixture
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).PairMaximalCorrelationAtMost
      (Real.sqrt (1 - (1 - ρ) ^ m)) := by
  classical
  intro A B _hA hB
  let r : ℝ := 1 - (1 - ρ) ^ m
  have hr_nonneg : 0 ≤ r := by
    have hbase0 : 0 ≤ 1 - ρ := by linarith
    have hbase1 : 1 - ρ ≤ 1 := by linarith
    have hpow : (1 - ρ) ^ m ≤ 1 :=
      pow_le_one₀ hbase0 hbase1
    dsimp [r]
    linarith
  have hpair_eq :
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).pairProductAvg A B
        =
      ∑ xy : LongCodePoint q m × LongCodeValue q,
        projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
          (A xy.1 * B xy.2) := by
    exact projectionBlockResidual_pairProductAvg_eq
      (q := q) (m := m) ⟨hρ0, hρ1⟩ hB
  have hcs :
      |∑ xy : LongCodePoint q m × LongCodeValue q,
        projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
          (A xy.1 * B xy.2)|
        ≤
      Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              A xy.1 ^ (2 : ℕ)) *
        Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              B xy.2 ^ (2 : ℕ)) := by
    exact abs_sum_weight_mul_le_sqrt_sum_weight_sq_mul_sqrt_sum_weight_sq
      (fun xy : LongCodePoint q m × LongCodeValue q =>
        projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy)
      (projectionBlockResidualWeight_nonneg (q := q) (m := m) hρ0 hρ1)
      (fun xy : LongCodePoint q m × LongCodeValue q => A xy.1)
      (fun xy : LongCodePoint q m × LongCodeValue q => B xy.2)
  have hleft_sqrt :
      Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              A xy.1 ^ (2 : ℕ))
        ≤ Real.sqrt
          ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).leftSecondMoment A) := by
    exact Real.sqrt_le_sqrt
      (projectionBlockResidual_left_square_sum_le
        (q := q) (m := m) ⟨hρ0, hρ1⟩ A)
  have hright_sqrt :
      Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              B xy.2 ^ (2 : ℕ))
        =
      Real.sqrt r *
        Real.sqrt
          ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).rightSecondMoment B) := by
    rw [projectionBlockResidual_right_square_sum_eq
      (q := q) (m := m) ⟨hρ0, hρ1⟩ B]
    dsimp [r]
    rw [Real.sqrt_mul hr_nonneg]
  have hright_nonneg :
      0 ≤
        Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              B xy.2 ^ (2 : ℕ)) :=
    Real.sqrt_nonneg _
  calc
    |(projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).pairProductAvg A B|
        =
      |∑ xy : LongCodePoint q m × LongCodeValue q,
        projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
          (A xy.1 * B xy.2)| := by
          rw [hpair_eq]
    _ ≤
      Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              A xy.1 ^ (2 : ℕ)) *
        Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              B xy.2 ^ (2 : ℕ)) := hcs
    _ ≤
      Real.sqrt
          ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).leftSecondMoment A) *
        Real.sqrt
          (∑ xy : LongCodePoint q m × LongCodeValue q,
            projectionBlockResidualWeight q m ρ ⟨hρ0, hρ1⟩ xy *
              B xy.2 ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_right hleft_sqrt hright_nonneg
    _ =
      Real.sqrt
          ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).leftSecondMoment A) *
        (Real.sqrt r *
          Real.sqrt
            ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).rightSecondMoment B)) := by
          rw [hright_sqrt]
    _ =
      Real.sqrt r *
        (Real.sqrt
            ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).leftSecondMoment A) *
          Real.sqrt
            ((projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).rightSecondMoment B)) := by
          ring

theorem projectionBlockJointMass_maxCorrelationAtMost_mixture
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (Real.sqrt (1 - (1 - ρ) ^ m)) := by
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
    (Real.sqrt_nonneg _)
    (projectionBlockJointMass_pairMaximalCorrelationAtMost_mixture
      (q := q) (m := m) hρ0 hρ1)

theorem projectionBlockJointMass_uniform_mixture_pairMaximalCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩).PairMaximalCorrelationAtMost
      (projectionBlockMixtureCorrelationBound D ρ) := by
  have hmono :
      Real.sqrt (1 - (1 - ρ) ^ m)
        ≤ projectionBlockMixtureCorrelationBound D ρ :=
    projectionBlockMixtureCorrelationBound_mono_fiber
      (m := m) (D := D) hρ0 hρ1 hmD
  exact pairMaximalCorrelationAtMost_mono
    (projectionBlockJointMass_pairMaximalCorrelationAtMost_mixture
      (q := q) (m := m) hρ0 hρ1)
    hmono

/--
For `m ≤ D`, the size-`m` projection block law has maximal correlation at most
`projectionBlockMixtureCorrelationBound D ρ = sqrt (1 - (1 - ρ)^D)`.
-/
theorem projectionBlockJointMass_uniform_mixture_maxCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (projectionBlockMixtureCorrelationBound D ρ) := by
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
    (projectionBlockMixtureCorrelationBound_nonneg D ρ)
    (projectionBlockJointMass_uniform_mixture_pairMaximalCorrelationAtMost
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD)

/--
Independent square padding preserves the mixture maximal-correlation parameter
for projection blocks.
-/
theorem projectionBlock_rectangularSquarePad_maxCorrelationAtMost_mixture
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
      (projectionBlockMixtureCorrelationBound D ρ) := by
  classical
  let ρstar : ℝ := projectionBlockMixtureCorrelationBound D ρ
  have hρstar0 : 0 ≤ ρstar := by
    exact projectionBlockMixtureCorrelationBound_nonneg D ρ
  have hρstar1 : ρstar ≤ 1 := by
    exact le_of_lt (projectionBlockMixtureCorrelationBound_lt_one
      (D := D) hρ1)
  have hpair :
      Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost
        (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
        ρstar := by
    unfold projectionBlockSquarePadJointMass
    have htensor :=
      pairTensorMass_pairMaximalCorrelationAtMost_max
        (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
        (projectionBlockPaddingMass q m D)
        (projectionBlockJointMass_leftFullSupport_of_lt_one
          (q := q) (m := m) (D := D) hρ0 hρ1 hmD)
        (projectionBlockPaddingMass_leftFullSupport q m D)
        hρstar0 hρstar1
        (le_refl 0) (by norm_num)
        (projectionBlockJointMass_uniform_mixture_pairMaximalCorrelationAtMost
          (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD)
        (projectionBlockPaddingMass_pairMaximalCorrelationAtMost_zero q m D)
    simpa [ρstar, max_eq_left hρstar0] using htensor
  exact maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρstar0 hpair

/--
The common fixed endpoint for padded projection blocks inherits the same
mixture maximal-correlation parameter.
-/
theorem projectionBlock_commonSquarePad_maxCorrelationAtMost_mixture
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
      (projectionBlockMixtureCorrelationBound D ρ) := by
  exact maxCorrelationAtMost_reindexPairEquiv
    (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
    (projectionPaddedBlockLeftCommonEquiv (q := q) hmD) (Equiv.refl _)
    (projectionBlock_rectangularSquarePad_maxCorrelationAtMost_mixture
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD)

end FiniteProbabilityMass

end

end Invariance.Mossel
