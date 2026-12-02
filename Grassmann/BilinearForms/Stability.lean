import Grassmann.BilinearForms.FixedWidthModulus
import Grassmann.BilinearForms.ExactClassification
import Grassmann.BilinearForms.DegreeOne
import Grassmann.BilinearForms.Cross.DistanceAttainment

/-!
# Stability for Boolean functions on binary bilinear forms

This file records the main theorem of the paper "Dimension-Free Stability of Boolean Degree One on
Binary Bilinear Forms Graphs" in terms of the canonical fixed-width modulus.  It also gives the
sharp quantitative consequence for the balanced rank-one matrix walk: acceptance at least
`3 / 4 - eta` evaluates the modulus at the paper's exact tail bound `8 * eta`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Distance to the paper's Fourier-defined Boolean degree-one class. -/
def booleanMatrixDegreeOneDistance {p q : ℕ} (g : MatrixSpace p q → Sign) : ℝ :=
  sInf (Set.range fun h : {h : MatrixSpace p q → Sign // IsBooleanMatrixDegreeOne h} ↦
    hammingDistance g h.1)

/-- The exact classification identifies distance to the Fourier-defined degree-one
class with distance to the explicit generalized-cross class. -/
theorem booleanMatrixDegreeOneDistance_eq_generalizedCrossDistance
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    booleanMatrixDegreeOneDistance g = generalizedCrossDistance g := by
  unfold booleanMatrixDegreeOneDistance generalizedCrossDistance
  congr 1
  ext d
  constructor
  · rintro ⟨h, rfl⟩
    rcases (isBooleanMatrixDegreeOne_iff_isGeneralizedCross p hp q h.1).1 h.2 with
      ⟨G, hG⟩
    refine ⟨G, ?_⟩
    apply congrArg (hammingDistance g)
    funext T
    exact (hG T).symm
  · rintro ⟨G, rfl⟩
    let h : MatrixSpace p q → Sign := fun T ↦ G T
    have hdegree : IsBooleanMatrixDegreeOne h :=
      (isBooleanMatrixDegreeOne_iff_isGeneralizedCross p hp q h).2 ⟨G, fun _ ↦ rfl⟩
    exact ⟨⟨h, hdegree⟩, rfl⟩

/-- On a finite matrix space, some affine-hyperplane geometric cross realizes the minimum
distance to the Boolean degree-one class. -/
theorem exists_geometricCross_realizing_booleanMatrixDegreeOneDistance
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    ∃ G : GeometricCross p q,
      hammingDistance g (fun T ↦ G T) = booleanMatrixDegreeOneDistance g := by
  obtain ⟨G, hG⟩ := exists_cross_realizing_generalizedCrossDistance g
  refine ⟨GeometricCross.ofCross G, ?_⟩
  rw [booleanMatrixDegreeOneDistance_eq_generalizedCrossDistance p hp q g]
  simpa using hG

/-- The canonical stability modulus, with the paper's literal domain and codomain `[0,1]`. -/
def binaryBilinearFormsStabilityModulus (p : ℕ) :
    Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  fun epsilon ↦ ⟨fixedWidthGeneralizedCrossModulus p epsilon.1,
    fixedWidthGeneralizedCrossModulus_nonneg p epsilon.1,
    fixedWidthGeneralizedCrossModulus_le_one p epsilon.1⟩

/-- The `[0,1]`-valued stability modulus is nondecreasing. -/
theorem binaryBilinearFormsStabilityModulus_mono (p : ℕ) :
    Monotone (binaryBilinearFormsStabilityModulus p) := by
  intro epsilon epsilon' hepsilon
  exact fixedWidthGeneralizedCrossModulus_mono p hepsilon

/-- At positive fixed width, the `[0,1]`-valued stability modulus tends to zero at zero. -/
theorem tendsto_binaryBilinearFormsStabilityModulus_zero
    (p : ℕ) (hp : 1 ≤ p) :
    Filter.Tendsto (binaryBilinearFormsStabilityModulus p)
      (nhds ⟨0, by constructor <;> norm_num⟩) (nhds ⟨0, by constructor <;> norm_num⟩) := by
  rw [tendsto_subtype_rng]
  have hreal :
      Filter.Tendsto (fixedWidthGeneralizedCrossModulus p)
        (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) (nhds 0) :=
    (tendsto_fixedWidthGeneralizedCrossModulus_zero p hp).mono_left
      (nhdsWithin_mono 0 Set.Icc_subset_Ici_self)
  exact (tendsto_nhdsWithin_iff_subtype (by constructor <;> norm_num)
    (fixedWidthGeneralizedCrossModulus p) (nhds 0)).1 hreal

/-- The main binary-bilinear-forms stability theorem.  At every positive fixed row
width, the canonical modulus is monotone, takes values in `[0, 1]`, tends to zero at
zero, and bounds the distance of every sign function to the degree-one class, uniformly
in the column width. -/
theorem binaryBilinearFormsStability
    (p : ℕ) (hp : 1 ≤ p) :
    Monotone (fixedWidthGeneralizedCrossModulus p) ∧
      (∀ epsilon : ℝ, 0 ≤ fixedWidthGeneralizedCrossModulus p epsilon) ∧
      (∀ epsilon : ℝ, fixedWidthGeneralizedCrossModulus p epsilon ≤ 1) ∧
      Filter.Tendsto (fixedWidthGeneralizedCrossModulus p)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        booleanMatrixDegreeOneDistance g ≤
          fixedWidthGeneralizedCrossModulus p
            (highRankTail (fun T ↦ (g T : ℝ))) := by
  refine ⟨fixedWidthGeneralizedCrossModulus_mono p, ?_, ?_,
    tendsto_fixedWidthGeneralizedCrossModulus_zero p hp, ?_⟩
  · exact fixedWidthGeneralizedCrossModulus_nonneg p
  · exact fixedWidthGeneralizedCrossModulus_le_one p
  · intro q g
    rw [booleanMatrixDegreeOneDistance_eq_generalizedCrossDistance p hp q g]
    exact generalizedCrossDistance_le_fixedWidthGeneralizedCrossModulus
      p q g _ le_rfl

/-- The main stability theorem with the paper's exact type: a nondecreasing map
`[0,1] → [0,1]`, converging to zero at zero, controls every Boolean degree-one
distance at the high-rank Fourier tail. -/
theorem binaryBilinearFormsStability_unitInterval
    (p : ℕ) (hp : 1 ≤ p) :
    Monotone (binaryBilinearFormsStabilityModulus p) ∧
      Filter.Tendsto (binaryBilinearFormsStabilityModulus p)
        (nhds ⟨0, by constructor <;> norm_num⟩) (nhds ⟨0, by constructor <;> norm_num⟩) ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        booleanMatrixDegreeOneDistance g ≤
          (binaryBilinearFormsStabilityModulus p
            ⟨highRankTail (fun T ↦ (g T : ℝ)), highRankTail_sign_mem_Icc g⟩ : ℝ) := by
  refine ⟨binaryBilinearFormsStabilityModulus_mono p,
    tendsto_binaryBilinearFormsStabilityModulus_zero p hp, ?_⟩
  intro q g
  exact (binaryBilinearFormsStability p hp).2.2.2.2 q g

/-- Witness form of the main stability theorem: the canonical modulus is attained by an
explicit affine-hyperplane geometric generalized cross. -/
theorem binaryBilinearFormsStability_exists_geometricCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    ∃ G : GeometricCross p q,
      hammingDistance g (fun T ↦ G T) ≤
        fixedWidthGeneralizedCrossModulus p
          (highRankTail (fun T ↦ (g T : ℝ))) := by
  obtain ⟨G, hG⟩ :=
    exists_geometricCross_realizing_booleanMatrixDegreeOneDistance p hp q g
  refine ⟨G, ?_⟩
  rw [hG]
  exact (binaryBilinearFormsStability p hp).2.2.2.2 q g

/-- A literal Boolean matrix function is balanced when its `{0,1}` density is one half. -/
def IsBalancedBoolMatrix {p q : ℕ} (f : MatrixSpace p q → Bool) : Prop :=
  Probability.avg (boolMatrixReal f) = 1 / 2

/-- The mean of the paper's sign lift `(-1)^f` is the affine transform of the Boolean density. -/
theorem avg_boolMatrixSign_eq_one_sub_two_mul_avg_boolMatrixReal
    {p q : ℕ} (f : MatrixSpace p q → Bool) :
    Probability.avg (fun T ↦ (boolMatrixSign f T : ℝ)) =
      1 - 2 * Probability.avg (boolMatrixReal f) := by
  rw [show (fun T ↦ (boolMatrixSign f T : ℝ)) =
      fun T ↦ 1 - 2 * boolMatrixReal f T by
    funext T
    exact boolMatrixSign_coe_eq_one_sub_two_mul_boolMatrixReal f T]
  rw [Probability.avg_sub, Probability.avg_const, Probability.avg_mul_left]

/-- Literal Boolean balance is equivalent to mean zero of its sign lift. -/
theorem isBalancedBoolMatrix_iff_avg_boolMatrixSign_eq_zero
    {p q : ℕ} (f : MatrixSpace p q → Bool) :
    IsBalancedBoolMatrix f ↔ Probability.avg (fun T ↦ (boolMatrixSign f T : ℝ)) = 0 := by
  rw [avg_boolMatrixSign_eq_one_sub_two_mul_avg_boolMatrixReal]
  unfold IsBalancedBoolMatrix
  constructor <;> intro h <;> linarith

/-- Equality probability for a Boolean function `f` under the rank-one matrix walk: the
probability that `f T = f (T + b cᵀ)` for uniform `T`, `b` and `c`. -/
def boolRankOneMatrixWalkAcceptance {p q : ℕ}
    (f : MatrixSpace p q → Bool) : ℝ :=
  Probability.avg fun T ↦ Probability.avg fun c : Fin q → F2 ↦ Probability.avg fun b : Fin p → F2 ↦
    if f T = f (T + outerProduct b c) then 1 else 0

/-- Boolean equality probability is exactly the sign-lift walk acceptance. -/
theorem boolRankOneMatrixWalkAcceptance_eq_sign
    {p q : ℕ} (f : MatrixSpace p q → Bool) :
    boolRankOneMatrixWalkAcceptance f = rankOneMatrixWalkAcceptance (boolMatrixSign f) := by
  unfold boolRankOneMatrixWalkAcceptance rankOneMatrixWalkAcceptance
  apply Probability.avg_eq_of_const
  intro T
  apply Probability.avg_eq_of_const
  intro c
  apply Probability.avg_eq_of_const
  intro b
  simp [boolMatrixSign]

/-- Sharp quantitative rank-one-walk consequence.  For a balanced sign function,
acceptance at least `3 / 4 - eta` forces high-rank Fourier tail at most `8 * eta`, so
its distance to the degree-one class is bounded by the fixed-width modulus at exactly
that argument. -/
theorem binaryBilinearFormsStability_rankOneWalk
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) (eta : ℝ)
    (hbalanced : Probability.avg (fun T ↦ (g T : ℝ)) = 0)
    (hacceptance : 3 / 4 - eta ≤ rankOneMatrixWalkAcceptance g) :
    booleanMatrixDegreeOneDistance g ≤
      fixedWidthGeneralizedCrossModulus p (8 * eta) := by
  have hacceptanceUpper :=
    rankOneMatrixWalkAcceptance_le_three_quarters_sub_eighth_highRankTail
      g hbalanced
  have htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ 8 * eta := by
    nlinarith
  rw [booleanMatrixDegreeOneDistance_eq_generalizedCrossDistance p hp q g]
  exact generalizedCrossDistance_le_fixedWidthGeneralizedCrossModulus
    p q g (8 * eta) htail

/-- The inverse corollary of the paper for `{0,1}`-valued functions: a balanced
Boolean function with equality probability at least `3 / 4 - eta` under the rank-one walk is
within the fixed-width modulus at `8 * eta` of the Boolean degree-one class. -/
theorem binaryBilinearFormsStability_rankOneWalk_bool
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (f : MatrixSpace p q → Bool) (eta : ℝ)
    (hbalanced : IsBalancedBoolMatrix f)
    (hacceptance : 3 / 4 - eta ≤ boolRankOneMatrixWalkAcceptance f) :
    booleanMatrixDegreeOneDistance (boolMatrixSign f) ≤
      fixedWidthGeneralizedCrossModulus p (8 * eta) := by
  apply binaryBilinearFormsStability_rankOneWalk p hp q (boolMatrixSign f) eta
  · exact (isBalancedBoolMatrix_iff_avg_boolMatrixSign_eq_zero f).1 hbalanced
  · rw [← boolRankOneMatrixWalkAcceptance_eq_sign]
    exact hacceptance

/-- Explicit geometric-cross form of `binaryBilinearFormsStability_rankOneWalk_bool`. -/
theorem binaryBilinearFormsStability_rankOneWalk_bool_exists_geometricCross
    (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (f : MatrixSpace p q → Bool) (eta : ℝ)
    (hbalanced : IsBalancedBoolMatrix f)
    (hacceptance : 3 / 4 - eta ≤ boolRankOneMatrixWalkAcceptance f) :
    ∃ G : GeometricCross p q,
      hammingDistance (boolMatrixSign f) (fun T ↦ G T) ≤
        fixedWidthGeneralizedCrossModulus p (8 * eta) := by
  obtain ⟨G, hG⟩ :=
    exists_geometricCross_realizing_booleanMatrixDegreeOneDistance
      p hp q (boolMatrixSign f)
  refine ⟨G, ?_⟩
  rw [hG]
  exact binaryBilinearFormsStability_rankOneWalk_bool
    p hp q f eta hbalanced hacceptance

end
end Grassmann.BilinearForms
