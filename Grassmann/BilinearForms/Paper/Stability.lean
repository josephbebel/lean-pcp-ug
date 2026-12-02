import Grassmann.BilinearForms.Stability
import Grassmann.BilinearForms.ExactClassification
import Grassmann.BilinearForms.RankOne.Walk

/-!
# Dimension-free stability of Boolean degree one on binary bilinear forms graphs

Statements of the main results of "Dimension-Free Stability of Boolean Degree One on Binary
Bilinear Forms Graphs", under the paper's names and numbering. The proofs are in the other
modules of `Grassmann.BilinearForms`; this file restates them.

## Main results

* `exactClassification` (Theorem 1.3, the exact classification of the companion paper
  "Boolean Degree-One Functions on Binary Bilinear Forms Graphs").
* `mainTheorem` (Theorem 1.1): for fixed `p ≥ 1`, a monotone modulus `[0,1] → [0,1]`, tending
  to zero at zero, bounds the distance of every `g : M_{p,q} → {±1}` to the degree-one class
  by its high-rank Fourier tail, uniformly in `q`.
* `walkSpectrum` (Proposition 8.1): the spectrum of the rank-one matrix walk.
* `walkCorollary` (Corollary 1.4, endpoint inverse theorem): a balanced Boolean strategy
  accepted by the rank-one matrix walk with probability at least `3/4 - η` is within
  `ρ_p(8η)` of a generalized cross.
-/

noncomputable section

namespace Grassmann.BilinearForms.Paper.Stability

open Grassmann.BilinearForms

/-! ## Theorem 1.3: the exact classification -/

/-- **Theorem 1.3** (exact classification, from the companion paper). For all `p ≥ 1`, the
elements of `D₁(p,q)`, the functions `g : M_{p,q} → {±1}` whose Fourier support lies in
matrices of rank at most one, are precisely the generalized crosses (including the degenerate
row, column and constant cases). -/
theorem exactClassification (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (g : MatrixSpace p q → Sign) :
    IsBooleanMatrixDegreeOne g ↔ IsGeneralizedCross g :=
  isBooleanMatrixDegreeOne_iff_isGeneralizedCross p hp q g

/-! ## Theorem 1.1: the main stability theorem -/

/-- **Theorem 1.1** (main stability theorem). For every fixed `p ≥ 1` the modulus
`ρ_p = binaryBilinearFormsStabilityModulus p : [0,1] → [0,1]` is nondecreasing and tends to
zero at zero, and for every `q` and every `g : M_{p,q} → {±1}`,
`dist(g, D₁(p,q)) ≤ ρ_p(ε(g))`, where `ε(g)` is the high-rank (`rank ≥ 2`) Fourier tail
and `dist` is the normalized Hamming distance to the degree-one class (equal to the distance
to the generalized crosses by `exactClassification`). The paper's "there is a modulus" is
here an explicit modulus. -/
theorem mainTheorem (p : ℕ) (hp : 1 ≤ p) :
    Monotone (binaryBilinearFormsStabilityModulus p) ∧
      Filter.Tendsto (binaryBilinearFormsStabilityModulus p)
        (nhds ⟨0, by constructor <;> norm_num⟩) (nhds ⟨0, by constructor <;> norm_num⟩) ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        booleanMatrixDegreeOneDistance g ≤
          (binaryBilinearFormsStabilityModulus p
            ⟨highRankTail (fun T ↦ (g T : ℝ)), highRankTail_sign_mem_Icc g⟩ : ℝ) :=
  binaryBilinearFormsStability_unitInterval p hp

/-- Witness form of `mainTheorem`: for `p ≥ 1` there is an explicit affine-hyperplane
geometric generalized cross `G` (Definition 1.2 of the paper) with
`hammingDistance g G ≤ ρ_p(ε(g))`, where `ρ_p = fixedWidthGeneralizedCrossModulus p`. -/
theorem mainTheorem_exists_geometricCross (p : ℕ) (hp : 1 ≤ p) (q : ℕ)
    (g : MatrixSpace p q → Sign) :
    ∃ G : GeometricCross p q,
      hammingDistance g (fun T ↦ G T) ≤
        fixedWidthGeneralizedCrossModulus p (highRankTail (fun T ↦ (g T : ℝ))) :=
  binaryBilinearFormsStability_exists_geometricCross p hp q g

/-! ## Proposition 8.1: the spectrum of the rank-one matrix walk -/

/-- **Proposition 8.1.** Every matrix character `χ_A` is an eigenfunction of the rank-one
matrix walk `P` with eigenvalue `2^{-rank A}`; consequently, for `g : M_{p,q} → {±1}` of mean
`μ`, `⟨g, Pg⟩ ≤ 1/2 + μ²/2 - ε(g)/4`. -/
theorem walkSpectrum {p q : ℕ} :
    (∀ A T : MatrixSpace p q,
      rankOneMatrixWalk (matrixCharacter A) T =
        ((2 : ℝ) ^ A.rank)⁻¹ * matrixCharacter A T) ∧
      (∀ g : MatrixSpace p q → Sign,
        Probability.avg (fun T ↦ (g T : ℝ) * rankOneMatrixWalk (fun S ↦ (g S : ℝ)) T) ≤
          1 / 2 + 1 / 2 * (Probability.avg (fun T ↦ (g T : ℝ))) ^ 2 -
            1 / 4 * highRankTail (fun T ↦ (g T : ℝ))) :=
  ⟨fun A T ↦ rankOneMatrixWalk_matrixCharacter A T,
    fun g ↦ avg_mul_rankOneMatrixWalk_le_half_add_half_mean_sq_sub_quarter_highRankTail g⟩

/-! ## Corollary 1.4: the endpoint inverse theorem -/

/-- **Corollary 1.4** (endpoint inverse theorem). Fix `p ≥ 1`. If `f : M_{p,q} → {0,1}` is
balanced (density `1/2`) and its equality-test acceptance under the rank-one matrix walk is at
least `3/4 - η`, then its sign lift `(-1)^f` is within `ρ_p(8η)` of the degree-one class
`D₁(p,q)`, where `ρ_p = fixedWidthGeneralizedCrossModulus p`. -/
theorem walkCorollary (p : ℕ) (hp : 1 ≤ p) (q : ℕ) (f : MatrixSpace p q → Bool) (eta : ℝ)
    (hbalanced : IsBalancedBoolMatrix f)
    (hacceptance : 3 / 4 - eta ≤ boolRankOneMatrixWalkAcceptance f) :
    booleanMatrixDegreeOneDistance (boolMatrixSign f) ≤
      fixedWidthGeneralizedCrossModulus p (8 * eta) :=
  binaryBilinearFormsStability_rankOneWalk_bool p hp q f eta hbalanced hacceptance

/-- Witness form of `walkCorollary`: under the same hypotheses, the sign lift of `f` is within
Hamming distance `ρ_p(8η)` of an explicit affine-hyperplane geometric generalized cross. -/
theorem walkCorollary_exists_geometricCross (p : ℕ) (hp : 1 ≤ p) (q : ℕ)
    (f : MatrixSpace p q → Bool) (eta : ℝ) (hbalanced : IsBalancedBoolMatrix f)
    (hacceptance : 3 / 4 - eta ≤ boolRankOneMatrixWalkAcceptance f) :
    ∃ G : GeometricCross p q,
      hammingDistance (boolMatrixSign f) (fun T ↦ G T) ≤
        fixedWidthGeneralizedCrossModulus p (8 * eta) :=
  binaryBilinearFormsStability_rankOneWalk_bool_exists_geometricCross
    p hp q f eta hbalanced hacceptance

end Grassmann.BilinearForms.Paper.Stability
