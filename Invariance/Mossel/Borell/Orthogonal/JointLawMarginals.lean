import Invariance.Mossel.Borell.Orthogonal.JointLaw

/-!
# Marginals of the orthogonal-diagonal Gaussian joint law

This file computes the marginals of the Gaussian joint law obtained after the singular value
decomposition (SVD) in the proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise
correlation of functions*. The diagonal bivariate Gaussian product law has standard Gaussian
coordinate marginals, and the orthogonal image keeps those marginals because the two coordinate
changes preserve `gaussianPi`.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

variable {n : ℕ}

/-- Left coordinate projection from a coordinatewise bivariate Gaussian vector. -/
def diagonalPairLeft (xy : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i => (xy i).1

/-- Right coordinate projection from a coordinatewise bivariate Gaussian vector. -/
def diagonalPairRight (xy : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i => (xy i).2

lemma measurable_diagonalPairLeft :
    Measurable (diagonalPairLeft (n := n)) :=
  Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)

lemma measurable_diagonalPairRight :
    Measurable (diagonalPairRight (n := n)) :=
  Measurable.of_eval fun i =>
    measurable_snd.comp (measurable_pi_apply i)

lemma sq_mul_le_one_of_sq_le_one {a b : ℝ}
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    (a * b) ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- The left marginal of the diagonal bivariate Gaussian product is standard Gaussian. -/
lemma diagonalBivariateGaussianPi_map_left (θ : Fin n → ℝ) :
    (diagonalBivariateGaussianPi n θ).map (diagonalPairLeft (n := n)) =
      gaussianPi n := by
  let μg : Measure (Fin n → ℝ) := gaussianPi n
  let T := diagonalGaussianPairCoupling (n := n) θ
  let L := diagonalPairLeft (n := n)
  have hpush := gaussianPi_prod_map_diagonalGaussianPairCoupling (n := n) θ
  have hT : Measurable T := measurable_diagonalGaussianPairCoupling (n := n) θ
  have hL : Measurable L := measurable_diagonalPairLeft (n := n)
  calc
    (diagonalBivariateGaussianPi n θ).map L
        = (((μg).prod μg).map T).map L := by
          rw [hpush]
    _ = ((μg).prod μg).map (L ∘ T) := by
          rw [Measure.map_map hL hT]
    _ = ((μg).prod μg).map Prod.fst := by
          rfl
    _ = gaussianPi n := by
          simp [μg]

/--
The right marginal of the diagonal bivariate Gaussian product is standard
Gaussian when every coordinate correlation satisfies `θᵢ² ≤ 1`.
-/
lemma diagonalBivariateGaussianPi_map_right
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ^ 2 ≤ 1) :
    (diagonalBivariateGaussianPi n θ).map (diagonalPairRight (n := n)) =
      gaussianPi n := by
  let μg : Measure (Fin n → ℝ) := gaussianPi n
  let T := diagonalGaussianPairCoupling (n := n) θ
  let R := diagonalPairRight (n := n)
  have hpush := gaussianPi_prod_map_diagonalGaussianPairCoupling (n := n) θ
  have hT : Measurable T := measurable_diagonalGaussianPairCoupling (n := n) θ
  have hR : Measurable R := measurable_diagonalPairRight (n := n)
  calc
    (diagonalBivariateGaussianPi n θ).map R
        = (((μg).prod μg).map T).map R := by
          rw [hpush]
    _ = ((μg).prod μg).map (R ∘ T) := by
          rw [Measure.map_map hR hT]
    _ = ((μg).prod μg).map (diagonalGaussianCouplingVec (n := n) θ) := by
          rfl
    _ = gaussianPi n := by
          exact gaussianPi_prod_map_diagonalGaussianCouplingVec (n := n) θ hθ

/--
The left marginal of the orthogonal-diagonal joint law is standard Gaussian.
-/
lemma orthogonalDiagonalGaussianJoint_map_fst
    (ρ : ℝ) (s : Fin n → ℝ)
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ))
    (hleft : MeasurePreserving leftMap (gaussianPi n) (gaussianPi n)) :
    (orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap).map Prod.fst =
      gaussianPi n := by
  let θ : Fin n → ℝ := fun i => ρ * s i
  let D : Measure (Fin n → ℝ × ℝ) := diagonalBivariateGaussianPi n θ
  let T := orthogonalDiagonalPairMap (n := n) leftMap rightMap
  let L := diagonalPairLeft (n := n)
  have hT : Measurable T :=
    measurable_orthogonalDiagonalPairMap (n := n) leftMap rightMap
  have hL : Measurable L := measurable_diagonalPairLeft (n := n)
  calc
    (orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap).map Prod.fst
        = (D.map T).map Prod.fst := by
          rfl
    _ = D.map (Prod.fst ∘ T) := by
          rw [Measure.map_map measurable_fst hT]
    _ = D.map (leftMap ∘ L) := by
          rfl
    _ = (D.map L).map leftMap := by
          rw [Measure.map_map leftMap.measurable hL]
    _ = (gaussianPi n).map leftMap := by
          rw [diagonalBivariateGaussianPi_map_left (n := n) θ]
    _ = gaussianPi n := hleft.map_eq

/--
The right marginal of the orthogonal-diagonal joint law is standard Gaussian.
-/
lemma orthogonalDiagonalGaussianJoint_map_snd
    (ρ : ℝ) (s : Fin n → ℝ)
    (leftMap rightMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ))
    (hright : MeasurePreserving rightMap (gaussianPi n) (gaussianPi n))
    (hθ : ∀ i, (ρ * s i) ^ 2 ≤ 1) :
    (orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap).map Prod.snd =
      gaussianPi n := by
  let θ : Fin n → ℝ := fun i => ρ * s i
  let D : Measure (Fin n → ℝ × ℝ) := diagonalBivariateGaussianPi n θ
  let T := orthogonalDiagonalPairMap (n := n) leftMap rightMap
  let R := diagonalPairRight (n := n)
  have hT : Measurable T :=
    measurable_orthogonalDiagonalPairMap (n := n) leftMap rightMap
  have hR : Measurable R := measurable_diagonalPairRight (n := n)
  calc
    (orthogonalDiagonalGaussianJoint n ρ s leftMap rightMap).map Prod.snd
        = (D.map T).map Prod.snd := by
          rfl
    _ = D.map (Prod.snd ∘ T) := by
          rw [Measure.map_map measurable_snd hT]
    _ = D.map (rightMap ∘ R) := by
          rfl
    _ = (D.map R).map rightMap := by
          rw [Measure.map_map rightMap.measurable hR]
    _ = (gaussianPi n).map rightMap := by
          rw [diagonalBivariateGaussianPi_map_right (n := n) θ hθ]
    _ = gaussianPi n := hright.map_eq

namespace BorellOrthogonalDiagonalJointLaw

/--
The left marginal of a `BorellOrthogonalDiagonalJointLaw` is the standard Gaussian `gaussianPi n`.
-/
theorem map_fst
    {ρ : ℝ} {joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint) :
    joint.map Prod.fst = gaussianPi n := by
  rw [H.law_eq]
  exact orthogonalDiagonalGaussianJoint_map_fst
    (n := n) ρ H.s H.leftMap H.rightMap H.left_preserving

/--
The right marginal of a `BorellOrthogonalDiagonalJointLaw` is the standard Gaussian
`gaussianPi n`.
-/
theorem map_snd
    {ρ : ℝ} {joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint)
    (hρ : ρ ^ 2 ≤ 1) :
    joint.map Prod.snd = gaussianPi n := by
  have hθ : ∀ i, (ρ * H.s i) ^ 2 ≤ 1 := fun i =>
    sq_mul_le_one_of_sq_le_one hρ (H.coeff_sq_le i)
  rw [H.law_eq]
  exact orthogonalDiagonalGaussianJoint_map_snd
    (n := n) ρ H.s H.leftMap H.rightMap H.right_preserving hθ

/--
The first coordinate projection is measure-preserving for a bundled
orthogonal-diagonal joint law.
-/
theorem measurePreserving_fst
    {ρ : ℝ} {joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint) :
    MeasurePreserving Prod.fst joint (gaussianPi n) :=
  ⟨measurable_fst, H.map_fst⟩

/--
The second coordinate projection is measure-preserving for a bundled
orthogonal-diagonal joint law.
-/
theorem measurePreserving_snd
    {ρ : ℝ} {joint : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (H : BorellOrthogonalDiagonalJointLaw n ρ joint)
    (hρ : ρ ^ 2 ≤ 1) :
    MeasurePreserving Prod.snd joint (gaussianPi n) :=
  ⟨measurable_snd, H.map_snd hρ⟩

end BorellOrthogonalDiagonalJointLaw

end

end Invariance.Mossel
