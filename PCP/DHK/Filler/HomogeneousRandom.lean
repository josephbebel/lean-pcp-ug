import PCP.DHK.Filler.Orbit
import PCP.DHK.Filler.HoeffdingMGF

/-!
# Random fillers on homogeneous orbit sections

This file proves the probabilistic method for homogeneous (folded) Hadamard fillers given an
orbit section `S : HomogeneousOrbitSection F (HadAmbient F m) Dir`. Instead of sampling an
independent value at every point of `F^m`, we sample independent values on the projective
directions `Dir` and extend them by homogeneity. The resulting agreement bound is
`1 / |F^m| + 1 / |F| + a`: the direction-level random-function bound plus the contribution of
the origin (`exists_homogeneousHadamardFillerData_of_orbit_field_budget`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F Dir : Type*} {m : ℕ}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Dir] [Nonempty Dir] [DecidableEq Dir] [Fintype Fˣ]
variable [Fintype (HadAmbient F m →ₗ[F] F)]

omit [DecidableEq F] in
/--
If the probabilities, over random direction values, that the direction agreement with a linear
function `L` exceeds `θ` sum over all `L` to less than one, then there is a homogeneous filler
word with agreement at most `1 / |F^m| + θ` with every linear function.
-/
theorem exists_homogeneousHadamardFillerData_of_orbit_bad_sum_lt_one
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    {θ : ℝ}
    (hbad :
      (∑ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun value : Dir → F =>
          θ < eventProb (S.directionAgrees value L))) < 1) :
    ∃ Fill : HadamardFillerData F m,
      HomogeneousWord Fill.filler ∧
        Fill.agreementBound = 1 / (Fintype.card (HadAmbient F m) : ℝ) + θ := by
  classical
  rcases exists_forall_not_bad_of_sum_eventProb_lt_one
      (Sample := Dir → F)
      (ι := HadAmbient F m →ₗ[F] F)
      (fun L value => θ < eventProb (S.directionAgrees value L))
      hbad with ⟨value, hvalue⟩
  refine ⟨
    { filler := S.extension value
      agreementBound := 1 / (Fintype.card (HadAmbient F m) : ℝ) + θ
      agreement_le := ?_ },
    S.extension_homogeneous_hadAmbient value,
    rfl⟩
  intro L
  have hdir : eventProb (S.directionAgrees value L) ≤ θ :=
    not_lt.mp (hvalue L)
  have hmain := S.extension_linearAgreementProb_le_origin_add_directionAgreement value L
  nlinarith

omit [Fintype Fˣ] [Fintype (HadAmbient F m →ₗ[F] F)] in
/-- For a fixed linear function `L` and `a > 0`, the probability over random direction values
that the direction agreement with `L` exceeds `1 / |F| + a` is at most `exp(-2a² |Dir|)`. -/
theorem orbit_directionAgreement_gt_inv_add_le_exp
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (L : HadAmbient F m →ₗ[F] F) {a : ℝ} (ha : 0 < a) :
    eventProb
        (fun value : Dir → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (S.directionAgrees value L)) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card Dir : ℝ))) := by
  classical
  let target : Dir → F := fun d => L (S.rep d)
  have hmgf :
      Probability.avg
          (fun value : Dir → F =>
            Real.exp ((4 * a) *
              randomFunctionAgreementExcessSum
                (V := Dir) (F := F) target value)) ≤
        Real.exp (((4 * a) ^ (2 : ℕ)) *
          (Fintype.card Dir : ℝ) / 8) := by
    exact randomFunction_centeredAgreement_mgf_le_exp_card_mul_sq_div_eight
      (V := Dir) (F := F) target (lam := 4 * a)
      (fun d =>
        centeredAgreementCoordinate_mgf_le_exp_sq_div_eight
          (V := Dir) (F := F) target d (4 * a))
  have htail :=
    randomFunction_agreement_gt_inv_add_le_exp_of_mgf
      (V := Dir) (F := F) target ha hmgf
  have hevent :
      (fun value : Dir → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (S.directionAgrees value L)) =
        (fun value : Dir → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (fun d : Dir => value d = target d)) := by
    funext value
    rfl
  rw [hevent]
  exact htail

/--
For `a > 0` with `(number of linear functions) · exp(-2a² |Dir|) < 1`, there is a homogeneous
filler word with agreement at most `1 / |F^m| + (1 / |F| + a)` with every linear function.
The last two terms bound the agreement on the random directions, and `1 / |F^m|` is the
agreement forced at the origin.
-/
theorem exists_homogeneousHadamardFillerData_of_orbit_field_budget
    (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    {a : ℝ} (ha : 0 < a)
    (hbudget :
      (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card Dir : ℝ))) < 1) :
    ∃ Fill : HadamardFillerData F m,
      HomogeneousWord Fill.filler ∧
        Fill.agreementBound =
          1 / (Fintype.card (HadAmbient F m) : ℝ) +
            (1 / (Fintype.card F : ℝ) + a) := by
  classical
  refine exists_homogeneousHadamardFillerData_of_orbit_bad_sum_lt_one
    (S := S) (θ := 1 / (Fintype.card F : ℝ) + a) ?_
  have hsum :
      (∑ L : HadAmbient F m →ₗ[F] F,
        eventProb (fun value : Dir → F =>
          1 / (Fintype.card F : ℝ) + a <
            eventProb (S.directionAgrees value L))) ≤
        ∑ _L : HadAmbient F m →ₗ[F] F,
          Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card Dir : ℝ))) := by
    exact Finset.sum_le_sum fun L _hL =>
      orbit_directionAgreement_gt_inv_add_le_exp (S := S) L ha
  have hconst :
      (∑ _L : HadAmbient F m →ₗ[F] F,
          Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card Dir : ℝ)))) =
        (Fintype.card (HadAmbient F m →ₗ[F] F) : ℝ) *
          Real.exp (-(2 * a ^ (2 : ℕ) * (Fintype.card Dir : ℝ))) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans_lt (by simpa [hconst] using hbudget)

end HadLintest

end

end PCP.DHK
