import PCP.DHK.BLR.FourierCoefficients

/-!
# Coefficient algebra for the BLR lower inequality

This file derives the plane-local lower inequality of the finite-field Blum–Luby–Rubinfeld (BLR)
theorem (Theorem 22 of Moshkovitz–Raz, MR),

`Lin(f|plane)^3 ≤ BLR(f|plane)`,

from Fourier coefficient identities for the plane agreements and the plane BLR acceptance
probability together with a cubic-moment lower bound on the coefficients
(`CubicMomentLowerBound`). These inputs are the fields of `PlaneBLRLowerCoefficientSystem`; they
are hypotheses here. The conclusion has the form of the field
`BLRLinearityBounds.local_lower`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

namespace BLRLowerCoeff

variable {ι : Type*} [Fintype ι]

/-- The agreement value `(1 + (q - 1) c_i) / q` represented by the coefficient `c_i`. -/
def agreementValue (q : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  (1 + (q - 1) * c i) / q

/-- The BLR acceptance value `(1 + (q - 1) ∑_i c_i³) / q` represented by the coefficients. -/
def blrValue (q : ℝ) (c : ι → ℝ) : ℝ :=
  (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ)) / q

/--
The cubic-moment lower bound `(1 + (q - 1) c_best)³ ≤ q² (1 + (q - 1) ∑_i c_i³)` on the
coefficients, the division-free form of `agreementValue best ^ 3 ≤ blrValue`, used in the Fourier
proof of MR Theorem 22.
-/
def CubicMomentLowerBound (q : ℝ) (c : ι → ℝ) (best : ι) : Prop :=
  (1 + (q - 1) * c best) ^ (3 : ℕ) ≤
    q ^ (2 : ℕ) * (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ))

/--
For `q > 0`, the cubic-moment bound gives `agreementValue q c best ^ 3 ≤ blrValue q c`.
-/
theorem agreementValue_cube_le_blrValue_of_cubicMomentLowerBound
    {q : ℝ} (hq_pos : 0 < q) (c : ι → ℝ) (best : ι)
    (hmoment : CubicMomentLowerBound q c best) :
    agreementValue q c best ^ (3 : ℕ) ≤ blrValue q c := by
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hq_cube_nonneg : 0 ≤ q ^ (3 : ℕ) := by
    exact pow_nonneg (le_of_lt hq_pos) 3
  unfold CubicMomentLowerBound at hmoment
  unfold agreementValue blrValue
  calc
    ((1 + (q - 1) * c best) / q) ^ (3 : ℕ)
        = (1 + (q - 1) * c best) ^ (3 : ℕ) / q ^ (3 : ℕ) := by
          rw [div_pow]
    _ ≤ (q ^ (2 : ℕ) * (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ))) /
          q ^ (3 : ℕ) := by
          exact div_le_div_of_nonneg_right hmoment hq_cube_nonneg
    _ = (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ)) / q := by
          have hfinal :
              (q ^ (2 : ℕ) * (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ))) /
                  q ^ (3 : ℕ) =
                (1 + (q - 1) * ∑ i : ι, c i ^ (3 : ℕ)) / q := by
            field_simp [hq_ne]
          exact hfinal

omit [Fintype ι] in
/-- The coefficient agreement formula is monotone in the coefficient. -/
theorem agreementValue_le_agreementValue_of_coeff_le
    {q : ℝ} (hq_pos : 0 < q) (hq_one_le : 1 ≤ q)
    {c : ι → ℝ} {i j : ι} (hij : c i ≤ c j) :
    agreementValue q c i ≤ agreementValue q c j := by
  unfold agreementValue
  apply div_le_div_of_nonneg_right
  · have hscale : 0 ≤ q - 1 := by linarith
    nlinarith
  · exact le_of_lt hq_pos

omit [Fintype ι] in
/--
A coefficient maximizing `c` also maximizes the represented agreement values.
-/
theorem agreementValue_le_best
    {q : ℝ} (hq_pos : 0 < q) (hq_one_le : 1 ≤ q)
    {c : ι → ℝ} {best : ι} (hbest : ∀ i, c i ≤ c best) (i : ι) :
    agreementValue q c i ≤ agreementValue q c best :=
  agreementValue_le_agreementValue_of_coeff_le hq_pos hq_one_le (hbest i)

end BLRLowerCoeff

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

/--
Plane-local Fourier coefficient data for the BLR lower bound on the plane spanned by `z, y`:

* coefficients indexed by bivariate linear forms, with a maximizer `bestCoeff`;
* the agreement identity for every plane-linear form;
* the BLR cubic identity;
* the cubic-moment lower bound `CubicMomentLowerBound`.
-/
structure PlaneBLRLowerCoefficientSystem
    (f : HadAmbient F m → F) (z y : HadAmbient F m) where
  coeff : HadPlaneParam F → ℝ
  bestCoeff : HadPlaneParam F
  bestCoeff_max : ∀ c : HadPlaneParam F, coeff c ≤ coeff bestCoeff
  agreement_identity :
    ∀ c : HadPlaneParam F,
      planeRestrictionAgreementProbCoeff f z y c =
        BLRLowerCoeff.agreementValue (Fintype.card F : ℝ) coeff c
  blr_identity :
    planeBLRAcceptProb f z y =
      BLRLowerCoeff.blrValue (Fintype.card F : ℝ) coeff
  cubic_moment_lower :
    BLRLowerCoeff.CubicMomentLowerBound
      (Fintype.card F : ℝ) coeff bestCoeff

namespace PlaneBLRLowerCoefficientSystem

variable {f : HadAmbient F m → F} {z y : HadAmbient F m}

theorem card_pos : 0 < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem one_le_card : (1 : ℝ) ≤ Fintype.card F := by
  have hlt : (1 : ℕ) < Fintype.card F := Fintype.one_lt_card
  exact_mod_cast hlt.le

/--
The best plane-linear agreement is the agreement value of the maximizing coefficient.
-/
theorem planeBestLinearAgreement_eq_agreementValue_best
    (S : PlaneBLRLowerCoefficientSystem (F := F) (m := m) f z y) :
    planeBestLinearAgreement f z y =
      BLRLowerCoeff.agreementValue (Fintype.card F : ℝ) S.coeff S.bestCoeff := by
  classical
  apply le_antisymm
  · unfold planeBestLinearAgreement
    apply Finset.max'_le
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨c, _hc, rfl⟩
    rw [S.agreement_identity c]
    exact BLRLowerCoeff.agreementValue_le_best
      (card_pos (F := F)) (one_le_card (F := F)) S.bestCoeff_max c
  · rw [← S.agreement_identity S.bestCoeff]
    exact planeRestrictionAgreementProbCoeff_le_best f z y S.bestCoeff

/--
The plane-local BLR lower inequality `Lin(f|plane)^3 ≤ BLR(f|plane)`, from the coefficient
identities and the cubic-moment lower bound.
-/
theorem planeBestLinearAgreement_cube_le_planeBLRAcceptProb
    (S : PlaneBLRLowerCoefficientSystem (F := F) (m := m) f z y) :
    planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y := by
  rw [S.planeBestLinearAgreement_eq_agreementValue_best, S.blr_identity]
  exact BLRLowerCoeff.agreementValue_cube_le_blrValue_of_cubicMomentLowerBound
    (card_pos (F := F)) S.coeff S.bestCoeff S.cubic_moment_lower

end PlaneBLRLowerCoefficientSystem

end HadLintest

end

end PCP.DHK
