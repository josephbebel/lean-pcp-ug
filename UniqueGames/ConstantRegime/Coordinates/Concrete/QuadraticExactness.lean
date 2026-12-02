import UniqueGames.LongCodeMOO.Coordinates.Concrete.Defs

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.QuadraticExactness

Low-level quadratic-exactness rewrites for the concrete paper-coordinate route.

The Gaussian quadratic approximation agrees with the full Gaussian Taylor-2 average under
the stated integrability hypotheses, vanishing of the averaged linear term, and quadratic
factorization at the base. These identities separate those structural assumptions from the
direct-witness and common-approximation arguments that consume them.
-/

namespace UniqueGames.ConstantRegime

attribute [local irreducible] longCodePaperCoordinateBase longCodePaperCoordinateGaussianBlock

open MeasureTheory ProbabilityTheory

noncomputable section

theorem longCodePaperCoordinateGaussianQuadraticApprox_eq_gaussianMean_base_add_blockSq_of_quadraticAtBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hquad :
      MooPaperCoordinateConcreteQuadraticAtBase
        (q := q) (R := R) γ d k h Ψ x)
    (hbase_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_block_int :
      Integrable
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_label_int :
      Integrable
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            ∑ a : LongCodePaperGaussianLabel q,
              (longCodePaperCoordinateGaussianLabelCoeff
                (q := q) (R := R) γ d k h a x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x
      =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2) := by
  let μ :=
    Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)
  have hquad' :
      (∫ z : Fin (longCodePaperGaussianDim q R) → ℝ,
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff
              (q := q) (R := R) γ d k h a x z) ^ 2 ∂μ)
        =
      (∫ z : Fin (longCodePaperGaussianDim q R) → ℝ,
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          (longCodePaperCoordinateGaussianBlock
            (q := q) (R := R) γ d k h x z) ^ 2 ∂μ) := by
    simpa [μ, Gaussian.gaussianMean, gaussianMean, MooPaperCoordinateConcreteQuadraticAtBase,
      MooPaperCoordinateConcreteGaussianQuadraticFactorization] using hquad.symm
  unfold longCodePaperCoordinateGaussianQuadraticApprox Gaussian.gaussianMean gaussianMean
  rw [MeasureTheory.integral_add hbase_int hquad_label_int]
  rw [MeasureTheory.integral_add hbase_int hquad_block_int]
  exact congrArg
    (fun t =>
      (∫ z : Fin (longCodePaperGaussianDim q R) → ℝ,
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) ∂μ) + t)
    hquad'

theorem longCodePaperCoordinateGaussianQuadraticApprox_eq_gaussianMean_taylor2_of_linear_zero_of_quadraticAtBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hlin :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) = 0)
    (hquad :
      MooPaperCoordinateConcreteQuadraticAtBase
        (q := q) (R := R) γ d k h Ψ x)
    (hbase_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_block_int :
      Integrable
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_label_int :
      Integrable
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            ∑ a : LongCodePaperGaussianLabel q,
              (longCodePaperCoordinateGaussianLabelCoeff
                (q := q) (R := R) γ d k h a x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hlin_int :
      Integrable
        (fun z =>
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x
      =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2) := by
  have hquad0 :=
    longCodePaperCoordinateGaussianQuadraticApprox_eq_gaussianMean_base_add_blockSq_of_quadraticAtBase
      (q := q) (R := R) γ d k h Ψ x hquad hbase_int hquad_block_int hquad_label_int
  have hsplit :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianBlock
                (q := q) (R := R) γ d k h x z) ^ 2)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianBlock
                (q := q) (R := R) γ d k h x z) ^ 2) +
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) := by
    let μ :=
      Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)
    let f : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ :=
      fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2
    let g : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ :=
      fun z =>
        deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
          longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z
    calc
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
              deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
                longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
              (iteratedDeriv 2 Ψ
                  (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
                (longCodePaperCoordinateGaussianBlock
                  (q := q) (R := R) γ d k h x z) ^ 2)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
              (iteratedDeriv 2 Ψ
                  (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
                (longCodePaperCoordinateGaussianBlock
                  (q := q) (R := R) γ d k h x z) ^ 2) +
              deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
                longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro z
            ring
      _ =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
              (iteratedDeriv 2 Ψ
                  (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
                (longCodePaperCoordinateGaussianBlock
                  (q := q) (R := R) γ d k h x z) ^ 2) +
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) := by
            have hf_bound := hbase_int.add hquad_block_int
            have hf_int : Integrable f μ := hf_bound
            have hg_int : Integrable g μ := by
              simpa [g, μ] using hlin_int
            unfold Gaussian.gaussianMean gaussianMean
            simpa [f, g, μ] using (MeasureTheory.integral_add hf_int hg_int)
  calc
    longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x
      =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2) := hquad0
    _ =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2) +
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) := by
        simp [hlin]
    _ =
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z) ^ 2) := hsplit.symm

end

end UniqueGames.ConstantRegime
