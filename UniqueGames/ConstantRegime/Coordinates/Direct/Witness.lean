import UniqueGames.ConstantRegime.Coordinates.Concrete.CanonicalWitness
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.Witness

Direct explicit-witness consequences of the concrete paper-coordinate averaged bounds.

Realizing increments for every chain is stronger than needed for the explicit-witness theorem.
This file uses bounds on the concrete chain's own increments. Its inputs are:

* the averaged quadratic-gap bound;
* the combined cubic bound;
* the structural integrability / Gaussian quadratic-exactness hypotheses needed to apply
  the pointwise common-approximation theorems.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

lemma abs_avg_sub_le_avg_abs_three_subs
    {α : Type*} [Fintype α] [Nonempty α] (A B C D : α → ℝ) :
    |Probability.avg (fun x => A x - D x)| ≤
      Probability.avg (fun x => |A x - B x|) +
      Probability.avg (fun x => |B x - C x|) +
      Probability.avg (fun x => |C x - D x|) := by
  have hsplit :
      Probability.avg (fun x => A x - D x) =
        Probability.avg (fun x => (A x - B x) + (B x - C x) + (C x - D x)) := by
    refine avg_congr ?_
    intro x
    ring
  calc
    |Probability.avg (fun x => A x - D x)|
        = |Probability.avg (fun x => (A x - B x) + (B x - C x) + (C x - D x))| := by
            rw [hsplit]
    _ ≤ Probability.avg (fun x => |(A x - B x) + (B x - C x) + (C x - D x)|) :=
          Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun x => |A x - B x| + |B x - C x| + |C x - D x|) := by
          refine Probability.avg_le_avg ?_
          intro x
          calc
            |(A x - B x) + (B x - C x) + (C x - D x)|
                ≤ |A x - B x| + |(B x - C x) + (C x - D x)| := by
                    simpa [add_assoc] using abs_add_le (A x - B x) ((B x - C x) + (C x - D x))
            _ ≤ |A x - B x| + (|B x - C x| + |C x - D x|) := by
                    gcongr
                    exact abs_add_le (B x - C x) (C x - D x)
            _ = |A x - B x| + |B x - C x| + |C x - D x| := by ring
    _ =
      Probability.avg (fun x => |A x - B x|) +
      Probability.avg (fun x => |B x - C x|) +
      Probability.avg (fun x => |C x - D x|) := by
        rw [Probability.avg_add, Probability.avg_add]

lemma abs_avg_coordinateDiscreteGaussianAveragedEval_sub_gaussianEval_le_three_avgs
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) (Ψ : ℝ → ℝ) :
    |Probability.avg (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x)|
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x|) := by
  exact
    abs_avg_sub_le_avg_abs_three_subs
      (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x)
      (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x)
      (fun x : LongCodePoint q R =>
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x)
      (fun x : LongCodePoint q R =>
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x)

def MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ,
        ∃ G : ℕ → ℝ, ∃ Δ : Fin R → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) ∧
          (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) ∧
          ∀ i : Fin R,
            Δ i =
              Probability.avg (fun x : LongCodePoint q R =>
                longCodePaperCoordinateGaussianEval
                  (q := q) (R := R) γ d i h Ψ x -
                longCodePaperCoordinateDiscreteGaussianAveragedEval
                  (q := q) (R := R) γ d i h Ψ x)

def MooUniformQaryPaperCoordinateConcreteQuadraticGapBoundDirect
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                (q := q) (R := R) γ d i h Ψ x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d i h Ψ x|)
            ≤
          M * ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z)) +
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianCubicMajorant
            (q := q) (R := R) γ d i h x)
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateConcreteStructuralApprox
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ i : Fin R, ∀ x : LongCodePoint q R,
          MeasureTheory.Integrable
            (fun z =>
              longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d i h Ψ x z)
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun z =>
              longCodePaperCoordinateDiscreteQuadraticApprox
                (q := q) (R := R) γ d i h Ψ x z)
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun z =>
              M * ((1 : ℝ) / 6) *
                longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x z)
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun z =>
              Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x z))
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun z =>
              Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) +
                deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) *
                  longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d i h x z +
                (iteratedDeriv 2 Ψ
                    (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) / 2) *
                  (longCodePaperCoordinateGaussianBlock
                    (q := q) (R := R) γ d i h x z) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d i h Ψ x
            =
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) +
                deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) *
                  longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d i h x z +
                (iteratedDeriv 2 Ψ
                    (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z) / 2) *
                  (longCodePaperCoordinateGaussianBlock
                    (q := q) (R := R) γ d i h x z) ^ 2) ∧
          MeasureTheory.Integrable
            (fun z =>
              M * ((1 : ℝ) / 6) *
                |longCodePaperCoordinateGaussianBlock
                  (q := q) (R := R) γ d i h x z| ^ 3)
            (MeasureTheory.Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) =>
              ProbabilityTheory.gaussianReal 0 1))

def MooUniformQaryPaperCoordinateConcreteDirectPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteQuadraticGapBoundDirect q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q

theorem abs_avg_longCodePaperCoordinateConcreteIncrement_le_of_quadraticGap_combinedCubic
    {q : ℕ} [NeZero q]
    (hquad : MooUniformQaryPaperCoordinateConcreteQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
          MooUniformThirdDerivBound Ψ M →
          ∀ i : Fin R,
            |Probability.avg (fun x : LongCodePoint q R =>
              longCodePaperCoordinateDiscreteGaussianAveragedEval
                (q := q) (R := R) γ d i h Ψ x -
              longCodePaperCoordinateGaussianEval
                (q := q) (R := R) γ d i h Ψ x)|
              ≤
            mooUniformQaryPaperCoordinateError q d
              ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3 i
  let discCubicAvg : ℝ :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x z))
  let gaussCubicAvg : ℝ :=
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant
        (q := q) (R := R) γ d i h x)
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (abs_nonneg (iteratedDeriv 3 Ψ 0)) (hC3.2 0)
  have hscale_avg :
      ∀ f : LongCodePoint q R → ℝ,
        Probability.avg (fun x : LongCodePoint q R => M * ((1 : ℝ) / 6) * f x) =
          M * ((1 : ℝ) / 6) * Probability.avg f := by
    intro f
    calc
      Probability.avg (fun x : LongCodePoint q R => M * ((1 : ℝ) / 6) * f x)
        =
      Probability.avg (fun x : LongCodePoint q R => f x * (M * ((1 : ℝ) / 6))) := by
          refine avg_congr ?_
          intro x
          ring
      _ =
      Probability.avg f * (M * ((1 : ℝ) / 6)) := by
          simpa using (Probability.avg_mul_const
            (f := f) (c := M * ((1 : ℝ) / 6))).symm
      _ =
      M * ((1 : ℝ) / 6) * Probability.avg f := by
          ring
  have hdisc_avg :
      Probability.avg (fun x : LongCodePoint q R =>
        |longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d i h Ψ x -
          longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d i h Ψ x|)
        ≤
      M * ((1 : ℝ) / 6) * discCubicAvg := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateDiscreteGaussianAveragedEval
              (q := q) (R := R) γ d i h Ψ x -
            longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d i h Ψ x|)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
          M * ((1 : ℝ) / 6) *
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x z)) := by
            refine Probability.avg_le_avg ?_
            intro x
            rcases hstruct γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 i x with
              ⟨hdisc_eval_int, hdisc_quad_int, hdisc_cube_int, _, _, _, _⟩
            exact abs_longCodePaperCoordinateDiscreteGaussianEval_sub_quadraticApprox_le
              (q := q) (R := R) γ d i h Ψ M hC3 x
              hdisc_eval_int hdisc_quad_int hdisc_cube_int
      _ = M * ((1 : ℝ) / 6) * discCubicAvg := by
            simpa [discCubicAvg] using
              hscale_avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                  (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                    (q := q) (R := R) γ d i h x z))
  have hgauss_avg :
      Probability.avg (fun x : LongCodePoint q R =>
        |longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d i h Ψ x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d i h Ψ x|)
        ≤
      M * ((1 : ℝ) / 6) * gaussCubicAvg := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d i h Ψ x -
            longCodePaperCoordinateGaussianEval
              (q := q) (R := R) γ d i h Ψ x|)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
          M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateGaussianCubicMajorant
              (q := q) (R := R) γ d i h x) := by
            refine Probability.avg_le_avg ?_
            intro x
            rcases hstruct γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 i x with
              ⟨_, _, _, hgauss_eval_int, hgauss_quad_int, hquad_exact, hgauss_cube_int⟩
            have hpt :=
              abs_longCodePaperCoordinateGaussianEval_sub_quadraticApprox_le
                (q := q) (R := R) γ d i h Ψ M hC3 x
                hgauss_eval_int hgauss_quad_int hquad_exact hgauss_cube_int
            simpa [abs_sub_comm] using hpt
      _ = M * ((1 : ℝ) / 6) * gaussCubicAvg := by
            simpa [gaussCubicAvg] using
              hscale_avg (fun x : LongCodePoint q R =>
                longCodePaperCoordinateGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x)
  have hquad_i :=
    hquad γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 i
  have hcubic_i :=
    hcubic γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x)|
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianAveragedEval
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x|) +
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h Ψ x -
        longCodePaperCoordinateGaussianEval
          (q := q) (R := R) γ d i h Ψ x|) := by
          exact
            abs_avg_coordinateDiscreteGaussianAveragedEval_sub_gaussianEval_le_three_avgs
              γ d i h Ψ
    _ ≤
      M * ((1 : ℝ) / 6) * discCubicAvg +
      M * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) +
      M * ((1 : ℝ) / 6) * gaussCubicAvg := by
          gcongr
          simpa [mul_assoc, mul_left_comm, mul_comm] using hquad_i
    _ ≤
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          unfold discCubicAvg gaussCubicAvg mooUniformQaryPaperCoordinateError at *
          nlinarith

theorem mooUniformQarySingleSwapAtExplicitWitness_of_concreteIncrementExistence_of_quadraticGap_combinedCubic
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ with
    ⟨G, Δ, hG0, hGR, hinc, hΔ⟩
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, hG0, hGR, ?_, ?_⟩
  · intro k hk
    have hΔk := hΔ ⟨k, hk⟩
    rw [hinc k hk, hΔk]
    have hnegavg :
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)
          =
        -Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x) := by
            calc
              Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)
                =
              Probability.avg (fun x : LongCodePoint q R =>
                  -(longCodePaperCoordinateDiscreteGaussianAveragedEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                    longCodePaperCoordinateGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)) := by
                        refine avg_congr ?_
                        intro x
                        ring
              _ =
              -Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x) := by
                      unfold Probability.avg
                      rw [Finset.sum_neg_distrib]
                      ring
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)|
        =
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)| := by
            rw [hnegavg, abs_neg]
      _ ≤
        mooUniformQaryPaperCoordinateError q d
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩) ^ (3 / 2 : ℝ)) M :=
            abs_avg_longCodePaperCoordinateConcreteIncrement_le_of_quadraticGap_combinedCubic
              (q := q) hquad hcubic hstruct
              γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 ⟨k, hk⟩
      _ = M * ((1 : ℝ) / 3) * B k := by
            have hBk :
                B k =
                  (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) := by
                      simp [B, hk]
            rw [hBk]
            unfold mooUniformQaryPaperCoordinateError
            ring
  · intro k hk
    simp [B, hk]

theorem mooUniformQaryExactCanonicalUpgrade_of_concreteIncrementExistence_of_quadraticGap_combinedCubic
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hquad : MooUniformQaryPaperCoordinateConcreteQuadraticGapBoundDirect q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  exact
    mooUniformQaryExactCanonicalUpgrade_of_singleSwapAtExplicitWitness
      (q := q) ρ hρ
      (mooUniformQarySingleSwapAtExplicitWitness_of_concreteIncrementExistence_of_quadraticGap_combinedCubic
        (q := q) hrealize hquad hcubic hstruct)

theorem mooUniformQarySingleSwapAtExplicitWitness_of_concreteDirectPackage
    {q : ℕ} [NeZero q]
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectPackage q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  rcases hpack with ⟨hrealize, hquad, hcubic, hstruct⟩
  exact
    mooUniformQarySingleSwapAtExplicitWitness_of_concreteIncrementExistence_of_quadraticGap_combinedCubic
      (q := q) hrealize hquad hcubic hstruct

theorem mooUniformQaryExactCanonicalUpgrade_of_concreteDirectPackage
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack : MooUniformQaryPaperCoordinateConcreteDirectPackage q) :
    MooUniformQaryExactCanonicalUpgrade q ρ := by
  rcases hpack with ⟨hrealize, hquad, hcubic, hstruct⟩
  exact
    mooUniformQaryExactCanonicalUpgrade_of_concreteIncrementExistence_of_quadraticGap_combinedCubic
      (q := q) ρ hρ hrealize hquad hcubic hstruct

end

end UniqueGames.ConstantRegime
