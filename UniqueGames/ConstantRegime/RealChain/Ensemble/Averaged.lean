import UniqueGames.LongCodeMOO.RealChain.Ensemble.CubicIntegrability
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox

/-!
# UniqueGames.ConstantRegime.RealChain.Ensemble.Averaged

Averaged comparisons for the real-ensemble paper local model.

This file averages the pointwise real-coordinate comparison first over the Gaussian variables
`z` and then over the discrete inputs `x`. The local-bound reduction uses increment realization
and the discrete and Gaussian cubic bounds.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

def longCodePaperCoordinateRealGaussianEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun y =>
      Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z +
        longCodePaperRealGaussianBlock (q := q)
          (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y))

def longCodePaperCoordinateRealGaussianAveragedEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x z)

def MooUniformQaryPaperCoordinateRealDiscreteCubicBound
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
              (q := q) (R := R) γ d i h x z))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperCoordinateRealGaussianCubicBound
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
            (fun z => longCodePaperRealGaussianCubicMajorant
              (q := q) (R := R) γ d i h x z))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem abs_avg_longCodePaperCoordinateRealCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateDiscreteEval
              (q := q) (R := R) γ d i h Ψ x z -
            longCodePaperCoordinateRealGaussianEval
              (q := q) (R := R) γ d i h Ψ x z))|
      ≤
    M * ((1 : ℝ) / 6) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperRealGaussianCubicMajorant
            (q := q) (R := R) γ d i h x z))) := by
  have hdisc_cube_int (x : LongCodePoint q R) :=
    (integrable_longCodePaperCoordinateDiscreteCubicMajorant γ d i h x).const_mul
      (M * (1 / 6))
  have hgauss_cube_int (x : LongCodePoint q R) :=
    (integrable_longCodePaperRealGaussianCubicMajorant γ d i h x).const_mul
      (M * (1 / 6))
  refine le_trans (Probability.abs_avg_le_avg_abs _) ?_
  refine le_trans
    (Probability.avg_le_avg
    (f := fun x : LongCodePoint q R =>
      |Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateDiscreteEval
              (q := q) (R := R) γ d i h Ψ x z -
            longCodePaperCoordinateRealGaussianEval
              (q := q) (R := R) γ d i h Ψ x z)|)
    (g := fun x : LongCodePoint q R =>
      M * ((1 : ℝ) / 6) *
        (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z) +
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperRealGaussianCubicMajorant
            (q := q) (R := R) γ d i h x z)))
    (fun x => by
      have hx :
          |Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateDiscreteEval
                  (q := q) (R := R) γ d i h Ψ x z -
                longCodePaperCoordinateRealGaussianEval
                  (q := q) (R := R) γ d i h Ψ x z)|
            ≤
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              M * ((1 : ℝ) / 6) *
                (longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x z +
                longCodePaperRealGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x z)) := by
        refine abs_gaussianMean_le_gaussianMean_of_abs_le ?_ ?_
        · have hsum_int := (hdisc_cube_int x).add (hgauss_cube_int x)
          refine hsum_int.congr ?_
          filter_upwards with z
          have hring :
              M * ((1 : ℝ) / 6) *
                  longCodePaperCoordinateDiscreteCubicMajorant
                    (q := q) (R := R) γ d i h x z +
                M * ((1 : ℝ) / 6) *
                  longCodePaperRealGaussianCubicMajorant
                    (q := q) (R := R) γ d i h x z
                =
              M * ((1 : ℝ) / 6) *
                (longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x z +
                longCodePaperRealGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x z) := by
            ring
          simpa using hring
        · intro z
          simpa [longCodePaperCoordinateDiscreteEval, longCodePaperCoordinateRealGaussianEval,
            longCodePaperCoordinateDiscretePoly_eq_base_add_block,
            longCodePaperCoordinateBase_update_discrete_active]
            using
              abs_longCodePaperCoordinateRealCommonApprox_le
                (q := q) (R := R) γ d i h Ψ M hΨ x z
      calc
        |Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              longCodePaperCoordinateDiscreteEval
                (q := q) (R := R) γ d i h Ψ x z -
              longCodePaperCoordinateRealGaussianEval
                (q := q) (R := R) γ d i h Ψ x z)|
          ≤
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            M * ((1 : ℝ) / 6) *
              (longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x z +
              longCodePaperRealGaussianCubicMajorant
                (q := q) (R := R) γ d i h x z)) := hx
        _ =
          M * ((1 : ℝ) / 6) *
            (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x z) +
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperRealGaussianCubicMajorant
                (q := q) (R := R) γ d i h x z)) := by
              calc
                Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                    (fun z =>
                      M * ((1 : ℝ) / 6) *
                        (longCodePaperCoordinateDiscreteCubicMajorant
                          (q := q) (R := R) γ d i h x z +
                        longCodePaperRealGaussianCubicMajorant
                          (q := q) (R := R) γ d i h x z))
                  =
                Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                    (fun z =>
                      M * ((1 : ℝ) / 6) *
                        longCodePaperCoordinateDiscreteCubicMajorant
                          (q := q) (R := R) γ d i h x z +
                      M * ((1 : ℝ) / 6) *
                        longCodePaperRealGaussianCubicMajorant
                          (q := q) (R := R) γ d i h x z) := by
                      refine Gaussian.gaussianMean_eq_of_pointwise ?_
                      intro z
                      ring
                _ =
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z =>
                        M * ((1 : ℝ) / 6) *
                          longCodePaperCoordinateDiscreteCubicMajorant
                            (q := q) (R := R) γ d i h x z) +
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z =>
                        M * ((1 : ℝ) / 6) *
                          longCodePaperRealGaussianCubicMajorant
                            (q := q) (R := R) γ d i h x z) := by
                      unfold Gaussian.gaussianMean gaussianMean
                      rw [MeasureTheory.integral_add (hdisc_cube_int x) (hgauss_cube_int x)]
                _ =
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                        (q := q) (R := R) γ d i h x z) * (M * ((1 : ℝ) / 6)) +
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z => longCodePaperRealGaussianCubicMajorant
                        (q := q) (R := R) γ d i h x z) * (M * ((1 : ℝ) / 6)) := by
                      have hdisc_scale :
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                M * ((1 : ℝ) / 6) *
                                  longCodePaperCoordinateDiscreteCubicMajorant
                                    (q := q) (R := R) γ d i h x z)
                            =
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                longCodePaperCoordinateDiscreteCubicMajorant
                                  (q := q) (R := R) γ d i h x z) *
                            (M * ((1 : ℝ) / 6)) := by
                        calc
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                M * ((1 : ℝ) / 6) *
                                  longCodePaperCoordinateDiscreteCubicMajorant
                                    (q := q) (R := R) γ d i h x z)
                            =
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                longCodePaperCoordinateDiscreteCubicMajorant
                                  (q := q) (R := R) γ d i h x z *
                                (M * ((1 : ℝ) / 6))) := by
                                  refine Gaussian.gaussianMean_eq_of_pointwise ?_
                                  intro z
                                  ring
                          _ = _ := by
                                simp [gaussianMean_mul_const]
                      have hgauss_scale :
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                M * ((1 : ℝ) / 6) *
                                  longCodePaperRealGaussianCubicMajorant
                                    (q := q) (R := R) γ d i h x z)
                            =
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                longCodePaperRealGaussianCubicMajorant
                                  (q := q) (R := R) γ d i h x z) *
                            (M * ((1 : ℝ) / 6)) := by
                        calc
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                M * ((1 : ℝ) / 6) *
                                  longCodePaperRealGaussianCubicMajorant
                                    (q := q) (R := R) γ d i h x z)
                            =
                          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                              (fun z =>
                                longCodePaperRealGaussianCubicMajorant
                                  (q := q) (R := R) γ d i h x z *
                                (M * ((1 : ℝ) / 6))) := by
                                  refine Gaussian.gaussianMean_eq_of_pointwise ?_
                                  intro z
                                  ring
                          _ = _ := by
                                simp [gaussianMean_mul_const]
                      rw [hdisc_scale, hgauss_scale]
                _ =
                  M * ((1 : ℝ) / 6) *
                    (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                        (q := q) (R := R) γ d i h x z) +
                    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z => longCodePaperRealGaussianCubicMajorant
                        (q := q) (R := R) γ d i h x z)) := by
                      ring)) (le_of_eq (by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
          M * ((1 : ℝ) / 6) *
            (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x z) +
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperRealGaussianCubicMajorant
                (q := q) (R := R) γ d i h x z)))
        =
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z) +
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperRealGaussianCubicMajorant
              (q := q) (R := R) γ d i h x z)) := by
          exact Probability.avg_const_mul
            (f := fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x z) +
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z => longCodePaperRealGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x z))
            (c := M * ((1 : ℝ) / 6))
      _ =
      M * ((1 : ℝ) / 6) * (
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x z)) +
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperRealGaussianCubicMajorant
              (q := q) (R := R) γ d i h x z))) := by
          rw [Probability.avg_add]))

def MooUniformQaryPaperCoordinateRealIncrementRealization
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
        ∀ G : ℕ → ℝ, ∀ Δ : Fin R → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) →
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) →
          (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) →
          ∀ i : Fin R,
            Δ i =
              Probability.avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                  (fun z =>
                    longCodePaperCoordinateDiscreteEval
                      (q := q) (R := R) γ d i h Ψ x z -
                    longCodePaperCoordinateRealGaussianEval
                      (q := q) (R := R) γ d i h Ψ x z))

theorem mooUniformQaryPaperCoordinateRealLocalBound
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateRealIncrementRealization q)
    (hdisc3 : MooUniformQaryPaperCoordinateRealDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperCoordinateRealGaussianCubicBound q) :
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
          ∀ G : ℕ → ℝ, ∀ Δ : Fin R → ℝ,
            G 0 =
              Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) →
            G R =
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) →
            (∀ k : ℕ, ∀ hk : k < R, G (k + 1) - G k = Δ ⟨k, hk⟩) →
            ∀ i : Fin R,
              |Δ i|
                ≤
              mooUniformQaryPaperCoordinateError q d
                ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3 G Δ hG0 hGR hinc i
  have hΔreal :=
    hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ G Δ hG0 hGR hinc i
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (abs_nonneg (iteratedDeriv 3 Ψ 0)) (hC3.2 0)
  have hsum :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperRealGaussianCubicMajorant
            (q := q) (R := R) γ d i h x z))
        ≤
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) +
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
    exact add_le_add
      (hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
      (hgauss3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i)
  rw [hΔreal]
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateDiscreteEval
              (q := q) (R := R) γ d i h Ψ x z -
            longCodePaperCoordinateRealGaussianEval
              (q := q) (R := R) γ d i h Ψ x z))|
      ≤
    M * ((1 : ℝ) / 6) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x z)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperRealGaussianCubicMajorant
            (q := q) (R := R) γ d i h x z))) := by
          exact abs_avg_longCodePaperCoordinateRealCommonApprox_le
            (q := q) (R := R) γ d i h Ψ M hC3
    _ ≤
      M * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) +
         (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          unfold mooUniformQaryPaperCoordinateError
          ring
