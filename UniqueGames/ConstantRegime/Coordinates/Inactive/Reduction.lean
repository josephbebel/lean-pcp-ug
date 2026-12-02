import UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged
import UniqueGames.ConstantRegime.Coordinates.Quadratic.SmallLam

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.Reduction

Inactive-slice reduction for the explicit-`ζ` corrected quadratic mass bound.

The corrected quadratic mass integrand depends on the full Gaussian variable only through the
inactive block. This file proves that dependence and the resulting Gaussian integral
decomposition, then derives the small-`lam` weighted corrected-mass bound conditionally from
the corresponding inactive-slice estimate and integrability hypotheses.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The corrected quadratic mass integrand, restricted to the inactive Gaussian slice by setting
the active block to `0`. -/
def longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  longCodePaperCoordinateCorrectedQuadraticMassIntegrand
    (q := q) (R := R) γ d k h Ψ x
    (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)

theorem longCodePaperCoordinateCorrectedQuadraticMassIntegrand_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
      (q := q) (R := R) γ d k h Ψ x yr := by
  unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
  unfold longCodePaperCoordinateCorrectedQuadraticMassIntegrand
  rw [longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h x ya yr]
  rw [longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h x ya yr]

theorem gaussianMean_longCodePaperCoordinateCorrectedQuadraticMassIntegrand_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (h_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d k h Ψ x z)
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d k h Ψ x z)
      =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x yr
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = k
  have hF_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d k h Ψ x
            (fun i => z (e.symm i)))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d k h Ψ x z)
        h_int
  calc
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d k h Ψ x z)
      =
    ∫ z : (longCodePaperGaussianIndex q R → ℝ),
      longCodePaperCoordinateCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x
        (fun i => z (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
        unfold Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                (q := q) (R := R) γ d k h Ψ x z)
    _ =
    ∫ ya, ∫ yr,
      longCodePaperCoordinateCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x
        (fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr) (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperGaussianIndex q R → ℝ =>
              longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                (q := q) (R := R) γ d k h Ψ x
                (fun i => z (e.symm i)))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x yr
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        refine integral_congr_ae ?_
        filter_upwards with ya
        refine integral_congr_ae ?_
        filter_upwards with yr
        have hsplit :
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i))
              =
            longCodePaperGaussianSplitAssemble (q := q) (R := R) k
              (fun a =>
                ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
              yr := by
          have hidx :=
            congrArg
              (fun f : longCodePaperGaussianIndex q R → ℝ =>
                fun i => f (e.symm i))
              (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
                (q := q) (R := R) (k := k) (a := ya) (b := yr))
          change
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i))
              =
            (fun i =>
              longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
                (fun a =>
                  ya ((longCodePaperGaussianActiveSubtypeEquiv
                    (q := q) (R := R) k).symm a))
                yr (e.symm i))
          exact hidx
        rw [hsplit]
        rw [longCodePaperCoordinateCorrectedQuadraticMassIntegrand_splitAssemble_eq_zeroActive
          (q := q) (R := R) γ d k h Ψ x
          (ya := fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
          (yr := yr)]
    _ =
    (∫ ya, (∫ yr,
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x yr
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1))) := by
        simp
    _ =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x yr
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
        rw [MeasureTheory.integral_const]
        simp

/-- Small-`lam` weighted corrected-mass and integrability requirements on the inactive
Gaussian slice. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteSmallLam
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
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
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (mooExplicitZetaWitnessThirdDerivConst / lam) *
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteSmallLamDirect_of_inactiveBound
    {q : ℕ} [NeZero q]
    (hinactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteSmallLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteSmallLamDirect q := by
  rcases hinactive with ⟨hint, hinactive⟩
  refine ⟨hint, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
          refine avg_congr ?_
          intro x
          symm
          have h_int :=
            (hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i x).2.2.2
          exact
            gaussianMean_longCodePaperCoordinateCorrectedQuadraticMassIntegrand_eq_split_of_integrable
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x h_int |>.symm
    _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          exact hinactive γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i

end

end UniqueGames.ConstantRegime
