import UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.MomentAveraged

Averaged consequences of the corrected paper-coordinate active mass `V`.

The local block inequalities in `UniqueGames.ConstantRegime.Coordinates.Active.MomentBounds` reduce both cubic
majorants to the corrected active label mass

`V(x,z) = longCodePaperCoordinateActiveLabelNormSqMass ... x z`.

This file averages the discrete and Gaussian cubic comparisons over the outer Gaussian and
cube variables, using inactive-slice resampling for the Gaussian block. Under the stated
integrability assumptions, the combined bound has factor `sqrt q + 2` times the averaged
`V^(3/2)` moment.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateActiveLabelNormSqMass
  refine Finset.sum_congr rfl ?_
  intro a ha
  exact congrArg Complex.normSq
    (longCodePaperCoordinateGaussianLabelCoeffC_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h a x ya yr)

theorem gaussianMean_activeLabelNormSqMass_rpow_threeHalves_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hV_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
      =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = k
  have hF_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
            (fun i => z (e.symm i))) ^ (3 / 2 : ℝ))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
        hV_int
  calc
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
      =
    ∫ z : (longCodePaperGaussianIndex q R → ℝ),
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (fun i => z (e.symm i))) ^ (3 / 2 : ℝ)
      ∂(Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
        unfold Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
    _ =
    ∫ ya, ∫ yr,
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr) (e.symm i))) ^
        (3 / 2 : ℝ)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperGaussianIndex q R → ℝ =>
              (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
                (fun i => z (e.symm i))) ^ (3 / 2 : ℝ))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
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
                (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr))
                (e.symm i))
              =
            (fun i =>
              longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
                (fun u =>
                  ya ((longCodePaperGaussianActiveSubtypeEquiv
                    (q := q) (R := R) k).symm u))
                yr (e.symm i))
          exact hidx
        rw [hsplit]
        rw [longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_eq_zeroActive
          (q := q) (R := R) γ d k h x
          (ya := fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
          (yr := yr)]
    _ =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
        simp

theorem avg_gaussianMean_longCodePaperCoordinateDiscreteCubicMajorant_le_sqrt_q_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hV_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z))
      ≤
    Real.sqrt q *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z))
      ≤
        Probability.avg (fun x : LongCodePoint q R =>
          Real.sqrt q *
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                (longCodePaperCoordinateActiveLabelNormSqMass
                  (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
        refine Slice.avg_le_avg_of_mono ?_
        intro x hx
        have hright_int :
            Integrable
              (fun z =>
                Real.sqrt q *
                  (longCodePaperCoordinateActiveLabelNormSqMass
                    (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) :=
          (hV_int x).const_mul (Real.sqrt q)
        have hmono :=
          abs_gaussianMean_le_gaussianMean_of_abs_le
            (n := longCodePaperGaussianDim q R)
            (F := fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x z)
            (G := fun z =>
              Real.sqrt q *
                (longCodePaperCoordinateActiveLabelNormSqMass
                  (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
            hright_int
        have hpoint :
            ∀ z,
              |longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d k h x z|
                ≤
              Real.sqrt q *
                (longCodePaperCoordinateActiveLabelNormSqMass
                  (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ) := by
          intro z
          have hnonneg :
              0 ≤ longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d k h x z := by
            unfold longCodePaperCoordinateDiscreteCubicMajorant Probability.avg
            positivity
          simpa [abs_of_nonneg hnonneg] using
            longCodePaperCoordinateDiscreteCubicMajorant_le_sqrt_q_mul_activeLabelNormSqMass_rpow_threeHalves
              (q := q) (R := R) γ d k h x z
        have hmono' := hmono hpoint
        have hleft_nonneg :
            0 ≤
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                  (q := q) (R := R) γ d k h x z) := by
          unfold Gaussian.gaussianMean _root_.gaussianMean
          refine MeasureTheory.integral_nonneg ?_
          intro z
          unfold longCodePaperCoordinateDiscreteCubicMajorant
          exact Probability.avg_nonneg (fun a => by positivity)
        calc
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x z)
            ≤
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              Real.sqrt q *
                (longCodePaperCoordinateActiveLabelNormSqMass
                  (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ)) := by
              simpa [abs_of_nonneg hleft_nonneg] using hmono'
          _ =
          Real.sqrt q *
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                (longCodePaperCoordinateActiveLabelNormSqMass
                  (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ)) := by
              unfold Gaussian.gaussianMean _root_.gaussianMean
              rw [MeasureTheory.integral_const_mul]
    _ =
    Real.sqrt q *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
        rw [Probability.avg_mul_left]

theorem longCodePaperCoordinateGaussianCubicMajorant_le_two_mul_gaussianMean_activeLabelNormSqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hblock_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          |longCodePaperCoordinateGaussianBlock
            (q := q) (R := R) γ d k h x z| ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R)))
    (hV_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x
      ≤
    2 *
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = k
  let μa : Measure ({s : longCodePaperGaussianIndex q R // p s} → ℝ) :=
    Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)
  let μr : Measure (longCodePaperGaussianInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : longCodePaperGaussianIndex q R => ℝ) p
  let G :
      ({s : longCodePaperGaussianIndex q R // p s} → ℝ) →
        (longCodePaperGaussianInactiveIndex q R k → ℝ) → ℝ := fun ya yr =>
      |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
          yr)| ^ (3 : ℕ)
  let Vcurried :
      ({s : longCodePaperGaussianIndex q R // p s} → ℝ) →
        (longCodePaperGaussianInactiveIndex q R k → ℝ) → ℝ := fun _ yr =>
      (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
  have hF_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
            (fun i => z (e.symm i))| ^ (3 : ℕ))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          |longCodePaperCoordinateGaussianBlock
            (q := q) (R := R) γ d k h x z| ^ (3 : ℕ))
        hblock_int
  have hV_idx_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
            (fun i => z (e.symm i))) ^ (3 / 2 : ℝ))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
        hV_int
  have hmp_symm :
      MeasurePreserving eSplit.symm (μa.prod μr)
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [eSplit, μa, μr, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1) p).symm
  have hG_prod_base :
      Integrable
        (fun w :
          (({s : longCodePaperGaussianIndex q R // p s} → ℝ) ×
            (longCodePaperGaussianInactiveIndex q R k → ℝ)) =>
          |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
            (fun i => eSplit.symm w (e.symm i))| ^ (3 : ℕ))
        (μa.prod μr) := by
    have hint := hmp_symm.integrable_comp_of_integrable hF_int
    exact hint
  have hG_prod :
      Integrable (Function.uncurry G) (μa.prod μr) := by
    refine hG_prod_base.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    have hsplit :
        (fun i => eSplit.symm (ya, yr) (e.symm i))
          =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) k
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) k).symm a))
          yr := by
      have hidx :=
        congrArg
          (fun f : longCodePaperGaussianIndex q R → ℝ =>
            fun i => f (e.symm i))
          (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
            (q := q) (R := R) (k := k) (a := ya) (b := yr))
      change
        (fun i => eSplit.symm (ya, yr) (e.symm i))
          =
        (fun i =>
          longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
            (fun u =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) k).symm u))
            yr (e.symm i))
      exact hidx
    rw [show (fun i => eSplit.symm (ya, yr) (e.symm i)) =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) k
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) k).symm a))
          yr from hsplit]
    simp [Function.uncurry, G]
  have hV_prod_base :
      Integrable
        (fun w :
          (({s : longCodePaperGaussianIndex q R // p s} → ℝ) ×
            (longCodePaperGaussianInactiveIndex q R k → ℝ)) =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
            (fun i => eSplit.symm w (e.symm i))) ^ (3 / 2 : ℝ))
        (μa.prod μr) := by
    exact MeasurePreserving.integrable_comp_of_integrable hmp_symm hV_idx_int
  have hV_prod :
      Integrable (Function.uncurry Vcurried) (μa.prod μr) := by
    refine hV_prod_base.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    have hsplit :
        (fun i => eSplit.symm (ya, yr) (e.symm i))
          =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) k
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) k).symm a))
          yr := by
      have hidx :=
        congrArg
          (fun f : longCodePaperGaussianIndex q R → ℝ =>
            fun i => f (e.symm i))
          (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
            (q := q) (R := R) (k := k) (a := ya) (b := yr))
      change
        (fun i => eSplit.symm (ya, yr) (e.symm i))
          =
        (fun i =>
          longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
            (fun u =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) k).symm u))
            yr (e.symm i))
      exact hidx
    rw [show (fun i => eSplit.symm (ya, yr) (e.symm i)) =
        longCodePaperGaussianSplitAssemble (q := q) (R := R) k
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv
              (q := q) (R := R) k).symm a))
          yr from hsplit]
    rw [longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x
      (ya := fun a =>
        ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
      (yr := yr)]
    simp [Function.uncurry, Vcurried]
  have hleft_int :
      Integrable (fun yr => ∫ ya, G ya yr ∂μa) μr := by
    simpa [Function.uncurry, μa, μr] using hG_prod.integral_prod_right
  have hright_base_int0 :
      Integrable (fun yr => ∫ ya, Vcurried ya yr ∂μa) μr := by
    simpa [Function.uncurry, μa, μr] using hV_prod.integral_prod_right
  have hright_base_int :
      Integrable
        (fun yr =>
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
            (3 / 2 : ℝ))
        μr := by
    refine hright_base_int0.congr ?_
    filter_upwards with yr
    simp [Vcurried, μa]
  have hright_int :
      Integrable
        (fun yr =>
          2 *
            (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
              (3 / 2 : ℝ))
        μr := hright_base_int.const_mul 2
  have hpoint :
      ∀ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        (∫ ya, G ya yr ∂μa)
          ≤
        2 *
          (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
            (3 / 2 : ℝ) := by
    intro yr
    calc
      (∫ ya, G ya yr ∂μa)
        =
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) := by
          simpa [G, μa] using
            (integral_gaussianPi_comp_equiv
              (e := longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k)
              (F := fun ya : LongCodePaperGaussianLabel q → ℝ =>
                |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
                  (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)| ^ (3 : ℕ)))
      _ ≤
      2 *
        (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
          (3 / 2 : ℝ) := by
          exact
            gaussianMean_abs_longCodePaperCoordinateGaussianBlock_splitAssemble_le_two_mul_activeLabelNormSqMass_rpow_threeHalves
              (q := q) (R := R) γ d k h x yr
  calc
    longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x
      =
    ∫ ya, ∫ yr, G ya yr ∂μr ∂μa := by
        unfold longCodePaperCoordinateGaussianCubicMajorant Gaussian.gaussianMean _root_.gaussianMean
        calc
          ∫ z : Fin (longCodePaperGaussianDim q R) → ℝ,
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ (3 : ℕ)
            ∂Gaussian.gaussianPi (longCodePaperGaussianDim q R)
            =
          ∫ z : longCodePaperGaussianIndex q R → ℝ,
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
              (fun i => z (e.symm i))| ^ (3 : ℕ)
            ∂(Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
              symm
              simpa using
                integral_gaussianPi_comp_equiv
                  (e := e)
                  (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                    |longCodePaperCoordinateGaussianBlock
                      (q := q) (R := R) γ d k h x z| ^ (3 : ℕ))
          _ =
          ∫ ya, ∫ yr,
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
              (fun i =>
                (MeasurableEquiv.piEquivPiSubtypeProd
                  (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr) (e.symm i))| ^
                (3 : ℕ)
            ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
            ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
              simpa [p] using
                (integral_gaussianPi_piEquivPiSubtypeProd
                  (p := p)
                  (F := fun z : longCodePaperGaussianIndex q R → ℝ =>
                    |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
                      (fun i => z (e.symm i))| ^ (3 : ℕ))
                  (hF_int := hF_int))
          _ =
          ∫ ya, ∫ yr,
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k
                (fun a =>
                  ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
                yr)| ^ (3 : ℕ)
            ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
            ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
              refine integral_congr_ae ?_
              filter_upwards with ya
              refine integral_congr_ae ?_
              filter_upwards with yr
              have hsplit :
                  (fun i =>
                    (eSplit.symm (ya, yr)) (e.symm i))
                    =
                  longCodePaperGaussianSplitAssemble (q := q) (R := R) k
                    (fun a =>
                      ya ((longCodePaperGaussianActiveSubtypeEquiv
                        (q := q) (R := R) k).symm a))
                    yr := by
                  have hidx :=
                    congrArg
                      (fun f : longCodePaperGaussianIndex q R → ℝ =>
                        fun i => f (e.symm i))
                      (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
                        (q := q) (R := R) (k := k) (a := ya) (b := yr))
                  change
                    (fun i => eSplit.symm (ya, yr) (e.symm i))
                      =
                    (fun i =>
                      longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
                        (fun u =>
                          ya ((longCodePaperGaussianActiveSubtypeEquiv
                            (q := q) (R := R) k).symm u))
                        yr (e.symm i))
                  exact hidx
              rw [hsplit]
    _ = ∫ yr, ∫ ya, G ya yr ∂μa ∂μr := by
        simpa [Function.uncurry, G, μa, μr] using
          (MeasureTheory.integral_integral_swap (μ := μa) (ν := μr) (f := G) hG_prod)
    _ ≤
    ∫ yr,
      2 *
        (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
          (3 / 2 : ℝ)
      ∂μr := by
        exact
          MeasureTheory.integral_mono_ae hleft_int hright_int
            (Filter.Eventually.of_forall hpoint)
    _ =
    2 *
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        (longCodePaperCoordinateActiveLabelNormSqMass (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^
          (3 / 2 : ℝ)
      ∂μr := by
        rw [integral_const_mul]
    _ =
    2 *
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ)) := by
        rw [gaussianMean_activeLabelNormSqMass_rpow_threeHalves_eq_split_of_integrable
          (q := q) (R := R) γ d k h x hV_int]

theorem avg_longCodePaperCoordinateGaussianCubicMajorant_le_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hblock_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            |longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z| ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)))
    (hV_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x)
      ≤
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      2 *
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
        refine Slice.avg_le_avg_of_mono ?_
        intro x hx
        exact
          longCodePaperCoordinateGaussianCubicMajorant_le_two_mul_gaussianMean_activeLabelNormSqMass_rpow_threeHalves
            (q := q) (R := R) γ d k h x (hblock_int x) (hV_int x)
    _ =
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
        rw [Probability.avg_mul_left]

theorem avg_combinedPaperCoordinateCubicMajorants_le_sqrt_q_add_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hblock_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            |longCodePaperCoordinateGaussianBlock
              (q := q) (R := R) γ d k h x z| ^ (3 : ℕ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R)))
    (hV_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))
          (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z)) +
    Probability.avg (fun x : LongCodePoint q R =>
      longCodePaperCoordinateGaussianCubicMajorant
        (q := q) (R := R) γ d k h x)
      ≤
    (Real.sqrt q + 2) *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d k h x z) ^ (3 / 2 : ℝ))) := by
  have hdisc :=
    avg_gaussianMean_longCodePaperCoordinateDiscreteCubicMajorant_le_sqrt_q_mul
      (q := q) (R := R) γ d k h hV_int
  have hgauss :=
    avg_longCodePaperCoordinateGaussianCubicMajorant_le_two_mul
      (q := q) (R := R) γ d k h hblock_int hV_int
  linarith

end

end UniqueGames.ConstantRegime
