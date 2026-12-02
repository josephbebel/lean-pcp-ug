import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingCore
import UniqueGames.LongCodeMOO.RealChain.Gaussian.Split
import UniqueGames.LongCodeMOO.RealChain.Increment
import UniqueGames.LongCodeMOO.RealChain.Gaussian.PolyIntegrable

/-!
# Gaussian resampling of the active coordinate

`longCodePaperRealChainGaussianEval γ d k h Ψ x y` averages `Ψ (base + ∑ u, c_u · yk u)` over a
fresh standard Gaussian vector `yk` for the active coordinate `k`, with the base and coefficients
computed from `y`. This file proves that its Gaussian mean over `y` equals the Gaussian mean over
`y` of the step-`k` integrand `Ψ (base + Gaussian block)`: both sides split, by the identities of
`UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingCore`, into the same iterated integral over
the inactive and active Gaussians.

Each identity is proved first under explicit integrability hypotheses (`..._of_integrable`) and
then for every test function `Ψ` with bounded third derivative (`..._of_thirdDerivBound`).
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

lemma integrable_gaussianPi_comp_equiv
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι)
    (F : (ι → ℝ) → ℝ)
    (hF_int : Integrable F (Measure.pi (fun _ : ι => gaussianReal 0 1))) :
    Integrable
      (fun z : ι' → ℝ => F (fun i => z (e.symm i)))
      (Measure.pi (fun _ : ι' => gaussianReal 0 1)) := by
  let μ' : Measure (ι' → ℝ) := Measure.pi (fun _ : ι' => gaussianReal 0 1)
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let em : (ι' → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hmp : MeasurePreserving em μ' μ := by
    simpa [μ', μ, em] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : ι => gaussianReal 0 1) (α := fun _ : ι => ℝ) e)
  have hem :
      (fun z : ι' → ℝ => F (fun i => z (e.symm i))) = fun z => F (em z) := by
    funext z
    congr 1
    funext i
    simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hem]
  exact MeasurePreserving.integrable_comp_of_integrable hmp hF_int

theorem gaussianMean_longCodePaperRealChainGaussianEval_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
  let e := longCodePaperRealGaussianEquiv q R
  let p : longCodePaperRealGaussianIndex q R → Prop := fun s => s.1 = k
  have hF_int :
      Integrable
        (fun z : longCodePaperRealGaussianIndex q R → ℝ =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
            (fun i => z (e.symm i)))
        (Measure.pi (fun _ : longCodePaperRealGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
        hEval_int
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    ∫ z : (longCodePaperRealGaussianIndex q R → ℝ),
      longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
        (fun i => z (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperRealGaussianIndex q R => gaussianReal 0 1)) := by
        unfold Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun y =>
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d k h Ψ x y)
    _ =
    ∫ ya, ∫ yr,
      longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
        (fun i =>
          ((MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperRealGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperRealGaussianIndex q R → ℝ =>
              longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
                (fun i => z (e.symm i)))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
      ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperRealGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        refine integral_congr_ae ?_
        filter_upwards with ya
        refine integral_congr_ae ?_
        filter_upwards with yr
        have hsplit :
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i))
              =
            longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
              yr := by
          have hidx :=
            congrArg
              (fun f : longCodePaperRealGaussianIndex q R → ℝ =>
                fun i => f (e.symm i))
              (piEquivPiSubtypeProd_symm_eq_longCodePaperRealSplitAssemble
                (q := q) (R := R) (k := k) (a := ya) (b := yr))
          change
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr))
                (e.symm i))
              =
            (fun i =>
              longCodePaperRealSplitAssembleIndex (q := q) (R := R) k
                (fun u =>
                  ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
                yr (e.symm i))
          exact hidx
        rw [hsplit]
        exact
          longCodePaperRealChainGaussianEval_splitAssemble_eq
            (q := q) (R := R) γ d k h Ψ x
            (fun u => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
            yr
    _ =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
        rw [MeasureTheory.integral_const]
        simp

/-- For `Ψ` with bounded third derivative, the Gaussian mean of
`longCodePaperRealChainGaussianEval` is the iterated integral over the inactive Gaussians `yr`
and the active Gaussians `yk` of `Ψ (base + ∑ u, c_u · yk u)`, with base and coefficients
evaluated at the active Gaussians set to `0`. -/
theorem gaussianMean_longCodePaperRealChainGaussianEval_eq_split_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
  refine gaussianMean_longCodePaperRealChainGaussianEval_eq_split_of_integrable
    (q := q) (R := R) γ d k h Ψ x ?_
  exact integrable_longCodePaperRealChainGaussianEval_of_thirdDerivBound
    (q := q) (R := R) γ d k h Ψ M hΨ x

theorem gaussianMean_longCodePaperRealChainPointwise_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hΨ_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
      =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
  let e := longCodePaperRealGaussianEquiv q R
  let p : longCodePaperRealGaussianIndex q R → Prop := fun s => s.1 = k
  let μa : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)
  let G :
      (LongCodePaperRealCoord q → ℝ) →
        (longCodePaperRealInactiveIndex q R k → ℝ) → ℝ :=
    fun ya yr =>
      Ψ (
        longCodePaperRealChainBase (q := q) (R := R) γ d k h x
          (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
        longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
            (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
          (longCodePaperRealActiveVec (q := q) ya))
  let H : (LongCodePaperRealCoord q → ℝ) → ℝ := fun ya =>
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ, G ya yr ∂μr
  have hF_int :
      Integrable
        (fun z : longCodePaperRealGaussianIndex q R → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x (fun i => z (e.symm i)) +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
              (fun i => z (e.symm i))))
        (Measure.pi (fun _ : longCodePaperRealGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
        hΨ_int
  have hG_prod : Integrable (Function.uncurry G) (μa.prod μr) := by
    have hcomp :=
      (longCodePaperRealSplitMeasurableEquiv_measurePreserving
        (q := q) (R := R) k).integrable_comp_of_integrable hΨ_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simp [G, Function.comp, Function.uncurry,
      longCodePaperRealSplitMeasurableEquiv_apply]
    exact longCodePaperRealChainPointwise_splitAssemble_eq
      (q := q) (R := R) γ d k h Ψ x ya yr
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
      =
    ∫ z : (longCodePaperRealGaussianIndex q R → ℝ),
      Ψ (
        longCodePaperRealChainBase (q := q) (R := R) γ d k h x (fun i => z (e.symm i)) +
        longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
          (fun i => z (e.symm i)))
      ∂(Measure.pi (fun _ : longCodePaperRealGaussianIndex q R => gaussianReal 0 1)) := by
        unfold Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun y =>
              Ψ (
                longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
                longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
    _ =
    ∫ ya, ∫ yr,
      Ψ (
        longCodePaperRealChainBase (q := q) (R := R) γ d k h x
          (fun i =>
            ((MeasurableEquiv.piEquivPiSubtypeProd
              (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i)) +
        longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
          (fun i =>
            ((MeasurableEquiv.piEquivPiSubtypeProd
              (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i)))
      ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperRealGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperRealGaussianIndex q R → ℝ =>
              Ψ (
                longCodePaperRealChainBase (q := q) (R := R) γ d k h x
                  (fun i => z (e.symm i)) +
                longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
                  (fun i => z (e.symm i))))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      Ψ (
        longCodePaperRealChainBase (q := q) (R := R) γ d k h x
          (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
        longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
            (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
          (longCodePaperRealActiveVec (q := q)
            (fun u => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))))
      ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperRealGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        refine integral_congr_ae ?_
        filter_upwards with ya
        refine integral_congr_ae ?_
        filter_upwards with yr
        have hsplit :
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr)) (e.symm i))
              =
            longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
              yr := by
          have hidx :=
            congrArg
              (fun f : longCodePaperRealGaussianIndex q R → ℝ =>
                fun i => f (e.symm i))
              (piEquivPiSubtypeProd_symm_eq_longCodePaperRealSplitAssemble
                (q := q) (R := R) (k := k) (a := ya) (b := yr))
          change
            (fun i =>
              ((MeasurableEquiv.piEquivPiSubtypeProd
                (fun _ : longCodePaperRealGaussianIndex q R => ℝ) p).symm (ya, yr))
                (e.symm i))
              =
            (fun i =>
              longCodePaperRealSplitAssembleIndex (q := q) (R := R) k
                (fun u =>
                  ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
                yr (e.symm i))
          exact hidx
        rw [hsplit]
        exact
          longCodePaperRealChainPointwise_splitAssemble_eq
            (q := q) (R := R) γ d k h Ψ x
            (fun u => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))
            yr
    _ =
    ∫ ya : LongCodePaperRealCoord q → ℝ,
      ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
        G ya yr
      ∂μr ∂μa := by
        have hcomp :
            ∫ ya,
                ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
                  Ψ (
                    longCodePaperRealChainBase (q := q) (R := R) γ d k h x
                      (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                    longCodePaperRealGaussianBlock (q := q)
                      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                        (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
                      (longCodePaperRealActiveVec (q := q)
                        (fun u =>
                          ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u))))
                ∂μr
              ∂(Measure.pi (fun _ : {s : longCodePaperRealGaussianIndex q R // p s} => gaussianReal 0 1))
              =
            ∫ ya, H ya ∂μa := by
          simpa [H, G, μa, μr, p] using
            integral_gaussianPi_comp_equiv
              (e := longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k)
              (F := H)
        simpa [H] using hcomp
    _ =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
        rw [MeasureTheory.integral_integral_swap (μ := μa) (ν := μr) (f := G) hG_prod]
        refine integral_congr_ae ?_
        filter_upwards with yr
        rw [integral_gaussianPi_active_eq_gaussianMean (q := q)
          (F := fun yk =>
            Ψ (
              longCodePaperRealChainBase (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
              longCodePaperRealGaussianBlock (q := q)
                (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                  (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))]

theorem gaussianMean_longCodePaperRealChainPointwise_eq_split_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
      =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun yk =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk))
        ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
  refine gaussianMean_longCodePaperRealChainPointwise_eq_split_of_integrable
    (q := q) (R := R) γ d k h Ψ x ?_
  simpa [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
    integrable_comp_longCodePaperRealChainPoly_of_thirdDerivBound
      (q := q) (R := R) γ d h (k.1 + 1) x Ψ M hΨ

theorem gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hΨ_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y)) := by
  have hEval_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_longCodePaperRealChainGaussianEval_of_integrable_pointwise
      (q := q) (R := R) γ d k h Ψ x hΨ_int
  rw [gaussianMean_longCodePaperRealChainGaussianEval_eq_split_of_integrable
    (q := q) (R := R) γ d k h Ψ x hEval_int]
  rw [gaussianMean_longCodePaperRealChainPointwise_eq_split_of_integrable
    (q := q) (R := R) γ d k h Ψ x hΨ_int]

/-- Gaussian resampling at step `k`: for `Ψ` with bounded third derivative, the Gaussian mean of
`longCodePaperRealChainGaussianEval` equals the Gaussian mean of
`Ψ (base + Gaussian block)`. -/
theorem gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y)) := by
  have hΨ_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
      integrable_comp_longCodePaperRealChainPoly_of_thirdDerivBound
        (q := q) (R := R) γ d h (k.1 + 1) x Ψ M hΨ
  exact gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_integrable
    (q := q) (R := R) γ d k h Ψ x hΨ_int

end

end
end UniqueGames
