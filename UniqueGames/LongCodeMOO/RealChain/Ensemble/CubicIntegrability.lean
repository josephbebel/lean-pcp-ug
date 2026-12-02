import Gaussian.Integrability.FiniteMoments
import Mathlib.MeasureTheory.Integral.Prod
import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianCubicReduction

/-!
# Integrability of the local Long Code cubic majorants

Each discrete block is the real part of a polynomial in Gaussian coordinates. Its third
absolute moment remains integrable after averaging over the active discrete coordinate.
The real Gaussian majorant is measurable as a parameter integral and is dominated by twice
the discrete majorant.
-/

namespace UniqueGames

open MeasureTheory

open scoped ENNReal

noncomputable section

theorem continuous_longCodePaperGaussianFactor {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) :
    Continuous (longCodePaperGaussianFactor β j) := by
  unfold longCodePaperGaussianFactor
  split
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (continuous_apply _)

theorem longCodePaperCoordinateDiscreteBlockC_mem_finiteMomentSubalgebra
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    longCodePaperCoordinateDiscreteBlockC γ d k h x ∈
      finiteMomentSubalgebra (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  let A := finiteMomentSubalgebra (𝕜 := ℂ) (Gaussian.gaussianPi (longCodePaperGaussianDim q R))
  have hconst (c : ℂ) : (fun _ : Fin (longCodePaperGaussianDim q R) → ℝ => c) ∈ A := by
    intro p hp
    exact memLp_const c
  have hfactor (β : LongCodePoint q R) (j : Fin R) :
      longCodePaperGaussianFactor β j ∈ A := by
    unfold longCodePaperGaussianFactor
    split
    · exact hconst 1
    · exact Gaussian.complexCoord_mem_finiteMomentSubalgebra_gaussianPi _
  let s := Finset.univ.filter
    (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree β ≤ d)
  let t := Finset.univ.filter (fun j : Fin R => j.1 < k.1)
  let term (β : LongCodePoint q R) : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ :=
    (fun _ => ((1 - γ : ℂ) ^ longCodeDegree β) * longCodeFourierCoeffReal h β) *
      (∏ j ∈ t, longCodePaperGaussianFactor β j) *
      (fun _ => longCodePaperDiscreteFactor β k x) *
      (fun _ => ∏ j ∈ Finset.univ.filter (fun j : Fin R => k.1 < j.1),
        longCodePaperDiscreteFactor β j x)
  have hterm (β : LongCodePoint q R) : term β ∈ A :=
    A.mul_mem (A.mul_mem (A.mul_mem (hconst _) (prod_mem (fun j _ => hfactor β j)))
      (hconst _)) (hconst _)
  have hsum : (∑ β ∈ s, term β) ∈ A := sum_mem (fun β _ => hterm β)
  have heq : longCodePaperCoordinateDiscreteBlockC γ d k h x = ∑ β ∈ s, term β := by
    funext z
    simp only [longCodePaperCoordinateDiscreteBlockC, s, t, term, Finset.sum_apply,
      Finset.prod_apply, Pi.mul_apply]
  rw [heq]
  exact hsum

theorem memLp_longCodePaperCoordinateDiscreteBlock {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R) (x : LongCodePoint q R)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (longCodePaperCoordinateDiscreteBlock γ d k h x) p
      (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  have hC := longCodePaperCoordinateDiscreteBlockC_mem_finiteMomentSubalgebra γ d k h x p hp
  refine MemLp.of_le hC
    (Complex.continuous_re.comp_aestronglyMeasurable hC.aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => Complex.abs_re_le_norm _

theorem integrable_longCodePaperCoordinateDiscreteCubicMajorant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Integrable (fun z => longCodePaperCoordinateDiscreteCubicMajorant γ d k h x z)
      (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  let μ := Gaussian.gaussianPi (longCodePaperGaussianDim q R)
  let f (a : LongCodeValue q) (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
    |longCodePaperCoordinateDiscreteBlock γ d k h (Function.update x k a) z| ^ 3
  have hf (a : LongCodeValue q) : Integrable (f a) μ := by
    have h3 := memLp_longCodePaperCoordinateDiscreteBlock γ d k h (Function.update x k a)
      (p := 3) (by norm_num)
    simpa only [f, μ, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs] using
      h3.integrable_norm_rpow (by norm_num) (by norm_num)
  change Integrable (fun z => (∑ a : LongCodeValue q, f a z) / (Fintype.card (LongCodeValue q) : ℝ)) μ
  exact (integrable_finsetSum (f := f) Finset.univ (fun a _ => hf a)).div_const _

theorem continuous_longCodePaperCoordinateDiscreteRealCoeff
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) (u : LongCodePaperRealCoord q) :
    Continuous (fun z => longCodePaperCoordinateDiscreteRealCoeff γ d k h x z u) := by
  unfold longCodePaperCoordinateDiscreteRealCoeff
  refine continuous_finsetSum _ (fun β _ => ?_)
  split
  · exact continuous_const
  have hC : Continuous (longCodePaperCoordinateRestCoeffC γ k h β x) := by
    unfold longCodePaperCoordinateRestCoeffC
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ =>
      continuous_longCodePaperGaussianFactor β j)).mul continuous_const
  cases u <;> dsimp only [longCodePaperRealCoordCoeffOfChar]
  all_goals
    split_ifs <;> first
      | exact Complex.continuous_re.comp hC
      | exact (Complex.continuous_re.comp hC).div_const _
      | exact ((Complex.continuous_im.comp hC).div_const _).neg
      | exact (Complex.continuous_im.comp hC).div_const _
      | exact continuous_const

theorem integrable_longCodePaperRealGaussianCubicMajorant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Integrable (fun z => longCodePaperRealGaussianCubicMajorant γ d k h x z)
      (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
  let f (zy : (Fin (longCodePaperGaussianDim q R) → ℝ) ×
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ)) : ℝ :=
    |longCodePaperRealGaussianBlock
      (longCodePaperCoordinateDiscreteRealCoeff γ d k h x zy.1) zy.2| ^ 3
  have hc : Continuous f := by
    unfold f longCodePaperRealGaussianBlock
    exact (continuous_finsetSum _ fun u _ =>
      ((continuous_longCodePaperCoordinateDiscreteRealCoeff γ d k h x u).comp continuous_fst).mul
        ((continuous_apply _).comp continuous_snd)).abs.pow 3
  let g := fun z => longCodePaperRealGaussianCubicMajorant γ d k h x z
  let D := fun z => longCodePaperCoordinateDiscreteCubicMajorant γ d k h x z
  let μ := Gaussian.gaussianPi (longCodePaperGaussianDim q R)
  have hmeas : StronglyMeasurable g := by
    change StronglyMeasurable (fun z => ∫ y, f (z, y)
      ∂Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q))
    exact hc.stronglyMeasurable.integral_prod_right'
  have hdom (z) : ‖g z‖ ≤ 2 * D z := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact longCodePaperRealGaussianCubicMajorant_le_two_mul_discreteCubicMajorant γ d k h x z
    · exact integral_nonneg (fun _ => by positivity)
  have hD : Integrable (fun z => 2 * D z) μ :=
    (integrable_longCodePaperCoordinateDiscreteCubicMajorant γ d k h x).const_mul 2
  exact hD.mono' hmeas.aestronglyMeasurable (ae_of_all μ hdom)

end

end UniqueGames
