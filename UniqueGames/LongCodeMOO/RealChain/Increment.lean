import UniqueGames.LongCodeMOO.RealChain.AveragedBasic
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging
import UniqueGames.LongCodeMOO.RealChain.Gaussian.PolyIntegrable
import UniqueGames.LongCodeMOO.RealChain.SplitModel
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingCore

/-!
# The one-step increment of the real-basis chain

This file computes the difference of consecutive test averages
`longCodePaperRealChainTestAverage` of the replacement chain. On the discrete side, averaging
over the active coordinate (fiber averaging) identifies the average of
`longCodePaperRealChainDiscreteEval` with that of `Ψ (base + discrete block)` exactly. On the
Gaussian side the corresponding identity, which integrates out the active Gaussians, is the
proposition `MooUniformQaryPaperRealChainGaussianResampling`; the main theorem
`mooUniformQaryPaperRealChainIncrementRealization_of_gaussianResampling` derives the increment
identity `MooUniformQaryPaperRealChainIncrementRealization` from it.

The file also provides the measure-preserving identification
`longCodePaperRealSplitMeasurableEquiv` of the Gaussians with the pair (active Gaussians,
inactive Gaussians), and the integrability facts these identities need.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The measurable equivalence sending a pair `(ya, yr)` of active Gaussians (for coordinate `k`)
and inactive Gaussians to the assembled Gaussian vector `longCodePaperRealSplitAssemble k ya yr`.
It maps the product of standard Gaussian measures to the standard Gaussian measure. -/
noncomputable def longCodePaperRealSplitMeasurableEquiv
    {q R : ℕ} [NeZero q] (k : Fin R) :
    ((LongCodePaperRealCoord q → ℝ) ×
        (longCodePaperRealInactiveIndex q R k → ℝ)) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ) ≃ᵐ ({s : ι // p s} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let eFull : (ι → ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ)
      (longCodePaperRealGaussianEquiv q R)
  exact (eActive.prodCongr (MeasurableEquiv.refl _)).trans (eSplit.symm.trans eFull)

lemma longCodePaperRealSplitMeasurableEquiv_apply
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k (ya, yr)
      =
    longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ) ≃ᵐ ({s : ι // p s} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let eFull : (ι → ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ)
      (longCodePaperRealGaussianEquiv q R)
  have hActive :
      eActive ya = fun s => ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k) s) := by
    funext s
    simp [eActive, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hSplit :
      eSplit.symm (eActive ya, yr) = longCodePaperRealSplitAssembleIndex (q := q) (R := R) k ya yr := by
    rw [piEquivPiSubtypeProd_symm_eq_longCodePaperRealSplitAssemble
      (q := q) (R := R) (k := k) (a := eActive ya) (b := yr)]
    funext s
    rw [hActive]
    simp
  funext i
  change eFull (eSplit.symm (eActive ya, yr)) i =
    longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr i
  rw [hSplit]
  simp [eFull, longCodePaperRealSplitAssemble, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]

lemma longCodePaperRealSplitMeasurableEquiv_measurePreserving
    {q R : ℕ} [NeZero q] (k : Fin R) :
    MeasurePreserving
      (longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k)
      ((Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  let ι := longCodePaperRealGaussianIndex q R
  let p : ι → Prop := fun s => s.1 = k
  let eActive : (LongCodePaperRealCoord q → ℝ) ≃ᵐ ({s : ι // p s} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {s : ι // p s} => ℝ)
      (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm
  let eSplit : (ι → ℝ) ≃ᵐ
      (({s : ι // p s} → ℝ) × (longCodePaperRealInactiveIndex q R k → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let eFull : (ι → ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q R) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q R) => ℝ)
      (longCodePaperRealGaussianEquiv q R)
  have hA :
      MeasurePreserving eActive
        (Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
        (Measure.pi (fun _ : {s : ι // p s} => gaussianReal 0 1)) := by
    simpa [eActive] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : {s : ι // p s} => gaussianReal 0 1)
        (longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm)
  have hProd :=
    MeasurePreserving.prod hA
      (MeasurePreserving.id
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)))
  have hSplit :
      MeasurePreserving eSplit.symm
        ((Measure.pi (fun _ : {s : ι // p s} => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)))
        (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    simpa [eSplit, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => gaussianReal 0 1) p).symm
  have hFull :
      MeasurePreserving eFull
        (Measure.pi (fun _ : ι => gaussianReal 0 1))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    simpa [Gaussian.gaussianPi, eFull] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1)
        (longCodePaperRealGaussianEquiv q R))
  change MeasurePreserving
    (eFull ∘ eSplit.symm ∘
      (eActive.prodCongr
        (MeasurableEquiv.refl (longCodePaperRealInactiveIndex q R k → ℝ))))
    ((Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)).prod
      (Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)))
    (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))
  exact hFull.comp (hSplit.comp hProd)

theorem longCodePaperRealChainBase_update_discrete_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (a : LongCodeValue q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBase (q := q) (R := R) γ d k h (Function.update x k a) y
      =
    longCodePaperRealChainBase (q := q) (R := R) γ d k h x y := by
  unfold longCodePaperRealChainBase longCodePaperRealChainBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hprod :
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
        =
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjne : j ≠ k := by
      have hjgt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
      simp at hjgt
      intro hEq
      subst hEq
      exact (lt_irrefl j.1) hjgt
    simp [longCodePaperDiscreteFactor, Function.update, hjne]
  rw [hprod]

lemma integrable_longCodePaperRealChainDiscreteUpdate_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Ψ
          (longCodePaperRealChainBase
              (q := q) (R := R) γ d k h (Function.update x k a) y +
            longCodePaperRealChainDiscreteBlock
              (q := q) (R := R) γ d k h (Function.update x k a) y))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  simpa [longCodePaperRealChainPoly_eq_base_add_discreteBlock]
    using
      integrable_comp_longCodePaperRealChainPoly_of_thirdDerivBound
        (q := q) (R := R) γ d h k.1 (Function.update x k a) Ψ M hΨ

lemma integrable_longCodePaperRealChainDiscreteUpdate_sq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        (longCodePaperRealChainBase
            (q := q) (R := R) γ d k h (Function.update x k a) y +
          longCodePaperRealChainDiscreteBlock
            (q := q) (R := R) γ d k h (Function.update x k a) y) ^ (2 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  simpa [longCodePaperRealChainPoly_eq_base_add_discreteBlock]
    using
      integrable_sq_longCodePaperRealChainPoly
        (q := q) (R := R) γ d h k.1 (Function.update x k a)

lemma integrable_longCodePaperRealChainDiscreteUpdate_abs_cube
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        |longCodePaperRealChainBase
            (q := q) (R := R) γ d k h (Function.update x k a) y +
          longCodePaperRealChainDiscreteBlock
            (q := q) (R := R) γ d k h (Function.update x k a) y| ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  simpa [longCodePaperRealChainPoly_eq_base_add_discreteBlock]
    using
      integrable_abs_cube_longCodePaperRealChainPoly
        (q := q) (R := R) γ d h k.1 (Function.update x k a)

lemma integrable_longCodePaperRealChainDiscreteEval_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainDiscreteEval (q := q) (R := R) γ d k h Ψ x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  unfold longCodePaperRealChainDiscreteEval Probability.avg
  have hsum :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          ∑ a : LongCodeValue q,
            Ψ
              (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
                longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
                  (Function.update x k a) y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_finsetSum _ fun a _ =>
      (integrable_longCodePaperRealChainDiscreteUpdate_of_thirdDerivBound
        (q := q) (R := R) γ d k h Ψ M hΨ x a).congr <| by
          filter_upwards with y
          rw [longCodePaperRealChainBase_update_discrete_active
            (q := q) (R := R) γ d k h x a y]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hsum.const_mul ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)

lemma integrable_longCodePaperRealChainGaussianEval_of_integrable_pointwise
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Ψ
          (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) →
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  intro hFfull_int
  let μa : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)
  let Ffull : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ := fun y =>
    Ψ
      (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y)
  have hSplit_int :
      Integrable
        (Function.uncurry (fun ya (yr : longCodePaperRealInactiveIndex q R k → ℝ) =>
          Ffull (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)))
        (μa.prod μr) := by
    have hcomp :=
      (longCodePaperRealSplitMeasurableEquiv_measurePreserving
        (q := q) (R := R) k).integrable_comp_of_integrable hFfull_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simp [Ffull, Function.comp, Function.uncurry,
      longCodePaperRealSplitMeasurableEquiv_apply]
  have hPointwise_int :
      Integrable
        (Function.uncurry (fun ya (yr : longCodePaperRealInactiveIndex q R k → ℝ) =>
          Ψ
            (longCodePaperRealChainBase (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
              longCodePaperRealGaussianBlock (q := q)
                (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                  (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
                (longCodePaperRealActiveVec (q := q) ya))))
        (μa.prod μr) := by
    refine hSplit_int.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simpa [Ffull, Function.uncurry] using
      longCodePaperRealChainPointwise_splitAssemble_eq
        (q := q) (R := R) γ d k h Ψ x ya yr
  let J : (longCodePaperRealInactiveIndex q R k → ℝ) → ℝ := fun yr =>
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        Ψ
          (longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
              yk))
  have hJ_int : Integrable J μr := by
    have hInner :=
      hPointwise_int.integral_prod_right
    refine hInner.congr ?_
    filter_upwards with yr
    dsimp [J]
    rw [integral_gaussianPi_active_eq_gaussianMean (q := q)
      (F := fun yk =>
        Ψ
          (longCodePaperRealChainBase (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
                (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
              yk))]
  have hComp_int :
      Integrable
        (Function.uncurry (fun ya (yr : longCodePaperRealInactiveIndex q R k → ℝ) =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)))
        (μa.prod μr) := by
    have hbase : Integrable (fun w : (LongCodePaperRealCoord q → ℝ) ×
        (longCodePaperRealInactiveIndex q R k → ℝ) => J w.2) (μa.prod μr) := by
      simpa [μa, μr, J, Function.comp] using hJ_int.comp_snd μa
    refine hbase.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simp [Function.uncurry, J, longCodePaperRealChainGaussianEval_splitAssemble_eq]
  have hiff :=
    (longCodePaperRealSplitMeasurableEquiv_measurePreserving
      (q := q) (R := R) k).integrable_comp_emb
      (longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k).measurableEmbedding
      (g := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
  have hComp_int' :
      Integrable
        ((fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y) ∘
          longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k)
        (μa.prod μr) := by
    refine hComp_int.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simp [Function.comp, Function.uncurry,
      longCodePaperRealSplitMeasurableEquiv_apply]
  exact hiff.mp hComp_int'

lemma integrable_longCodePaperRealChainGaussianEval_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x y)
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  refine integrable_longCodePaperRealChainGaussianEval_of_integrable_pointwise
    (q := q) (R := R) γ d k h Ψ x ?_
  simpa [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock] using
    integrable_comp_longCodePaperRealChainPoly_of_thirdDerivBound
      (q := q) (R := R) γ d h (k.1 + 1) x Ψ M hΨ

theorem avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (hΨ_int :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            Ψ
              (longCodePaperRealChainBase
                  (q := q) (R := R) γ d k h (Function.update x k a) y +
                longCodePaperRealChainDiscreteBlock
                  (q := q) (R := R) γ d k h (Function.update x k a) y))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteEval (q := q) (R := R) γ d k h Ψ x y))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y))) := by
  let f : LongCodePoint q R → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y))
  rw [← avg_avg_update_eq_avg (q := q) (R := R) k (f := f)]
  refine avg_congr ?_
  intro x
  dsimp [f]
  rw [UniqueGames.avg_gaussianMean_comm
    (n := longCodePaperRealGaussianDim q R)
    (g := fun a : LongCodeValue q =>
      fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Ψ
          (longCodePaperRealChainBase
              (q := q) (R := R) γ d k h (Function.update x k a) y +
            longCodePaperRealChainDiscreteBlock
              (q := q) (R := R) γ d k h (Function.update x k a) y))
    (hg_int := fun a => hΨ_int x a)]
  refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
  funext y
  unfold longCodePaperRealChainDiscreteEval
  refine Probability.avg_eq_of_const ?_
  intro a
  rw [longCodePaperRealChainBase_update_discrete_active
    (q := q) (R := R) γ d k h x a y]

/-- Fiber averaging on the discrete side: for `Ψ` with bounded third derivative, the average over
`x` of the Gaussian mean of `longCodePaperRealChainDiscreteEval` equals that of
`Ψ (base + discrete block)` at step `k`. -/
theorem avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteEval (q := q) (R := R) γ d k h Ψ x y))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
            longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y))) := by
  refine avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_integrable
    (q := q) (R := R) γ d k h Ψ ?_
  intro x a
  exact integrable_longCodePaperRealChainDiscreteUpdate_of_thirdDerivBound
    (q := q) (R := R) γ d k h Ψ M hΨ x a

/-- The Gaussian resampling identity for the real-basis chain, as a proposition: for all
parameters `0 < γ < 1`, `0 < τ < 1/2`, every `[0, 1]`-valued `h` with mean `1 / q` and low-degree
influences at most `τ`, every `Ψ` with bounded third derivative and every coordinate `i`, the
average over `x` and `y` of `longCodePaperRealChainGaussianEval` equals that of
`Ψ (base + Gaussian block)` at step `i`. It follows, for each `x`, from
`gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_thirdDerivBound` in
`UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction`. -/
def MooUniformQaryPaperRealChainGaussianResampling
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
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainGaussianEval
              (q := q) (R := R) γ d i h Ψ x y))
          =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d i h x y +
                longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i h x y)))

/-- The one-step increment identity `MooUniformQaryPaperRealChainIncrementRealization` follows
from the Gaussian resampling identity `MooUniformQaryPaperRealChainGaussianResampling`. -/
theorem mooUniformQaryPaperRealChainIncrementRealization_of_gaussianResampling
    {q : ℕ} [NeZero q]
    (hgauss : MooUniformQaryPaperRealChainGaussianResampling q) :
    MooUniformQaryPaperRealChainIncrementRealization q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hΨ i
  have hsucc :=
    longCodePaperRealChainTestAverage_succ_sub
      (q := q) (R := R) γ d h Ψ (hk := i.2)
  rw [hsucc]
  have hgaussEq :=
    hgauss γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hΨ i
  have hdiscEq :=
    avg_gaussianMean_longCodePaperRealChainDiscreteEval_eq_pointwise_of_thirdDerivBound
      (q := q) (R := R) γ d i h Ψ M hΨ
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d i h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i h x y))) -
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d i h x y +
              longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d i h x y +
              longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d i h x y))) -
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d i h x y +
                longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d i h x y))) := by
          unfold Probability.avg Gaussian.gaussianMean
          ring
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainGaussianEval
          (q := q) (R := R) γ d i h Ψ x y)) -
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteEval
            (q := q) (R := R) γ d i h Ψ x y)) := by
          rw [← hgaussEq, hdiscEq]
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainGaussianEval
          (q := q) (R := R) γ d i h Ψ x y) -
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteEval
          (q := q) (R := R) γ d i h Ψ x y)) := by
          rw [Probability.avg_sub]
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainGaussianEval
            (q := q) (R := R) γ d i h Ψ x y -
          longCodePaperRealChainDiscreteEval
            (q := q) (R := R) γ d i h Ψ x y)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          unfold Gaussian.gaussianMean _root_.gaussianMean
          simpa [Pi.sub_apply] using
            (MeasureTheory.integral_sub
              (integrable_longCodePaperRealChainGaussianEval_of_thirdDerivBound
                (q := q) (R := R) γ d i h Ψ M hΨ x)
              (integrable_longCodePaperRealChainDiscreteEval_of_thirdDerivBound
                (q := q) (R := R) γ d i h Ψ M hΨ x)).symm

end

end
end UniqueGames
