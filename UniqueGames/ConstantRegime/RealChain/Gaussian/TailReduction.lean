import UniqueGames.ConstantRegime.RealChain.Basis.Split
import UniqueGames.LongCodeMOO.RealChain.Gaussian.Split
import UniqueGames.LongCodeMOO.RealChain.Increment
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Gaussian.TailReduction

Gaussian splitting lemmas for functions depending only on the tail Gaussian coordinates.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

private def longCodePointTailGaussianIndexEquiv
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    longCodePaperRealInactiveIndex q (R + 1) k ≃
      longCodePaperRealGaussianIndex q R where
  toFun s := (((finSuccAboveEquiv k).symm ⟨s.1.1, s.2⟩), s.1.2)
  invFun t := ⟨(finSuccAboveEquiv k t.1, t.2), (finSuccAboveEquiv k t.1).2⟩
  left_inv s := by
    rcases s with ⟨⟨j, u⟩, hj⟩
    simp
  right_inv t := by
    rcases t with ⟨j, u⟩
    simp

noncomputable def longCodePaperRealTailSplitMeasurableEquiv
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    ((Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
        (Fin (longCodePaperRealGaussianDim q R) → ℝ)) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) := by
  let eActive :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
        (LongCodePaperRealCoord q → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : LongCodePaperRealCoord q => ℝ)
      (localPaperRealActiveGaussianEquiv q).symm
  let eTail :
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) ≃ᵐ
        (longCodePaperRealInactiveIndex q (R + 1) k → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => ℝ)
      ((longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).trans
        (longCodePaperRealGaussianEquiv q R)).symm
  exact
    (eActive.prodCongr eTail).trans
      (longCodePaperRealSplitMeasurableEquiv (q := q) (R := R + 1) k)

lemma longCodePaperRealTailSplitMeasurableEquiv_apply
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k (yk, yt)
      =
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
      (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
      yr := by
  let eActive :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
        (LongCodePaperRealCoord q → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : LongCodePaperRealCoord q => ℝ)
      (localPaperRealActiveGaussianEquiv q).symm
  let eTail :
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) ≃ᵐ
        (longCodePaperRealInactiveIndex q (R + 1) k → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => ℝ)
      ((longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).trans
        (longCodePaperRealGaussianEquiv q R)).symm
  change
    longCodePaperRealSplitMeasurableEquiv (q := q) (R := R + 1) k
      (eActive yk, eTail yt)
      =
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
      (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
      yr
  rw [longCodePaperRealSplitMeasurableEquiv_apply]
  dsimp [eActive, eTail]
  congr 1
  · funext u
    change
      Equiv.piCongrLeft (fun _ : LongCodePaperRealCoord q => ℝ)
        (localPaperRealActiveGaussianEquiv q).symm yk u
        =
      yk ((localPaperRealActiveGaussianEquiv q) u)
    let yk0 : Fin (localPaperRealActiveGaussianDim q) → ℝ := yk
    change Equiv.piCongrLeft (fun _ : LongCodePaperRealCoord q => ℝ)
      (localPaperRealActiveGaussianEquiv q).symm yk0 u =
        yk0 ((localPaperRealActiveGaussianEquiv q) u)
    simp [Equiv.piCongrLeft_apply_eq_cast]
  · funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      longCodePointTailGaussianIndexEquiv]

lemma longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    MeasurePreserving
      (longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k)
      ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
  let eActive :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
        (LongCodePaperRealCoord q → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : LongCodePaperRealCoord q => ℝ)
      (localPaperRealActiveGaussianEquiv q).symm
  let eTailEquiv :
      longCodePaperRealInactiveIndex q (R + 1) k ≃
        Fin (longCodePaperRealGaussianDim q R) :=
    (longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).trans
      (longCodePaperRealGaussianEquiv q R)
  let eTail :
      (Fin (longCodePaperRealGaussianDim q R) → ℝ) ≃ᵐ
        (longCodePaperRealInactiveIndex q (R + 1) k → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => ℝ)
      eTailEquiv.symm
  have hA :
      MeasurePreserving eActive
        (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q))
        (Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)) := by
    change MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : LongCodePaperRealCoord q => ℝ)
        (localPaperRealActiveGaussianEquiv q).symm)
      (Measure.pi (fun _ : Fin (localPaperRealActiveGaussianDim q) => gaussianReal 0 1))
      (Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
    exact
      MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
        (localPaperRealActiveGaussianEquiv q).symm
  have hT :
      MeasurePreserving eTail
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi, eTail, eTailEquiv] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1)
        eTailEquiv.symm)
  change MeasurePreserving
    (longCodePaperRealSplitMeasurableEquiv (q := q) (R := R + 1) k ∘
      (eActive.prodCongr eTail))
    ((Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)).prod
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)))
    (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1)))
  exact
    (longCodePaperRealSplitMeasurableEquiv_measurePreserving
      (q := q) (R := R + 1) k).comp
      (MeasurePreserving.prod hA hT)

lemma integrable_longCodePointTailGaussian_of_integrable
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ)
    (hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
        F (longCodePointTailGaussian (q := q) k y))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
  let ι := longCodePaperRealGaussianIndex q (R + 1)
  let p : ι → Prop := fun s => s.1 = k
  let eFull : (ι → ℝ) ≃ᵐ (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealGaussianDim q (R + 1)) => ℝ)
      (longCodePaperRealGaussianEquiv q (R + 1))
  let eSplit : (ι → ℝ) ≃ᵐ
      ((Subtype p → ℝ) × (longCodePaperRealInactiveIndex q (R + 1) k → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let eProd :
      (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) ≃ᵐ
        ((Subtype p → ℝ) × (longCodePaperRealInactiveIndex q (R + 1) k → ℝ)) :=
    eFull.symm.trans eSplit
  let eTail :
      longCodePaperRealInactiveIndex q (R + 1) k ≃
        Fin (longCodePaperRealGaussianDim q R) :=
    (longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).trans
      (longCodePaperRealGaussianEquiv q R)
  let G :
      ((Subtype p → ℝ) × (longCodePaperRealInactiveIndex q (R + 1) k → ℝ)) → ℝ :=
    fun w => F (fun i => w.2 (eTail.symm i))
  have hTail_int :
      Integrable
        (fun b : longCodePaperRealInactiveIndex q (R + 1) k → ℝ =>
          F (fun i => b (eTail.symm i)))
        (Measure.pi (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi, eTail] using
      integrable_gaussianPi_comp_equiv
        (e := eTail)
        (F := F)
        hF_int
  have hG_int :
      Integrable G
        ((Measure.pi (fun _ : Subtype p => gaussianReal 0 1)).prod
          (Measure.pi
            (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1))) := by
    simpa [G] using hTail_int.comp_snd
      (Measure.pi (fun _ : Subtype p => gaussianReal 0 1))
  have hmpFull :
      MeasurePreserving eFull.symm
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1)))
        (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi, eFull] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q (R + 1)) => gaussianReal 0 1)
        (longCodePaperRealGaussianEquiv q (R + 1))).symm
  have hmpSplit :
      MeasurePreserving eSplit
        (Measure.pi (fun _ : ι => gaussianReal 0 1))
        ((Measure.pi (fun _ : Subtype p => gaussianReal 0 1)).prod
          (Measure.pi
            (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1))) := by
    simpa [eSplit, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => gaussianReal 0 1) p)
  have hcomp_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ => G (eProd y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
    exact MeasurePreserving.integrable_comp_of_integrable
      (f := eProd)
      (g := G)
      (hmpSplit.comp hmpFull) hG_int
  refine hcomp_int.congr ?_
  filter_upwards with y
  have harg :
      (fun i => (eProd y).2 (eTail.symm i)) = longCodePointTailGaussian (q := q) k y := by
    funext i
    let j : longCodePaperRealGaussianIndex q R := (longCodePaperRealGaussianEquiv q R).symm i
    change
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p)
        (fun s => y ((longCodePaperRealGaussianEquiv q (R + 1)) s))).2
        (((longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).symm j))
      =
      y ((longCodePaperRealGaussianEquiv q (R + 1)) (k.succAbove j.1, j.2))
    simp [p, j, longCodePointTailGaussianIndexEquiv, finSuccAboveEquiv_apply]
  simpa [G] using congrArg F harg

theorem gaussianMean_longCodePointTailGaussian_eq_of_integrable
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ)
    (hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y => F (longCodePointTailGaussian (q := q) k y))
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) F := by
  let ι := longCodePaperRealGaussianIndex q (R + 1)
  let p : ι → Prop := fun s => s.1 = k
  let e := longCodePaperRealGaussianEquiv q (R + 1)
  let μa : Measure (Subtype p → ℝ) := Measure.pi (fun _ : Subtype p => gaussianReal 0 1)
  let μt : Measure (longCodePaperRealInactiveIndex q (R + 1) k → ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q (R + 1) k => gaussianReal 0 1)
  let eTail :
      longCodePaperRealInactiveIndex q (R + 1) k ≃
        Fin (longCodePaperRealGaussianDim q R) :=
    (longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).trans
      (longCodePaperRealGaussianEquiv q R)
  have hComp_int :
      Integrable
        (fun z : ι → ℝ =>
          F (longCodePointTailGaussian (q := q) k (fun i => z (e.symm i))))
        (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    have hTail_int :=
      integrable_longCodePointTailGaussian_of_integrable
        (q := q) (R := R) k F hF_int
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
          F (longCodePointTailGaussian (q := q) k y))
        hTail_int
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y => F (longCodePointTailGaussian (q := q) k y))
        =
    ∫ z : (ι → ℝ), F (longCodePointTailGaussian (q := q) k (fun i => z (e.symm i)))
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
          unfold Gaussian.gaussianMean
          symm
          simpa [e] using
            integral_gaussianPi_comp_equiv
              (e := e)
              (F := fun y => F (longCodePointTailGaussian (q := q) k y))
    _ =
    ∫ a, ∫ b,
      F (longCodePointTailGaussian (q := q) k
        (fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : ι => ℝ) p).symm (a, b) (e.symm i))) ∂μt ∂μa := by
          simpa [μa, μt, p] using
            (integral_gaussianPi_piEquivPiSubtypeProd
              (p := p)
              (F := fun z : ι → ℝ =>
                F (longCodePointTailGaussian (q := q) k (fun i => z (e.symm i))))
              (hF_int := hComp_int))
    _ =
    ∫ a, ∫ b, F (fun i => b (eTail.symm i)) ∂μt ∂μa := by
          refine integral_congr_ae ?_
          filter_upwards with a
          refine integral_congr_ae ?_
          filter_upwards with b
          congr 1
          funext i
          let j : longCodePaperRealGaussianIndex q R := (longCodePaperRealGaussianEquiv q R).symm i
          dsimp [longCodePointTailGaussian]
          have he :
              e.symm ((longCodePaperRealGaussianEquiv q (R + 1)) (k.succAbove j.1, j.2))
                =
              (k.succAbove j.1, j.2) := by
            simp [e, j]
          change
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (a, b))
              (e.symm ((longCodePaperRealGaussianEquiv q (R + 1)) (k.succAbove j.1, j.2)))
            =
            b (((longCodePointTailGaussianIndexEquiv (q := q) (R := R) k).symm j))
          rw [he]
          simp [MeasurableEquiv.piEquivPiSubtypeProd, p, j,
            longCodePointTailGaussianIndexEquiv, finSuccAboveEquiv_apply]
    _ =
    ∫ b, F (fun i => b (eTail.symm i)) ∂μt := by
          rw [MeasureTheory.integral_const]
          simp [μa]
    _ =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) F := by
          unfold Gaussian.gaussianMean
          simpa [μt, eTail] using
            integral_gaussianPi_comp_equiv
              (e := eTail)
              (F := F)

theorem gaussianMean_longCodePaperRealChainPointwise_eq_tailSplit_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin (R + 1)) (h : LongCodeRealFunc q (R + 1))
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q (R + 1))
    (hΨ_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
          Ψ (
            longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1)))) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y))
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
              yt ((longCodePaperRealGaussianEquiv q R)
                (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
            let y :=
              longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                yr
            Ψ (
              longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
              longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y))) := by
  let μa : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)
  let μt : Measure (Fin (longCodePaperRealGaussianDim q R) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
  let Ffull : (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℝ := fun y =>
    Ψ (
      longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
      longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y)
  let G :
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) →
        (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℝ :=
    fun yk yt =>
      let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
        yt ((longCodePaperRealGaussianEquiv q R)
          (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
      let y :=
        longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
          (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
          yr
      Ffull y
  have hG_prod : Integrable (Function.uncurry G) (μa.prod μt) := by
    have hcomp :=
      (longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
        (q := q) (R := R) k).integrable_comp_of_integrable hΨ_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨yk, yt⟩
    simp [Ffull, G, Function.comp, Function.uncurry,
      longCodePaperRealTailSplitMeasurableEquiv_apply]
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y))
      =
    ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
        (Fin (longCodePaperRealGaussianDim q R) → ℝ),
      (Function.uncurry G) w ∂(μa.prod μt) := by
        unfold Gaussian.gaussianMean
        let e := longCodePaperRealTailSplitMeasurableEquiv (q := q) (R := R) k
        have hmp :=
          longCodePaperRealTailSplitMeasurableEquiv_measurePreserving
            (q := q) (R := R) k
        have hI :
            ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                (Fin (longCodePaperRealGaussianDim q R) → ℝ),
              Ffull (e w) ∂(μa.prod μt)
            =
            ∫ y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ,
              Ffull y ∂(Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
          exact
            MeasureTheory.MeasurePreserving.integral_comp
              (h₁ := hmp) (h₂ := e.measurableEmbedding) (g := Ffull)
        have hcomp :
            (fun w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                (Fin (longCodePaperRealGaussianDim q R) → ℝ) =>
              Ffull (e w))
            =
            Function.uncurry G := by
          funext w
          rcases w with ⟨yk, yt⟩
          simpa [Ffull, G, Function.uncurry] using
            congrArg Ffull
              (longCodePaperRealTailSplitMeasurableEquiv_apply
                (q := q) (R := R) k yk yt)
        calc
          ∫ y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ,
              Ffull y ∂(Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1)))
            =
          ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ),
            Ffull (e w) ∂(μa.prod μt) := hI.symm
          _ =
          ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
              (Fin (longCodePaperRealGaussianDim q R) → ℝ),
            (Function.uncurry G) w ∂(μa.prod μt) := by
              simp [hcomp]
    _ =
    ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
      ∫ yt : Fin (longCodePaperRealGaussianDim q R) → ℝ,
        G yk yt ∂μt ∂μa := by
        simpa [MeasureTheory.integral_prod, Function.uncurry] using
          (MeasureTheory.integral_prod
            (μ := μa) (ν := μt) (f := Function.uncurry G) hG_prod)
    _ =
    ∫ yt : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
        G yk yt ∂μa ∂μt := by
        have hprod :
            ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                (Fin (longCodePaperRealGaussianDim q R) → ℝ),
              (Function.uncurry G) w ∂(μa.prod μt)
            =
            ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
              ∫ yt : Fin (longCodePaperRealGaussianDim q R) → ℝ,
                G yk yt ∂μt ∂μa := by
          simpa [MeasureTheory.integral_prod, Function.uncurry] using
            (MeasureTheory.integral_prod
              (μ := μa) (ν := μt) (f := Function.uncurry G) hG_prod)
        have hprod_symm :
            ∫ w : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ×
                (Fin (longCodePaperRealGaussianDim q R) → ℝ),
              (Function.uncurry G) w ∂(μa.prod μt)
            =
            ∫ yt : Fin (longCodePaperRealGaussianDim q R) → ℝ,
              ∫ yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
                G yk yt ∂μa ∂μt := by
          simpa [MeasureTheory.integral_prod, Function.uncurry] using
            (MeasureTheory.integral_prod_symm
            (μ := μa) (ν := μt) (f := Function.uncurry G) hG_prod)
        exact hprod.symm.trans hprod_symm
    _ =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun yt =>
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun yk =>
            let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
              yt ((longCodePaperRealGaussianEquiv q R)
                (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
            let y :=
              longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                yr
            Ψ (
              longCodePaperRealChainBase (q := q) (R := R + 1) γ d k h x y +
              longCodePaperRealChainGaussianBlock (q := q) (R := R + 1) γ d k h x y))) := by
        unfold Gaussian.gaussianMean
        rfl

end

end UniqueGames.ConstantRegime
