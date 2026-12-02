import Gaussian.Measure.MeanComplex
import UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffTail
import UniqueGames.LongCodeMOO.RealChain.Gaussian.Split
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingCore

/-!
# UniqueGames.ConstantRegime.Coordinates.GaussianTailReduction

Gaussian splitting lemmas for functions depending only on the inactive paper Gaussian coordinates.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory

noncomputable section

private abbrev longCodePaperGaussianInactiveIndex
    (q R : ℕ) [NeZero q] (k : Fin (R + 1)) :=
  {s : longCodePaperGaussianIndex q (R + 1) // s.1 ≠ k}

private def longCodePaperGaussianTailIndexEquiv
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    longCodePaperGaussianInactiveIndex q R k ≃
      longCodePaperGaussianIndex q R where
  toFun s := (((finSuccAboveEquiv k).symm ⟨s.1.1, s.2⟩), s.1.2)
  invFun t := ⟨(finSuccAboveEquiv k t.1, t.2), (finSuccAboveEquiv k t.1).2⟩
  left_inv s := by
    rcases s with ⟨⟨j, u⟩, hj⟩
    simp
  right_inv t := by
    rcases t with ⟨i, u⟩
    simp

theorem integral_gaussianPi_piEquivPiSubtypeProd_complex
    {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p]
    (F : (ι → ℝ) → ℂ)
    (hF_int :
      Integrable F (Measure.pi (fun _ : ι => gaussianReal 0 1))) :
    ∫ z, F z ∂(Measure.pi (fun _ : ι => gaussianReal 0 1))
      =
    ∫ a, ∫ b,
        F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm (a, b))
          ∂(Measure.pi (fun _ : {i // ¬p i} => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : Subtype p => gaussianReal 0 1)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let μp : Measure ((Subtype p) → ℝ) := Measure.pi (fun _ : Subtype p => gaussianReal 0 1)
  let μc : Measure ({i // ¬p i} → ℝ) := Measure.pi (fun _ : {i // ¬p i} => gaussianReal 0 1)
  have hmp : MeasurePreserving e μ (μp.prod μc) := by
    simpa [e, μ, μp, μc] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => gaussianReal 0 1) p)
  have h_int_prod :
      Integrable (fun w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ) => F (e.symm w))
        (μp.prod μc) := by
    have hmp_symm : MeasurePreserving e.symm (μp.prod μc) μ := by
      simpa [e, μ, μp, μc] using
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (μ := fun _ : ι => gaussianReal 0 1) p).symm
    exact MeasurePreserving.integrable_comp_of_integrable hmp_symm hF_int
  calc
    ∫ z, F z ∂μ
      =
    ∫ w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ), F (e.symm w) ∂(μp.prod μc) := by
        simpa [e, μ, μp, μc] using
          (hmp.integral_comp' (g := fun w : ((Subtype p) → ℝ) × ({i // ¬p i} → ℝ) => F (e.symm w)))
    _ =
    ∫ a, ∫ b, F (e.symm (a, b)) ∂μc ∂μp := by
        exact MeasureTheory.integral_prod _ h_int_prod

theorem integrable_gaussianPi_comp_equiv_complex
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι)
    (F : (ι → ℝ) → ℂ)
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
  exact hem ▸ (hmp.integrable_comp_of_integrable hF_int)

theorem integrable_longCodePaperGaussianTail_of_integrable
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ)
    (hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Integrable
      (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        F (longCodePaperGaussianTail (q := q) (R := R) k z))
      (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
  let ι := longCodePaperGaussianIndex q (R + 1)
  let p : ι → Prop := fun s => s.1 = k
  let eFull : (ι → ℝ) ≃ᵐ (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperGaussianDim q (R + 1)) => ℝ)
      (longCodePaperGaussianEquiv q (R + 1))
  let eSplit : (ι → ℝ) ≃ᵐ
      ((Subtype p → ℝ) × (longCodePaperGaussianInactiveIndex q R k → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let eProd :
      (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) ≃ᵐ
        ((Subtype p → ℝ) × (longCodePaperGaussianInactiveIndex q R k → ℝ)) :=
    eFull.symm.trans eSplit
  let eTail :
      longCodePaperGaussianInactiveIndex q R k ≃
        Fin (longCodePaperGaussianDim q R) :=
    (longCodePaperGaussianTailIndexEquiv (q := q) (R := R) k).trans
      (longCodePaperGaussianEquiv q R)
  let G :
      ((Subtype p → ℝ) × (longCodePaperGaussianInactiveIndex q R k → ℝ)) → ℂ :=
    fun w => F (fun i => w.2 (eTail.symm i))
  have hTail_int :
      Integrable
        (fun b : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          F (fun i => b (eTail.symm i)))
        (Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi, eTail] using
      integrable_gaussianPi_comp_equiv_complex
        (e := eTail)
        (F := F)
        hF_int
  have hG_int :
      Integrable G
        ((Measure.pi (fun _ : Subtype p => gaussianReal 0 1)).prod
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
    simpa [G] using hTail_int.comp_snd
      (Measure.pi (fun _ : Subtype p => gaussianReal 0 1))
  have hmpFull :
      MeasurePreserving eFull.symm
        (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1)))
        (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi, eFull] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperGaussianDim q (R + 1)) => gaussianReal 0 1)
        (longCodePaperGaussianEquiv q (R + 1))).symm
  have hmpSplit :
      MeasurePreserving eSplit
        (Measure.pi (fun _ : ι => gaussianReal 0 1))
        ((Measure.pi (fun _ : Subtype p => gaussianReal 0 1)).prod
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
    simpa [eSplit, p] using
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (μ := fun _ : ι => gaussianReal 0 1) p)
  have hcomp_int :
      Integrable
        (fun y : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ => G (eProd y))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
    exact MeasurePreserving.integrable_comp_of_integrable
      (f := eProd)
      (g := G)
      (hmpSplit.comp hmpFull) hG_int
  refine hcomp_int.congr ?_
  filter_upwards with y
  have harg :
      (fun i => (eProd y).2 (eTail.symm i))
        =
      longCodePaperGaussianTail (q := q) (R := R) k y := by
    funext i
    let j : longCodePaperGaussianIndex q R := (longCodePaperGaussianEquiv q R).symm i
    calc
      (eProd y).2 (eTail.symm i)
          =
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p)
          (fun s => y ((longCodePaperGaussianEquiv q (R + 1)) s))).2
          (((longCodePaperGaussianTailIndexEquiv (q := q) (R := R) k).symm j)) := by
            rfl
      _ = y ((longCodePaperGaussianEquiv q (R + 1)) (k.succAbove j.1, j.2)) := by
            simp [p, j, longCodePaperGaussianTailIndexEquiv,
              MeasurableEquiv.piEquivPiSubtypeProd, finSuccAboveEquiv_apply]
      _ = longCodePaperGaussianTail (q := q) (R := R) k y i := by
            simp [longCodePaperGaussianTail, j]
  simpa [G] using congrArg F harg

theorem gaussianMeanC_longCodePaperGaussianTail_eq_of_integrable
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ)
    (hF_int : Integrable F (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z => F (longCodePaperGaussianTail (q := q) (R := R) k z))
      =
    gaussianMeanC (longCodePaperGaussianDim q R) F := by
  let ι := longCodePaperGaussianIndex q (R + 1)
  let p : ι → Prop := fun s => s.1 = k
  let eFull := longCodePaperGaussianEquiv q (R + 1)
  let μa : Measure (Subtype p → ℝ) := Measure.pi (fun _ : Subtype p => gaussianReal 0 1)
  let μt : Measure (longCodePaperGaussianInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  let eTail :
      longCodePaperGaussianInactiveIndex q R k ≃
        Fin (longCodePaperGaussianDim q R) :=
    (longCodePaperGaussianTailIndexEquiv (q := q) (R := R) k).trans
      (longCodePaperGaussianEquiv q R)
  let G :
      ((Subtype p → ℝ) × (longCodePaperGaussianInactiveIndex q R k → ℝ)) → ℂ :=
    fun w => F (fun i => w.2 (eTail.symm i))
  have hTail_int :
      Integrable
        (fun b : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          F (fun i => b (eTail.symm i)))
        μt := by
    simpa [μt, Gaussian.gaussianPi, eTail] using
      integrable_gaussianPi_comp_equiv_complex
        (e := eTail)
        (F := F)
        hF_int
  have hG_int : Integrable G (μa.prod μt) := by
    simpa [G] using hTail_int.comp_snd μa
  have hfull_repr :
      (fun z : ι → ℝ =>
        F (longCodePaperGaussianTail (q := q) (R := R) k (fun i => z (eFull.symm i))))
        =
      fun z => G ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p) z) := by
    funext z
    unfold G
    congr 1
    funext i
    let j : longCodePaperGaussianIndex q R := (longCodePaperGaussianEquiv q R).symm i
    calc
      longCodePaperGaussianTail (q := q) (R := R) k (fun i => z (eFull.symm i)) i
          = z (k.succAbove j.1, j.2) := by
              simp [longCodePaperGaussianTail, j, eFull]
      _ =
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p) z).2
          (((longCodePaperGaussianTailIndexEquiv (q := q) (R := R) k).symm j)) := by
            simp [p, j, longCodePaperGaussianTailIndexEquiv,
              MeasurableEquiv.piEquivPiSubtypeProd, finSuccAboveEquiv_apply]
  calc
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z => F (longCodePaperGaussianTail (q := q) (R := R) k z))
      =
    ∫ z : (ι → ℝ),
      F (longCodePaperGaussianTail (q := q) (R := R) k (fun i => z (eFull.symm i)))
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
        unfold gaussianMeanC
        symm
        simpa using
          integral_gaussianPi_comp_equiv_complex
            (e := eFull)
            (F := fun z => F (longCodePaperGaussianTail (q := q) (R := R) k z))
    _ =
    ∫ w : ((Subtype p → ℝ) × (longCodePaperGaussianInactiveIndex q R k → ℝ)),
      G w ∂(μa.prod μt) := by
        let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
        have hmp :
            MeasurePreserving eSplit
              (Measure.pi (fun _ : ι => gaussianReal 0 1))
              (μa.prod μt) := by
          simpa [eSplit, μa, μt, p] using
            (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
              (μ := fun _ : ι => gaussianReal 0 1) p)
        rw [hfull_repr]
        exact hmp.integral_comp' (g := G)
    _ =
    ∫ a, ∫ b, G (a, b) ∂μt ∂μa := by
        exact MeasureTheory.integral_prod _ hG_int
    _ =
    ∫ a : Subtype p → ℝ,
      (∫ b : longCodePaperGaussianInactiveIndex q R k → ℝ,
        F (fun i => b (eTail.symm i)) ∂μt) ∂μa := by
        simp [G]
    _ =
    ∫ b : longCodePaperGaussianInactiveIndex q R k → ℝ,
      F (fun i => b (eTail.symm i)) ∂μt := by
        rw [MeasureTheory.integral_const]
        have hμa : μa.real Set.univ = 1 := by
          simp [μa]
        rw [hμa]
        exact one_smul ℂ _
    _ =
    gaussianMeanC (longCodePaperGaussianDim q R) F := by
        unfold gaussianMeanC
        simpa [μt] using
          integral_gaussianPi_comp_equiv_complex (e := eTail) (F := F)

end

end UniqueGames.ConstantRegime
