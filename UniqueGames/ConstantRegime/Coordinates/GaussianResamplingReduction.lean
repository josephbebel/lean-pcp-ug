import UniqueGames.ConstantRegime.RealChain.Ensemble.Averaged
import UniqueGames.LongCodeMOO.RealChain.Ensemble.ActiveCharExpansion
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingCore
import UniqueGames.LongCodeMOO.RealChain.Gaussian.Split

/-!
# UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

Gaussian splitting reductions for the explicit-witness coordinate route.

This isolates the structural part of the remaining blocker in the explicit-witness path:
split the paper Gaussian coordinates into the active block at `k` and its complement, then
rewrite both the old paper Gaussian local expectation and the corrected real Gaussian local
expectation in that split form.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

abbrev longCodePaperGaussianInactiveIndex
    (q R : ℕ) [NeZero q] (k : Fin R) :=
  {s : longCodePaperGaussianIndex q R // s.1 ≠ k}

noncomputable def longCodePaperGaussianActiveSubtypeEquiv
    {q R : ℕ} [NeZero q] (k : Fin R) :
    {s : longCodePaperGaussianIndex q R // s.1 = k} ≃ LongCodePaperGaussianLabel q where
  toFun s := s.1.2
  invFun a := ⟨(k, a), rfl⟩
  left_inv s := by
    cases s with
    | mk s hs =>
        cases s with
        | mk j a =>
            simp at hs
            subst hs
            rfl
  right_inv a := rfl

def longCodePaperGaussianSplitAssembleIndex
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperGaussianIndex q R → ℝ := by
  intro s
  by_cases hs : s.1 = k
  · exact ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k) ⟨s, hs⟩)
  · exact yr ⟨s, hs⟩

def longCodePaperGaussianSplitAssemble
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    Fin (longCodePaperGaussianDim q R) → ℝ :=
  fun i =>
    longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k ya yr
      ((longCodePaperGaussianEquiv q R).symm i)

theorem longCodePaperGaussianSplitAssemble_apply_active
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ)
    (a : LongCodePaperGaussianLabel q) :
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperGaussianEquiv q R) (k, a))
      =
    ya a := by
  unfold longCodePaperGaussianSplitAssemble longCodePaperGaussianSplitAssembleIndex
  simp [longCodePaperGaussianActiveSubtypeEquiv]

theorem longCodePaperGaussianSplitAssemble_apply_inactive
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ)
    (s : longCodePaperGaussianInactiveIndex q R k) :
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperGaussianEquiv q R) s.1)
      =
    yr s := by
  unfold longCodePaperGaussianSplitAssemble longCodePaperGaussianSplitAssembleIndex
  simp [s.2]

theorem longCodePaperGaussianSplitAssemble_apply_inactive'
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ)
    {j : Fin R} (hjk : j ≠ k)
    (a : LongCodePaperGaussianLabel q) :
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperGaussianEquiv q R) (j, a))
      =
    yr ⟨(j, a), hjk⟩ := by
  exact longCodePaperGaussianSplitAssemble_apply_inactive
    (q := q) (R := R) k ya yr ⟨(j, a), hjk⟩

theorem piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
    {q R : ℕ} [NeZero q] (k : Fin R)
    (a : {s : longCodePaperGaussianIndex q R // s.1 = k} → ℝ)
    (b : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : longCodePaperGaussianIndex q R => ℝ)
      (fun s => s.1 = k)).symm (a, b)
      =
    longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) k
      (fun u => a ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm u)) b := by
  funext s
  unfold longCodePaperGaussianSplitAssembleIndex
  by_cases hs : s.1 = k
  · rcases s with ⟨j, u⟩
    simp at hs
    subst hs
    simp [MeasurableEquiv.piEquivPiSubtypeProd, longCodePaperGaussianActiveSubtypeEquiv]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, hs]

theorem longCodePaperCoordinateRestCoeffC_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateRestCoeffC
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    intro hEq
    simp [hEq] at hjlt
  unfold longCodePaperGaussianFactor
  split_ifs with hβj
  · simp
  · rw [longCodePaperGaussianSplitAssemble_apply_inactive'
      (q := q) (R := R) k ya yr hjne]
    rw [longCodePaperGaussianSplitAssemble_apply_inactive'
      (q := q) (R := R) k (fun _ => 0) yr hjne]

theorem longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateBase longCodePaperCoordinateBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    intro hEq
    simp [hEq] at hjlt
  unfold longCodePaperGaussianFactor
  split_ifs with hβj
  · simp
  · rw [longCodePaperGaussianSplitAssemble_apply_inactive'
      (q := q) (R := R) k ya yr hjne]
    rw [longCodePaperGaussianSplitAssemble_apply_inactive'
      (q := q) (R := R) k (fun _ => 0) yr hjne]

theorem longCodePaperCoordinateGaussianLabelCoeff_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateGaussianLabelCoeff longCodePaperCoordinateGaussianLabelCoeffC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [longCodePaperCoordinateRestCoeffC_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ k h β x ya yr]

theorem longCodePaperCoordinateGaussianLabelCoeffC_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [longCodePaperCoordinateRestCoeffC_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ k h β x ya yr]

theorem longCodePaperCoordinateDiscreteRealCoeff_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr) u
      =
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) u := by
  unfold longCodePaperCoordinateDiscreteRealCoeff
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [longCodePaperCoordinateRestCoeffC_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ k h β x ya yr]

theorem longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr))
      =
    Ψ (
      longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
      ∑ a : LongCodePaperGaussianLabel q,
        longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
          ya a) := by
  rw [longCodePaperCoordinateGaussianPoly_eq_base_add_block]
  rw [longCodePaperCoordinateGaussianBlock_eq_sum_labels]
  rw [longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h x ya yr]
  apply congrArg Ψ
  refine congrArg (fun z : ℝ => _ + z) ?_
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [longCodePaperCoordinateGaussianLabelCoeff_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h a x ya yr]
  rw [longCodePaperGaussianSplitAssemble_apply_active (q := q) (R := R) k ya yr a]

theorem longCodePaperCoordinateRealGaussianEval_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y)) := by
  unfold longCodePaperCoordinateRealGaussianEval
  refine congrArg (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)) ?_
  funext y
  rw [longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h x ya yr]
  have hcoeff :
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
    funext u
    exact longCodePaperCoordinateDiscreteRealCoeff_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x u ya yr
  rw [hcoeff]

theorem gaussianMean_longCodePaperCoordinateGaussianEval_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z => Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
      =
    ∫ ya : LongCodePaperGaussianLabel q → ℝ,
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          ∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
              ya a)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = k
  have hF_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
            (fun i => z (e.symm i))))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
        hEval_int
  calc
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z => Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
      =
    ∫ z : (longCodePaperGaussianIndex q R → ℝ),
      Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
        (fun i => z (e.symm i)))
      ∂(Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
        unfold Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun z =>
              Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
    _ =
    ∫ ya, ∫ yr,
      Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
        (fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr) (e.symm i)))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperGaussianIndex q R → ℝ =>
              Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
                (fun i => z (e.symm i))))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      Ψ (
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
        ∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
            ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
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
        exact
          longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
            (q := q) (R := R) γ d k h Ψ x
            (fun a => ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
            yr
    _ =
    ∫ ya : LongCodePaperGaussianLabel q → ℝ,
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          ∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
              ya a)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
        let μa :=
          Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)
        let μl :=
          Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
        let Fsub : ({s : longCodePaperGaussianIndex q R // p s} → ℝ) → ℝ := fun ya =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
            Ψ (
              longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
              ∑ a : LongCodePaperGaussianLabel q,
                longCodePaperCoordinateGaussianLabelCoeff
                  (q := q) (R := R) γ d k h a x
                  (longCodePaperGaussianSplitAssemble
                    (q := q) (R := R) k (fun _ => 0) yr) *
                  ya ((longCodePaperGaussianActiveSubtypeEquiv
                    (q := q) (R := R) k).symm a))
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
        let F : (LongCodePaperGaussianLabel q → ℝ) → ℝ := fun ya =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
            Ψ (
              longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
              ∑ a : LongCodePaperGaussianLabel q,
                longCodePaperCoordinateGaussianLabelCoeff
                  (q := q) (R := R) γ d k h a x
                  (longCodePaperGaussianSplitAssemble
                    (q := q) (R := R) k (fun _ => 0) yr) *
                  ya a)
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
        have htransport :
            Fsub =
            fun ya =>
              F (fun a =>
                ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a)) := by
          funext ya
          simp [Fsub, F]
        have hμa :
            (∫ ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                  Ψ (
                    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                    ∑ a : LongCodePaperGaussianLabel q,
                      longCodePaperCoordinateGaussianLabelCoeff
                        (q := q) (R := R) γ d k h a x
                        (longCodePaperGaussianSplitAssemble
                          (q := q) (R := R) k (fun _ => 0) yr) *
                        ya ((longCodePaperGaussianActiveSubtypeEquiv
                          (q := q) (R := R) k).symm a))
                ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
                ∂μa) =
            MeasureTheory.integral μa Fsub := by
          show
            MeasureTheory.integral μa
              (fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
                ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                  Ψ (
                    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                    ∑ a : LongCodePaperGaussianLabel q,
                      longCodePaperCoordinateGaussianLabelCoeff
                        (q := q) (R := R) γ d k h a x
                        (longCodePaperGaussianSplitAssemble
                          (q := q) (R := R) k (fun _ => 0) yr) *
                        ya ((longCodePaperGaussianActiveSubtypeEquiv
                          (q := q) (R := R) k).symm a))
                  ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) =
            MeasureTheory.integral μa Fsub
          simp [Fsub]
        have hμl :
            MeasureTheory.integral μl F =
            (∫ ya : LongCodePaperGaussianLabel q → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                  Ψ (
                    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                    ∑ a : LongCodePaperGaussianLabel q,
                      longCodePaperCoordinateGaussianLabelCoeff
                        (q := q) (R := R) γ d k h a x
                        (longCodePaperGaussianSplitAssemble
                        (q := q) (R := R) k (fun _ => 0) yr) *
                        ya a)
                ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
                ∂μl) := by
          show
            MeasureTheory.integral μl F =
            MeasureTheory.integral μl
              (fun ya : LongCodePaperGaussianLabel q → ℝ =>
                ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                  Ψ (
                    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                    ∑ a : LongCodePaperGaussianLabel q,
                      longCodePaperCoordinateGaussianLabelCoeff
                        (q := q) (R := R) γ d k h a x
                        (longCodePaperGaussianSplitAssemble
                          (q := q) (R := R) k (fun _ => 0) yr) *
                        ya a)
                ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
          simp [F]
        calc
          (∫ ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ,
              ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                Ψ (
                  longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                  ∑ a : LongCodePaperGaussianLabel q,
                    longCodePaperCoordinateGaussianLabelCoeff
                      (q := q) (R := R) γ d k h a x
                      (longCodePaperGaussianSplitAssemble
                        (q := q) (R := R) k (fun _ => 0) yr) *
                      ya ((longCodePaperGaussianActiveSubtypeEquiv
                        (q := q) (R := R) k).symm a))
              ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
              ∂μa)
            = MeasureTheory.integral μa Fsub := by
              exact hμa
          _ =
            MeasureTheory.integral μa
              (fun ya =>
                F (fun a =>
                  ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))) := by
              simp [htransport]
          _ = MeasureTheory.integral μl F := by
              simpa [μa, μl, p] using
                integral_gaussianPi_comp_equiv
                  (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k))
                  (F := F)
          _ =
            ∫ ya : LongCodePaperGaussianLabel q → ℝ,
              ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
                Ψ (
                  longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
                  ∑ a : LongCodePaperGaussianLabel q,
                    longCodePaperCoordinateGaussianLabelCoeff
                      (q := q) (R := R) γ d k h a x
                      (longCodePaperGaussianSplitAssemble
                        (q := q) (R := R) k (fun _ => 0) yr) *
                      ya a)
              ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
              ∂μl := by
              exact hμl

theorem longCodePaperCoordinateGaussianEval_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x
      =
    ∫ ya : LongCodePaperGaussianLabel q → ℝ,
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          ∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
              ya a)
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
  simpa [longCodePaperCoordinateGaussianEval] using
    gaussianMean_longCodePaperCoordinateGaussianEval_eq_split_of_integrable
      (q := q) (R := R) γ d k h Ψ x hEval_int

theorem longCodePaperCoordinateRealGaussianAveragedEval_eq_split_of_integrable
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x z)
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    longCodePaperCoordinateRealGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x
      =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          Ψ (
            longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
  let e := longCodePaperGaussianEquiv q R
  let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = k
  have hF_int :
      Integrable
        (fun z : longCodePaperGaussianIndex q R → ℝ =>
          longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x
            (fun i => z (e.symm i)))
        (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      integrable_gaussianPi_comp_equiv
        (e := e)
        (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x z)
        hEval_int
  calc
    longCodePaperCoordinateRealGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x
      =
    ∫ z : (longCodePaperGaussianIndex q R → ℝ),
      longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x
        (fun i => z (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
        unfold longCodePaperCoordinateRealGaussianAveragedEval Gaussian.gaussianMean
        symm
        simpa using
          integral_gaussianPi_comp_equiv
            (e := e)
            (F := fun z =>
              longCodePaperCoordinateRealGaussianEval
                (q := q) (R := R) γ d k h Ψ x z)
    _ =
    ∫ ya, ∫ yr,
      longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x
        (fun i =>
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperGaussianIndex q R => ℝ) p).symm (ya, yr) (e.symm i))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      ∂(Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)) := by
        simpa [p] using
          (integral_gaussianPi_piEquivPiSubtypeProd
            (p := p)
            (F := fun z : longCodePaperGaussianIndex q R → ℝ =>
              longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x
                (fun i => z (e.symm i)))
            (hF_int := hF_int))
    _ =
    ∫ ya, ∫ yr,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          Ψ (
            longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y))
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
        exact
          longCodePaperCoordinateRealGaussianEval_splitAssemble_eq
            (q := q) (R := R) γ d k h Ψ x
            (fun a => ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) k).symm a))
            yr
    _ =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          Ψ (
            longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
        simp

end

end UniqueGames.ConstantRegime
