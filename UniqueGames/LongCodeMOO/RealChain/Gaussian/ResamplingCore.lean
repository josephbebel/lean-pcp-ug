import UniqueGames.LongCodeMOO.RealChain.AveragedCore
import UniqueGames.LongCodeMOO.RealChain.SplitModel
import Slice.Harmonic.Gaussian.Measure

/-!
# Splitting the Gaussians into active and inactive coordinates

A Gaussian vector `y` of the real-basis chain is assembled from its active part
`ya : LongCodePaperRealCoord q → ℝ` (the Gaussians of coordinate `k`) and its inactive part `yr`
by `longCodePaperRealSplitAssemble k ya yr`. This file proves the identities needed to rewrite
the full Gaussian integral over `y` as an integral over `(ya, yr)`:

* reindexing a standard Gaussian integral along an equivalence of index types
  (`integral_gaussianPi_comp_equiv`), and the evaluation of the assembled vector;
* the base, rest coefficients and coordinate coefficients at step `k` depend only on `yr`;
* hence the step-`k` Gaussian evaluation `Ψ (base + Gaussian block)` is
  `Ψ (base + ∑ u, c_u · ya u)` with `base` and `c_u` computed from `yr` alone
  (`longCodePaperRealChainPointwise_splitAssemble_eq`).

These lemmas are used in `UniqueGames.LongCodeMOO.RealChain.Increment`, which does not import
the resampling theorems of `UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction`.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- A standard Gaussian integral is invariant under reindexing the coordinates along an
equivalence `e : ι' ≃ ι`. -/
theorem integral_gaussianPi_comp_equiv
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι)
    (F : (ι → ℝ) → ℝ) :
    ∫ z : (ι' → ℝ), F (fun i => z (e.symm i)) ∂(Measure.pi (fun _ : ι' => gaussianReal 0 1))
      =
    ∫ y : (ι → ℝ), F y ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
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
  simpa [μ', μ, hem] using
    (hmp.integral_comp' (g := F))

theorem longCodePaperRealSplitAssemble_apply_active
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperRealGaussianEquiv q R) (k, u))
      =
    ya u := by
  unfold longCodePaperRealSplitAssemble longCodePaperRealSplitAssembleIndex
  simp [longCodePaperRealActiveSubtypeEquiv]

theorem longCodePaperRealSplitAssemble_apply_inactive
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ)
    {j : Fin R} (hjk : j ≠ k)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperRealGaussianEquiv q R) (j, u))
      =
    yr ⟨(j, u), hjk⟩ := by
  unfold longCodePaperRealSplitAssemble longCodePaperRealSplitAssembleIndex
  simp [hjk]

theorem longCodePaperRealChainRestCoeffC_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperRealChainRestCoeffC
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    intro hEq
    exact (lt_irrefl k.1) (by simp [hEq] at hjlt)
  unfold longCodePaperRealGaussianFactor
  by_cases hbj : β j = 0
  · simp [hbj]
  · by_cases hself :
        (longCodePaperRealRep (q := q) hbj).1 =
          -(longCodePaperRealRep (q := q) hbj).1
    · have hre :
          longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
            ((longCodePaperRealGaussianEquiv q R)
              (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
            =
          yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
        exact longCodePaperRealSplitAssemble_apply_inactive
          (q := q) (R := R) k ya yr hjne _
      have hre0 :
          longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
            ((longCodePaperRealGaussianEquiv q R)
              (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
            =
          yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
        exact longCodePaperRealSplitAssemble_apply_inactive
          (q := q) (R := R) k (fun _ => 0) yr hjne _
      rw [dite_eq_right hbj, dite_eq_right hbj, dite_eq_left hself, dite_eq_left hself]
      rw [hre, hre0]
    · by_cases hrep : β j = (longCodePaperRealRep (q := q) hbj).1
      · have hre :
            longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
              =
            yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k ya yr hjne _
        have hre0 :
            longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
              =
            yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k (fun _ => 0) yr hjne _
        have him :
            longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.im
                  ⟨longCodePaperRealRep (q := q) hbj, hself⟩))
              =
            yr ⟨(j, LongCodePaperRealCoord.im
              ⟨longCodePaperRealRep (q := q) hbj, hself⟩), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k ya yr hjne _
        have him0 :
            longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.im
                  ⟨longCodePaperRealRep (q := q) hbj, hself⟩))
              =
            yr ⟨(j, LongCodePaperRealCoord.im
              ⟨longCodePaperRealRep (q := q) hbj, hself⟩), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k (fun _ => 0) yr hjne _
        rw [dite_eq_right hbj, dite_eq_right hbj, dite_eq_right hself, dite_eq_right hself, dite_eq_left hrep, dite_eq_left hrep]
        rw [hre, hre0, him, him0]
      · have hre :
            longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
              =
            yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k ya yr hjne _
        have hre0 :
            longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)))
              =
            yr ⟨(j, LongCodePaperRealCoord.re (longCodePaperRealRep (q := q) hbj)), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k (fun _ => 0) yr hjne _
        have him :
            longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.im
                  ⟨longCodePaperRealRep (q := q) hbj, hself⟩))
              =
            yr ⟨(j, LongCodePaperRealCoord.im
              ⟨longCodePaperRealRep (q := q) hbj, hself⟩), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k ya yr hjne _
        have him0 :
            longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
              ((longCodePaperRealGaussianEquiv q R)
                (j, LongCodePaperRealCoord.im
                  ⟨longCodePaperRealRep (q := q) hbj, hself⟩))
              =
            yr ⟨(j, LongCodePaperRealCoord.im
              ⟨longCodePaperRealRep (q := q) hbj, hself⟩), hjne⟩ := by
          exact longCodePaperRealSplitAssemble_apply_inactive
            (q := q) (R := R) k (fun _ => 0) yr hjne _
        rw [dite_eq_right hbj, dite_eq_right hbj, dite_eq_right hself, dite_eq_right hself, dite_eq_right hrep, dite_eq_right hrep]
        rw [hre, hre0, him, him0]

theorem longCodePaperRealChainBase_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealChainBase (q := q) (R := R) γ d k h x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperRealChainBase (q := q) (R := R) γ d k h x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  unfold longCodePaperRealChainBase longCodePaperRealChainBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  simpa [longCodePaperRealChainRestCoeffC] using
    longCodePaperRealChainRestCoeffC_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ k h β x ya yr

theorem longCodePaperRealChainCoordCoeff_splitAssemble_eq_zeroActive
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr) u
      =
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) u := by
  unfold longCodePaperRealChainCoordCoeff
  refine Finset.sum_congr rfl ?_
  intro β hβ
  by_cases hβk : β k = 0
  · simp [hβk]
  · have hrest :=
        longCodePaperRealChainRestCoeffC_splitAssemble_eq_zeroActive
          (q := q) (R := R) γ k h β x ya yr
    simpa [hβk] using
      congrArg
        (fun C =>
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβk C u)
        hrest

theorem longCodePaperRealChainGaussianEval_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealChainGaussianEval (q := q) (R := R) γ d k h Ψ x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x
            (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
              (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) yk)) := by
  have hcoeff :
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
        =
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
    funext u
    exact longCodePaperRealChainCoordCoeff_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x ya yr u
  unfold longCodePaperRealChainGaussianEval
  rw [longCodePaperRealChainBase_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x ya yr, hcoeff]

theorem integral_gaussianPi_active_eq_gaussianMean
    {q : ℕ} [NeZero q]
    (F : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℝ) :
    ∫ ya : (LongCodePaperRealCoord q → ℝ),
        F (longCodePaperRealActiveVec (q := q) ya)
          ∂(Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) F := by
  unfold Gaussian.gaussianMean longCodePaperRealActiveVec
  simpa using
    integral_gaussianPi_comp_equiv
      (e := longCodePaperRealActiveGaussianEquiv q) F

theorem piEquivPiSubtypeProd_symm_eq_longCodePaperRealSplitAssemble
    {q R : ℕ} [NeZero q] (k : Fin R)
    (a : {s : longCodePaperRealGaussianIndex q R // s.1 = k} → ℝ)
    (b : longCodePaperRealInactiveIndex q R k → ℝ) :
    (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : longCodePaperRealGaussianIndex q R => ℝ)
      (fun s => s.1 = k)).symm (a, b)
      =
    longCodePaperRealSplitAssembleIndex (q := q) (R := R) k
      (fun u => a ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k).symm u)) b := by
  funext s
  unfold longCodePaperRealSplitAssembleIndex
  by_cases hs : s.1 = k
  · rcases s with ⟨j, u⟩
    simp at hs
    subst hs
    simp [MeasurableEquiv.piEquivPiSubtypeProd, longCodePaperRealActiveSubtypeEquiv]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, hs]

/-- The step-`k` integrand `Ψ (base + Gaussian block)` at the assembled vector
`longCodePaperRealSplitAssemble k ya yr` equals `Ψ (base + ∑ u, c_u · ya u)`, where the base and
the coefficients `c_u` are evaluated with the active Gaussians set to `0`. -/
theorem longCodePaperRealChainPointwise_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    Ψ (
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr) +
      longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr))
      =
    Ψ (
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
      longCodePaperRealGaussianBlock (q := q)
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
          (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
        (longCodePaperRealActiveVec (q := q) ya)) := by
  have hcoeff :
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
        =
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
    funext u
    exact longCodePaperRealChainCoordCoeff_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x ya yr u
  rw [longCodePaperRealChainBase_splitAssemble_eq_zeroActive]
  rw [longCodePaperRealChainGaussianBlock_splitAssemble_eq]
  rw [hcoeff]

end

end
end UniqueGames
