import Grassmann.Pseudorandom.Theorem215.TermOne.RankLayoutD1Sum

/-!
# Term₂ static/live source filter and forced-support reductions

For Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), which bounds `Term₂` of equation (30), the term pairing `M₄` with
`M₂` (Lean indices `(3,1)`). A source quadruple `((T₁, T₂), (T₃, T₄))` has a first/third pair
`(T₁, T₃)` and a companion pair `(T₂, T₄)`. *Static* and *live* are the two coordinate blocks of
the common ambient index set separated by `data.blockSplitEquiv`: the live coordinates are the
`K_s` variables of §7, on which the factors are Fourier-expanded, and the static ones are held
fixed. The static filter `sourceFourFreqSplitPairEqStatic` imposes the transported pair equation
on the static coordinates, and the live filter compares the images of `T₁ + T₃` under
`data.m4LiveCoeffMap` and of `T₂ + T₄` under `data.secondForm18LiveCoordinates`.

For fixed first/third frequencies, the companion sum restricted by both filters is bounded (with
and without absolute values) by the zoom square mass. The file then defines the fibered source
coefficient `MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff`, the sum of source Fourier
coefficients over a fiber of the coordinatization map, and proves its fiber triangle inequality.
It identifies the forced-role images, the cleared frequencies of the form
`Eq29.ClearedFrequency.ofForcedProduct` for a Term₁ or Term₂ role tuple, with the Section 7
forced support `Eq29.ClearedFrequency.forcedSupport` (the cleared equation-(29) frequencies with
`P2 = Y2`, `Y5 = P5`, `S0 = 0` and `X1 = 0`), and combines these into bounds of the role sums by
sums over the forced-support source filter.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Fixed-first/third companion bound for the Term₂ static/live source filter: for fixed `T1, T3`,
the sum over `(T₂,T₄)` of `f̂(T₂) f̂(T₄)`, restricted to pairs passing the static filter
`sourceFourFreqSplitPairEqStatic data 3 1` and the live equation, is at most `E[zoom²]`.
The two filter indicators combine into a single shifted fiber indicator for row 1 (`M₂`)
(`MainTheorem.RoleReindexing.termTwoD1_indicator_eq_rowOne_shift`), which
`MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq` bounds.
-/
theorem MainTheorem.RoleReindexing.termTwo_companion_d1_sum_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
              (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
            (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.secondForm18LiveCoordinates
                (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0))) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  rw [show
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.secondForm18LiveCoordinates
                  (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
        ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
                  (fun k => T2 k + T4 k) =
                fun j =>
                  Sum.elim
                    (fun static =>
                      dualFrequencyAction
                        (data.reprCoeffMapFun 3 :
                          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                        (fun k => T1 k + T3 k)
                        (data.blockSplitEquiv.symm (Sum.inl static)))
                    (fun live =>
                      dualFrequencyAction data.m4LiveCoeffMap
                        (fun k => T1 k + T3 k) live)
                    (termOneReprSplit data j) then
              (1 : ℝ) else 0) from by
        apply Finset.sum_congr rfl
        intro T2 _
        apply Finset.sum_congr rfl
        intro T4 _
        rw [MainTheorem.RoleReindexing.termTwoD1_indicator_eq_rowOne_shift
          data T1 T2 T3 T4]]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq
    data B hB F 1
    (fun static =>
      dualFrequencyAction
        (data.reprCoeffMapFun 3 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
    (fun live =>
      dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live)

open Boolean
/--
The absolute value of the fixed-first/third companion sum of
`MainTheorem.RoleReindexing.termTwo_companion_d1_sum_le_zoomAvgSq` is at most `E[zoom²]`.
This is the `(3,1)` mirror of
`MainTheorem.RoleReindexing.termOne_companion_staticM1M3Live_sum_abs_le_zoomAvgSq`.
-/
theorem MainTheorem.RoleReindexing.termTwo_companion_d1_sum_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    |(∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
              (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
            (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.secondForm18LiveCoordinates
                (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0)))| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  rw [show
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.secondForm18LiveCoordinates
                  (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
        ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
                  (fun k => T2 k + T4 k) =
                fun j =>
                  Sum.elim
                    (fun static =>
                      dualFrequencyAction
                        (data.reprCoeffMapFun 3 :
                          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                        (fun k => T1 k + T3 k)
                        (data.blockSplitEquiv.symm (Sum.inl static)))
                    (fun live =>
                      dualFrequencyAction data.m4LiveCoeffMap
                        (fun k => T1 k + T3 k) live)
                    (termOneReprSplit data j) then
              (1 : ℝ) else 0) from by
        apply Finset.sum_congr rfl
        intro T2 _
        apply Finset.sum_congr rfl
        intro T4 _
        rw [MainTheorem.RoleReindexing.termTwoD1_indicator_eq_rowOne_shift
          data T1 T2 T3 T4]]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq
    data B hB F 1
    (fun static =>
      dualFrequencyAction
        (data.reprCoeffMapFun 3 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
    (fun live =>
      dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live)

open Boolean
/-- The indicator that the four transported frequencies `Lᵢ^* qᵢ` of a source-frequency quadruple
`q` sum to zero at every coordinate (coordinates relabelled along `e`). -/
def MainTheorem.RoleReindexing.sourceFourFreqIndicator
    {d idx : ℕ} {V : Type v} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {d' : ℕ} (e : Fin d ≃ Fin d')
    (L1 L2 L3 L4 : (Fin idx → F2) →ₗ[F2] (Fin d → F2))
    (q : MainTheorem.FourierBounds.SourceFourFreq idx V) : ℝ :=
  if ∀ i : Fin d',
      dualFrequencyAction L1 q.1.1 (e.symm i) +
          dualFrequencyAction L2 q.1.2 (e.symm i) +
        dualFrequencyAction L3 q.2.1 (e.symm i) +
          dualFrequencyAction L4 q.2.2 (e.symm i) =
        0
    then 1 else 0

open Boolean
/--
Fourier-coefficient weight of one cleared equation (29) frequency: the sum of
`sourceFourFreqCoeff` over all source-frequency quadruples that `freqOf` maps to it.

The sum over the whole fiber is needed because the Section 5.5 coordinatization `freqOf` need not
be injective.
-/
def MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
      (fun q => freqOf q = freq),
    MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q

/--
Triangle inequality for a finite sum after grouping by arbitrary fibers.

This is the finite step needed before applying the paper's Cauchy-Schwarz
argument to the original source-frequency tuples: an absolute value of a
fiber-collapsed coefficient is bounded by the sum of absolute source
coefficients in that fiber.
-/
theorem sum_abs_fibered_coeff_comp_le_sum_fiber_abs
    {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (fiberOf : α → γ) (roleToFiber : β → γ) (coeff : α → ℝ) :
    (∑ b : β,
      |∑ a ∈ (Finset.univ : Finset α).filter
          (fun a => fiberOf a = roleToFiber b),
        coeff a|) ≤
      ∑ b : β,
        ∑ a ∈ (Finset.univ : Finset α).filter
            (fun a => fiberOf a = roleToFiber b),
          |coeff a| := by
  exact Finset.sum_le_sum (fun b _ =>
    Finset.abs_sum_le_sum_abs coeff
      ((Finset.univ : Finset α).filter
        (fun a => fiberOf a = roleToFiber b)))

/--
Flatten a sum over injectively indexed fibers into a single filtered source sum.

This is the exact finite reindexing behind the source-level Eq. (30) bound:
once the forced-product role table is injected into cleared frequencies, the
sum over roles and then over source frequencies in that role fiber is just the
sum over source frequencies whose image lies in the forced-role image.
-/
theorem sum_role_fibers_eq_sum_filter_exists
    {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (fiberOf : α → γ) (roleToFiber : β → γ)
    (hinj : Function.Injective roleToFiber) (coeff : α → ℝ) :
    (∑ b : β,
      ∑ a ∈ (Finset.univ : Finset α).filter
          (fun a => fiberOf a = roleToFiber b),
        coeff a) =
      ∑ a ∈ (Finset.univ : Finset α).filter
          (fun a => ∃ b : β, fiberOf a = roleToFiber b),
        coeff a := by
  classical
  calc
    (∑ b : β,
      ∑ a ∈ (Finset.univ : Finset α).filter
          (fun a => fiberOf a = roleToFiber b),
        coeff a) =
        ∑ b : β, ∑ a : α,
          if fiberOf a = roleToFiber b then coeff a else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_filter]
    _ = ∑ a : α, ∑ b : β,
          if fiberOf a = roleToFiber b then coeff a else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ a : α, if ∃ b : β, fiberOf a = roleToFiber b then coeff a else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : ∃ b : β, fiberOf a = roleToFiber b
          · obtain ⟨b0, hb0⟩ := h
            have hsingle :
                (∑ b : β, if fiberOf a = roleToFiber b then coeff a else 0) =
                  if fiberOf a = roleToFiber b0 then coeff a else 0 := by
              refine Finset.sum_eq_single b0 ?_ ?_
              · intro b _ hb_ne
                have hb_false : ¬ fiberOf a = roleToFiber b := by
                  intro hb
                  apply hb_ne
                  apply hinj
                  rw [← hb, hb0]
                simp [hb_false]
              · intro hb0_not_mem
                exact False.elim (hb0_not_mem (Finset.mem_univ b0))
            rw [hsingle]
            rw [ite_eq_left hb0, ite_eq_left ⟨b0, hb0⟩]
          · rw [ite_eq_right h]
            apply Finset.sum_eq_zero
            intro b _
            have hb_false : ¬ fiberOf a = roleToFiber b := by
              intro hb
              exact h ⟨b, hb⟩
            simp [hb_false]
    _ = ∑ a ∈ (Finset.univ : Finset α).filter
          (fun a => ∃ b : β, fiberOf a = roleToFiber b),
        coeff a := by
          rw [Finset.sum_filter]

open Boolean
/--
The Term₁ forced-role image is exactly the Section 7 forced support.

This turns the source-level Eq. (30) filter from "there exists a
role tuple whose forced product is this frequency" into the paper's
four forced equalities.
-/
theorem exists_termOneRole_forcedProduct_eq_iff_mem_forcedSupport
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (∃ roles :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
      freq =
        Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles)) ↔
      freq ∈
        Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1 := by
  constructor
  · rintro ⟨roles, hroles⟩
    rw [hroles]
    exact Eq29.ClearedFrequency.ofForcedProduct_mem_forcedSupport _
  · intro hfreq
    let roles :=
      (Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V sigma1
        sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
        (Eq29.ClearedFrequency.toForcedProduct freq)
    refine ⟨roles, ?_⟩
    dsimp [roles]
    rw [Equiv.symm_apply_apply]
    exact
      (Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
        hfreq).symm

open Boolean
/--
The Term₂ forced-role image is exactly the Section 7 forced support.
-/
theorem exists_termTwoRole_forcedProduct_eq_iff_mem_forcedSupport
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    (∃ roles :
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right),
      freq =
        Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles)) ↔
      freq ∈
        Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1 := by
  constructor
  · rintro ⟨roles, hroles⟩
    rw [hroles]
    exact Eq29.ClearedFrequency.ofForcedProduct_mem_forcedSupport _
  · intro hfreq
    let roles :=
      (Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V sigma1
        sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
        (Eq29.ClearedFrequency.toForcedProduct freq)
    refine ⟨roles, ?_⟩
    dsimp [roles]
    rw [Equiv.symm_apply_apply]
    exact
      (Eq29.ClearedFrequency.ofForcedProduct_toForcedProduct_of_mem_forcedSupport
        hfreq).symm

open Boolean
/--
Term₁ role-sum form of the fiber triangle inequality.

After the Section 7 forced-support and `(W,Y,D)/(Q,N,P,T)/(Z,B)` role
reindexing, the sum of absolute fibered cleared coefficients is bounded by the
sum of absolute source Fourier-coefficient products over the corresponding
`freqOf` fibers.
-/
theorem sum_abs_termOneRoles_sourceFourFreqFiberCoeff_le_sum_sourceFourFreqCoeff_abs
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    (∑ roles :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
      |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))|) ≤
      ∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q =>
              freqOf q =
                Eq29.ClearedFrequency.ofForcedProduct
                  ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
                    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                    delta1).symm roles)),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  simpa [MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff] using
    sum_abs_fibered_coeff_comp_le_sum_fiber_abs
      (fiberOf := freqOf)
      (roleToFiber := fun roles =>
        Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))
      (coeff := MainTheorem.FourierBounds.sourceFourFreqCoeff B F j)

open Boolean
/--
Term₂ role-sum form of the fiber triangle inequality, for the
`(W,Z,P,Q)/(Y,B,T,N)/D` role table.
-/
theorem sum_abs_termTwoRoles_sourceFourFreqFiberCoeff_le_sum_sourceFourFreqCoeff_abs
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    (∑ roles :
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right),
      |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))|) ≤
      ∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q =>
              freqOf q =
                Eq29.ClearedFrequency.ofForcedProduct
                  ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
                    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                    delta1).symm roles)),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  simpa [MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff] using
    sum_abs_fibered_coeff_comp_le_sum_fiber_abs
      (fiberOf := freqOf)
      (roleToFiber := fun roles =>
        Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))
      (coeff := MainTheorem.FourierBounds.sourceFourFreqCoeff B F j)

open Boolean
/--
Term₁ reduction to the forced-support source filter: the sum over Term₁ role tuples of
`|sourceFourFreqFiberCoeff|` is at most the sum of `|sourceFourFreqCoeff q|` over the source
quadruples `q` with `freqOf q` in the Section 7 forced support.

The proof combines the fiber triangle inequality, the injective forced-role flattening
`sum_role_fibers_eq_sum_filter_exists`, and
`exists_termOneRole_forcedProduct_eq_iff_mem_forcedSupport`.
-/
theorem
    sum_abs_termOneRoles_sourceFourFreqFiberCoeff_le_sum_forcedSupport_sourceFourFreqCoeff_abs
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    (∑ roles :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
      |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))|) ≤
      ∑ q ∈
        (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
          (fun q =>
            freqOf q ∈
              Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
        |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  let roleToFiber :
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4) →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 :=
    fun roles =>
      Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
            roles)
  have hRoleToFiber_inj : Function.Injective roleToFiber := by
    intro roles roles' hroles
    have hprod := congrArg Eq29.ClearedFrequency.toForcedProduct hroles
    have hprod' :
        ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
            roles) =
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
              roles') := by
      simpa [roleToFiber, Eq29.ClearedFrequency.toForcedProduct_ofForcedProduct]
        using hprod
    exact
      (Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm.injective
          hprod'
  have htriangle :=
    sum_abs_termOneRoles_sourceFourFreqFiberCoeff_le_sum_sourceFourFreqCoeff_abs
      B F j freqOf
  have hflatten :
      (∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q => freqOf q = roleToFiber roles),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|) =
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q =>
              freqOf q ∈
                Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                  sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
    calc
      (∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q => freqOf q = roleToFiber roles),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|) =
          ∑ q ∈
            (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
              (fun q =>
                ∃ roles :
                  (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
                      d0Right ×
                    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1
                        phi5 phi6 ×
                      Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
                  freqOf q = roleToFiber roles),
            |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
            exact sum_role_fibers_eq_sum_filter_exists
              (fiberOf := freqOf) (roleToFiber := roleToFiber)
              (hinj := hRoleToFiber_inj)
              (coeff := fun q => |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|)
      _ =
          ∑ q ∈
            (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
              (fun q =>
                freqOf q ∈
                  Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                    sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
            |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
            apply Finset.sum_congr
            · ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact exists_termOneRole_forcedProduct_eq_iff_mem_forcedSupport
                (freqOf q)
            · intro q _
              rfl
  exact htriangle.trans_eq hflatten

open Boolean
/--
Term₂ reduction to the forced-support source filter: the sum over Term₂ role tuples of
`|sourceFourFreqFiberCoeff|` is at most the sum of `|sourceFourFreqCoeff q|` over the source
quadruples `q` with `freqOf q` in the Section 7 forced support.
-/
theorem
    sum_abs_termTwoRoles_sourceFourFreqFiberCoeff_le_sum_forcedSupport_sourceFourFreqCoeff_abs
    {l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (j : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freqOf :
      MainTheorem.FourierBounds.SourceFourFreq j.1 V →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) :
    (∑ roles :
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right),
      |MainTheorem.RoleReindexing.sourceFourFreqFiberCoeff B F j freqOf
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))|) ≤
      ∑ q ∈
        (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
          (fun q =>
            freqOf q ∈
              Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
        |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
  let roleToFiber :
      (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right) →
        Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1 :=
    fun roles =>
      Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
            roles)
  have hRoleToFiber_inj : Function.Injective roleToFiber := by
    intro roles roles' hroles
    have hprod := congrArg Eq29.ClearedFrequency.toForcedProduct hroles
    have hprod' :
        ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
            roles) =
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm
              roles') := by
      simpa [roleToFiber, Eq29.ClearedFrequency.toForcedProduct_ofForcedProduct]
        using hprod
    exact
      (Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
        sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm.injective
          hprod'
  have htriangle :=
    sum_abs_termTwoRoles_sourceFourFreqFiberCoeff_le_sum_sourceFourFreqCoeff_abs
      B F j freqOf
  have hflatten :
      (∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q => freqOf q = roleToFiber roles),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|) =
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q =>
              freqOf q ∈
                Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                  sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
    calc
      (∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        ∑ q ∈
          (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
            (fun q => freqOf q = roleToFiber roles),
          |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|) =
          ∑ q ∈
            (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
              (fun q =>
                ∃ roles :
                  (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                      phi5 psi7a ×
                    Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4
                        phi6 delta1 ×
                      Eq29.ClearedFrequency.TermTwoFreq V d0Right),
                  freqOf q = roleToFiber roles),
            |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
            exact sum_role_fibers_eq_sum_filter_exists
              (fiberOf := freqOf) (roleToFiber := roleToFiber)
              (hinj := hRoleToFiber_inj)
              (coeff := fun q => |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q|)
      _ =
          ∑ q ∈
            (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq j.1 V)).filter
              (fun q =>
                freqOf q ∈
                  Eq29.ClearedFrequency.forcedSupport V sigma1 sigma2
                    sigma3 sigma4 phi5 phi6 psi7a d0Right delta1),
            |MainTheorem.FourierBounds.sourceFourFreqCoeff B F j q| := by
            apply Finset.sum_congr
            · ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact exists_termTwoRole_forcedProduct_eq_iff_mem_forcedSupport
                (freqOf q)
            · intro q _
              rfl
  exact htriangle.trans_eq hflatten


end Grassmann.Pseudorandom
