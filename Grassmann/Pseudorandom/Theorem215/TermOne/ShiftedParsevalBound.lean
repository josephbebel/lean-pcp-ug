import Grassmann.Pseudorandom.Theorem215.Boundary.GeneratedSpanParsevalCollapse

/-!
# Shifted Parseval bound for a coefficient row

From the proofs of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), which bound the two terms of the
Cauchy–Schwarz bound (30). Fix a row `s` of the coefficient map `termOneCreprFin data` (the
coefficient map of the matrix `M_{s+1}` in the basis (26) coordinates) and a shift, given by its
static and live parts: its values on the *static* coordinates held fixed in §7
(`CleanKAmbientStaticIndex`) and on the *live* coordinates, the variables of the `K_s`
expansions (`CleanKVariableIndex`). The sum of `f̂(T₂) f̂(T₄)` over the frequency pairs whose
row-`s` image of `T₂ + T₄` equals the shift is at most the zoom-square mass `E_z[f(z)²]` of
`f = theorem213ZoomLevelTable F idx`. The file proves this in a fixed-static Fourier form, as a
sum over pairs, with an absolute value, and for an arbitrary shift `freq` not split into static
and live parts.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Shifted fixed-static Parseval bound for a row `s` of `termOneCreprFin data`: the sum over live
frequencies of the static average of `hCharacter B staticShift static` times a product of two
Fourier coefficients of the restriction to live coordinates, one of them at a frequency shifted
by `liveShift`, is at most the zoom-square mass `E_z[f(z)²]`. The static coordinates contribute
only a character of absolute value at most `1`, and the bound uses that the row
`termOneCreprFin data s` has full row rank.
-/
theorem MainTheorem.Boundary.termOneCreprFin_fixedStaticShifted_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4)
    (staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V)
    (liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    (∑ liveFreq :
        CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V,
      Probability.avg
        (fun static :
            HVertex
              (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                data.HN.carriers.w data.HN.carriers.psi7b) V =>
          hCharacter B staticShift static *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              liveFreq *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              (fun k => liveFreq k + liveShift k))) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let G :
      HVertex
        (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
          data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1) V → ℝ :=
    fun y =>
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((termOneCreprFin data s :
              FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2))
          (fun j => y (termOneReprSplit data j)))
  calc
    (∑ liveFreq :
        CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V,
      Probability.avg
        (fun static :
            HVertex
              (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                data.HN.carriers.w data.HN.carriers.psi7b) V =>
          hCharacter B staticShift static *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              liveFreq *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              (fun k => liveFreq k + liveShift k)))
        = ∑ liveFreq :
            CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1 → V,
          Probability.avg
            (fun static :
                HVertex
                  (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                    data.HN.carriers.v data.HN.carriers.deltaTail
                    data.HN.carriers.omega1 data.HN.carriers.omega2
                    data.HN.carriers.gamma data.HN.carriers.gammaBar
                    data.HN.carriers.w data.HN.carriers.psi7b) V =>
              hCharacter B staticShift static *
                fourierCoeff B
                  (fun live :
                      HVertex
                        (CleanKVariableIndex data.HN.carriers.sigma1
                          data.HN.carriers.sigma2 data.HN.carriers.sigma3
                          data.HN.carriers.sigma4 data.HN.carriers.phi5
                          data.HN.carriers.phi6 data.HN.carriers.psi7a
                          data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                    G (Sum.elim static live))
                  liveFreq *
                fourierCoeff B
                  (fun live :
                      HVertex
                        (CleanKVariableIndex data.HN.carriers.sigma1
                          data.HN.carriers.sigma2 data.HN.carriers.sigma3
                          data.HN.carriers.sigma4 data.HN.carriers.phi5
                          data.HN.carriers.phi6 data.HN.carriers.psi7a
                          data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                    G (Sum.elim static live))
                  (fun k => liveFreq k + liveShift k)) := by
          rfl
    _ ≤ Probability.avg
          (fun y :
              HVertex
                (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                  data.HN.carriers.v data.HN.carriers.deltaTail
                  data.HN.carriers.omega1 data.HN.carriers.omega2
                  data.HN.carriers.gamma data.HN.carriers.gammaBar
                  data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1) V =>
            G y ^ 2) := by
          exact
            sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_avg_sq
              B hB G staticShift liveShift
    _ = Probability.avg
          (fun y : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((termOneCreprFin data s :
                    FullRowRankMap (Fin idx.1)
                      (Fin (Fintype.card data.form18BasisIndex))) :
                  (Fin idx.1 → F2) →ₗ[F2]
                    (Fin (Fintype.card data.form18BasisIndex) → F2))
                y)) ^ 2) := by
          rw [← avg_comp_equiv
            (Equiv.arrowCongr (termOneReprSplit data) (Equiv.refl V))
            (fun y :
                HVertex
                  (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                    data.HN.carriers.v data.HN.carriers.deltaTail
                    data.HN.carriers.omega1 data.HN.carriers.omega2
                    data.HN.carriers.gamma data.HN.carriers.gammaBar
                    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.phi5
                    data.HN.carriers.phi6 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
              G y ^ 2)]
          apply Probability.avg_eq_of_const
          intro y
          simp [G, Equiv.arrowCongr_apply]
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
          exact MainTheorem.Boundary.termOneCreprFin_avgSq_eq_zoomAvgSq data F s

open Boolean
/--
For a row `s` of `termOneCreprFin data` and a shift with static part `staticShift` and live
part `liveShift`, the sum of `f̂(T₂) f̂(T₄)` over pairs `(T₂, T₄)` with
`commonAmbientCoeffMap (termOneCreprFin data) s (T₂ + T₄)` equal to the shift is at most the
zoom-square mass `E_z[f(z)²]`. It is used after the diagonal source-frequency collapse of
Lemma 7.2, where the first and third frequencies determine the shift.
-/
theorem MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4)
    (staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V)
    (liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) =
            fun j => Sum.elim staticShift liveShift (termOneReprSplit data j) then
          1 else 0)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  rw [MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_eq_fixedStaticShifted
    data B hB F s staticShift liveShift]
  exact MainTheorem.Boundary.termOneCreprFin_fixedStaticShifted_le_zoomAvgSq
    data B hB F s staticShift liveShift

open Boolean
/--
Absolute-value form of `termOneCreprFin_sourcePair_shift_le_zoomAvgSq`: the absolute value of the
sum of `f̂(T₂) f̂(T₄)` over pairs `(T₂, T₄)` whose row-`s` image of `T₂ + T₄` equals the given
static/live shift is at most the zoom-square mass `E_z[f(z)²]`.
-/
theorem MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4)
    (staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V)
    (liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) =
            fun j => Sum.elim staticShift liveShift (termOneReprSplit data j) then
          1 else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let G :
      HVertex
        (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
          data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1) V → ℝ :=
    fun y =>
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((termOneCreprFin data s :
              FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2))
          (fun j => y (termOneReprSplit data j)))
  calc
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) =
            fun j => Sum.elim staticShift liveShift (termOneReprSplit data j) then
          1 else 0)|
        =
      |∑ liveFreq :
          CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1 → V,
        Probability.avg
          (fun static :
              HVertex
                (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                  data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                  data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                  data.HN.carriers.w data.HN.carriers.psi7b) V =>
            hCharacter B staticShift static *
              fourierCoeff B
                (fun live :
                    HVertex
                      (CleanKVariableIndex data.HN.carriers.sigma1
                        data.HN.carriers.sigma2 data.HN.carriers.sigma3
                        data.HN.carriers.sigma4 data.HN.carriers.phi5
                        data.HN.carriers.phi6 data.HN.carriers.psi7a
                        data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                  theorem213ZoomLevelTable F idx
                    (tupleLinearMapAction
                      ((termOneCreprFin data s :
                          FullRowRankMap (Fin idx.1)
                            (Fin (Fintype.card data.form18BasisIndex))) :
                        (Fin idx.1 → F2) →ₗ[F2]
                          (Fin (Fintype.card data.form18BasisIndex) → F2))
                      (fun j => Sum.elim static live (termOneReprSplit data j))))
                liveFreq *
              fourierCoeff B
                (fun live :
                    HVertex
                      (CleanKVariableIndex data.HN.carriers.sigma1
                        data.HN.carriers.sigma2 data.HN.carriers.sigma3
                        data.HN.carriers.sigma4 data.HN.carriers.phi5
                        data.HN.carriers.phi6 data.HN.carriers.psi7a
                        data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                  theorem213ZoomLevelTable F idx
                    (tupleLinearMapAction
                      ((termOneCreprFin data s :
                          FullRowRankMap (Fin idx.1)
                            (Fin (Fintype.card data.form18BasisIndex))) :
                        (Fin idx.1 → F2) →ₗ[F2]
                          (Fin (Fintype.card data.form18BasisIndex) → F2))
                      (fun j => Sum.elim static live (termOneReprSplit data j))))
                (fun k => liveFreq k + liveShift k))| := by
          rw [MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_eq_fixedStaticShifted
            data B hB F s staticShift liveShift]
    _ ≤ Probability.avg
          (fun y :
              HVertex
                (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                  data.HN.carriers.v data.HN.carriers.deltaTail
                  data.HN.carriers.omega1 data.HN.carriers.omega2
                  data.HN.carriers.gamma data.HN.carriers.gammaBar
                  data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1) V =>
            G y ^ 2) := by
          exact
            abs_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul_le_avg_sq
              B hB G staticShift liveShift
    _ = Probability.avg
          (fun y : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((termOneCreprFin data s :
                    FullRowRankMap (Fin idx.1)
                      (Fin (Fintype.card data.form18BasisIndex))) :
                  (Fin idx.1 → F2) →ₗ[F2]
                    (Fin (Fintype.card data.form18BasisIndex) → F2))
                y)) ^ 2) := by
          rw [← avg_comp_equiv
            (Equiv.arrowCongr (termOneReprSplit data) (Equiv.refl V))
            (fun y :
                HVertex
                  (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                    data.HN.carriers.v data.HN.carriers.deltaTail
                    data.HN.carriers.omega1 data.HN.carriers.omega2
                    data.HN.carriers.gamma data.HN.carriers.gammaBar
                    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.phi5
                    data.HN.carriers.phi6 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
              G y ^ 2)]
          apply Probability.avg_eq_of_const
          intro y
          simp [G, Equiv.arrowCongr_apply]
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
          exact MainTheorem.Boundary.termOneCreprFin_avgSq_eq_zoomAvgSq data F s

open Boolean
/--
Version of `termOneCreprFin_sourcePair_shift_le_zoomAvgSq` for an arbitrary frequency
`freq : Fin (card form18BasisIndex) → V`: the sum of `f̂(T₂) f̂(T₄)` over pairs with
`commonAmbientCoeffMap (termOneCreprFin data) s (T₂ + T₄) = freq` is at most the zoom-square
mass. The proof splits `freq` into static and live parts through `termOneReprSplit`.
-/
theorem MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4) (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) = freq then
          1 else 0)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V :=
    fun static => freq ((termOneReprSplit data).symm (Sum.inl static))
  let liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V :=
    fun live => freq ((termOneReprSplit data).symm (Sum.inr live))
  have hfreq :
      (fun j =>
        Sum.elim staticShift liveShift (termOneReprSplit data j)) = freq := by
    funext j
    cases hsplit : termOneReprSplit data j with
    | inl static =>
        have hj : (termOneReprSplit data).symm (Sum.inl static) = j := by
          rw [← hsplit]
          exact Equiv.symm_apply_apply (termOneReprSplit data) j
        simp [staticShift, liveShift, hj]
    | inr live =>
        have hj : (termOneReprSplit data).symm (Sum.inr live) = j := by
          rw [← hsplit]
          exact Equiv.symm_apply_apply (termOneReprSplit data) j
        simp [staticShift, liveShift, hj]
  rw [← hfreq]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq
    data B hB F s staticShift liveShift


end Grassmann.Pseudorandom
