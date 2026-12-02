import Grassmann.Pseudorandom.Eq30.Diagonal.CoefficientStatic

/-!
# The signed frequency sum of equation (30) in form-(18) coordinates

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). Form-(18) coordinates are those of
the ambient basis indexed by the variables `v, p, q, u, w, y, z, a` of the §5.2 presentation (18).
The signed sum `cleanThreeStaticFrequencyDiagonal` of products of Fourier coefficients in basis (26)
(each frequency split into a static part and a live part, the live coordinates being the variables
of the `K_s` of §7) is rewritten with every coefficient taken in form-(18) coordinates, through the
change of coordinates `form18ToBasis26CoordinateEquiv`
(`MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal_eq_form18`). This is an identity; absolute
values and Cauchy–Schwarz come later.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- For an orthogonal pairing `B`, the Fourier coefficient of the `s`-th form-(18) row factor at
the frequency induced by `sourceFrequency` (its static and live parts transported back by
`form18ToBasis26CoordinateEquiv`) is the Fourier coefficient of the zoom-level table of `F` at
`sourceFrequency`. Since the row has full row rank, `sourceFrequency` is the only frequency
inducing this one. -/
theorem MainTheorem.Eq30.form18RowFourierCoeff_of_paperSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (sourceFrequency : Fin idx.1 → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        (dualFrequencyAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          (Sum.elim
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
              (data.paperRows hnormal) s sourceFrequency)
            (MainTheorem.Eq30.paperRowSourceLiveFrequency data
              (data.paperRows hnormal) s sourceFrequency))) =
      fourierCoeff B (theorem213ZoomLevelTable F idx) sourceFrequency := by
  rw [MainTheorem.Eq30.form18FiberFrequency_of_paperSource
    data hnormal s sourceFrequency]
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if
    B hB F idx (termOneCreprFin data) s]
  exact sum_fourierCoeff_mul_if_dualFrequencyAction_fullRowRank_eq
    B (termOneCreprFin data s) (theorem213ZoomLevelTable F idx) sourceFrequency

/-- `cleanThreeStaticFrequencyDiagonal` with every row Fourier coefficient taken in form-(18)
coordinates, at the frequency transported back by `form18ToBasis26CoordinateEquiv`. -/
noncomputable def MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  let inverseDual :=
    dualFrequencyAction
      (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second
        let frequency3 :=
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
        let frequency4 := frequency1 + frequency2 + frequency3
        ∑ static3 : data.source.simultaneousStaticIndex A → V,
          ∑ static2 : data.source.simultaneousStaticIndex A → V,
            ∑ static1 : data.source.simultaneousStaticIndex A → V,
              fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 0)
                    (inverseDual (Sum.elim static1 frequency1)) *
                  fourierCoeff B
                    (CommonAmbient.Factor.commonAmbientFactor F idx
                      (termOneCreprFin data) 1)
                    (inverseDual (Sum.elim static2 frequency2)) *
                fourierCoeff B
                  (CommonAmbient.Factor.commonAmbientFactor F idx
                    (termOneCreprFin data) 2)
                  (inverseDual (Sum.elim static3 frequency3)) *
              fourierCoeff B
                (CommonAmbient.Factor.commonAmbientFactor F idx
                  (termOneCreprFin data) 3)
                (inverseDual
                  (Sum.elim (static1 + static2 + static3) frequency4))

/-- `cleanThreeStaticFrequencyDiagonal` equals its form-(18) form
`form18ThreeStaticFrequencyDiagonal`; only the coordinates of the coefficients change, and the
fourth frequency is still the sum of the other three. -/
theorem MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal_eq_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal data hnormal B F =
      MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal
        data hnormal B F := by
  classical
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  have hinverse
      (frequency : data.source.simultaneousSplitIndex A → V) :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (dualFrequencyAction coordinateEquiv.symm.toLinearMap frequency) =
        frequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.toLinearMap.comp coordinateEquiv.symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      apply LinearMap.ext
      intro assignment
      exact coordinateEquiv.apply_symm_apply assignment
    rw [hcomp, dualFrequencyAction_id]
  unfold MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal
    MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal
  dsimp only
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro static3 _
  apply Finset.sum_congr rfl
  intro static2 _
  apply Finset.sum_congr rfl
  intro static1 _
  dsimp only [coordinateEquiv] at hinverse
  simp only [← MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18 data hnormal B F,
    hinverse]

end Grassmann.Pseudorandom
