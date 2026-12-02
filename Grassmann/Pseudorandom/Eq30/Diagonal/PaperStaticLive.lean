import Grassmann.Pseudorandom.Eq30.BasisCoordinates
import Grassmann.Pseudorandom.FourWise.FourierExpansion

/-!
# Static/live disintegration of the four-wise correlation

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the
restrictions `λ_s` are Fourier-expanded; the *static* coordinates are the others. "Renumbered
basis-(26) coordinates" index basis (26) by `Fin paperDimension` through
`Basis26.NormalForm.paperSplit`. The four-wise correlation (25), in these coordinates, is written as
an outer average over the static coordinates of an inner average over the live coordinates
(`MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit`). For fixed static values, the inner
average is expanded in Fourier coefficients of the four row factors on the live coordinates, and
character orthogonality keeps only frequency tuples summing to zero
(`MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe v

/-- For any splitting `Fin d ≃ Static ⊕ Live` of the ambient coordinates, the four-wise
correlation `commonAmbientCorrelation` is the average over static values of the average over
live values of the product of the four row factors. -/
theorem MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_split
    {l d : ℕ} {idx : Fin (l + 1)}
    {Static Live : Type*} [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (split : Fin d ≃ Static ⊕ Live) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx rows =
      Probability.avg (fun static : HVertex Static V =>
        Probability.avg (fun live : HVertex Live V =>
          ∏ s : Fin 4,
            CommonAmbient.Factor.commonAmbientFactor F idx rows s
              (fun coord => Sum.elim static live (split coord)))) := by
  classical
  let integrand : HVertex (Static ⊕ Live) V → ℝ :=
    fun assignment =>
      ∏ s : Fin 4,
        CommonAmbient.Factor.commonAmbientFactor F idx rows s
          (fun coord => assignment (split coord))
  calc
    MainTheorem.Boundary.commonAmbientCorrelation F idx rows =
        Probability.avg integrand := by
      unfold MainTheorem.Boundary.commonAmbientCorrelation
      rw [← avg_comp_equiv
        (Equiv.arrowCongr split (Equiv.refl V)) integrand]
      apply Probability.avg_eq_of_const
      intro assignment
      simp [integrand, Equiv.arrowCongr_apply]
    _ = Probability.avg (fun static : HVertex Static V =>
        Probability.avg (fun live : HVertex Live V =>
          integrand (Sum.elim static live))) := by
      exact Fourier.NormalForm.avg_sumElim_eq_avg_avg (G := integrand)
    _ = _ := by
      rfl

/-- The `s`-th row factor of (25) in renumbered basis-(26) coordinates, as a function of the live
values `live` with the static values `static` fixed. -/
noncomputable def MainTheorem.Eq30.paperSplitRowFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) : ℝ :=
  CommonAmbient.Factor.commonAmbientFactor F idx rows s
    (fun coord => Sum.elim static live (data.paperSplit coord))

/-- The average over static values of the average over live values of the product of the four
row factors `paperSplitRowFactor`. -/
noncomputable def MainTheorem.Eq30.paperStaticLiveCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg
    (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
      Probability.avg
        (fun live : HVertex data.source.simultaneousLiveIndex V =>
          ∏ s : Fin 4,
            MainTheorem.Eq30.paperSplitRowFactor data F rows s static live))

/-- The four-wise correlation along rows in renumbered basis-(26) coordinates equals
`paperStaticLiveCorrelation`. -/
theorem MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx rows =
      MainTheorem.Eq30.paperStaticLiveCorrelation
        (A := A) (V := V) data F rows := by
  classical
  simpa only [MainTheorem.Eq30.paperStaticLiveCorrelation,
    MainTheorem.Eq30.paperSplitRowFactor] using
    MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_split
      F rows data.paperSplit

/-- For an orthogonal pairing `B` and fixed static values, the live average of the product of the
four row factors is the sum, over four live frequencies summing to zero, of the product of their
Fourier coefficients. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    Probability.avg
        (fun live : HVertex data.source.simultaneousLiveIndex V =>
          ∏ s : Fin 4,
            MainTheorem.Eq30.paperSplitRowFactor data F rows s static live) =
      ∑ frequency4 : data.source.simultaneousLiveIndex → V,
        ∑ frequency3 : data.source.simultaneousLiveIndex → V,
          ∑ frequency2 : data.source.simultaneousLiveIndex → V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F rows 0 static) frequency1 *
                  fourierCoeff B
                    (MainTheorem.Eq30.paperSplitRowFactor
                      data F rows 1 static) frequency2 *
                fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F rows 2 static) frequency3 *
              fourierCoeff B
                  (MainTheorem.Eq30.paperSplitRowFactor
                    data F rows 3 static) frequency4 *
                (if ∀ live,
                    frequency1 live + frequency2 live + frequency3 live +
                      frequency4 live = 0 then 1 else 0) := by
  classical
  rw [show
      (fun live : HVertex data.source.simultaneousLiveIndex V =>
        ∏ s : Fin 4,
          MainTheorem.Eq30.paperSplitRowFactor data F rows s static live) =
        fun live =>
          MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static live *
            MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static live *
            MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static live *
            MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static live by
    funext live
    rw [Fin.prod_univ_four]]
  rw [avg_fourierExpansion_product_four B hB]
  apply Finset.sum_congr rfl
  intro frequency4 _
  apply Finset.sum_congr rfl
  intro frequency3 _
  apply Finset.sum_congr rfl
  intro frequency2 _
  apply Finset.sum_congr rfl
  intro frequency1 _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]

end Grassmann.Pseudorandom
