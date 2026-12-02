import Grassmann.Pseudorandom.Eq29.Fourier.Reindex
import Grassmann.Pseudorandom.Theorem215.TermOneD1.CommonAmbientSplitRowFactor

/-!
# Equation (30): the static/live disintegration

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the coordinates of the common ambient space of the
four-row correlation split into live coordinates (`termOneD1LiveIndex`: the §7 variables
`K₁, …, K₄` in which `λ₁, …, λ₄` are Fourier-expanded in equation (29)) and static coordinates
(`termOneD1StaticIndex`: the rest of the basis-(26) coordinates of §5.5, held fixed). This file
writes the correlation as an average over static assignments of an average over live assignments
of the product of the four row factors, keeping the static variables outside, as the batchwise
Cauchy–Schwarz argument of equation (30) needs. For a fixed static assignment, it then expands
the live average in the Fourier basis: by character orthogonality it is the sum of products of
the four rows' Fourier coefficients over live frequencies `T1, T2, T3, T4` (the paper's
`T₁, …, T₄`) with `T1 + T2 + T3 + T4 = 0`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The four-row common-ambient correlation equals the average over static assignments of the
average over live assignments of the product of the four split row factors. Each row occurs once,
and the static average stays outside the live average. -/
theorem MainTheorem.Boundary.commonAmbientCorrelation_termOneCreprFin_eq_staticLiveAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx (termOneCreprFin data) =
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          Probability.avg
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor data F 0 static live *
                termOneD1CommonAmbientSplitRowFactor data F 1 static live *
                termOneD1CommonAmbientSplitRowFactor data F 2 static live *
                termOneD1CommonAmbientSplitRowFactor data F 3 static live)) := by
  classical
  let G : HVertex (termOneD1SplitIndex data) V → ℝ := fun y =>
    theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            (fun j => y (termOneReprSplit data j))) *
      theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
            (fun j => y (termOneReprSplit data j))) *
      theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
            (fun j => y (termOneReprSplit data j))) *
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 3)
          (fun j => y (termOneReprSplit data j)))
  calc
    MainTheorem.Boundary.commonAmbientCorrelation F idx (termOneCreprFin data) =
        Probability.avg (fun y : HVertex (termOneD1SplitIndex data) V => G y) := by
          unfold MainTheorem.Boundary.commonAmbientCorrelation
          rw [← avg_comp_equiv
            (Equiv.arrowCongr (termOneReprSplit data) (Equiv.refl V)) G]
          apply Probability.avg_eq_of_const
          intro y
          rw [Fin.prod_univ_four]
          simp [G, CommonAmbient.Factor.commonAmbientFactor,
            Equiv.arrowCongr_apply]
          rfl
    _ = Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          Probability.avg
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              G (Sum.elim static live))) := by
          exact Fourier.NormalForm.avg_sumElim_eq_avg_avg (G := G)
    _ = Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          Probability.avg
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor data F 0 static live *
                termOneD1CommonAmbientSplitRowFactor data F 1 static live *
                termOneD1CommonAmbientSplitRowFactor data F 2 static live *
                termOneD1CommonAmbientSplitRowFactor data F 3 static live)) := by
          apply Probability.avg_eq_of_const
          intro static
          apply Probability.avg_eq_of_const
          intro live
          rfl

open Boolean
/-- For a fixed static assignment and an orthogonal pairing `B`, the live average of the product of
the four row factors is the sum, over live frequencies `T1, T2, T3, T4` with
`T1 i + T2 i + T3 i + T4 i = 0` for every `i`, of the product of the rows' Fourier coefficients.
This is the Fourier form to which the equation-(29) kernel reindexing is applied. -/
theorem MainTheorem.Eq30.StaticLive.termOne_fixedStaticLiveAvg_eq_fourierDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V) :
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 0 static live *
            termOneD1CommonAmbientSplitRowFactor data F 1 static live *
            termOneD1CommonAmbientSplitRowFactor data F 2 static live *
            termOneD1CommonAmbientSplitRowFactor data F 3 static live) =
      ∑ T4 : termOneD1LiveIndex data → V,
        ∑ T3 : termOneD1LiveIndex data → V,
          ∑ T2 : termOneD1LiveIndex data → V,
            ∑ T1 : termOneD1LiveIndex data → V,
              fourierCoeff B
                    (termOneD1CommonAmbientSplitRowFactor data F 0 static) T1 *
                  fourierCoeff B
                    (termOneD1CommonAmbientSplitRowFactor data F 1 static) T2 *
                fourierCoeff B
                  (termOneD1CommonAmbientSplitRowFactor data F 2 static) T3 *
              fourierCoeff B
                  (termOneD1CommonAmbientSplitRowFactor data F 3 static) T4 *
                (if ∀ i, T1 i + T2 i + T3 i + T4 i = 0 then 1 else 0) := by
  classical
  rw [avg_fourierExpansion_product_four B hB]
  apply Finset.sum_congr rfl
  intro T4 _
  apply Finset.sum_congr rfl
  intro T3 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T1 _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]

end Grassmann.Pseudorandom
