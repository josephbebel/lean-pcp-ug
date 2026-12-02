import Grassmann.Pseudorandom.Theorem215.CommonAmbientFactor

/-!
# Common-ambient correlation

The coefficient maps, the four-correlation and the pair-square masses used in the Fourier proof
of Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). Each of the four factors is the zoom-level table
`theorem213ZoomLevelTable F idx` pulled back along a full-row-rank map `C s` into a common ambient
coordinate space `Fin d`. The file also proves that a linear change of the ambient coordinates
preserves the correlation.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The linear map `F₂^i → F₂^d` underlying the `s`-th full-row-rank map `C s`. -/
def MainTheorem.Boundary.commonAmbientCoeffMap
    {i d : ℕ} (C : Fin 4 → FullRowRankMap (Fin i) (Fin d)) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (Fin d → F2) :=
  ((C s : FullRowRankMap (Fin i) (Fin d)) :
    (Fin i → F2) →ₗ[F2] (Fin d → F2))

/-- The Theorem 2.15 four-correlation in a common ambient space: the average over
`y ∈ V^d` of the product of the four factors `commonAmbientFactor F idx C s y`. -/
def MainTheorem.Boundary.commonAmbientCorrelation
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) : ℝ :=
  Probability.avg (fun y : HVertex (Fin d) V =>
    ∏ s : Fin 4, CommonAmbient.Factor.commonAmbientFactor F idx C s y)

/-- The square mass of the pair `(s, t)` of factors: the average over `y ∈ V^d` of
`(factor_s(y) · factor_t(y))²`. -/
def MainTheorem.Boundary.commonAmbientPairSqMass
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) : ℝ :=
  Probability.avg (fun y : HVertex (Fin d) V =>
    (CommonAmbient.Factor.commonAmbientFactor F idx C s y *
      CommonAmbient.Factor.commonAmbientFactor F idx C t y) ^ 2)

/-- A linear equivalence `E` of the ambient coordinates, applied to all four maps `C s`,
preserves the four-factor common-ambient correlation. -/
theorem MainTheorem.Boundary.commonAmbientCorrelation_eq_codomainLinEquivAction
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (E : (Fin d → F2) ≃ₗ[F2] (Fin d' → F2)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      MainTheorem.Boundary.commonAmbientCorrelation F idx
        (fun row => FullRowRankMap.codomainLinEquivAction E (C row)) := by
  unfold MainTheorem.Boundary.commonAmbientCorrelation
    CommonAmbient.Factor.commonAmbientFactor
  rw [← avg_tupleLinEquivAction E
    (fun y : HVertex (Fin d) V =>
      ∏ row : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C row : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y))]
  apply Probability.avg_eq_of_const
  intro y
  apply Finset.prod_congr rfl
  intro row _
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]

end Grassmann.Pseudorandom
