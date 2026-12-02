import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap

/-!
# Range of the `K₁` coordinate inclusion

The range of the eq. (29) map `K₁` (`eq29ClearedK1Map`) of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), which places seven
coordinate blocks into the clean `K`-variable coordinates: a vector lies in the range exactly
when it vanishes off the seven target blocks (`mem_range_eq29ClearedK1Map_iff`). This is pure
finite linear algebra and does not use the basis construction.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A linear map with exact coordinate readback and off-image vanishing has
range equal to the functions supported on the image coordinates. -/
theorem mem_range_of_coordinateReadback_iff
    {κ ι : Type*} (A : (κ → F2) →ₗ[F2] (ι → F2)) (target : κ → ι)
    (hon : ∀ w k, A w (target k) = w k)
    (hoff : ∀ w i, (∀ k, target k ≠ i) → A w i = 0)
    (x : ι → F2) :
    x ∈ LinearMap.range A ↔
      ∀ i, (∀ k, target k ≠ i) → x i = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ i hi
    exact hoff w i hi
  · intro hx
    let w : κ → F2 := fun k => x (target k)
    refine ⟨w, funext fun i => ?_⟩
    by_cases hi : ∃ k, target k = i
    · obtain ⟨k, rfl⟩ := hi
      exact hon w k
    · exact (hoff w i (fun k h => hi ⟨k, h⟩)).trans
        (hx i (fun k h => hi ⟨k, h⟩)).symm

/-- A vector lies in the range of `K₁` (`eq29ClearedK1Map`) if and only if it vanishes on
every coordinate outside the image of `eq29ClearedK1Target`, i.e. off the seven target
blocks. -/
theorem mem_range_eq29ClearedK1Map_iff
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (x : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1 → F2) :
    x ∈ LinearMap.range
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) ↔
      ∀ c, (∀ k, eq29ClearedK1Target
        (sigma3 := sigma3) (sigma4 := sigma4) k ≠ c) → x c = 0 := by
  classical
  apply mem_range_of_coordinateReadback_iff
  · intro w k
    calc
      _ = dualFrequencyAction
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) w
          (eq29ClearedK1Target
            (sigma3 := sigma3) (sigma4 := sigma4) k) :=
        congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm _
      _ = w k :=
        dualFrequencyAction_eq29ClearedK1Map_target
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w k
  · intro w c hc
    calc
      _ = dualFrequencyAction
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) w c :=
        congrFun (dualFrequencyAction_eq_linearMap_apply _ w).symm c
      _ = 0 :=
        dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 w c hc

end Grassmann.Pseudorandom
