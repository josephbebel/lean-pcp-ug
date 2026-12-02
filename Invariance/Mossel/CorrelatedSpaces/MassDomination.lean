import Invariance.Mossel.CorrelatedSpaces.Basic

/-!
# Finite mass domination

On a finite type, every probability mass `P` is dominated atomwise by a full-support reference
mass `Q`: `P ω ≤ C · Q ω` with the explicit constant `C = ∑ ω, P ω / Q ω`. Consequently
`E_P[f²] ≤ C · E_Q[f²]` for every `f`. This is used to compare `L²` norms under a correlated block
marginal with those under a reference product mass.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
An explicit domination constant for comparing a finite mass `P` with a
full-support reference mass `Q`.

If every `Q.weight ω` is positive, then

`P.weight ω ≤ massDominationConstant P Q * Q.weight ω`

for every atom `ω`.
-/
def massDominationConstant (P Q : FiniteProbabilityMass Ω) : ℝ :=
  ∑ ω : Ω, P.weight ω / Q.weight ω

theorem massDominationConstant_nonneg
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) :
    0 ≤ massDominationConstant P Q := by
  classical
  unfold massDominationConstant
  exact Finset.sum_nonneg fun ω _hω =>
    div_nonneg (P.nonneg ω) (le_of_lt (hQpos ω))

/--
The explicit finite domination constant controls every atom of `P` by the
corresponding atom of a full-support reference mass `Q`.
-/
theorem weight_le_massDominationConstant_mul_weight
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) (ω : Ω) :
    P.weight ω ≤ massDominationConstant P Q * Q.weight ω := by
  classical
  have hterm :
      P.weight ω / Q.weight ω ≤ massDominationConstant P Q := by
    unfold massDominationConstant
    exact Finset.single_le_sum
      (fun ξ _hξ => div_nonneg (P.nonneg ξ) (le_of_lt (hQpos ξ)))
      (Finset.mem_univ ω)
  have hmul :=
    mul_le_mul_of_nonneg_right hterm (le_of_lt (hQpos ω))
  have hcancel :
      P.weight ω / Q.weight ω * Q.weight ω = P.weight ω := by
    exact div_mul_cancel₀ (P.weight ω) (ne_of_gt (hQpos ω))
  rwa [hcancel] at hmul

/--
The domination constant is at least one when `Q` has full support.
-/
theorem one_le_massDominationConstant_of_fullSupport
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) :
    1 ≤ massDominationConstant P Q := by
  classical
  calc
    (1 : ℝ) = ∑ ω : Ω, P.weight ω := by
      rw [P.total]
    _ ≤ ∑ ω : Ω, massDominationConstant P Q * Q.weight ω := by
      exact Finset.sum_le_sum fun ω _hω =>
        weight_le_massDominationConstant_mul_weight P Q hQpos ω
    _ = massDominationConstant P Q := by
      rw [← Finset.mul_sum, Q.total]
      ring

theorem massDominationConstant_pos_of_fullSupport
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) :
    0 < massDominationConstant P Q :=
  lt_of_lt_of_le zero_lt_one
    (one_le_massDominationConstant_of_fullSupport P Q hQpos)

/--
Atomwise domination of `P` by `Q`: a constant `C > 0` with `P.weight ω ≤ C * Q.weight ω` for
every atom `ω`.
-/
structure MassDomination (P Q : FiniteProbabilityMass Ω) where
  C : ℝ
  C_pos : 0 < C
  weight_le : ∀ ω : Ω, P.weight ω ≤ C * Q.weight ω

/-- The atomwise domination of `P` by a full-support `Q`, with constant
`massDominationConstant P Q`. -/
def massDominationOfFullSupport
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) :
    MassDomination P Q where
  C := massDominationConstant P Q
  C_pos := massDominationConstant_pos_of_fullSupport P Q hQpos
  weight_le := weight_le_massDominationConstant_mul_weight P Q hQpos

/--
Atomwise domination with constant `C` gives `E_P[f²] ≤ C · E_Q[f²]` for every `f`.
-/
theorem secondMoment_le_of_massDomination
    (P Q : FiniteProbabilityMass Ω) (H : MassDomination P Q) (f : Ω → ℝ) :
    P.secondMoment f ≤ H.C * Q.secondMoment f := by
  classical
  calc
    P.secondMoment f
        ≤ ∑ ω : Ω, (H.C * Q.weight ω) * f ω ^ (2 : ℕ) := by
          unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
          exact Finset.sum_le_sum fun ω _hω =>
            mul_le_mul_of_nonneg_right (H.weight_le ω) (sq_nonneg (f ω))
    _ = H.C * Q.secondMoment f := by
          unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring

/--
If `Q` has full support, `E_P[f²] ≤ massDominationConstant P Q · E_Q[f²]` for every `f`.
-/
theorem secondMoment_le_massDominationConstant_mul
    (P Q : FiniteProbabilityMass Ω)
    (hQpos : ∀ ω : Ω, 0 < Q.weight ω) (f : Ω → ℝ) :
    P.secondMoment f
      ≤ massDominationConstant P Q * Q.secondMoment f := by
  exact secondMoment_le_of_massDomination P Q
    (massDominationOfFullSupport P Q hQpos) f

end FiniteProbabilityMass

end

end Invariance.Mossel
