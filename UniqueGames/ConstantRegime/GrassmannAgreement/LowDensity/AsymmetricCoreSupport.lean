import Probability.Hellinger.Pushforward
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives

/-!
# Asymmetric core/support primitives

This file starts the analytic part of the low-density Grassmann route.  The main lemma converts
a one-sided unsupported heavy core atom into a definite pushed-forward Hellinger deficit on the
common restriction space.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open Probability.Hellinger

noncomputable section

namespace GrassmannAgreement

/--
Scalar square-root gap used in the asymmetric support argument.

If `x` carries at least `h` mass and `y` carries at most `h / 4`, then the squared distance of
their square roots is at least `h / 4`.
-/
theorem sqrt_sub_sq_ge_quarter_of_ge_le {x y h : ℝ}
    (hh : 0 ≤ h) (hx : h ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ h / 4) :
    h / 4 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := by
  have hsqrt_h_le_x : Real.sqrt h ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsqrt_y_sq_le : (Real.sqrt y) ^ 2 ≤ (Real.sqrt h / 2) ^ 2 := by
    have hright : (Real.sqrt h / 2) ^ 2 = h / 4 := by
      rw [div_pow, Real.sq_sqrt hh]
      norm_num
    rw [Real.sq_sqrt hy0, hright]
    exact hy
  have hsqrt_y_le : Real.sqrt y ≤ Real.sqrt h / 2 := by
    have habs := sq_le_sq.mp hsqrt_y_sq_le
    have hrhs_nonneg : 0 ≤ Real.sqrt h / 2 := by
      positivity
    rwa [abs_of_nonneg (Real.sqrt_nonneg y), abs_of_nonneg hrhs_nonneg] at habs
  have hgap : Real.sqrt h / 2 ≤ Real.sqrt x - Real.sqrt y := by
    linarith
  have hleft_nonneg : 0 ≤ Real.sqrt h / 2 := by
    positivity
  have hright_nonneg : 0 ≤ Real.sqrt x - Real.sqrt y := by
    linarith
  have hsq :
      (Real.sqrt h / 2) ^ 2 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg]
    exact hgap
  have hleft : (Real.sqrt h / 2) ^ 2 = h / 4 := by
    rw [div_pow, Real.sq_sqrt hh]
    norm_num
  rw [hleft] at hsq
  exact hsq

/-- `pushMass` is the same finite weighted fiber mass used by the generic primitives. -/
theorem pushMass_eq_finiteWeightedFiberMass
    {A C : Type*} [Fintype A] [DecidableEq C]
    (ρ : A → C) (μ : A → ℝ) (c : C) :
    pushMass ρ μ c = finiteWeightedFiberMass μ ρ c := by
  unfold pushMass finiteWeightedFiberMass finiteWeightedEventMass
  simp

/-- The DHK Hellinger overlap is the same Bhattacharyya overlap used by the finite primitives. -/
theorem hellingerOverlap_eq_finiteBhattacharyya
    {C : Type*} [Fintype C] (μ ν : C → ℝ) :
    hellingerOverlap μ ν = finiteBhattacharyya μ ν := by
  rfl

/--
One unsupported heavy atom forces a pushed-forward Hellinger deficit.

Here `ρA` and `ρB` map two local occurrence spaces to the common restriction space.  If `a0`
has `μ`-mass at least `h`, every `ρB`-fiber has size at most `K`, and every `B`-atom compatible
with `a0` has `ν`-mass at most `h / (4K)`, then the Hellinger overlap of the two pushforwards
loses at least `h / 8`.
-/
theorem unsupported_core_imp_bhattacharyya_deficit
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (ρA : A → C) (ρB : B → C) (μ : A → ℝ) (ν : B → ℝ)
    (a0 : A) {K : ℕ} {h : ℝ}
    (hK : 0 < K)
    (hh : 0 < h)
    (hμ_nonneg : ∀ a, 0 ≤ μ a)
    (hν_nonneg : ∀ b, 0 ≤ ν b)
    (hμ_sum : ∑ a : A, μ a = 1)
    (hν_sum : ∑ b : B, ν b = 1)
    (hfiberB :
      ∀ c : C, ((Finset.univ : Finset B).filter (fun b : B => ρB b = c)).card ≤ K)
    (hheavy : h ≤ μ a0)
    (hlight : ∀ b : B, ρB b = ρA a0 → ν b ≤ h / (4 * (K : ℝ))) :
    h / 8 ≤
      1 - hellingerOverlap (pushMass ρA μ) (pushMass ρB ν) := by
  classical
  have hKreal_pos : 0 < (K : ℝ) := by
    exact_mod_cast hK
  have hfiber_real :
      ∀ c : C,
        (((Finset.univ : Finset B).filter (fun b : B => ρB b = c)).card : ℝ) ≤
          (K : ℝ) := by
    intro c
    exact_mod_cast hfiberB c
  have hgeneric :=
    finiteWeightedFiber_unsupported_core_imp_bhattacharyya_deficit
      (ρA := ρA) (ρB := ρB) (μ := μ) (ν := ν)
      (hμ_nonneg := hμ_nonneg)
      (hν_nonneg := hν_nonneg)
      (hμ_sum := by simpa [finiteTotalWeight] using hμ_sum)
      (hν_sum := by simpa [finiteTotalWeight] using hν_sum)
      (K := (K : ℝ)) (h := h)
      (hK := hKreal_pos)
      (hh := hh)
      (hfiber_card := hfiber_real)
      (a₀ := a0)
      (hheavy := hheavy)
      (hunsupported := hlight)
  change h / 8 ≤
    1 - finiteBhattacharyya
      (fun c : C => finiteWeightedFiberMass μ ρA c)
      (fun c : C => finiteWeightedFiberMass ν ρB c)
  exact hgeneric

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
