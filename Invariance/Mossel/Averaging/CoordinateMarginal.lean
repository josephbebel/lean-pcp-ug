import Invariance.Mossel.Averaging.BaseFiber

/-!
# Coordinate marginals for the base-fiber averaging step

This file restates the one-coordinate step of Lemma 6.7 of Mossel, "Gaussian bounds for noise
correlation of functions" (the averaging lemma), with the inactive factors controlled by
coordinate influences instead of squared replacement errors
(`abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt_of_influence`). The key
identity is that the squared error of replacing a factor by its coordinate fiber average equals
its coordinate influence computed with respect to the corresponding marginal of the fiber law
(`baseFiberAverageFactor_secondMoment_eq_coordinateInfluence`). The file also defines pushforwards
of finite probability masses and coordinate marginals.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω Ω' Base J A : Type*}

/-- Pushforward of a finite probability mass along a map. -/
def pushForward [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (P : FiniteProbabilityMass Ω) (φ : Ω → Ω') :
    FiniteProbabilityMass Ω' where
  weight y := ∑ x : Ω, if φ x = y then P.weight x else 0
  nonneg y := by
    refine Finset.sum_nonneg ?_
    intro x _hx
    by_cases hxy : φ x = y
    · simp [hxy, P.nonneg x]
    · simp [hxy]
  total := by
    classical
    calc
      ∑ y : Ω', ∑ x : Ω, (if φ x = y then P.weight x else 0)
          =
        ∑ x : Ω, ∑ y : Ω', (if φ x = y then P.weight x else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ x : Ω, P.weight x := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          simp
      _ = 1 := P.total

/-- Expectations under a pushforward are expectations of pulled-back functions. -/
theorem pushForward_avg [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (P : FiniteProbabilityMass Ω) (φ : Ω → Ω') (f : Ω' → ℝ) :
    (pushForward P φ).avg f = P.avg (fun x : Ω => f (φ x)) := by
  classical
  unfold pushForward Probability.FiniteProbabilityMass.avg
  calc
    ∑ y : Ω', (∑ x : Ω, (if φ x = y then P.weight x else 0)) * f y
        =
      ∑ y : Ω', ∑ x : Ω,
        (if φ x = y then P.weight x * f y else 0) := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hxy : φ x = y
        · simp [hxy]
        · simp [hxy]
    _ =
      ∑ x : Ω, ∑ y : Ω',
        (if φ x = y then P.weight x * f y else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ x : Ω, P.weight x * f (φ x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        simp

variable [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]

/-- The marginal of a law on `J → A` on the `j`-th coordinate. -/
def coordinateMarginal (P : FiniteProbabilityMass (J → A)) (j : J) :
    FiniteProbabilityMass A :=
  pushForward P fun x : J → A => x j

/-- Coordinate averages are expectations under the coordinate marginal. -/
theorem coordinateMarginal_avg
    (P : FiniteProbabilityMass (J → A)) (j : J) (f : A → ℝ) :
    (coordinateMarginal P j).avg f = coordinateAvg P j f := by
  rw [coordinateMarginal, pushForward_avg]
  rfl

/--
The squared error of replacing the factor `F j` by its coordinate fiber average, under the product
of the base law and the fiber law, equals the coordinate influence of `F j` with respect to the
`j`-th marginal of the fiber law.
-/
theorem baseFiberAverageFactor_secondMoment_eq_coordinateInfluence
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) (j : J) :
    (productMass Pbase Pfiber).secondMoment
      (fun z : Base × (J → A) =>
        baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)
      =
    coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j) := by
  calc
    (productMass Pbase Pfiber).secondMoment
        (fun z : Base × (J → A) =>
          baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)
        =
      Pbase.avg fun b : Base =>
        Pfiber.avg fun x : J → A =>
          (F j (b, x j) -
            coordinateAvg Pfiber j (fun a : A => F j (b, a))) ^ (2 : ℕ) := by
        rw [Probability.FiniteProbabilityMass.secondMoment, productMass_avg]
        rfl
    _ =
      Pbase.avg fun b : Base =>
        variance (coordinateMarginal Pfiber j) (fun a : A => F j (b, a)) := by
        refine congrArg Pbase.avg ?_
        funext b
        let Pj := coordinateMarginal Pfiber j
        let μ := Pj.avg fun a : A => F j (b, a)
        calc
          (Pfiber.avg fun x : J → A =>
              (F j (b, x j) -
                coordinateAvg Pfiber j (fun a : A => F j (b, a))) ^ (2 : ℕ))
              =
            coordinateAvg Pfiber j
              (fun a : A =>
                (F j (b, a) -
                  coordinateAvg Pfiber j (fun a' : A => F j (b, a'))) ^ (2 : ℕ)) := by
              rfl
          _ =
            coordinateAvg Pfiber j
              (fun a : A => (F j (b, a) - μ) ^ (2 : ℕ)) := by
              rw [show coordinateAvg Pfiber j (fun a' : A => F j (b, a')) = μ by
                dsimp [μ, Pj]
                rw [coordinateMarginal_avg]]
          _ =
            Pj.avg (fun a : A => (F j (b, a) - μ) ^ (2 : ℕ)) := by
              rw [show Pj.avg (fun a : A => (F j (b, a) - μ) ^ (2 : ℕ)) =
                coordinateAvg Pfiber j
                  (fun a : A => (F j (b, a) - μ) ^ (2 : ℕ)) by
                dsimp [Pj]
                rw [coordinateMarginal_avg]]
          _ =
            variance (coordinateMarginal Pfiber j) (fun a : A => F j (b, a)) := by
              dsimp [Pj, μ]
              rw [← variance_eq_avg_sq_sub_avg]
    _ = coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j) := by
        rfl

/--
One-coordinate averaging (Lemma 6.7 of Mossel) with the inactive hypotheses stated as
coordinate-influence bounds: if the fiber law is `r`-wise independent, `|s| ≤ r`, all factors take
values in `[0, 1]`, and every factor outside `s` has coordinate influence at most `η`, then
replacing the factors by their fiber averages changes the expected product by at most `|J| √η`.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt_of_influence
    [Fintype Base]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j) ≤ η) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ (Fintype.card J : ℝ) * Real.sqrt η := by
  exact
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt
      Pbase Pfiber hPfiber hs F hF
      (fun j hj => by
        rw [baseFiberAverageFactor_secondMoment_eq_coordinateInfluence]
        exact hinactive j hj)

end FiniteProbabilityMass

end

end Invariance.Mossel
