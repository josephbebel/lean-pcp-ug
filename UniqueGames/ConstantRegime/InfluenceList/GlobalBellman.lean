import UniqueGames.ConstantRegime.InfluenceList.Doob.SeparatedTruncation
import UniqueGames.ConstantRegime.InfluenceList.Doob.LindebergTensorization

/-!
# Route 1: global Bellman extension for unbounded low-degree truncations

This file records the Route-1 global Bellman extension surface for the
two-function no-common-influence theorem: do not apply the local
`borellJRegularized` API to unbounded low-degree truncations.  Instead, use a
global Bellman comparison function which agrees with `borellJRegularized` on
`[0,1]^2`, has a global Lipschitz bound, and supports the one-coordinate
replacement theorem on arbitrary real endpoints.

This file records that route in the form needed by the existing long-code Doob
machinery.  The genuinely analytic extension theorem is represented by the
`GlobalBellmanRoute1Contract`; the rest of the file proves the finite
probability and tensorization consequences needed downstream.
-/

namespace UniqueGames.ConstantRegime
open Gaussian Probability

open scoped BigOperators

noncomputable section

/--
Route-1 Bellman comparison data.

The field `oneCoordinateReplacement` is the finite weighted consequence of the
global `C^3` bound and global Borell Hessian inequality.  Keeping it as a
contract lets the long-code proof proceed without forcing the local `[0,1]`
regularized-Borell API onto unbounded low-degree truncations.
-/
structure GlobalBellmanRoute1Contract (rho delta : ℝ) : Type where
  J : ℝ → ℝ → ℝ
  lipConst : ℝ
  replacementConst : ℝ
  lipConst_nonneg : 0 ≤ lipConst
  replacementConst_nonneg : 0 ≤ replacementConst
  agreement :
    ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        J x y = borellJRegularized rho delta x y
  productDomination :
    ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        x * y ≤ J x y + 3 * delta
  lipschitz :
    ∀ x y x' y' : ℝ,
      |J x y - J x' y'|
        ≤ lipConst * (|x - x'| + |y - y'|)
  oneCoordinateReplacement :
    ∀ {X Y : Type} [Fintype X] [Fintype Y],
      ∀ (mass : FiniteProbabilityMass (X × Y))
        (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
        {alpha beta K : ℝ},
        mass.PairMaximalCorrelationAtMost rho →
        0 ≤ alpha → 0 ≤ beta → 0 ≤ K →
        mass.leftAvg A = 0 →
        mass.rightAvg B = 0 →
        mass.leftSecondMoment A = alpha →
        mass.rightSecondMoment B = beta →
        mass.leftFourthAbsMoment A ≤ (K * alpha) ^ (2 : ℕ) →
        mass.rightFourthAbsMoment B ≤ (K * beta) ^ (2 : ℕ) →
          mass.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
            ≤ J x y + replacementConst * K * mixedMomentError alpha beta

namespace GlobalBellmanRoute1Contract

variable {rho delta : ℝ} (bell : GlobalBellmanRoute1Contract rho delta)

/--
The paper's mixed-third replacement scale implies the common-influence scale.
This is the form consumed by the existing Doob/tensorization API.
-/
theorem pairReplacement_commonInfluence
    {X Y : Type} [Fintype X] [Fintype Y]
    (mass : FiniteProbabilityMass (X × Y))
    (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {alpha beta K : ℝ}
    (hmax : mass.PairMaximalCorrelationAtMost rho)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = alpha)
    (hB2 : mass.rightSecondMoment B = beta)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * alpha) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * beta) ^ (2 : ℕ)) :
    mass.avg (fun xy : X × Y => bell.J (x + A xy.1) (y + B xy.2))
      ≤ bell.J x y +
        (2 * bell.replacementConst * K) * commonInfluenceError alpha beta := by
  have hfield :
      ∀ (mass : FiniteProbabilityMass (X × Y))
        (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
        {alpha beta K : ℝ},
        mass.PairMaximalCorrelationAtMost rho →
        0 ≤ alpha → 0 ≤ beta → 0 ≤ K →
        mass.leftAvg A = 0 →
        mass.rightAvg B = 0 →
        mass.leftSecondMoment A = alpha →
        mass.rightSecondMoment B = beta →
        mass.leftFourthAbsMoment A ≤ (K * alpha) ^ (2 : ℕ) →
        mass.rightFourthAbsMoment B ≤ (K * beta) ^ (2 : ℕ) →
          mass.avg (fun xy : X × Y => bell.J (x + A xy.1) (y + B xy.2))
            ≤ bell.J x y + bell.replacementConst * K *
              mixedMomentError alpha beta := by
    intro mass x y A B alpha beta K hmax
      halpha hbeta hK hAmean hBmean hA2 hB2 hA4 hB4
    exact bell.oneCoordinateReplacement mass x y A B hmax
      halpha hbeta hK hAmean hBmean hA2 hB2 hA4 hB4
  have hreplace :
      mass.avg (fun xy : X × Y => bell.J (x + A xy.1) (y + B xy.2))
        ≤ bell.J x y +
          bell.replacementConst * K * mixedMomentError alpha beta :=
    hfield mass x y A B hmax
      halpha hbeta hK hAmean hBmean hA2 hB2 hA4 hB4
  have hmixed :
      mixedMomentError alpha beta ≤
        2 * commonInfluenceError alpha beta :=
    mixedMomentError_le_two_commonInfluenceError halpha hbeta
  have hcoef_nonneg : 0 ≤ bell.replacementConst * K :=
    mul_nonneg bell.replacementConst_nonneg hK
  have hterm :
      bell.replacementConst * K * mixedMomentError alpha beta
        ≤
      bell.replacementConst * K *
        (2 * commonInfluenceError alpha beta) :=
    mul_le_mul_of_nonneg_left hmixed hcoef_nonneg
  calc
    mass.avg (fun xy : X × Y => bell.J (x + A xy.1) (y + B xy.2))
        ≤ bell.J x y +
            bell.replacementConst * K * mixedMomentError alpha beta :=
          hreplace
    _ ≤ bell.J x y +
          bell.replacementConst * K *
            (2 * commonInfluenceError alpha beta) := by
          exact add_le_add_right hterm _
    _ = bell.J x y +
          (2 * bell.replacementConst * K) *
            commonInfluenceError alpha beta := by
          ring

/--
Route-1 one-coordinate replacement for the actual q-ary correlated coordinate
law, stated with uniform moment hypotheses on the endpoint increments.
-/
theorem longCodeCoordPairReplacement_commonInfluence
    {q : ℕ} [NeZero q]
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (x y : ℝ) (A B : LongCodeValue q → ℝ)
    {alpha beta K : ℝ}
    (hK : 0 ≤ K)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : Probability.avg (fun a : LongCodeValue q => A a ^ (2 : ℕ)) = alpha)
    (hB2 : Probability.avg (fun b : LongCodeValue q => B b ^ (2 : ℕ)) = beta)
    (hA4 :
      Probability.avg (fun a : LongCodeValue q => |A a| ^ (4 : ℕ))
        ≤ (K * alpha) ^ (2 : ℕ))
    (hB4 :
      Probability.avg (fun b : LongCodeValue q => |B b| ^ (4 : ℕ))
        ≤ (K * beta) ^ (2 : ℕ)) :
    (longCodeCoordPairMass (q := q) rho hrho).avg
        (fun ab : LongCodeValue q × LongCodeValue q =>
          bell.J (x + A ab.1) (y + B ab.2))
      ≤
    bell.J x y +
      (2 * bell.replacementConst * K) * commonInfluenceError alpha beta := by
  let mass := longCodeCoordPairMass (q := q) rho hrho
  have hAmean_mass : mass.leftAvg A = 0 := by
    rw [longCodeCoordPairMass_leftAvg_eq_uniform (q := q) (ρ := rho) hrho A]
    exact hAmean
  have hBmean_mass : mass.rightAvg B = 0 := by
    rw [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := rho) hrho B]
    exact hBmean
  have hA2_mass : mass.leftSecondMoment A = alpha := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := rho) hrho A]
    exact hA2
  have hB2_mass : mass.rightSecondMoment B = beta := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := rho) hrho B]
    exact hB2
  have halpha : 0 ≤ alpha := by
    rw [← hA2_mass]
    exact mass.secondMoment_nonneg
      (fun ab : LongCodeValue q × LongCodeValue q => A ab.1)
  have hbeta : 0 ≤ beta := by
    rw [← hB2_mass]
    exact mass.secondMoment_nonneg
      (fun ab : LongCodeValue q × LongCodeValue q => B ab.2)
  have hA4_mass :
      mass.leftFourthAbsMoment A ≤ (K * alpha) ^ (2 : ℕ) := by
    rw [longCodeCoordPairMass_leftFourthAbsMoment_eq_uniform
      (q := q) (ρ := rho) hrho A]
    exact hA4
  have hB4_mass :
      mass.rightFourthAbsMoment B ≤ (K * beta) ^ (2 : ℕ) := by
    rw [longCodeCoordPairMass_rightFourthAbsMoment_eq_uniform
      (q := q) (ρ := rho) hrho B]
    exact hB4
  exact
    bell.pairReplacement_commonInfluence mass x y A B
      (longCodeCoordPairMass_pairMaximalCorrelationAtMost
        (q := q) (ρ := rho) hrho)
      halpha hbeta hK hAmean_mass hBmean_mass hA2_mass hB2_mass
      hA4_mass hB4_mass

end GlobalBellmanRoute1Contract

/-- Bellman energy along the long-code Doob reveal chain. -/
def longCodeDoobBellmanEnergy
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (k : ℕ) (F G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
    (fun xy : LongCodePoint q R × LongCodePoint q R =>
      bell.J
        (longCodeDoobReveal (q := q) (R := R) k F xy.1)
        (longCodeDoobReveal (q := q) (R := R) k G xy.2))

/-- Fiberwise Bellman replacement step with a named coefficient. -/
def LongCodeDoobBellmanFiberStepBound
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (C : ℝ) (F G : LongCodeRealFunc q R) : Prop :=
  ∀ k : ℕ, ∀ hk : k < R,
    ∀ xy : LongCodePoint q R × LongCodePoint q R,
      (longCodeCoordPairMass (q := q) rho hrho).avg
          (fun ab : LongCodeValue q × LongCodeValue q =>
            bell.J
              (longCodeDoobFiberEndpoint
                (q := q) (R := R) k hk F xy.1 ab.1)
              (longCodeDoobFiberEndpoint
                (q := q) (R := R) k hk G xy.2 ab.2))
        ≤
      bell.J
          (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
          (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) +
        C * longCodeDoobFiberCommonInfluenceError
          (q := q) (R := R) k hk F G xy

namespace GlobalBellmanRoute1Contract

variable {rho delta : ℝ} (bell : GlobalBellmanRoute1Contract rho delta)

/--
Instantiate the Bellman one-coordinate replacement on every Doob fiber, from
uniform fourth-moment bounds on the actual fiber increments.
-/
theorem longCodeDoobBellmanFiberStepBound_of_fourthMoment
    {q R : ℕ} [NeZero q]
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (F G : LongCodeRealFunc q R)
    (hA4 :
      ∀ k : ℕ, ∀ hk : k < R, ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
            |longCodeDoobFiberIncrement
              (q := q) (R := R) k hk F x a| ^ (4 : ℕ))
          ≤
        (K * longCodeDoobFiberVariance
          (q := q) (R := R) k hk F x) ^ (2 : ℕ))
    (hB4 :
      ∀ k : ℕ, ∀ hk : k < R, ∀ y : LongCodePoint q R,
        Probability.avg (fun b : LongCodeValue q =>
            |longCodeDoobFiberIncrement
              (q := q) (R := R) k hk G y b| ^ (4 : ℕ))
          ≤
        (K * longCodeDoobFiberVariance
          (q := q) (R := R) k hk G y) ^ (2 : ℕ)) :
    LongCodeDoobBellmanFiberStepBound
      (q := q) (R := R) hrho bell (2 * bell.replacementConst * K) F G := by
  intro k hk xy
  let x0 : ℝ := longCodeDoobFiberBase (q := q) (R := R) k F xy.1
  let y0 : ℝ := longCodeDoobFiberBase (q := q) (R := R) k G xy.2
  let A : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1
  let B : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2
  have hAmean : Probability.avg A = 0 := by
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk F xy.1
  have hBmean : Probability.avg B = 0 := by
    exact longCodeDoobFiberIncrement_mean_zero
      (q := q) (R := R) k hk G xy.2
  have hA2 :
      Probability.avg (fun a : LongCodeValue q => A a ^ (2 : ℕ)) =
        longCodeDoobFiberVariance
          (q := q) (R := R) k hk F xy.1 := by
    rfl
  have hB2 :
      Probability.avg (fun b : LongCodeValue q => B b ^ (2 : ℕ)) =
        longCodeDoobFiberVariance
          (q := q) (R := R) k hk G xy.2 := by
    rfl
  have hstep :=
    bell.longCodeCoordPairReplacement_commonInfluence
      (q := q) hrho x0 y0 A B hK hAmean hBmean hA2 hB2
      (by simpa [A] using hA4 k hk xy.1)
      (by simpa [B] using hB4 k hk xy.2)
  simpa [LongCodeDoobBellmanFiberStepBound,
    longCodeDoobFiberCommonInfluenceError, x0, y0, A, B,
    longCodeDoobFiberBase_add_increment] using hstep

end GlobalBellmanRoute1Contract

@[simp] theorem longCodeDoobBellmanEnergy_zero
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell 0 F G =
      bell.J (Probability.avg F) (Probability.avg G) := by
  unfold longCodeDoobBellmanEnergy
  simp [longCodeDoobReveal_zero]
  exact FiniteProbabilityMass.avg_const
    (longCodeNoisePairMass (q := q) (R := R) rho hrho)
    (bell.J (Probability.avg F) (Probability.avg G))

@[simp] theorem longCodeDoobBellmanEnergy_all
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell R F G =
      (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2)) := by
  unfold longCodeDoobBellmanEnergy
  apply congrArg
    (FiniteProbabilityMass.avg
      (longCodeNoisePairMass (q := q) (R := R) rho hrho))
  funext xy
  simp [longCodeDoobReveal_all]

theorem longCodeDoobBellmanEnergy_succ_eq_resample
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell (k + 1) F G =
      (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          (longCodeCoordPairMass (q := q) rho hrho).avg
            (fun ab : LongCodeValue q × LongCodeValue q =>
              bell.J
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk F xy.1 ab.1)
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk G xy.2 ab.2))) := by
  let H : LongCodePoint q R × LongCodePoint q R → ℝ :=
    fun xy =>
      bell.J
        (longCodeDoobReveal (q := q) (R := R) (k + 1) F xy.1)
        (longCodeDoobReveal (q := q) (R := R) (k + 1) G xy.2)
  have hresample :=
    longCodeNoisePairMass_avg_coord_resample_eq
      (q := q) (R := R) hrho ⟨k, hk⟩ H
  unfold longCodeDoobBellmanEnergy
  rw [← hresample]
  rfl

theorem longCodeDoobBellmanEnergy_step_le_of_fiber_bound
    {q R : ℕ} [NeZero q] {rho delta C : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      LongCodeDoobBellmanFiberStepBound
        (q := q) (R := R) hrho bell C F G) :
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell (k + 1) F G
      ≤
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell k F G +
      longCodeDoobFiberAveragedError
        (q := q) (R := R) rho hrho C k hk F G := by
  let prob := longCodeNoisePairMass (q := q) (R := R) rho hrho
  have havg :=
    FiniteProbabilityMass.avg_le_of_pointwise prob (hfiber k hk)
  rw [FiniteProbabilityMass.avg_add] at havg
  rw [longCodeDoobBellmanEnergy_succ_eq_resample
    (q := q) (R := R) hrho bell k hk F G]
  simpa [longCodeDoobBellmanEnergy,
    longCodeDoobFiberAveragedError, longCodeDoobFiberBase] using havg

theorem longCodeDoobBellmanEnergy_le_initial_add_sum_fiberErrors
    {q R : ℕ} [NeZero q] {rho delta C : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      LongCodeDoobBellmanFiberStepBound
        (q := q) (R := R) hrho bell C F G) :
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell R F G
      ≤
    longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell 0 F G +
      (Finset.range R).sum
        (fun k =>
          longCodeDoobFiberAveragedErrorOfNat
            (q := q) (R := R) rho hrho C F G k) := by
  apply telescoping_le_initial_add_sum_range
    (E := fun k =>
      longCodeDoobBellmanEnergy
        (q := q) (R := R) hrho bell k F G)
    (err := fun k =>
      longCodeDoobFiberAveragedErrorOfNat
        (q := q) (R := R) rho hrho C F G k)
    R
  intro k hk
  have hstep :=
    longCodeDoobBellmanEnergy_step_le_of_fiber_bound
      (q := q) (R := R) (rho := rho) (delta := delta) (C := C)
      hrho bell k hk F G hfiber
  simpa [longCodeDoobFiberAveragedErrorOfNat, hk] using hstep

/--
Tensorized Route-1 product replacement for a global Bellman comparison
function.
-/
theorem longCodeDoob_bellman_productReplacement_le_sum_fiberErrors
    {q R : ℕ} [NeZero q] {rho delta C : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      LongCodeDoobBellmanFiberStepBound
        (q := q) (R := R) hrho bell C F G) :
    (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2))
      ≤
    bell.J (Probability.avg F) (Probability.avg G) +
      (Finset.range R).sum
        (fun k =>
          longCodeDoobFiberAveragedErrorOfNat
            (q := q) (R := R) rho hrho C F G k) := by
  simpa using
    longCodeDoobBellmanEnergy_le_initial_add_sum_fiberErrors
      (q := q) (R := R) (rho := rho) (delta := delta) (C := C)
      hrho bell F G hfiber

/--
Route-1 product-domination plus Lipschitz truncation comparison.

This is the critical place where the bounded smoothed functions `F,G` are
compared to the possibly unbounded low-degree truncations `P,Q`.  The tail cost
uses only the global Lipschitz constant of the Bellman extension.
-/
theorem longCodeNoisePairMass_avg_mul_le_bellman_truncation_add
    {q R : ℕ} [NeZero q] {rho delta : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (bell : GlobalBellmanRoute1Contract rho delta)
    (F Ftrunc G Gtrunc : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, 0 ≤ F x ∧ F x ≤ 1)
    (hG : ∀ y : LongCodePoint q R, 0 ≤ G y ∧ G y ≤ 1) :
    (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          F xy.1 * G xy.2)
      ≤
    (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (Ftrunc xy.1) (Gtrunc xy.2)) +
      3 * delta +
      bell.lipConst *
        (Probability.avg (fun x : LongCodePoint q R => |F x - Ftrunc x|) +
          Probability.avg (fun y : LongCodePoint q R => |G y - Gtrunc y|)) := by
  let mass := longCodeNoisePairMass (q := q) (R := R) rho hrho
  have hpoint :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        F xy.1 * G xy.2 ≤ bell.J (F xy.1) (G xy.2) + 3 * delta := by
    intro xy
    exact bell.productDomination (F xy.1) (G xy.2)
      (hF xy.1).1 (hF xy.1).2 (hG xy.2).1 (hG xy.2).2
  have hprod_avg :
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          F xy.1 * G xy.2)
        ≤
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2) + 3 * delta) :=
    mass.avg_le_of_pointwise hpoint
  have hprod :
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          F xy.1 * G xy.2)
        ≤
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2)) + 3 * delta := by
    calc
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          F xy.1 * G xy.2)
          ≤
        mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2) + 3 * delta) := hprod_avg
      _ =
        mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2)) + 3 * delta := by
          rw [FiniteProbabilityMass.avg_add, FiniteProbabilityMass.avg_const]
  have hlip_abs :=
    longCodeNoisePairMass_abs_pairComparison_avg_sub_le_of_lipschitz
      (q := q) (R := R) hrho bell.J F Ftrunc G Gtrunc bell.lipschitz
  have hlip :
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (F xy.1) (G xy.2))
        ≤
      mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
          bell.J (Ftrunc xy.1) (Gtrunc xy.2)) +
        bell.lipConst *
          (Probability.avg (fun x : LongCodePoint q R => |F x - Ftrunc x|) +
            Probability.avg (fun y : LongCodePoint q R => |G y - Gtrunc y|)) := by
    have hle_abs :
        mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
            bell.J (F xy.1) (G xy.2)) -
          mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
            bell.J (Ftrunc xy.1) (Gtrunc xy.2))
          ≤
        |mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
            bell.J (F xy.1) (G xy.2)) -
          mass.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
            bell.J (Ftrunc xy.1) (Gtrunc xy.2))| :=
      le_abs_self _
    linarith
  linarith

end

end UniqueGames.ConstantRegime
