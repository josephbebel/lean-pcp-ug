import Invariance.Mossel.LongCode.Projection.ProductOverlap
import Invariance.Mossel.LongCode.RelaxedInput

/-!
# Projection product-overlap soundness from a no-common-influence MIST bound

States the no-common-influence Majority-Is-Stablest (MIST) bound for a projection edge
`π : Fin RL → Fin RR` (`TwoFunctionProjectionNoCommonInfluenceInvarianceQary`): if no left
coordinate `i` has both its influence and the influence of `π i` large, then the projection noise
pairing of two `[0,1]`-valued functions of mean `1/q` is at most a given bound.

The rest is combinatorial: a projection score overlap at most `θ²` forces the no-common condition
with threshold `θ` on each answer fiber (`projection_fiber_noCommon_of_scoreOverlap_le_sq`), and
summing the one-fiber bounds `(σ + η) / q` over the `q` answers gives cross-acceptance at most
`σ + η` (`projectionPartitionProductOverlapSoundness_of_projectionRelaxedMIST`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

/--
The projection inner product `E_y[(T_ρ^π f)(y) g(y)]` of a left long-code function `f` and a right
long-code function `g`, where `T_ρ^π = longCodeProjectionNoiseLR ρ π` and `y` is uniform.
-/
def longCodeProjectionInnerLR
    {q RL RR : ℕ} [NeZero q] (ρ : ℝ) (π : Fin RL → Fin RR)
    (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR) : ℝ :=
  Probability.avg fun y : LongCodePoint q RR =>
    longCodeProjectionNoiseLR (q := q) (RL := RL) (RR := RR) ρ π f y * g y

/--
No-common-influence MIST bound for projection edges with uniform means: for every `π` and all
`[0,1]`-valued `f, g` with `longCodeMean f = longCodeMean g = 1/q`, if every `i` has
`min(I_i^{≤L}(f), I_{π i}^{≤L}(g)) ≤ θ`, then the projection inner product is at most `fiberBound`.

Both means are uniform means; `TwoFunctionProjectionMarginalNoCommonInfluenceInvarianceQary` is the
variant with means under the projection-sampler marginals.
-/
def TwoFunctionProjectionNoCommonInfluenceInvarianceQary
    (q : ℕ) [NeZero q] (ρ fiberBound : ℝ) (L : ℕ) (θ : ℝ) : Prop :=
  ∀ {RL RR : ℕ},
    ∀ (π : Fin RL → Fin RR)
      (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q RR),
      (∀ x : LongCodePoint q RL, 0 ≤ f x) →
      (∀ x : LongCodePoint q RL, f x ≤ 1) →
      (∀ y : LongCodePoint q RR, 0 ≤ g y) →
      (∀ y : LongCodePoint q RR, g y ≤ 1) →
      longCodeMean f = 1 / q →
      longCodeMean g = 1 / q →
      (∀ i : Fin RL,
        min
          (longCodeLowDegreeInfluence (q := q) (R := RL) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := RR) L g (π i))
          ≤ θ) →
      longCodeProjectionInnerLR
          (q := q) (RL := RL) (RR := RR) ρ π f g
        ≤ fiberBound

/--
Hypothesis: for every `ε > 0` there are a degree `L` and `θ > 0` for which
`TwoFunctionProjectionNoCommonInfluenceInvarianceQary` holds with bound `(σ + ε) / q`; summing over
the `q` answer fibers then gives cross-acceptance at most `σ + ε`.
-/
structure ProjectionRelaxedMISTNoCommonBoundQary
    (q : ℕ) [NeZero q] (ρ σ : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ θ : ℝ, 0 < θ ∧
        TwoFunctionProjectionNoCommonInfluenceInvarianceQary
          q ρ ((σ + ε) / q) L θ

/--
A small projection partition score-overlap forces the coordinatewise
no-common condition on every same-answer fiber, with threshold `θ`, when the
overlap is at most `θ^2`.
-/
theorem projection_fiber_noCommon_of_scoreOverlap_le_sq
    {q RL RR : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (π : Fin RL → Fin RR)
    (hL : LongCodeInfluencePartition q RL)
    (hR : LongCodeInfluencePartition q RR)
    (hoverlap :
      longCodeProjectionInfluenceScoreOverlapLR
          (q := q) (RL := RL) (RR := RR) L π hL hR
        ≤ θ ^ (2 : ℕ))
    (a : LongCodeValue q) (i : Fin RL) :
    min
        (longCodeLowDegreeInfluence (q := q) (R := RL) L (hL a) i)
        (longCodeLowDegreeInfluence (q := q) (R := RR) L (hR a) (π i))
      ≤ θ := by
  let A : ℝ := longCodeLowDegreeInfluence (q := q) (R := RL) L (hL a) i
  let B : ℝ := longCodeLowDegreeInfluence (q := q) (R := RR) L (hR a) (π i)
  have hterm_le_fiber :
      A * B
        ≤ longCodeProjectionFiberInfluenceProductOverlapLR
            (q := q) (RL := RL) (RR := RR) L π (hL a) (hR a) := by
    unfold longCodeProjectionFiberInfluenceProductOverlapLR
    exact Finset.single_le_sum
      (fun j _hj =>
        mul_nonneg
          (longCodeLowDegreeInfluence_nonneg (q := q) (R := RL) L (hL a) j)
          (longCodeLowDegreeInfluence_nonneg (q := q) (R := RR) L (hR a) (π j)))
      (Finset.mem_univ i)
  have hterm_le_sq : A * B ≤ θ ^ (2 : ℕ) :=
    hterm_le_fiber.trans
      ((longCodeProjectionFiberInfluenceProductOverlapLR_le_scoreOverlap
        (q := q) (RL := RL) (RR := RR) L π hL hR a).trans hoverlap)
  exact min_le_of_mul_le_sq hθ hterm_le_sq

/--
`ProjectionRelaxedMISTNoCommonBoundQary q ρ σ` implies
`ProjectionPartitionProductOverlapSoundnessQary q ρ (σ + η)` for every `η > 0`.
-/
theorem projectionPartitionProductOverlapSoundness_of_projectionRelaxedMIST
    {q : ℕ} [NeZero q] {ρ σ η : ℝ}
    (H : ProjectionRelaxedMISTNoCommonBoundQary q ρ σ)
    (hη : 0 < η) :
    ProjectionPartitionProductOverlapSoundnessQary q ρ (σ + η) := by
  rcases H.bound (ε := η) hη with ⟨L, θ, hθ_pos, hnoCommon⟩
  refine ⟨L, θ ^ (2 : ℕ), pow_pos hθ_pos 2, ?_⟩
  intro RL RR π hL hR hLnon hRnon hLsum hRsum hLbal hRbal hoverlap
  unfold longCodeProjectionPartitionCrossAcceptanceLR
  calc
    ∑ a : LongCodeValue q,
        Probability.avg (fun y : LongCodePoint q RR =>
          longCodeProjectionNoiseLR
              (q := q) (RL := RL) (RR := RR) ρ π (hL a) y *
            hR a y)
        ≤ ∑ _a : LongCodeValue q, (σ + η) / q := by
          refine Finset.sum_le_sum ?_
          intro a _ha
          exact hnoCommon π (hL a) (hR a)
            (fun x => hLnon a x)
            (fun x => LongCodeInfluencePartition_le_one hLnon hLsum a x)
            (fun y => hRnon a y)
            (fun y => LongCodeInfluencePartition_le_one hRnon hRsum a y)
            (hLbal a) (hRbal a)
            (fun i =>
              projection_fiber_noCommon_of_scoreOverlap_le_sq
                (q := q) (RL := RL) (RR := RR) L
                (le_of_lt hθ_pos) π hL hR hoverlap a i)
    _ = σ + η := by
          have hq_ne : (q : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne q)
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
          field_simp [hq_ne]

/--
Projection relaxed MIST implies the projection product-influence Gaussian bound
`ProjectionProductInfluenceGaussianBoundQary`.
-/
theorem projectionProductInfluenceGaussianBound_of_projectionRelaxedMIST
    {q : ℕ} [NeZero q] {ρ σ : ℝ}
    (H : ProjectionRelaxedMISTNoCommonBoundQary q ρ σ) :
    ProjectionProductInfluenceGaussianBoundQary q ρ σ := by
  intro ε hε
  exact projectionPartitionProductOverlapSoundness_of_projectionRelaxedMIST
    (q := q) (ρ := ρ) (σ := σ) (η := ε) H hε

end

end Invariance.Mossel
