import Games.FeigeKilian.McKayWormald.Loops.N1Scale
import Games.FeigeKilian.McKayWormald.Loops.TruncatedProbability

/-!
# McKay–Wormald: the truncated loop tail at `N₁`

For degrees `4 ≤ d(n) = o(√n)`, the fraction of truncated pairings (`mckayWormaldTruncatedCarrier`)
with more than `N₁ = mckayWormaldN1 n d` loops is `o(1 / (n d))`. Truncated pairings may contain
triple links, so the event is first bounded by the probability of `N₁ + 1` loops in distinct ports
among all pairings, to which the `N₁` estimate of `Games.FeigeKilian.McKayWormald.Loops.N1Scale`
applies.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- For `4 ≤ d(n) = o(√n)` with `n * d(n)` even, `n d` times the fraction of truncated pairings
with more than `mckayWormaldN1 n d` loops tends to `0`. -/
theorem mckayWormaldTruncatedLoopTailProbability_mckayWormaldN1_mul_carrier_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedLoopTailEvent
                (L := mckayWormaldN1 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)))
      atTop (𝓝 0) := by
  have hfamily :=
    loopFamilyPairingProbability_mckayWormaldN1_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedLoopTailEvent
                (L := mckayWormaldN1 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) ≤
        ((n * d n : ℕ) : ℝ) *
          loopFamilyPairingProbability n (d n)
            (mckayWormaldN1 n (d n) + 1) := by
    filter_upwards [] with n
    exact mul_le_mul_of_nonneg_left
      (mckayWormaldTruncatedLoopTailProbability_le_loopFamilyPairingProbability
        (n := n) (d := d n) (L := mckayWormaldN1 n (d n))) (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedLoopTailEvent
                (L := mckayWormaldN1 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hfamily hlower hupper

end
end
end Games.FeigeKilian
