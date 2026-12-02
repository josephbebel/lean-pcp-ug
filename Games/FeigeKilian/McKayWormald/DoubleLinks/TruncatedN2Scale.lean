import Games.FeigeKilian.McKayWormald.DoubleLinks.N2Scale
import Games.FeigeKilian.McKayWormald.DoubleLinks.TruncatedProbability

/-!
# McKay--Wormald: the truncated double-link tail at the cutoff `N₂`

The truncated configuration set `mckayWormaldTruncatedCarrier n d` (at most one loop at a cell
and at most three links between two cells) still contains configurations with triple links. Its
double-link tail is therefore bounded by the probability, over all pairings, of the event that
the pairing contains an ordered family of `D + 1` double-link blocks
(`rDoubleLinksInDistinctCells`), and the `N₂` estimate for that event then shows the tail is
`o(1/(n d))`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- On the truncated configurations, the probability of more than `N₂ = mckayWormaldN2 n (d n)`
double links is `o(1/(n d))`: multiplied by `n * d n` it tends to `0`, for `4 ≤ d n`, `n * d n`
even, and `d = o(√n)`. -/
theorem mckayWormaldTruncatedDoubleLinkTailProbability_mckayWormaldN2_mul_carrier_tendsto_zero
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
              mckayWormaldTruncatedDoubleLinkTailEvent
                (D := mckayWormaldN2 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)))
      atTop (𝓝 0) := by
  have hfamily :=
    doubleLinkFamilyPairingProbability_mckayWormaldN2_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedDoubleLinkTailEvent
                (D := mckayWormaldN2 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) ≤
        ((n * d n : ℕ) : ℝ) *
          doubleLinkFamilyPairingProbability n (d n)
            (mckayWormaldN2 n (d n) + 1) := by
    filter_upwards [] with n
    exact mul_le_mul_of_nonneg_left
      (mckayWormaldTruncatedDoubleLinkTailProbability_le_doubleLinkFamilyPairingProbability
        (n := n) (d := d n) (D := mckayWormaldN2 n (d n))) (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedDoubleLinkTailEvent
                (D := mckayWormaldN2 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hfamily hlower hupper

end
end
end Games.FeigeKilian
