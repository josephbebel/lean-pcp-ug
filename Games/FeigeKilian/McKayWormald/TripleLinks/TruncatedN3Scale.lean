import Games.FeigeKilian.McKayWormald.TripleLinks.N3Scale
import Games.FeigeKilian.McKayWormald.TripleLinks.TruncatedTail

/-!
# McKay--Wormald: the truncated triple-link tail at `N₃`

On the truncated pairings (`mckayWormaldTruncatedCarrier`), the event of having more than `N₃`
triple links is contained in the corresponding event `tripleCellPairCountEvent` for all
pairings. Combining this inclusion with the rare-event estimate for the latter, this file shows
that the truncated `N₃` tail probability is `o(1 / (n d))` when `4 ≤ d = o(√n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- Along `n → ∞` with `4 ≤ d n`, `n * d n` even and `d n = o(√n)`, the probability that a
uniform pairing is truncated and has more than `mckayWormaldN3 n (d n)` triple links, multiplied by
`n * d n`, tends to `0`. -/
theorem mckayWormaldTruncatedTripleLinkTailProbability_mckayWormaldN3_mul_carrier_tendsto_zero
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
              mckayWormaldTruncatedTripleTailEvent
                (T := mckayWormaldN3 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)))
      atTop (𝓝 0) := by
  have hfamily :=
    tripleCellPairCountProbability_mckayWormaldN3_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedTripleTailEvent
                (T := mckayWormaldN3 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) ≤
        ((n * d n : ℕ) : ℝ) * tripleCellPairCountProbability n (d n) := by
    filter_upwards [] with n
    exact mul_le_mul_of_nonneg_left
      (mckayWormaldTruncatedTripleTail_probability_le_tripleCellPairCountProbability
        n (d n)) (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d n : ℕ) : ℝ) *
          ((Fintype.card
            {p : mckayWormaldTruncatedCarrier n (d n) //
              mckayWormaldTruncatedTripleTailEvent
                (T := mckayWormaldN3 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)) := by
    filter_upwards [] with n
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hfamily hlower hupper

end
end
end Games.FeigeKilian
