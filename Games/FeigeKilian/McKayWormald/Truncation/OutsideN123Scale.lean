import Games.FeigeKilian.McKayWormald.Loops.TruncatedN1Scale
import Games.FeigeKilian.McKayWormald.DoubleLinks.TruncatedN2Scale
import Games.FeigeKilian.McKayWormald.TripleLinks.TruncatedN3Scale

/-!
# McKay--Wormald: truncated pairings outside the `N₁, N₂, N₃` rectangle

For `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, this file shows that
`n d · P(truncated with more than N₁ loops, N₂ double links or N₃ triple links) → 0`. The outside
event is covered by the three tail events, more than `N₁` loops, more than `N₂` double links and
more than `N₃` triple links, each of which is `o(1/(n d))`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- If `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, then `n d(n)` times the probability that a
uniform pairing is truncated and lies outside the rectangle `ℓ ≤ N₁`, `δ ≤ N₂`, `t ≤ N₃` tends to
`0`. -/
theorem mckayWormaldTruncatedOutsideRectangleProbability_mckayWormaldN123_mul_carrier_tendsto_zero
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
              mckayWormaldTruncatedOutsideRectangleEvent
                (L := mckayWormaldN1 n (d n))
                (D := mckayWormaldN2 n (d n))
                (T := mckayWormaldN3 n (d n)) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)))
      atTop (𝓝 0) := by
  let C : ℕ → ℝ := fun n => ((n * d n : ℕ) : ℝ)
  let qL : ℕ → ℝ := fun n =>
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n (d n) //
        mckayWormaldTruncatedLoopTailEvent
          (L := mckayWormaldN1 n (d n)) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  let qD : ℕ → ℝ := fun n =>
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n (d n) //
        mckayWormaldTruncatedDoubleLinkTailEvent
          (D := mckayWormaldN2 n (d n)) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  let qT : ℕ → ℝ := fun n =>
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n (d n) //
        mckayWormaldTruncatedTripleTailEvent
          (T := mckayWormaldN3 n (d n)) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  let qOut : ℕ → ℝ := fun n =>
    (Fintype.card
      {p : mckayWormaldTruncatedCarrier n (d n) //
        mckayWormaldTruncatedOutsideRectangleEvent
          (L := mckayWormaldN1 n (d n))
          (D := mckayWormaldN2 n (d n))
          (T := mckayWormaldN3 n (d n)) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin (d n))) : ℝ)
  have hL :=
    mckayWormaldTruncatedLoopTailProbability_mckayWormaldN1_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hD :=
    mckayWormaldTruncatedDoubleLinkTailProbability_mckayWormaldN2_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hT :=
    mckayWormaldTruncatedTripleLinkTailProbability_mckayWormaldN3_mul_carrier_tendsto_zero
      d hd hN hdegree
  have hloop : Tendsto (fun n => C n * qL n) atTop (𝓝 0) := by
    exact hL
  have hdouble : Tendsto (fun n => C n * qD n) atTop (𝓝 0) := by
    exact hD
  have htriple : Tendsto (fun n => C n * qT n) atTop (𝓝 0) := by
    exact hT
  have hsum : Tendsto
      (fun n => C n * qL n + C n * qD n + C n * qT n)
      atTop (𝓝 0) := by
    simpa using (hloop.add hdouble).add htriple
  have houtside : ∀ᶠ n : ℕ in atTop,
      qOut n ≤ qL n + qD n + qT n := by
    filter_upwards [] with n
    exact mckayWormaldTruncatedOutsideRectangleProbability_le_three_tails
      (n := n) (d := d n)
      (L := mckayWormaldN1 n (d n))
      (D := mckayWormaldN2 n (d n))
      (T := mckayWormaldN3 n (d n))
  have hupper : ∀ᶠ n : ℕ in atTop,
      C n * qOut n ≤ C n * qL n + C n * qD n + C n * qT n := by
    filter_upwards [houtside] with n hn
    have hC : 0 ≤ C n := by
      dsimp [C]
      positivity
    have hmul := mul_le_mul_of_nonneg_left hn hC
    simpa [mul_add, add_assoc] using hmul
  have hlower : ∀ᶠ n : ℕ in atTop, 0 ≤ C n * qOut n := by
    filter_upwards [] with n
    dsimp [C, qOut]
    positivity
  have hresult : Tendsto (fun n => C n * qOut n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hsum hlower hupper
  simpa [C, qOut] using hresult

end
end
end Games.FeigeKilian
