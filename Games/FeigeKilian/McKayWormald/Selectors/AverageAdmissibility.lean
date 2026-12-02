import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage
import Games.FeigeKilian.McKayWormald.Selectors.Admissibility

/-!
# McKay--Wormald: positivity of the averaged forward d-switching bound

For `d`-regular degree sequences with `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, the cutoffs
`N₁, N₂, N₃` eventually satisfy the residual and capacity conditions of the d-switching. This
file deduces that, eventually, every nonempty class with no loops, no triple links and
`0 < δ ≤ N₂` double links has a positive averaged lower bound
`mckayWormaldDSwitching_cleanAveragedForwardEndpoint` on its number of forward d-switchings.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

set_option maxHeartbeats 2400000 in
/-- If `4 ≤ d(n)`, `2 ∣ n d(n)` and `d(n) = o(√n)`, then eventually in `n` the cutoffs `N₁, N₂, N₃`
are valid class coordinates and, for every `0 < b ≤ N₂`, if the class `(0, b, 0)` is nonempty
then its averaged forward d-switching lower bound is positive. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        ∀ b ≤ mckayWormaldN2 n (d n),
          0 < b →
          0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0)) →
          0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0) := by
  filter_upwards [
      mckayWormaldSelectors_eventually_fixedRectangle_admissible
        d hd hN hdegree,
      hd] with n hselector hdn
  rcases hselector with ⟨hL, hD, hT, hrect, htail⟩
  refine ⟨hL, hD, hT, ?_⟩
  intro b hb hbp hcard
  have hconditions := hrect 0 (by omega) b hb 0 (by omega)
  rcases hconditions with
    ⟨hLres, hLN, hLC, hDres, hDN, hDC, hTres, hTN⟩
  have hres :
      mckayWormaldDSwitchingResidual
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0) =
        n * d n - 4 * b := by
    simp [mckayWormaldDSwitchingResidual,
      mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hb]
  have hcoord :
      (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 = b := by
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hb]
  have hhi :
      0 < (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 := by
    rw [hcoord]
    exact hbp
  have hN' :
      n * d n ≤ 2 * (n * d n - 4 * b) := by
    rw [← hres]
    exact hDN
  have hN'' :
      n * d n ≤
        2 * (n * d n -
          4 * (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1) := by
    rw [hcoord]
    exact hN'
  have hcap' :
      2 * (11 * d n + 4 * (d n) ^ 2) ≤ n * d n - 4 * b := by
    rw [← hres]
    simpa [mckayWormaldDSwitchingCollisionCoefficient] using hDC
  have hcap'' :
      2 * (11 * d n + 4 * (d n) ^ 2) ≤
        n * d n -
          4 * (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0).2.1.1 := by
    rw [hcoord]
    exact hcap'
  exact mckayWormaldDSwitching_cleanAveragedForwardEndpoint_pos
    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 b 0)
    hhi hcard (by omega) hN'' hcap''

end
end
end Games.FeigeKilian
