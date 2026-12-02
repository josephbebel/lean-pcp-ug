import Games.FeigeKilian.McKayWormald.TripleLinks.Tail

/-!
# McKay–Wormald: the regular `N₃` truncation

For a `d`-regular configuration model, McKay and Wormald ("Asymptotic enumeration by degree
sequence of graphs with degrees `o(n^(1/2))`") truncate the number of triple links at

```text
M  = n*d/2,
M₃ = n*[d]₃,
N₃ = max(ceil(log M), ceil(M₃²/M³)).
```

This file defines that threshold `mckayWormaldN3` and the event that a pairing has more than
`N₃` canonical cell pairs carrying exactly three links.  The extraction theorem in
`Games.FeigeKilian.McKayWormald.TripleLinks.Factorial` turns more than `N₃` such pairs into
`N₃ + 1` globally disjoint triple-link blocks.  For fixed even degree, the monotonicity
`tripleLinkFamilyPairingProbability_mono` then shows that the event has probability `o(1/M)`
(`tripleCellPairCountProbability_mul_carrier_tendsto_zero`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- McKay–Wormald's truncation threshold `N₃ = max(⌈log M⌉, ⌈M₃²/M³⌉)` for the `d`-regular
configuration model on `n` vertices, with `M = n*d/2` and `M₃ = n*d*(d-1)*(d-2)`. -/
def mckayWormaldN3 (n d : ℕ) : ℕ :=
  max (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))))
    (Nat.ceil (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
      (((n * d / 2 : ℕ) : ℝ) ^ 3)))

/-- The event that the pairing `p` has more than `N₃` canonical cell pairs carrying exactly three
links. -/
def tripleCellPairCountEvent (n d : ℕ)
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  mckayWormaldN3 n d + 1 ≤ (tripleCellPairFinset p).card

/-- The probability, under a uniform pairing of `Fin n × Fin d`, of the `N₃` truncation event
`tripleCellPairCountEvent`. -/
def tripleCellPairCountProbability (n d : ℕ) : ℝ :=
  (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
      tripleCellPairCountEvent n d p} : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

lemma tripleCellPairCountEvent_implies_familyEvent {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (hp : tripleCellPairCountEvent n d p) :
    rTripleLinksInDistinctPorts (r := mckayWormaldN3 n d + 1) p := by
  apply rTripleCellPairs_implies_rTripleLinksInDistinctPorts
  apply (rTripleCellPairs_iff_card_le p).2
  exact hp

/-- The `N₃` truncation event has probability at most that of `N₃ + 1` globally disjoint
triple-link blocks. -/
theorem tripleCellPairCountProbability_le_familyProbability (n d : ℕ) :
    tripleCellPairCountProbability n d ≤
      tripleLinkFamilyPairingProbability n d (mckayWormaldN3 n d + 1) := by
  let f : {p : FinitePairingOn (Fin n × Fin d) //
      tripleCellPairCountEvent n d p} →
      tripleLinkFamilyEventType n d (mckayWormaldN3 n d + 1) := fun p =>
    ⟨p.1, tripleCellPairCountEvent_implies_familyEvent p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg
      (fun z : tripleLinkFamilyEventType n d (mckayWormaldN3 n d + 1) => z.1) hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card {p : FinitePairingOn (Fin n × Fin d) //
        tripleCellPairCountEvent n d p} : ℝ) ≤
        (Fintype.card (tripleLinkFamilyEventType n d (mckayWormaldN3 n d + 1)) : ℝ) := by
    exact_mod_cast hcard
  unfold tripleCellPairCountProbability tripleLinkFamilyPairingProbability
  exact div_le_div_of_nonneg_right hcardR (by positivity)

/-- For fixed even `d > 0`, eventually `N₃ + 1 ≥ 3`, since `⌈log M⌉ → ∞`. -/
theorem mckayWormaldN3_eventually_three (d : ℕ) (hd : 0 < d) (heven : 2 ∣ d) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ mckayWormaldN3 n d + 1 := by
  have hd2 : 2 ≤ d := by omega
  have hM : Tendsto (fun n : ℕ => ((n * d / 2 : ℕ) : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have hdiv : (2 : ℕ) ∣ n * d := dvd_mul_of_dvd_right heven n
    rw [Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith
  have hlog : Tendsto
      (fun n : ℕ => Real.log (((n * d / 2 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  have htwo : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ≤ Real.log (((n * d / 2 : ℕ) : ℝ)) :=
    hlog.eventually_ge_atTop 2
  have hceil : ∀ᶠ n : ℕ in atTop,
      2 ≤ Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) := by
    filter_upwards [htwo] with n hn
    have hc := Nat.le_ceil (Real.log (((n * d / 2 : ℕ) : ℝ)))
    have hcast : (2 : ℝ) ≤
        (Nat.ceil (Real.log (((n * d / 2 : ℕ) : ℝ))) : ℝ) := hn.trans hc
    exact_mod_cast hcast
  filter_upwards [hceil] with n hn
  dsimp [mckayWormaldN3]
  omega

/-- For fixed even `d > 0`, the `N₃` truncation event has probability `o(1/(n*d))`. -/
theorem tripleCellPairCountProbability_mul_carrier_tendsto_zero
    (d : ℕ) (hd : 0 < d) (heven : 2 ∣ d) :
    Tendsto
      (fun n : ℕ =>
        ((n * d : ℕ) : ℝ) * tripleCellPairCountProbability n d)
      atTop (𝓝 0) := by
  have hfamily :=
    tripleLinkFamilyPairingProbability_eventual_mul_carrier_tendsto_zero
      d hd heven (fun n => mckayWormaldN3 n d + 1)
      (mckayWormaldN3_eventually_three d hd heven)
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d : ℕ) : ℝ) * tripleCellPairCountProbability n d ≤
        ((n * d : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n d (mckayWormaldN3 n d + 1) := by
    filter_upwards [] with n
    exact mul_le_mul_of_nonneg_left
      (tripleCellPairCountProbability_le_familyProbability n d) (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d : ℕ) : ℝ) * tripleCellPairCountProbability n d := by
    filter_upwards [] with n
    unfold tripleCellPairCountProbability
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hfamily hlower hupper

end
end
end Games.FeigeKilian
