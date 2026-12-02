import Games.FeigeKilian.RandomRegular.Enumeration
import Games.FeigeKilian.RandomRegular.WeightedUnionBound
import Games.FeigeKilian.RandomRegular.ProfileAggregate

/-!
# Feige–Kilian: fixed-degree random regular small-set expanders

This module proves that for `d = 162` and `k = 80`, for all large `n` there is a `d`-regular
simple graph on `Fin n` in which every set `Q` with `|Q| ≤ n / d` satisfies
`edgeExpansionAtLeast H d k Q`. This is the random-regular expander used in Section 5.1 of
Feige–Kilian.

The argument works in the configuration model. The probability that some small set has a bad
profile of internal pairings is bounded by a sum of profile probabilities
(`Games.FeigeKilian.RandomRegular.WeightedUnionBound`), and that sum tends to zero by the
fixed-degree estimate of `Games.FeigeKilian.RandomRegular.ProfileAggregate`. Since the probability
that a uniform pairing is simple tends to `exp ((1 - d²) / 4) > 0`
(`Games.FeigeKilian.RandomRegular.Enumeration`), the bad event also has vanishing probability
among simple `d`-regular graphs, so a good graph exists.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- For `d = 162` and `k = 80`, the sum over all sets `Q ⊆ Fin n` with `|Q| ≤ n / d` of twice
the probability that a uniform pairing of the `n * d` ports has exactly `k |Q| / 8 + 1` pairs
inside the `|Q| * d` ports of `Q` (the first bad profile) tends to zero. It follows from the
fixed-degree profile bound and the exact identity grouping the sum by `|Q|`. -/
theorem feigeKilian_profile_probability_sum_fixed_degree_source :
    ∃ d k : ℕ,
      4 ≤ d ∧
        2 ∣ d ∧
        16 ≤ k ∧
        2 * k < d ∧
        Tendsto
          (fun n : ℕ =>
            ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun Q => Q.card ≤ n / d),
              2 * configurationPairingProfileProbability
                (n * d) (Q.card * d) (k * Q.card / 8 + 1))
          atTop (𝓝 0) := by
  refine ⟨162, 80, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · exact ⟨81, by omega⟩
  · have haggregate := feigeKilian_profile_sum_fixed_degree_tendsto
    apply haggregate.congr'
    filter_upwards [] with n
    symm
    simpa [feigeKilianProfileTerm] using
      (feigeKilian_profile_probability_sum_by_card n 162 80 (n / 162))

/-- The normalized configuration-model bad mass `configurationWeightedBoundPairingRatio n d k
(n / d)` tends to zero for some fixed even `d ≥ 4` and `16 ≤ k < d / 2`; it is squeezed between
`0` and the profile sum of `feigeKilian_profile_probability_sum_fixed_degree_source`. -/
theorem feigeKilian_configuration_bad_mass_fixed_degree_source :
    ∃ d k : ℕ,
      4 ≤ d ∧
        2 ∣ d ∧
        16 ≤ k ∧
        2 * k < d ∧
        Tendsto
          (fun n : ℕ =>
            configurationWeightedBoundPairingRatio n d k (n / d))
          atTop (𝓝 0) := by
  rcases feigeKilian_profile_probability_sum_fixed_degree_source with
    ⟨d, k, hd, heven, hk, hdk, hprofile⟩
  have hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d :=
    Filter.Eventually.of_forall (fun n => dvd_mul_of_dvd_right heven n)
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ configurationWeightedBoundPairingRatio n d k (n / d) := by
    filter_upwards [] with n
    unfold configurationWeightedBoundPairingRatio
    exact div_nonneg (by positivity) (by positivity)
  have hupper : ∀ᶠ n : ℕ in atTop,
      configurationWeightedBoundPairingRatio n d k (n / d) ≤
        ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun Q => Q.card ≤ n / d),
          2 * configurationPairingProfileProbability
            (n * d) (Q.card * d) (k * Q.card / 8 + 1) := by
    filter_upwards [hN] with n hn
    exact configurationWeightedBoundPairingRatio_le_profileProbability_sum hn
  have hconfig :
      Tendsto
        (fun n : ℕ =>
          configurationWeightedBoundPairingRatio n d k (n / d))
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hprofile hnonneg hupper
  exact ⟨d, k, hd, heven, hk, hdk, hconfig⟩

/-- Section 5.1 of Feige–Kilian: there are a fixed even degree `d ≥ 4` and `16 ≤ k` with
`2 * k < d` such that, for all large `n`, some `d`-regular simple graph on `Fin n` satisfies
`edgeExpansionAtLeast H d k Q` (that is, `4 d |Q| ≤ 4 e(Q, Qᶜ) + k |Q|`) for every `Q` with
`|Q| ≤ n / d`. -/
theorem feigeKilian_exists_fixed_degree_random_regular_expander :
    ∃ d k : ℕ,
      4 ≤ d ∧
        2 ∣ d ∧
        16 ≤ k ∧
        2 * k < d ∧
        ∀ᶠ n : ℕ in atTop,
          ∃ H : SimpleGraph (Fin n),
            H.IsRegularOfDegree d ∧
              ∀ Q : Finset (Fin n), Q.card ≤ n / d →
                edgeExpansionAtLeast H d k Q := by
  rcases feigeKilian_configuration_bad_mass_fixed_degree_source with
    ⟨d, k, hd, heven, hk, hdk, hconfig⟩
  have hk' : ∀ᶠ n : ℕ in atTop, 16 ≤ (fun _ : ℕ => k) n :=
    Filter.Eventually.of_forall (fun _ => hk)
  have hsmall' : ∀ᶠ n : ℕ in atTop,
      d * (fun n : ℕ => n / d) n ≤ n :=
    Filter.Eventually.of_forall (fun n => Nat.mul_div_le n d)
  have hsimple_limit :
      Tendsto (fun n : ℕ => simplePairingProbability n d) atTop
        (𝓝 (Real.exp ((1 - (d : ℝ) ^ 2) / 4))) :=
    simplePairingProbability_tendsto_exp_fixed_even_degree d hd heven
  let c : ℝ := Real.exp ((1 - (d : ℝ) ^ 2) / 4) / 2
  have hc : 0 < c := by
    positivity
  have hsimple : ∀ᶠ n : ℕ in atTop,
      c ≤ simplePairingProbability n d := by
    have hnear : ∀ᶠ n : ℕ in atTop,
        c < simplePairingProbability n d := by
      filter_upwards [hsimple_limit.eventually
        (Ioi_mem_nhds (by
          change Real.exp ((1 - (d : ℝ) ^ 2) / 4) / 2 <
            Real.exp ((1 - (d : ℝ) ^ 2) / 4)
          linarith [Real.exp_pos ((1 - (d : ℝ) ^ 2) / 4)]))] with n hn
      exact hn
    exact hnear.mono (fun _ hn => le_of_lt hn)
  have hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d :=
    Filter.Eventually.of_forall (fun n => dvd_mul_of_dvd_right heven n)
  have hd' : ∀ᶠ n : ℕ in atTop, 4 ≤ d :=
    Filter.Eventually.of_forall (fun _ => hd)
  have hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n d).card := by
    filter_upwards [hN, hsimple] with n hn hprob
    have hpairingQ : (0 : ℚ) <
        Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
      rw [finitePairingOn_product_card_cast_eq_internalPairingFactor hn]
      positivity
    have hpairing : (0 : ℝ) <
        Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
      exact_mod_cast hpairingQ
    have hsimple_pos : 0 < simplePairingProbability n d :=
      lt_of_lt_of_le hc hprob
    have hcarrier : (0 : ℝ) < Fintype.card (simplePairingCarrier n d) := by
      unfold simplePairingProbability at hsimple_pos
      rcases (div_pos_iff.mp hsimple_pos) with h | h
      · exact h.1
      · linarith
    have hcarrierNat : 0 < Fintype.card (simplePairingCarrier n d) := by
      exact_mod_cast hcarrier
    have hproductNat :
        0 < Fintype.card (simpleRegularGraphCarrier n d) *
          (Nat.factorial d) ^ n := by
      rw [← simplePairing_card_eq_graph_card_mul]
      exact hcarrierNat
    have hgraphNat : 0 < Fintype.card (simpleRegularGraphCarrier n d) :=
      Nat.pos_of_mul_pos_right hproductNat
    rw [simpleRegularGraphFinset_card]
    exact hgraphNat
  have hexpand :=
    eventually_exists_expanding_regular_graph_of_configuration_weighted_bound_ratio_tendsto_zero
      (fun _ : ℕ => d) (fun _ : ℕ => k) (fun n : ℕ => n / d)
      hN hd' hk' hsmall' hpositive hconfig hc hsimple
  exact ⟨d, k, hd, heven, hk, hdk, hexpand⟩

end
end
end Games.FeigeKilian
