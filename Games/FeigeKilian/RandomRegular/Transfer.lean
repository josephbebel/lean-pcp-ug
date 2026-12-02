import Games.FeigeKilian.RandomRegular.UnionBound

/-!
# Feige–Kilian: from the configuration model to simple regular graphs

The fixed-set profile calculation for the random regular graphs in Feige–Kilian's argument is
carried out in the configuration (pairing) model, while the union bound ranges over simple
`d`-regular graphs on `Fin n`. This file proves the exact finite conditioning identity between the
two models: a simple regular graph corresponds to exactly `(d!)^n` simple pairings, and there are
`(n * d - 1)!!` pairings in all. Its asymptotic theorems derive the existence of a `d`-regular
graph in which every vertex set of size at most `m` satisfies `edgeExpansionAtLeast` from a
configuration-model mass estimate together with a lower bound on the probability that a random
pairing is simple.

## Main results

* `configurationUniformBoundPairingRatio_div_simplePairingProbability_eq_graphRatio`: the exact
  cancellation of the `(d!)^n` fiber.
* `eventually_exists_expanding_simple_regular_graph_of_graph_enumeration_ratio_tendsto_pos`: the
  expanding graphs exist eventually, given that the configuration mass tends to `0` and the
  enumeration ratio `|G(n,d)| (d!)^n / (n d - 1)!!` tends to a positive limit.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The configuration-model union-bound mass: the graph-level bound
`(∑_{j ≤ m} (n choose j)) * simpleGraphBadUniformBound n d k m`, multiplied by the `(d!)^n` port
assignments of each graph and divided by the number of pairings of the `n * d` ports. -/
def configurationUniformBoundPairingRatio (n d k m : ℕ) : ℝ :=
  (((∑ j ∈ Finset.range (m + 1), Nat.choose n j) *
      simpleGraphBadUniformBound n d k m *
      (Nat.factorial d) ^ n : ℕ) : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- The probability that a uniformly random pairing of the `n * d` ports `Fin n × Fin d` is simple,
that is, lies in `simplePairingCarrier n d`. -/
def simplePairingProbability (n d : ℕ) : ℝ :=
  (Fintype.card (simplePairingCarrier n d) : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- For `n * d` even, the simplicity probability equals `|G(n,d)| (d!)^n / (n d - 1)!!`, the form
with the double-factorial denominator used in the enumeration literature: every simple regular
graph has `(d!)^n` port assignments, and there are `(n * d - 1)!!` pairings of `n * d` ports. -/
theorem simplePairingProbability_eq_graph_card_factorial_div_doubleFactorial
    {n d : ℕ} (hN : 2 ∣ n * d) :
    simplePairingProbability n d =
      (((simpleRegularGraphFinset n d).card : ℝ) *
          ((Nat.factorial d) ^ n : ℝ)) /
        (Nat.doubleFactorial (n * d - 1) : ℝ) := by
  have hcard :
      Fintype.card (FinitePairingOn (Fin n × Fin d)) =
        Nat.doubleFactorial (n * d - 1) := by
    let e : Fin (2 * (n * d / 2)) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simp only [Fintype.card_fin, Fintype.card_prod]
      omega
    have h :=
      finitePairingOn_card_eq_doubleFactorial
        (α := Fin n × Fin d) (n * d / 2) e
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    rw [hhalf] at h
    simpa using h
  unfold simplePairingProbability
  rw [simplePairing_card_eq_graph_card_mul, simpleRegularGraphFinset_card, hcard]
  norm_num [Nat.cast_mul, Nat.cast_pow]

/-- The exact finite cancellation of the `(d!)^n` fiber: the configuration mass divided by the
simplicity probability equals the graph-level union-bound mass divided by the number of simple
`d`-regular graphs on `Fin n`. -/
theorem configurationUniformBoundPairingRatio_div_simplePairingProbability_eq_graphRatio
    {n d k m : ℕ}
    (hpositive : 0 < Fintype.card (simplePairingCarrier n d)) :
    configurationUniformBoundPairingRatio n d k m /
        simplePairingProbability n d =
      (((∑ j ∈ Finset.range (m + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n d k m : ℕ) : ℝ) /
        ((simpleRegularGraphFinset n d).card : ℝ) := by
  let A : ℕ :=
    (∑ j ∈ Finset.range (m + 1), Nat.choose n j) *
      simpleGraphBadUniformBound n d k m
  let F : ℕ := (Nat.factorial d) ^ n
  let G : ℕ := Fintype.card (simpleRegularGraphCarrier n d)
  let S : ℕ := Fintype.card (simplePairingCarrier n d)
  let P : ℕ := Fintype.card (FinitePairingOn (Fin n × Fin d))
  have hS : S = G * F := by
    dsimp [S, G, F]
    exact simplePairing_card_eq_graph_card_mul
  have hGFpos : 0 < G * F := by
    rw [← hS]
    exact hpositive
  have hG : 0 < G := Nat.pos_of_mul_pos_right hGFpos
  have hF : 0 < F := by
    dsimp [F]
    positivity
  have hP : 0 < P := by
    have hle : S ≤ P := Fintype.card_le_of_injective (fun p => p.1) (by
      intro a b hab
      exact Subtype.ext hab)
    omega
  have hSreal : (S : ℝ) = (G : ℝ) * (F : ℝ) := by
    exact_mod_cast hS
  have hPreal : (0 : ℝ) < P := by
    exact_mod_cast hP
  have hGreal : (0 : ℝ) < G := by
    exact_mod_cast hG
  have hcarrier : (0 : ℝ) < Fintype.card (simpleRegularGraphCarrier n d) := by
    simpa [G] using hGreal
  have hpairing : (0 : ℝ) < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    simpa [P] using hPreal
  have hgraphcard :
      (simpleRegularGraphFinset n d).card = G := by
    exact simpleRegularGraphFinset_card
  have hGcast :
      (Fintype.card (simpleRegularGraphCarrier n d) : ℝ) = (G : ℝ) := by
    rfl
  have hFcast : (F : ℝ) = (Nat.factorial d : ℝ) ^ n := by
    simp [F]
  dsimp [configurationUniformBoundPairingRatio, simplePairingProbability]
  rw [hgraphcard]
  dsimp [A, F, G, S, P]
  rw [hSreal]
  push_cast
  field_simp [ne_of_gt hcarrier, ne_of_gt hpairing]
  rw [hGcast, hFcast]
  ring

/-- The global conditioning step of the paper, with a fixed lower bound on simplicity. Assume that
eventually `n * d` is even, `d ≥ 4`, `k ≥ 16`, `d * m ≤ n` and a simple `d`-regular graph on
`Fin n` exists. If the configuration-model mass tends to `0` and the simplicity probability is
eventually at least a constant `c > 0`, then eventually there is a `d`-regular graph on `Fin n` in
which every set of at most `m` vertices satisfies `edgeExpansionAtLeast H d k`. The graph-level ratio is squeezed
between `0` and the configuration mass divided by `c`. -/
theorem eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_tendsto_zero
    (d k m : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d n * m n ≤ n)
    (hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n (d n)).card)
    (hconfig :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n (d n) (k n) (m n))
        atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hsimple : ∀ᶠ n : ℕ in atTop,
      c ≤ simplePairingProbability n (d n)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree (d n) ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H (d n) (k n) Q := by
  have hconfig_upper :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n (d n) (k n) (m n) / c)
        atTop (𝓝 0) := by
    simpa using hconfig.div_const c
  have htarget_lower : ∀ᶠ n : ℕ in atTop,
      0 ≤ (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
        ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
    filter_upwards [] with n
    exact div_nonneg (by positivity) (by exact_mod_cast (Nat.zero_le _))
  have htarget_upper : ∀ᶠ n : ℕ in atTop,
      (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
        ((simpleRegularGraphFinset n (d n)).card : ℝ) ≤
      configurationUniformBoundPairingRatio n (d n) (k n) (m n) / c := by
    filter_upwards [hpositive, hsimple] with n hn hprob
    have hratio :=
      configurationUniformBoundPairingRatio_div_simplePairingProbability_eq_graphRatio
        (n := n) (d := d n) (k := k n) (m := m n) (by
          have hgraphpos : 0 < (simpleRegularGraphFinset n (d n)).card :=
            hn
          have hcarrier :
              0 < Fintype.card (simpleRegularGraphCarrier n (d n)) := by
            rw [← simpleRegularGraphFinset_card]
            exact hgraphpos
          have hfac : 0 < (Nat.factorial (d n)) ^ n := by positivity
          have hpair :
              Fintype.card (simplePairingCarrier n (d n)) =
                Fintype.card (simpleRegularGraphCarrier n (d n)) *
                  (Nat.factorial (d n)) ^ n :=
            simplePairing_card_eq_graph_card_mul
          rw [hpair]
          exact Nat.mul_pos hcarrier hfac)
    calc
      (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
          ((simpleRegularGraphFinset n (d n)).card : ℝ) =
          configurationUniformBoundPairingRatio n (d n) (k n) (m n) /
            simplePairingProbability n (d n) := hratio.symm
      _ ≤ configurationUniformBoundPairingRatio n (d n) (k n) (m n) / c := by
        apply div_le_div_of_nonneg_left
        · unfold configurationUniformBoundPairingRatio
          exact div_nonneg (by positivity) (by positivity)
        · exact hc
        · exact hprob
  have hratio :
      Tendsto
        (fun n : ℕ =>
          (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
              simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
            ((simpleRegularGraphFinset n (d n)).card : ℝ))
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hconfig_upper htarget_lower htarget_upper
  exact eventually_exists_expanding_simple_regular_graph_of_uniform_bound_ratio_tendsto_zero
    d k m hN hd hk hsmall hpositive hratio

/-- The conditioning step without a lower bound on simplicity. In the growing-degree regime the
simplicity probability need not stay bounded away from `0`, and the hypothesis is instead that the
configuration mass *divided by* the simplicity probability tends to `0`. The exact fiber identity
turns this quotient into the graph-level ratio, giving the same conclusion as
`eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_tendsto_zero`. -/
theorem eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_div_simple_pairing_probability_tendsto_zero
    (d k m : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d n * m n ≤ n)
    (hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n (d n)).card)
    (hrelative :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n (d n) (k n) (m n) /
            simplePairingProbability n (d n))
        atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree (d n) ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H (d n) (k n) Q := by
  have hsimple_positive : ∀ᶠ n : ℕ in atTop,
      0 < Fintype.card (simplePairingCarrier n (d n)) := by
    filter_upwards [hpositive] with n hn
    have hgraph : 0 < Fintype.card (simpleRegularGraphCarrier n (d n)) := by
      rw [← simpleRegularGraphFinset_card]
      exact hn
    have hfactor : 0 < (Nat.factorial (d n)) ^ n := by
      positivity
    rw [simplePairing_card_eq_graph_card_mul]
    exact Nat.mul_pos hgraph hfactor
  have hratio :
      Tendsto
        (fun n : ℕ =>
          (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
              simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
            ((simpleRegularGraphFinset n (d n)).card : ℝ))
        atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        configurationUniformBoundPairingRatio n (d n) (k n) (m n) /
            simplePairingProbability n (d n) =
          (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
              simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
            ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
      filter_upwards [hsimple_positive] with n hn
      exact configurationUniformBoundPairingRatio_div_simplePairingProbability_eq_graphRatio
        (n := n) (d := d n) (k := k n) (m := m n) hn
    exact hrelative.congr' heq
  exact eventually_exists_expanding_simple_regular_graph_of_uniform_bound_ratio_tendsto_zero
    d k m hN hd hk hsmall hpositive hratio

/-- The conditioning step with the simplicity probability converging to a positive limit `p`: then
it is eventually at least `p / 2`, and the fixed-lower-bound version applies. -/
theorem eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_tendsto_zero_of_simple_pairing_probability_tendsto_pos
    (d k m : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d n * m n ≤ n)
    (hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n (d n)).card)
    (hconfig :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n (d n) (k n) (m n))
        atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p)
    (hsimple_limit :
      Tendsto (fun n : ℕ => simplePairingProbability n (d n)) atTop (𝓝 p)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree (d n) ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H (d n) (k n) Q := by
  have hhalf : 0 < p / 2 := by
    linarith
  have hsimple : ∀ᶠ n : ℕ in atTop,
      p / 2 ≤ simplePairingProbability n (d n) := by
    filter_upwards [hsimple_limit.eventually (Ioi_mem_nhds (by linarith : p / 2 < p))] with n hn
    exact le_of_lt hn
  exact eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_tendsto_zero
    d k m hN hd hk hsmall hpositive hconfig hhalf hsimple

/-- The conditioning step with the enumeration hypothesis in the paper's normalization:
`|G(n,d)| (d!)^n / (n d - 1)!!` tends to a positive limit `p`. Eventual parity of `n * d` turns this
into convergence of `simplePairingProbability`, and positivity of the limit gives that simple
`d`-regular graphs eventually exist. -/
theorem eventually_exists_expanding_simple_regular_graph_of_graph_enumeration_ratio_tendsto_pos
    (d k m : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d n * m n ≤ n)
    (hconfig :
      Tendsto
        (fun n : ℕ =>
          configurationUniformBoundPairingRatio n (d n) (k n) (m n))
        atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p)
    (henumeration :
      Tendsto
        (fun n : ℕ =>
          (((simpleRegularGraphFinset n (d n)).card : ℝ) *
              ((Nat.factorial (d n)) ^ n : ℝ)) /
            (Nat.doubleFactorial (n * d n - 1) : ℝ))
        atTop (𝓝 p)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree (d n) ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H (d n) (k n) Q := by
  have heq : ∀ᶠ n : ℕ in atTop,
      simplePairingProbability n (d n) =
        (((simpleRegularGraphFinset n (d n)).card : ℝ) *
            ((Nat.factorial (d n)) ^ n : ℝ)) /
          (Nat.doubleFactorial (n * d n - 1) : ℝ) := by
    filter_upwards [hN] with n hn
    exact simplePairingProbability_eq_graph_card_factorial_div_doubleFactorial hn
  have heq' : ∀ᶠ n : ℕ in atTop,
      (((simpleRegularGraphFinset n (d n)).card : ℝ) *
          ((Nat.factorial (d n)) ^ n : ℝ)) /
        (Nat.doubleFactorial (n * d n - 1) : ℝ) =
      simplePairingProbability n (d n) := by
    filter_upwards [heq] with n hn
    exact hn.symm
  have hsimple_limit :
      Tendsto (fun n : ℕ => simplePairingProbability n (d n)) atTop (𝓝 p) :=
    henumeration.congr' heq'
  have hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n (d n)).card := by
    have hratio_pos : ∀ᶠ n : ℕ in atTop,
        0 <
          (((simpleRegularGraphFinset n (d n)).card : ℝ) *
              ((Nat.factorial (d n)) ^ n : ℝ)) /
            (Nat.doubleFactorial (n * d n - 1) : ℝ) :=
      henumeration.eventually (Ioi_mem_nhds hp)
    filter_upwards [hratio_pos] with n hn
    have hden : (0 : ℝ) < (Nat.doubleFactorial (n * d n - 1) : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos (n * d n - 1)
    have hnum :
        0 <
          ((simpleRegularGraphFinset n (d n)).card : ℝ) *
            ((Nat.factorial (d n)) ^ n : ℝ) := by
      rcases (div_pos_iff.mp hn) with h | h
      · exact h.1
      · exfalso
        linarith
    have hfac : (0 : ℝ) < ((Nat.factorial (d n)) ^ n : ℝ) := by
      positivity
    have hgraph : (0 : ℝ) < (simpleRegularGraphFinset n (d n)).card := by
      rcases (mul_pos_iff.mp hnum) with h | h
      · exact h.1
      · exfalso
        linarith
    exact_mod_cast hgraph
  exact eventually_exists_expanding_simple_regular_graph_of_configuration_uniform_bound_pairing_ratio_tendsto_zero_of_simple_pairing_probability_tendsto_pos
    d k m hN hd hk hsmall hpositive hconfig hp hsimple_limit

end
end
end Games.FeigeKilian
