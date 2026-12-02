import Games.FeigeKilian.RandomRegular.Transfer
import Games.FeigeKilian.RandomRegular.UnionBound
import Games.FeigeKilian.RandomRegular.ProfileProbability

/-!
# Feige–Kilian: the weighted fixed-set union bound

The uniform bound `simpleGraphBadUniformBound` takes a maximum over all set sizes, which is too
coarse for the random-regular-graph argument of Feige–Kilian: the fixed-set estimate depends
essentially on `|Q|`. This file keeps that dependence through the union over vertex sets `Q`
(`simpleGraphBadWeightedBound`), bounds the resulting configuration-model mass by a sum of profile
probabilities grouped by `|Q|`, and proves the corresponding finite and asymptotic existence
theorems for `d`-regular graphs in which every set of at most `m` vertices satisfies
`edgeExpansionAtLeast`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The weighted bad-graph bound: the sum, over all vertex sets `Q ⊆ Fin n` with `|Q| ≤ m`, of the
fixed-size bound `simpleGraphBadFloorBound n d k |Q|`. -/
def simpleGraphBadWeightedBound (n d k m : ℕ) : ℕ :=
  ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun Q => Q.card ≤ m),
    simpleGraphBadFloorBound n d k Q.card

/-- The configuration-model mass of the weighted bound: `simpleGraphBadWeightedBound n d k m`
times the `(d!)^n` port assignments of each graph, divided by the number of pairings of the
`n * d` ports. -/
def configurationWeightedBoundPairingRatio (n d k m : ℕ) : ℝ :=
  (((simpleGraphBadWeightedBound n d k m) * (Nat.factorial d) ^ n : ℕ) : ℝ) /
    (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)

/-- For `n d` even, the weighted configuration mass is at most
`∑_{|Q| ≤ m} 2 * configurationPairingProfileProbability (n d) (|Q| d) (k |Q| / 8 + 1)`, the
`Q`-dependent profile sum to which the paper's asymptotic estimate is applied. -/
theorem configurationWeightedBoundPairingRatio_le_profileProbability_sum
    {n d k m : ℕ} (hN : 2 ∣ n * d) :
    configurationWeightedBoundPairingRatio n d k m ≤
      ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun Q => Q.card ≤ m),
        2 * configurationPairingProfileProbability
          (n * d) (Q.card * d) (k * Q.card / 8 + 1) := by
  let U : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun Q => Q.card ≤ m)
  have hP : (0 : ℝ) <
      Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    have hQ : (0 : ℚ) <
        Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
      rw [finitePairingOn_product_card_cast_eq_internalPairingFactor hN]
      positivity
    exact_mod_cast hQ
  have hsum :
      ∑ Q ∈ U,
          (((simpleGraphBadFloorBound n d k Q.card : ℕ) : ℝ) *
              ((Nat.factorial d) ^ n : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ∑ Q ∈ U,
          2 * configurationPairingProfileProbability
            (n * d) (Q.card * d) (k * Q.card / 8 + 1) := by
    apply Finset.sum_le_sum
    intro Q hQ
    exact simpleGraphBadFloorBound_fiber_div_pairingTotal_le_profileProbability
      (n := n) (d := d) (k := k) (q := Q.card) hN
  have hsource :
      configurationWeightedBoundPairingRatio n d k m =
        ∑ Q ∈ U,
          (((simpleGraphBadFloorBound n d k Q.card : ℕ) : ℝ) *
              ((Nat.factorial d) ^ n : ℝ)) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    unfold configurationWeightedBoundPairingRatio simpleGraphBadWeightedBound
    dsimp [U]
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro Q hQ
    norm_num
  rw [hsource]
  exact hsum

/-- The profile sum over vertex sets, regrouped by size: each size `q ≤ m` contributes
`choose n q` copies of the same term. This is the paper's grouping of the union bound by `|Q|`. -/
theorem feigeKilian_profile_probability_sum_by_card
    (n d k m : ℕ) :
    ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun Q => Q.card ≤ m),
      2 * configurationPairingProfileProbability
        (n * d) (Q.card * d) (k * Q.card / 8 + 1) =
      ∑ q ∈ Finset.range (m + 1),
        (Nat.choose n q : ℝ) *
          (2 * configurationPairingProfileProbability
            (n * d) (q * d) (k * q / 8 + 1)) := by
  have hfiber := Finset.sum_fiberwise_eq_sum_filter
    (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (m + 1))
    (g := fun Q : Finset (Fin n) => Q.card)
    (f := fun q : Finset (Fin n) =>
      2 * configurationPairingProfileProbability
        (n * d) (q.card * d) (k * q.card / 8 + 1))
  have hfilter :
      (Finset.univ : Finset (Finset (Fin n))).filter
          (fun Q => Q.card ≤ m) =
        (Finset.univ : Finset (Finset (Fin n))).filter
          (fun Q => Q.card ∈ Finset.range (m + 1)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Nat.lt_succ_iff]
  rw [hfilter]
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  change
    (∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun Q => Q.card = q),
      2 * configurationPairingProfileProbability
        (n * d) (Q.card * d) (k * Q.card / 8 + 1)) =
      (Nat.choose n q : ℝ) *
        (2 * configurationPairingProfileProbability
          (n * d) (q * d) (k * q / 8 + 1))
  have hconst :
      (∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun Q => Q.card = q),
        2 * configurationPairingProfileProbability
          (n * d) (Q.card * d) (k * Q.card / 8 + 1)) =
        ∑ Q ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun Q => Q.card = q),
          2 * configurationPairingProfileProbability
            (n * d) (q * d) (k * q / 8 + 1) := by
    apply Finset.sum_congr rfl
    intro Q hQ
    have hcard := (Finset.mem_filter.mp hQ).2
    rw [hcard]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun Q => Q.card = q)).card = Nat.choose n q := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_fin] using
      (Fintype.card_finset_len (α := Fin n) q)
  rw [hcard]

/-- The exact conditioning identity for the weighted mass: divided by the simplicity probability,
it equals `simpleGraphBadWeightedBound n d k m` divided by the number of simple `d`-regular graphs
on `Fin n`. -/
theorem configurationWeightedBoundPairingRatio_div_simplePairingProbability_eq_graphRatio
    {n d k m : ℕ}
    (hpositive : 0 < Fintype.card (simplePairingCarrier n d)) :
    configurationWeightedBoundPairingRatio n d k m /
        simplePairingProbability n d =
      (simpleGraphBadWeightedBound n d k m : ℝ) /
        ((simpleRegularGraphFinset n d).card : ℝ) := by
  let A : ℕ := simpleGraphBadWeightedBound n d k m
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
  dsimp [configurationWeightedBoundPairingRatio, simplePairingProbability]
  rw [hgraphcard]
  dsimp [A, F, G, S, P]
  rw [hSreal]
  push_cast
  field_simp [ne_of_gt hcarrier, ne_of_gt hpairing]
  rw [hGcast, hFcast]
  ring

/-- For `n d` even, `d ≥ 4`, `k ≥ 16` and `d |Q| ≤ n`, the number of simple `d`-regular graphs
with more than `k |Q| / 8` edges inside `Q` is at most `simpleGraphBadFloorBound n d k |Q|`
(including the case where this bound is `0`). -/
theorem simpleGraphBadFilter_card_le_floor_bound
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n) :
    ((simpleRegularGraphFinset n d).filter
      (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card ≤
      simpleGraphBadFloorBound n d k Q.card := by
  by_cases hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2
  · have hhalf : Q.card * d ≤ (n * d) / 2 := by
      have hsmall' : Q.card * d ≤ n := by
        simpa [Nat.mul_comm] using hsmall
      have hdeg2 : 2 * n ≤ n * d := by
        have h := Nat.mul_le_mul_left n (show 2 ≤ d by omega)
        simpa [Nat.mul_comm] using h
      obtain ⟨r, hr⟩ := hN
      rw [hr] at hdeg2 ⊢
      omega
    have hfixed :=
      simpleGraphBadFilter_card_le_floor_of_profile_bound_of_small_set
        Q hN hhalf hd hk hsmall hstart
    simpa [simpleGraphBadFloorBound, hstart] using hfixed
  · have hzero := simpleGraphBadFilter_card_eq_zero_of_not_tail_start Q hstart
    rw [hzero]
    exact Nat.zero_le _

/-- A finite union bound with a set-dependent estimate: if for each `Q` with `|Q| ≤ m` at most
`b Q` graphs of `graphs` have more than `k |Q| / 8` edges inside `Q`, and `∑_{|Q| ≤ m} b Q` is
smaller than the number of graphs, then the graphs that are bad for some such `Q` are fewer than
all of `graphs`. -/
theorem bad_graph_count_lt_of_fixed_set_count_weighted
    {V : Type*} [Fintype V] [DecidableEq V]
    (graphs : Finset (SimpleGraph V)) (k m : ℕ)
    (b : Finset V → ℕ)
    (hfixed : ∀ Q : Finset V, Q.card ≤ m →
      (graphs.filter (fun H =>
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card ≤ b Q)
    (hcount :
      ∑ Q ∈ (Finset.univ : Finset (Finset V)).filter (fun Q => Q.card ≤ m),
        b Q < graphs.card) :
    (graphs.filter (fun H =>
      ∃ Q : Finset V, Q.card ≤ m ∧
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card < graphs.card := by
  let admissible : Finset (Finset V) :=
    Finset.univ.filter (fun Q : Finset V => Q.card ≤ m)
  let badAt : Finset V → Finset (SimpleGraph V) := fun Q =>
    graphs.filter (fun H => ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))
  let bad : Finset (SimpleGraph V) := graphs.filter (fun H =>
    ∃ Q : Finset V, Q.card ≤ m ∧
      ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))
  let union : Finset (SimpleGraph V) := admissible.biUnion badAt
  have hsubset : bad ⊆ union := by
    intro H hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨Q, hQ, hbad⟩
    rw [Finset.mem_biUnion]
    refine ⟨Q, ?_, ?_⟩
    · simp [admissible, hQ]
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1, hbad⟩
  have hunion : union.card ≤ ∑ Q ∈ admissible, (badAt Q).card := by
    change (admissible.biUnion badAt).card ≤ _
    exact Finset.card_biUnion_le
  have hfixed' :
      ∑ Q ∈ admissible, (badAt Q).card ≤ ∑ Q ∈ admissible, b Q := by
    apply Finset.sum_le_sum
    intro Q hQ
    exact hfixed Q (Finset.mem_filter.mp hQ).2
  have hcount' : ∑ Q ∈ admissible, b Q < graphs.card := by
    simpa [admissible] using hcount
  have hbad : bad.card < graphs.card :=
    lt_of_le_of_lt
      ((Finset.card_le_card hsubset).trans (hunion.trans hfixed'))
      hcount'
  simpa [bad] using hbad

/-- The finite union bound of Section 5 with the weighted bound: for `n d` even, `d ≥ 4`, `k ≥ 16`
and `d m ≤ n`, if `simpleGraphBadWeightedBound n d k m` is smaller than the number of simple
`d`-regular graphs on `Fin n`, then some `d`-regular graph satisfies `edgeExpansionAtLeast H d k Q`
for every `Q` with `|Q| ≤ m`. -/
theorem exists_expanding_regular_graph_of_configuration_weighted_bound
    {n d k m : ℕ}
    (hN : 2 ∣ n * d)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * m ≤ n)
    (hcount :
      simpleGraphBadWeightedBound n d k m <
        (simpleRegularGraphFinset n d).card) :
    ∃ H : SimpleGraph (Fin n),
      H.IsRegularOfDegree d ∧
        ∀ Q : Finset (Fin n), Q.card ≤ m →
          edgeExpansionAtLeast H d k Q := by
  let graphs := simpleRegularGraphFinset n d
  have hreg : ∀ H ∈ graphs, H.IsRegularOfDegree d :=
    simpleRegularGraphFinset_isRegular
  have hfixed : ∀ Q : Finset (Fin n), Q.card ≤ m →
      (graphs.filter (fun H =>
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card ≤
        simpleGraphBadFloorBound n d k Q.card := by
    intro Q hQ
    exact simpleGraphBadFilter_card_le_floor_bound Q hN hd hk
      ((Nat.mul_le_mul_left d hQ).trans hsmall)
  have hbad :=
    bad_graph_count_lt_of_fixed_set_count_weighted
      graphs k m (fun Q => simpleGraphBadFloorBound n d k Q.card) hfixed (by
        simpa [graphs, simpleGraphBadWeightedBound] using hcount)
  exact exists_expanding_regular_graph_of_bad_count_lt graphs d k m hreg hbad

/-- The asymptotic form with the weighted bound: if the weighted configuration mass tends to `0`
and the simplicity probability is eventually at least a constant `c > 0`, then eventually an
expanding `d`-regular graph exists. The graph-level ratio is squeezed between `0` and the
configuration mass divided by `c`, using the exact conditioning identity. -/
theorem eventually_exists_expanding_regular_graph_of_configuration_weighted_bound_ratio_tendsto_zero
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
          configurationWeightedBoundPairingRatio n (d n) (k n) (m n))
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
          configurationWeightedBoundPairingRatio n (d n) (k n) (m n) / c)
        atTop (𝓝 0) := by
    simpa using hconfig.div_const c
  have htarget_lower : ∀ᶠ n : ℕ in atTop,
      0 ≤ (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) /
        ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
    filter_upwards [] with n
    exact div_nonneg (by positivity) (by exact_mod_cast (Nat.zero_le _))
  have htarget_upper : ∀ᶠ n : ℕ in atTop,
      (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) /
          ((simpleRegularGraphFinset n (d n)).card : ℝ) ≤
        configurationWeightedBoundPairingRatio n (d n) (k n) (m n) / c := by
    filter_upwards [hpositive, hsimple] with n hn hprob
    have hratio :=
      configurationWeightedBoundPairingRatio_div_simplePairingProbability_eq_graphRatio
        (n := n) (d := d n) (k := k n) (m := m n) (by
          have hgraphpos : 0 < (simpleRegularGraphFinset n (d n)).card := hn
          have hcarrier :
              0 < Fintype.card (simpleRegularGraphCarrier n (d n)) := by
            rw [← simpleRegularGraphFinset_card]
            exact hgraphpos
          have hfac : 0 < (Nat.factorial (d n)) ^ n := by positivity
          rw [simplePairing_card_eq_graph_card_mul]
          exact Nat.mul_pos hcarrier hfac)
    calc
      (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) /
          ((simpleRegularGraphFinset n (d n)).card : ℝ) =
          configurationWeightedBoundPairingRatio n (d n) (k n) (m n) /
            simplePairingProbability n (d n) := hratio.symm
      _ ≤ configurationWeightedBoundPairingRatio n (d n) (k n) (m n) / c := by
        apply div_le_div_of_nonneg_left
        · unfold configurationWeightedBoundPairingRatio
          exact div_nonneg (by positivity) (by positivity)
        · exact hc
        · exact hprob
  have hratio_graph :
      Tendsto
        (fun n : ℕ =>
          (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) /
            ((simpleRegularGraphFinset n (d n)).card : ℝ))
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hconfig_upper htarget_lower htarget_upper
  have hupper : ∀ᶠ n : ℕ in atTop,
      (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) /
          ((simpleRegularGraphFinset n (d n)).card : ℝ) < 1 :=
    hratio_graph.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hN, hd, hk, hsmall, hpositive, hupper] with
    n hnN hdn hkn hsmalln hposn huppern
  have hgraphden : (0 : ℝ) <
      (simpleRegularGraphFinset n (d n)).card := by
    exact_mod_cast hposn
  have hcount_real :
      (simpleGraphBadWeightedBound n (d n) (k n) (m n) : ℝ) <
        ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
    have h := (div_lt_iff₀ hgraphden).mp huppern
    simpa using h
  have hcount :
      simpleGraphBadWeightedBound n (d n) (k n) (m n) <
        (simpleRegularGraphFinset n (d n)).card := by
    exact_mod_cast hcount_real
  exact exists_expanding_regular_graph_of_configuration_weighted_bound
    hnN hdn hkn hsmalln hcount

end
end
end Games.FeigeKilian
