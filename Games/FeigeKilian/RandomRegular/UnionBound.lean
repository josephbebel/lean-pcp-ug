import Games.FeigeKilian.RandomRegular.FiberCancellation

/-!
# Feige–Kilian: the union bound over simple regular graphs

This file carries out the union bound of Section 5 of Feige–Kilian for random `d`-regular graphs
on `Fin n`. The simple `d`-regular graphs, a subtype in the configuration-model development, are
identified with a `Finset` of graphs (`simpleRegularGraphFinset`). For each vertex set `Q`, the
number of graphs with more than `k |Q| / 8` edges inside `Q` is bounded by a floor of the
configuration-model profile estimate; the maximum of these bounds over `|Q| ≤ m`
(`simpleGraphBadUniformBound`), times the number of such sets, is compared with the number of
graphs.

## Main results

* `exists_expanding_simple_regular_graph_of_configuration_uniform_bound`: a `d`-regular graph in
  which every set of at most `m` vertices satisfies `edgeExpansionAtLeast` exists once the union
  bound mass is smaller than the number of graphs.
* `eventually_exists_expanding_simple_regular_graph_of_uniform_bound_ratio_tendsto_zero`: the
  asymptotic form, when the ratio of the two tends to `0`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped Topology

/-- The simple `d`-regular graphs on `Fin n`, as a `Finset` of graphs. -/
def simpleRegularGraphFinset (n d : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.image (fun G : simpleRegularGraphCarrier n d => G.1)

theorem simpleRegularGraphFinset_card {n d : ℕ} :
    (simpleRegularGraphFinset n d).card = Fintype.card (simpleRegularGraphCarrier n d) := by
  unfold simpleRegularGraphFinset
  have hinj : Function.Injective
      (fun G : simpleRegularGraphCarrier n d => G.1) := by
    intro G H h
    exact Subtype.ext h
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- There is no simple `d`-regular graph on `n ≥ 1` vertices when `d ≥ n`, so an enumeration
statement for positive counts must exclude this degree range. -/
theorem simpleRegularGraphCarrier_card_eq_zero_of_positive_degree_overflow
    {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) :
    Fintype.card (simpleRegularGraphCarrier n d) = 0 := by
  have hempty : IsEmpty (simpleRegularGraphCarrier n d) := by
    constructor
    intro G
    let v : Fin n := ⟨0, hn⟩
    have hlt : G.1.degree v < n := by
      simpa using (SimpleGraph.degree_lt_card_verts (G := G.1) v)
    have hdeg : G.1.degree v = d := G.2.degree_eq v
    omega
  rw [Fintype.card_eq_zero_iff]
  exact hempty

theorem simpleRegularGraphFinset_isRegular {n d : ℕ} :
    ∀ G ∈ simpleRegularGraphFinset n d, G.IsRegularOfDegree d := by
  intro G hG
  rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
  exact H.2

theorem simpleRegularGraphFinset_badFilter_card_eq
    {n d k : ℕ} (Q : Finset (Fin n)) :
    ((simpleRegularGraphFinset n d).filter
      (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card =
      Fintype.card (simpleGraphBadCarrier n d k Q) := by
  unfold simpleRegularGraphFinset
  rw [Finset.filter_image]
  have hinj : Function.Injective
      (fun G : simpleRegularGraphCarrier n d => G.1) := by
    intro G H h
    exact Subtype.ext h
  rw [Finset.card_image_of_injective _ hinj]
  have hcard :
      Fintype.card {G : simpleRegularGraphCarrier n d //
          ¬ (8 * internalEdgeCount G.1 Q ≤ k * Q.card)} =
        (Finset.univ.filter
          (fun G : simpleRegularGraphCarrier n d =>
            ¬ (8 * internalEdgeCount G.1 Q ≤ k * Q.card))).card :=
    Fintype.card_subtype _
  exact hcard.symm

/-- For `n d` even and a fixed set `Q` with `|Q| d ≤ n d / 2`, `d |Q| ≤ n`, `d ≥ 4`, `k ≥ 16` and
`k |Q| / 8 + 1 ≤ |Q| d / 2`, the number of simple `d`-regular graphs with more than `k |Q| / 8` edges inside `Q` is at most the
floor of `2 * configurationPairingProfile (n d) (|Q| d) (k |Q| / 8 + 1) / (d!)^n`. This is the
rational fiber-cancellation estimate cast to `ℝ` and bounded by `Nat.floor`, since the union bound
works with natural cardinalities. -/
theorem simpleGraphBadFilter_card_le_floor_of_profile_bound_of_small_set
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2) :
    ((simpleRegularGraphFinset n d).filter
      (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card ≤
      Nat.floor (((2 * configurationPairingProfile (n * d) (Q.card * d)
        (k * Q.card / 8 + 1)) /
        (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ) := by
  rw [simpleRegularGraphFinset_badFilter_card_eq]
  apply Nat.le_floor
  have hrat :=
    simpleGraphBadCarrier_rat_card_le_two_mul_profile_div_factorial_of_small_set
      Q hN haHalf hd hk hsmall hstart
  exact_mod_cast hrat

/-- If `k |Q| / 8 + 1 > |Q| d / 2`, no `d`-regular graph has more than `k |Q| / 8` edges inside
`Q`, since `Q` spans at most `|Q| d / 2` edges. -/
theorem simpleGraphBadFilter_card_eq_zero_of_not_tail_start
    {n d k : ℕ} (Q : Finset (Fin n))
    (hnot : ¬ (k * Q.card / 8 + 1 ≤ (Q.card * d) / 2)) :
    ((simpleRegularGraphFinset n d).filter
      (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro G hG hbad
  apply hbad
  have hstart_le : (Q.card * d) / 2 ≤ k * Q.card / 8 := by
    omega
  have hreg := simpleRegularGraphFinset_isRegular (n := n) (d := d) G hG
  have hmax := internalEdgeCount_le_half_degree_card G d Q hreg
  have hE : internalEdgeCount G Q ≤ (Q.card * d) / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
    simpa [Nat.mul_comm] using hmax
  have hE' : internalEdgeCount G Q ≤ k * Q.card / 8 :=
    hE.trans hstart_le
  have hbad' := (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).1 hE'
  simpa [Nat.mul_comm] using hbad'

/-- The natural-number bound on the number of bad graphs for a set of size `q`: the floor of the
profile estimate of `simpleGraphBadFilter_card_le_floor_of_profile_bound_of_small_set` when
`k q / 8 + 1 ≤ q d / 2`, and `0` otherwise, where no bad graph exists. -/
def simpleGraphBadFloorBound (n d k q : ℕ) : ℕ :=
  if k * q / 8 + 1 ≤ q * d / 2 then
    Nat.floor (((2 * configurationPairingProfile (n * d) (q * d)
        (k * q / 8 + 1)) /
        (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ)
  else 0

/-- The uniform bound on the number of bad graphs over all sets of size at most `m`: the maximum
of `simpleGraphBadFloorBound n d k q` over `q ≤ m`. -/
def simpleGraphBadUniformBound (n d k m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup (simpleGraphBadFloorBound n d k)

theorem simpleGraphBadFilter_card_le_uniform_bound
    {n d k m : ℕ} (Q : Finset (Fin n))
    (hQ : Q.card ≤ m)
    (hN : 2 ∣ n * d)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n) :
    ((simpleRegularGraphFinset n d).filter
      (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card ≤
      simpleGraphBadUniformBound n d k m := by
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
    have hmem : Q.card ∈ Finset.range (m + 1) := by
      exact Finset.mem_range.mpr (by omega)
    have hsup :
        simpleGraphBadFloorBound n d k Q.card ≤
          simpleGraphBadUniformBound n d k m :=
      Finset.le_sup hmem
    calc
      ((simpleRegularGraphFinset n d).filter
          (fun G => ¬ (8 * internalEdgeCount G Q ≤ k * Q.card))).card ≤
          Nat.floor (((2 * configurationPairingProfile (n * d) (Q.card * d)
            (k * Q.card / 8 + 1)) /
            (((Nat.factorial d) ^ n : ℕ) : ℚ) : ℚ) : ℝ) := hfixed
      _ = simpleGraphBadFloorBound n d k Q.card := by
        simp [simpleGraphBadFloorBound, hstart]
      _ ≤ simpleGraphBadUniformBound n d k m := hsup
  · have hzero := simpleGraphBadFilter_card_eq_zero_of_not_tail_start Q hstart
    rw [hzero]
    exact Nat.zero_le _

/-- The configuration-model form of the union bound of Section 5: for `n d` even, `d ≥ 4`,
`k ≥ 16` and `d m ≤ n`, if `(∑_{j ≤ m} (n choose j)) * simpleGraphBadUniformBound n d k m` is
smaller than the number of simple `d`-regular graphs on `Fin n`, then some `d`-regular graph
satisfies `edgeExpansionAtLeast H d k Q` for every `Q` with `|Q| ≤ m`. The proof combines the
fixed-set estimate, the sum over all admissible `Q`, and extraction of a good graph. The strict
count comparison is a hypothesis: it is the numerical estimate supplied by the paper's
asymptotic regime. -/
theorem exists_expanding_simple_regular_graph_of_configuration_uniform_bound
    {n d k m : ℕ}
    (hN : 2 ∣ n * d)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * m ≤ n)
    (hcount :
      (∑ j ∈ Finset.range (m + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n d k m <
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
        simpleGraphBadUniformBound n d k m := by
    intro Q hQ
    exact simpleGraphBadFilter_card_le_uniform_bound Q hQ hN hd hk
      ((Nat.mul_le_mul_left d hQ).trans hsmall)
  have hbad :=
    bad_graph_count_lt_of_fixed_set_count_choose_sum
      graphs k m (simpleGraphBadUniformBound n d k m) hfixed (by
        simpa [graphs] using hcount)
  exact exists_expanding_regular_graph_of_bad_count_lt graphs d k m hreg hbad

/-- The asymptotic form of the union bound: if the union-bound mass divided by the number of
simple `d`-regular graphs tends to `0`, then eventually an expanding `d`-regular graph exists. The
strict count comparison of
`exists_expanding_simple_regular_graph_of_configuration_uniform_bound` is derived from the limit
at each large `n`. -/
theorem eventually_exists_expanding_simple_regular_graph_of_uniform_bound_ratio_tendsto_zero
    (d k m : ℕ → ℕ)
    (hN : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hk : ∀ᶠ n : ℕ in atTop, 16 ≤ k n)
    (hsmall : ∀ᶠ n : ℕ in atTop, d n * m n ≤ n)
    (hpositive : ∀ᶠ n : ℕ in atTop,
      0 < (simpleRegularGraphFinset n (d n)).card)
    (hratio :
      Tendsto
        (fun n : ℕ =>
          (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
              simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
            ((simpleRegularGraphFinset n (d n)).card : ℝ))
        atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ H : SimpleGraph (Fin n),
        H.IsRegularOfDegree (d n) ∧
          ∀ Q : Finset (Fin n), Q.card ≤ m n →
            edgeExpansionAtLeast H (d n) (k n) Q := by
  classical
  have hupper : ∀ᶠ n : ℕ in atTop,
      (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) /
        ((simpleRegularGraphFinset n (d n)).card : ℝ) < 1 := by
    filter_upwards [hratio.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    intro n hn
    simpa using hn
  filter_upwards [hN, hd, hk, hsmall, hpositive, hupper] with
    n hnN hdn hkn hsmalln hnpos hnupper
  have hden : (0 : ℝ) < ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
    exact_mod_cast hnpos
  have hcountreal :
      (((∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) : ℕ) : ℝ) <
        ((simpleRegularGraphFinset n (d n)).card : ℝ) := by
    have hcountreal' := (div_lt_iff₀ hden).mp hnupper
    simpa only [one_mul] using hcountreal'
  have hcount :
      (∑ j ∈ Finset.range (m n + 1), Nat.choose n j) *
          simpleGraphBadUniformBound n (d n) (k n) (m n) <
        (simpleRegularGraphFinset n (d n)).card := by
    exact_mod_cast hcountreal
  exact exists_expanding_simple_regular_graph_of_configuration_uniform_bound
    hnN hdn hkn hsmalln hcount

end
end
end Games.FeigeKilian
