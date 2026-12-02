import Games.FeigeKilian.McKayWormald.P1.UniformWeightedError
import Games.FeigeKilian.McKayWormald.Lemma35.CapacityNonemptiness
import Games.FeigeKilian.McKayWormald.P1.ErrorScale

/-!
# McKay--Wormald: the residual-capacity square in the cross-degree `P₁` sum

The `P₁` count in Lemma 4.4 of McKay--Wormald keeps the residual degree `d - 2 deg_D(w)` at the
endpoint opposite the selected double-link endpoint. Writing the sum over valid ordered pairs as
the sum over all ordered pairs minus the invalid ones (diagonal pairs and `D`-edges), the second
factor of the unrestricted sum is the square of the residual capacity profile. This file

* expresses that square through the double-link factorial moment
  `F_D = ∑ᵥ deg_D(v) (deg_D(v) - 1)`, pointwise and weighted by class fibres;
* bounds the invalid part `mckayWormaldP1_crossWeightedDInvalid`;
* writes the class-level cross-degree sum as a baseline plus a signed defect, and bounds the
  normalized defect by `3072 δ / n² + 104 d / n²` given an averaged factorial-moment bound;
* deduces a lower bound for the normalized four-branch `P₁` aggregate;
* compares the baseline with the regular value `(d - 1)(d - 2) / (n d)` up to
  `O(1/n + δ/n²)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Under the capacity condition `2 deg_D(v) ≤ d`, the residual-capacity square
`∑ᵥ (d - 2 deg_D(v))²` equals `n d² - 8 |E(D)| d + 4 F_D + 8 |E(D)|`, where `F_D` is the
double-link factorial moment. -/
theorem mckayWormaldP1_residualCapacitySquare_eq_factorialMoment
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcap : ∀ v : Fin n, 2 * D.degree v ≤ d) :
    ∑ v : Fin n, (((d - 2 * D.degree v : ℕ) : ℝ) ^ 2) =
      (n : ℝ) * (d : ℝ) ^ 2 -
        8 * (D.edgeFinset.card : ℝ) * (d : ℝ) +
        4 * ∑ v : Fin n,
          ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
        8 * (D.edgeFinset.card : ℝ) := by
  have hpoint (v : Fin n) :
      (((d - 2 * D.degree v : ℕ) : ℝ) ^ 2) =
        (d : ℝ) ^ 2 -
          4 * (d : ℝ) * (D.degree v : ℝ) +
          4 * ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
          4 * (D.degree v : ℝ) := by
    have hcapv := hcap v
    have hsub : ((d - 2 * D.degree v : ℕ) : ℝ) =
        (d : ℝ) - 2 * (D.degree v : ℝ) := by
      rw [Nat.cast_sub hcapv]
      norm_num
    have hfac : ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) =
        (D.degree v : ℝ) * ((D.degree v : ℝ) - 1) := by
      by_cases hv : D.degree v = 0
      · simp [hv]
      · have hvpos : 1 ≤ D.degree v := Nat.one_le_iff_ne_zero.mpr hv
        rw [Nat.cast_mul, Nat.cast_sub hvpos]
        norm_num
    rw [hsub, hfac]
    ring
  have hsum :
      (∑ v : Fin n,
          ((d : ℝ) ^ 2 - 4 * (d : ℝ) * (D.degree v : ℝ) +
            4 * ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
            4 * (D.degree v : ℝ))) =
        (∑ _v : Fin n, (d : ℝ) ^ 2) -
          4 * (d : ℝ) * ∑ v : Fin n, (D.degree v : ℝ) +
          4 * ∑ v : Fin n,
            ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
          4 * ∑ v : Fin n, (D.degree v : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
  calc
    ∑ v : Fin n, (((d - 2 * D.degree v : ℕ) : ℝ) ^ 2) =
        ∑ v : Fin n,
          ((d : ℝ) ^ 2 - 4 * (d : ℝ) * (D.degree v : ℝ) +
            4 * ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
            4 * (D.degree v : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hpoint v
    _ = _ := hsum
    _ = (n : ℝ) * (d : ℝ) ^ 2 -
          4 * (d : ℝ) * ∑ v : Fin n, (D.degree v : ℝ) +
          4 * ∑ v : Fin n,
            ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
          4 * ∑ v : Fin n, (D.degree v : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      have hdeg := D.sum_degrees_eq_twice_card_edges
      have hdegR : ∑ v : Fin n, (D.degree v : ℝ) =
          2 * (D.edgeFinset.card : ℝ) := by
        exact_mod_cast hdeg
      nlinarith

/-- The residual-capacity square identity weighted by the double-link fibres of a class with no
loops and no triple links. Graphs with an empty fibre contribute zero, and a nonempty fibre forces
the capacity condition, so no pointwise hypothesis on `D` is needed. -/
theorem mckayWormaldP1_crossWeightedClassSum_residualCapacitySquare_eq_factorialMoment
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0) :
    ∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ∑ v : Fin n, (((d - 2 * D.degree v : ℕ) : ℝ) ^ 2) =
      ∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((n : ℝ) * (d : ℝ) ^ 2 -
            8 * (D.edgeFinset.card : ℝ) * (d : ℝ) +
        4 * ∑ v : Fin n,
              ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
            8 * (D.edgeFinset.card : ℝ)) := by
  apply Finset.sum_congr rfl
  intro D hD
  by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
  · simp [hzero]
  · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
      Nat.pos_of_ne_zero hzero
    rw [mckayWormaldP1_residualCapacitySquare_eq_factorialMoment D
      (mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
        i D hiell hit hpos)]

/-- The invalid part of the cross-degree sum for `D`: the sum over ordered pairs `(x, y)` that are
diagonal or `D`-edges of `deg_D(x) (d - 2 deg_D(y))` times
`(d - 2 deg_D(x)) (d - 2 deg_D(y)) / (n d - 4 |E(D)|)`, with truncated subtraction in the
capacities. -/
noncomputable def mckayWormaldP1_crossWeightedDInvalid
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ e ∈ Finset.univ.filter
      (fun e : Fin n × Fin n =>
        ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
      (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
        ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
          ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
          ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))

/-- The invalid part of the cross-degree sum is nonnegative and at most
`d³ (F_D + 4 |E(D)|)`: the diagonal pairs cost at most `2 |E(D)| d³` and the ordered `D`-edges at
most `d³ (F_D + 2 |E(D)|)`. Truncated residual capacities suffice, so no capacity hypothesis is
needed. -/
theorem mckayWormaldP1_crossWeightedDInvalid_nonneg_le
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hden : 0 < ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)) :
    0 ≤ mckayWormaldP1_crossWeightedDInvalid (d := d) D ∧
      mckayWormaldP1_crossWeightedDInvalid (d := d) D ≤
        (d : ℝ) ^ 3 *
          ((∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) +
            4 * (D.edgeFinset.card : ℝ)) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let F : ℝ := ∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)
  have hspos : 0 < s := by
    dsimp [s]
    exact hden
  have hsone : (1 : ℝ) ≤ s := by
    have hsN : 0 < n * d - 4 * D.edgeFinset.card := by
      exact_mod_cast hden
    have hsN' : 1 ≤ n * d - 4 * D.edgeFinset.card := by omega
    dsimp [s]
    exact_mod_cast hsN'
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hr0 (v : Fin n) : 0 ≤ r v := by
    dsimp [r]
    positivity
  have ha0 (v : Fin n) : 0 ≤ a v := by
    dsimp [a]
    positivity
  have had (v : Fin n) : a v ≤ (d : ℝ) := by
    dsimp [a]
    exact_mod_cast Nat.sub_le d (2 * D.degree v)
  have hsq (v w : Fin n) :
      a v * a w ≤ (d : ℝ) ^ 2 := by
    calc
      a v * a w ≤ (d : ℝ) * a w :=
        mul_le_mul_of_nonneg_right (had v) (ha0 w)
      _ ≤ (d : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left (had w) hd0
      _ = (d : ℝ) ^ 2 := by ring
  have hsqdiv (v w : Fin n) :
      a v * a w / s ≤ (d : ℝ) ^ 2 := by
    apply (div_le_iff₀ hspos).2
    have hdsqscale :
        (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * s := by
      calc
        (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := by ring
        _ ≤ (d : ℝ) ^ 2 * s :=
          mul_le_mul_of_nonneg_left hsone (sq_nonneg _)
    exact (hsq v w).trans hdsqscale
  have hdegree : ∑ v : Fin n, r v = 2 * (D.edgeFinset.card : ℝ) := by
    dsimp [r]
    exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have hfactorial_point (v : Fin n) :
      r v ^ 2 = ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) + r v := by
    dsimp [r]
    by_cases hv : D.degree v = 0
    · simp [hv]
    · have hvpos : 1 ≤ D.degree v := Nat.one_le_iff_ne_zero.mpr hv
      rw [Nat.cast_mul, Nat.cast_sub hvpos]
      norm_num
      ring
  have hdegreeSq :
      ∑ v : Fin n, r v ^ 2 = F + 2 * (D.edgeFinset.card : ℝ) := by
    calc
      ∑ v : Fin n, r v ^ 2 =
          ∑ v : Fin n,
            (((D.degree v * (D.degree v - 1) : ℕ) : ℝ) + r v) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hfactorial_point v
      _ = F + ∑ v : Fin n, r v := by
        dsimp [F]
        rw [Finset.sum_add_distrib]
      _ = F + 2 * (D.edgeFinset.card : ℝ) := by rw [hdegree]
  have hsumra :
      ∑ v : Fin n, r v * a v ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by
    calc
      ∑ v : Fin n, r v * a v ≤ ∑ v : Fin n, r v * (d : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact mul_le_mul_of_nonneg_left (had v) (hr0 v)
      _ = (∑ v : Fin n, r v) * (d : ℝ) := by
        rw [Finset.sum_mul]
      _ = 2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by rw [hdegree]
  have hdiag_term_nonneg (v : Fin n) :
      0 ≤ (r v * a v) * ((a v * a v) / s) :=
    mul_nonneg (mul_nonneg (hr0 v) (ha0 v))
      (div_nonneg (mul_nonneg (ha0 v) (ha0 v)) (le_of_lt hspos))
  have hdiag_term_upper (v : Fin n) :
      (r v * a v) * ((a v * a v) / s) ≤
        (r v * a v) * (d : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (hsqdiv v v)
      (mul_nonneg (hr0 v) (ha0 v))
  have hdiag_upper :
      (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 := by
    calc
      ∑ v : Fin n, (r v * a v) * ((a v * a v) / s) ≤
          ∑ v : Fin n, (r v * a v) * (d : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hdiag_term_upper v
      _ = (∑ v : Fin n, r v * a v) * (d : ℝ) ^ 2 := by
        rw [Finset.sum_mul]
      _ ≤ (2 * (D.edgeFinset.card : ℝ) * (d : ℝ)) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsumra (sq_nonneg _)
      _ = 2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 := by ring
  have hedge_core (v w : Fin n) :
      a w * ((a v * a w) / s) ≤ (d : ℝ) ^ 3 := by
    calc
      a w * ((a v * a w) / s) ≤ a w * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsqdiv v w) (ha0 w)
      _ ≤ (d : ℝ) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (had w) (sq_nonneg _)
      _ = (d : ℝ) ^ 3 := by ring
  have hedge_term_nonneg (v w : Fin n) :
      0 ≤ (r v * a w) * ((a v * a w) / s) :=
    mul_nonneg (mul_nonneg (hr0 v) (ha0 w))
      (div_nonneg (mul_nonneg (ha0 v) (ha0 w)) (le_of_lt hspos))
  have hedge_term_upper (v w : Fin n) :
      (r v * a w) * ((a v * a w) / s) ≤ r v * (d : ℝ) ^ 3 := by
    calc
      (r v * a w) * ((a v * a w) / s) =
          r v * (a w * ((a v * a w) / s)) := by ring
      _ ≤ r v * (d : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (hedge_core v w) (hr0 v)
  have hedge_upper :
      (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
        (r v * a w) * ((a v * a w) / s)) ≤
        (d : ℝ) ^ 3 * (F + 2 * (D.edgeFinset.card : ℝ)) := by
    calc
      (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
          (r v * a w) * ((a v * a w) / s)) ≤
          ∑ v : Fin n, ∑ w ∈ D.neighborFinset v, r v * (d : ℝ) ^ 3 := by
        apply Finset.sum_le_sum
        intro v hv
        apply Finset.sum_le_sum
        intro w hw
        exact hedge_term_upper v w
      _ = (d : ℝ) ^ 3 * ∑ v : Fin n, r v ^ 2 := by
        calc
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v, r v * (d : ℝ) ^ 3) =
              ∑ v : Fin n, (r v * (d : ℝ) ^ 3) *
                (D.neighborFinset v).card := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          _ = (d : ℝ) ^ 3 * ∑ v : Fin n, r v ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            rw [SimpleGraph.card_neighborFinset_eq_degree D v]
            dsimp [r]
            ring
      _ = (d : ℝ) ^ 3 * (F + 2 * (D.edgeFinset.card : ℝ)) := by rw [hdegreeSq]
  have hdecomp :
      mckayWormaldP1_crossWeightedDInvalid (d := d) D =
        (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) +
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
            (r v * a w) * ((a v * a w) / s)) := by
    unfold mckayWormaldP1_crossWeightedDInvalid
    rw [mckayWormaldDSwitchingForwardP1_crossWeightedD_invalid_eq_diagonal_add_Dedge,
      mckayWormaldDSwitchingForwardP1_crossWeightedD_diagonal_eq_vertexSum,
      mckayWormaldDSwitchingForwardP1_crossWeightedD_Dedge_eq_neighborSum]
    dsimp [r, a, s]
    simp only [Nat.cast_mul]
  have hnonneg : 0 ≤ mckayWormaldP1_crossWeightedDInvalid (d := d) D := by
    rw [hdecomp]
    exact add_nonneg
      (Finset.sum_nonneg (by
        intro v hv
        exact hdiag_term_nonneg v))
      (Finset.sum_nonneg (by
        intro v hv
        exact Finset.sum_nonneg (by
          intro w hw
          exact hedge_term_nonneg v w)))
  have hupper :
      mckayWormaldP1_crossWeightedDInvalid (d := d) D ≤
        (d : ℝ) ^ 3 * (F + 4 * (D.edgeFinset.card : ℝ)) := by
    rw [hdecomp]
    calc
      (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) +
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
            (r v * a w) * ((a v * a w) / s)) ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 +
          (d : ℝ) ^ 3 * (F + 2 * (D.edgeFinset.card : ℝ)) :=
        add_le_add hdiag_upper hedge_upper
      _ ≤ (d : ℝ) ^ 3 * (F + 4 * (D.edgeFinset.card : ℝ)) := by
        nlinarith [show 0 ≤ (d : ℝ) ^ 3 by positivity,
          show 0 ≤ F by
            dsimp [F]
            positivity]
  constructor
  · exact hnonneg
  · simpa [F] using hupper

/-- The invalid part of the cross-degree sum is at most `d³ (F_D + 4 |E(D)|) / (n d - 4 |E(D)|)`,
keeping the residual denominator. -/
theorem mckayWormaldP1_crossWeightedDInvalid_le_with_residual_denominator
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hden : 0 < ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)) :
    mckayWormaldP1_crossWeightedDInvalid (d := d) D ≤
      (d : ℝ) ^ 3 *
        ((∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) +
          4 * (D.edgeFinset.card : ℝ)) /
        ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let F : ℝ := ∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)
  have hspos : 0 < s := by
    dsimp [s]
    exact hden
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hr0 (v : Fin n) : 0 ≤ r v := by
    dsimp [r]
    positivity
  have ha0 (v : Fin n) : 0 ≤ a v := by
    dsimp [a]
    positivity
  have had (v : Fin n) : a v ≤ (d : ℝ) := by
    dsimp [a]
    exact_mod_cast Nat.sub_le d (2 * D.degree v)
  have hsq (v w : Fin n) :
      a v * a w ≤ (d : ℝ) ^ 2 := by
    calc
      a v * a w ≤ (d : ℝ) * a w :=
        mul_le_mul_of_nonneg_right (had v) (ha0 w)
      _ ≤ (d : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left (had w) hd0
      _ = (d : ℝ) ^ 2 := by ring
  have hdegree : ∑ v : Fin n, r v = 2 * (D.edgeFinset.card : ℝ) := by
    dsimp [r]
    exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have hfactorial_point (v : Fin n) :
      r v ^ 2 = ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) + r v := by
    dsimp [r]
    by_cases hv : D.degree v = 0
    · simp [hv]
    · have hvpos : 1 ≤ D.degree v := Nat.one_le_iff_ne_zero.mpr hv
      rw [Nat.cast_mul, Nat.cast_sub hvpos]
      norm_num
      ring
  have hdegreeSq :
      ∑ v : Fin n, r v ^ 2 = F + 2 * (D.edgeFinset.card : ℝ) := by
    calc
      ∑ v : Fin n, r v ^ 2 =
          ∑ v : Fin n,
            (((D.degree v * (D.degree v - 1) : ℕ) : ℝ) + r v) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hfactorial_point v
      _ = F + ∑ v : Fin n, r v := by
        dsimp [F]
        rw [Finset.sum_add_distrib]
      _ = F + 2 * (D.edgeFinset.card : ℝ) := by rw [hdegree]
  have hsumra :
      ∑ v : Fin n, r v * a v ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by
    calc
      ∑ v : Fin n, r v * a v ≤ ∑ v : Fin n, r v * (d : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact mul_le_mul_of_nonneg_left (had v) (hr0 v)
      _ = (∑ v : Fin n, r v) * (d : ℝ) := by
        rw [Finset.sum_mul]
      _ = 2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by rw [hdegree]
  have hdiag_term_upper (v : Fin n) :
      (r v * a v) * ((a v * a v) / s) ≤
        (r v * a v) * ((d : ℝ) ^ 2 / s) := by
    apply mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hsq v v) hspos.le)
    exact mul_nonneg (hr0 v) (ha0 v)
  have hdiag_upper :
      (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 / s := by
    calc
      ∑ v : Fin n, (r v * a v) * ((a v * a v) / s) ≤
          ∑ v : Fin n, (r v * a v) * ((d : ℝ) ^ 2 / s) := by
        apply Finset.sum_le_sum
        intro v hv
        exact hdiag_term_upper v
      _ = (∑ v : Fin n, r v * a v) * ((d : ℝ) ^ 2 / s) := by
        rw [Finset.sum_mul]
      _ ≤ (2 * (D.edgeFinset.card : ℝ) * (d : ℝ)) *
          ((d : ℝ) ^ 2 / s) := by
        exact mul_le_mul_of_nonneg_right hsumra
          (div_nonneg (sq_nonneg _) hspos.le)
      _ = 2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 / s := by ring
  have hedge_core (v w : Fin n) :
      a w * ((a v * a w) / s) ≤ (d : ℝ) ^ 3 / s := by
    calc
      a w * ((a v * a w) / s) ≤
          a w * ((d : ℝ) ^ 2 / s) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hsq v w) hspos.le) (ha0 w)
      _ ≤ (d : ℝ) * ((d : ℝ) ^ 2 / s) :=
        mul_le_mul_of_nonneg_right (had w)
          (div_nonneg (sq_nonneg _) hspos.le)
      _ = (d : ℝ) ^ 3 / s := by ring
  have hedge_term_upper (v w : Fin n) :
      (r v * a w) * ((a v * a w) / s) ≤ r v * ((d : ℝ) ^ 3 / s) := by
    calc
      (r v * a w) * ((a v * a w) / s) =
          r v * (a w * ((a v * a w) / s)) := by ring
      _ ≤ r v * ((d : ℝ) ^ 3 / s) :=
        mul_le_mul_of_nonneg_left (hedge_core v w) (hr0 v)
  have hedge_upper :
      (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
        (r v * a w) * ((a v * a w) / s)) ≤
        (d : ℝ) ^ 3 / s * (F + 2 * (D.edgeFinset.card : ℝ)) := by
    calc
      (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
          (r v * a w) * ((a v * a w) / s)) ≤
          ∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
            r v * ((d : ℝ) ^ 3 / s) := by
        apply Finset.sum_le_sum
        intro v hv
        apply Finset.sum_le_sum
        intro w hw
        exact hedge_term_upper v w
      _ = (d : ℝ) ^ 3 / s * ∑ v : Fin n, r v ^ 2 := by
        calc
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
              r v * ((d : ℝ) ^ 3 / s)) =
              ∑ v : Fin n, (r v * ((d : ℝ) ^ 3 / s)) *
                (D.neighborFinset v).card := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          _ = (d : ℝ) ^ 3 / s * ∑ v : Fin n, r v ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            rw [SimpleGraph.card_neighborFinset_eq_degree D v]
            dsimp [r]
            ring
      _ = (d : ℝ) ^ 3 / s * (F + 2 * (D.edgeFinset.card : ℝ)) := by
        rw [hdegreeSq]
  have hdecomp :
      mckayWormaldP1_crossWeightedDInvalid (d := d) D =
        (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) +
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
            (r v * a w) * ((a v * a w) / s)) := by
    unfold mckayWormaldP1_crossWeightedDInvalid
    rw [mckayWormaldDSwitchingForwardP1_crossWeightedD_invalid_eq_diagonal_add_Dedge,
      mckayWormaldDSwitchingForwardP1_crossWeightedD_diagonal_eq_vertexSum,
      mckayWormaldDSwitchingForwardP1_crossWeightedD_Dedge_eq_neighborSum]
    dsimp [r, a, s]
    simp only [Nat.cast_mul]
  have hupper :
      mckayWormaldP1_crossWeightedDInvalid (d := d) D ≤
        (d : ℝ) ^ 3 * (F + 4 * (D.edgeFinset.card : ℝ)) / s := by
    rw [hdecomp]
    calc
      (∑ v : Fin n, (r v * a v) * ((a v * a v) / s)) +
          (∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
            (r v * a w) * ((a v * a w) / s)) ≤
        2 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 3 / s +
          (d : ℝ) ^ 3 / s * (F + 2 * (D.edgeFinset.card : ℝ)) :=
        add_le_add hdiag_upper hedge_upper
      _ = (d : ℝ) ^ 3 * (F + 4 * (D.edgeFinset.card : ℝ)) / s := by ring
  simpa [F, s] using hupper

/-- The class-level cross-degree sum with a single residual denominator `n d - 4 δ`, where `δ` is
the double-link count of the class: each fibre contributes the unrestricted product sum minus the
invalid part. A nonempty fibre forces `|E(D)| = δ`, and an empty fibre contributes zero. -/
theorem mckayWormaldP1_crossWeightedClassSum_eq_constantResidualDenominator
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i =
      ∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (((∑ v : Fin n,
              (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ)) *
            (∑ w : Fin n,
              ((d - 2 * D.degree w : ℕ) : ℝ) *
                ((d - 2 * D.degree w : ℕ) : ℝ)) /
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
            mckayWormaldP1_crossWeightedDInvalid (d := d) D) := by
  unfold mckayWormaldDSwitchingForwardP1_crossWeightedClassSum
  apply Finset.sum_congr rfl
  intro D hD
  by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
  · simp [hzero]
  · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
      Nat.pos_of_ne_zero hzero
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hpos
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    have hedge : D.edgeFinset.card = i.2.1.1 :=
      hcountGraph.trans hcountClass
    rw [mckayWormaldDSwitchingForwardP1_crossWeightedD_eq_allProduct_sub_invalid]
    unfold mckayWormaldP1_crossWeightedDInvalid
    rw [hedge]

/-- The class-level cross-degree sum in terms of the factorial moment, for a class with no loops
and no triple links: in each fibre, the first factor is `2 δ (d - 2) - 2 F_D`, the residual
square is `d (n d - 4 δ) - 4 δ (d - 2) + 4 F_D`, and the invalid part is subtracted. -/
theorem mckayWormaldP1_crossWeightedClassSum_eq_factorialDefect
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i =
      ∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2) -
              2 * ∑ v : Fin n,
                ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) *
            ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
              4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2) +
              4 * ∑ v : Fin n,
                ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) /
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
            mckayWormaldP1_crossWeightedDInvalid (d := d) D) := by
  rw [mckayWormaldP1_crossWeightedClassSum_eq_constantResidualDenominator i]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
  · simp [hzero]
  · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
      Nat.pos_of_ne_zero hzero
    have hcap : ∀ v : Fin n, 2 * D.degree v ≤ d :=
      mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
        i D hiell hit hpos
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hpos
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    have hedge : D.edgeFinset.card = i.2.1.1 :=
      hcountGraph.trans hcountClass
    have hP := mckayWormaldDSwitchingForwardP1_allProduct_firstFactor_eq_signedProfile
      D hcap
    have hB0 := mckayWormaldP1_residualCapacitySquare_eq_factorialMoment D hcap
    have hcapSum :
        (∑ v : Fin n, 2 * D.degree v) ≤ ∑ v : Fin n, d := by
      apply Finset.sum_le_sum
      intro v _
      exact hcap v
    have hresNat : 4 * D.edgeFinset.card ≤ n * d := by
      calc
        4 * D.edgeFinset.card = 2 * (∑ v : Fin n, D.degree v) := by
          rw [D.sum_degrees_eq_twice_card_edges]
          ring
        _ = ∑ v : Fin n, 2 * D.degree v := by
          rw [Finset.mul_sum]
        _ ≤ ∑ v : Fin n, d := hcapSum
        _ = n * d := by simp
    have hresNat' : 4 * i.2.1.1 ≤ n * d := by
      omega
    have hB :
        ∑ w : Fin n,
            ((d - 2 * D.degree w : ℕ) : ℝ) *
              ((d - 2 * D.degree w : ℕ) : ℝ) =
          (d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
            4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2) +
            4 * ∑ v : Fin n,
              ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
      calc
        (∑ w : Fin n,
            ((d - 2 * D.degree w : ℕ) : ℝ) *
              ((d - 2 * D.degree w : ℕ) : ℝ)) =
            ∑ w : Fin n, ((d - 2 * D.degree w : ℕ) : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro w _
          ring
        _ = (n : ℝ) * (d : ℝ) ^ 2 -
            8 * (D.edgeFinset.card : ℝ) * (d : ℝ) +
            4 * ∑ v : Fin n,
              ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) +
            8 * (D.edgeFinset.card : ℝ) := hB0
        _ = _ := by
          rw [hedge, Nat.cast_sub hresNat']
          norm_num [Nat.cast_mul]
          ring
    rw [hP, hB, hedge]
    ring

/-- The class-level cross-degree sum as the baseline
`|class| · 2 δ (d - 2) (d (n d - 4 δ) - 4 δ (d - 2)) / (n d - 4 δ)` plus a signed defect that
is a sum over `D` of terms involving the factorial moment `F_D` and the invalid part. -/
theorem mckayWormaldP1_crossWeightedClassSum_eq_baseline_add_signedDefect
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i =
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) *
            ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
              4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) /
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) +
        ∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (((∑ v : Fin n,
                ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) *
                (4 * ((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                  2 * ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                    4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                  8 * (∑ v : Fin n,
                    ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)))) /
              ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
                mckayWormaldP1_crossWeightedDInvalid (d := d) D) := by
  rw [mckayWormaldP1_crossWeightedClassSum_eq_factorialDefect i hiell hit]
  calc
    (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) -
                2 * (∑ v : Fin n,
                  ((D.degree v * (D.degree v - 1) : ℕ) : ℝ))) *
              ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) +
                4 * (∑ v : Fin n,
                  ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)))) /
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
            mckayWormaldP1_crossWeightedDInvalid (d := d) D)) =
        ∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) *
                  ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                    4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2))) /
                ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) +
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (((∑ v : Fin n,
                  ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) *
                  (4 * ((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    2 * ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                      4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    8 * (∑ v : Fin n,
                      ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)))) /
                ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              mckayWormaldP1_crossWeightedDInvalid (d := d) D) := by
      apply Finset.sum_congr rfl
      intro D hD
      ring
    _ =
        (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) *
                  ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                    4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2))) /
                ((n * d - 4 * i.2.1.1 : ℕ) : ℝ))) +
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (((∑ v : Fin n,
                  ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) *
                  (4 * ((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    2 * ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                      4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    8 * (∑ v : Fin n,
                      ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)))) /
                ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              mckayWormaldP1_crossWeightedDInvalid (d := d) D := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ =
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) *
              ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) /
              ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) +
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              (((∑ v : Fin n,
                  ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) *
                  (4 * ((2 : ℝ) * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    2 * ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
                      4 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2)) -
                    8 * (∑ v : Fin n,
                      ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)))) /
                ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              mckayWormaldP1_crossWeightedDInvalid (d := d) D := by
      have hcard := mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i
      have hcardR :
          (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) =
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
        exact_mod_cast hcard.symm
      rw [← Finset.sum_mul]
      rw [hcardR]
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      ring

/-- Under the capacity condition `2 deg_D(v) ≤ d`, the double-link factorial moment satisfies
`F_D ≤ 2 |E(D)| d`. -/
lemma mckayWormaldP1_doubleLinkFactorialMoment_le_edge_capacity
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcap : ∀ v : Fin n, 2 * D.degree v ≤ d) :
    ∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) ≤
      2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by
  have hpoint (v : Fin n) :
      ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) ≤
        (D.degree v : ℝ) * (d : ℝ) := by
    have hcapv := hcap v
    have hdeg : D.degree v ≤ d := by omega
    have hminus : D.degree v - 1 ≤ d :=
      (Nat.sub_le (D.degree v) 1).trans hdeg
    have hnat : D.degree v * (D.degree v - 1) ≤ D.degree v * d :=
      Nat.mul_le_mul_left _ hminus
    exact_mod_cast hnat
  calc
    ∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) ≤
        ∑ v : Fin n, (D.degree v : ℝ) * (d : ℝ) := by
      exact Finset.sum_le_sum (fun v hv => hpoint v)
    _ = (∑ v : Fin n, (D.degree v : ℝ)) * (d : ℝ) := by
      rw [Finset.sum_mul]
    _ = 2 * (D.edgeFinset.card : ℝ) * (d : ℝ) := by
      have hdegree : ∑ v : Fin n, (D.degree v : ℝ) =
          2 * (D.edgeFinset.card : ℝ) := by
        exact_mod_cast D.sum_degrees_eq_twice_card_edges
      rw [hdegree]

lemma mckayWormaldP1_weightedResidualDefect_sum_fold
    {α : Type*} [Fintype α] (w F : α → ℝ) (d δ : ℝ) :
    (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ))) =
      (16 * d + d ^ 3) * (∑ x : α, w x * F x) +
        d ^ 3 * (4 * δ) * (∑ x : α, w x) := by
  calc
    (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ))) =
        ∑ x : α, ((16 * d + d ^ 3) * (w x * F x) +
          (d ^ 3 * (4 * δ)) * w x) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ =
        (∑ x : α, (16 * d + d ^ 3) * (w x * F x)) +
          ∑ x : α, (d ^ 3 * (4 * δ)) * w x := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]

lemma mckayWormaldP1_weightedResidualDefect_sourceScale_sum_fold
    {α : Type*} [Fintype α] (w F : α → ℝ) (d δ s : ℝ) :
    (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s)) =
      (16 * d + d ^ 3 / s) * (∑ x : α, w x * F x) +
        (d ^ 3 / s) * (4 * δ) * (∑ x : α, w x) := by
  calc
    (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s)) =
        ∑ x : α, ((16 * d + d ^ 3 / s) * (w x * F x) +
          ((d ^ 3 / s) * (4 * δ)) * w x) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ =
        (∑ x : α, (16 * d + d ^ 3 / s) * (w x * F x)) +
          ∑ x : α, ((d ^ 3 / s) * (4 * δ)) * w x := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- An abstract weighted estimate: if `|G x| ≤ w x (16 d F x + d³ (F x + 4 δ))`, the weights sum to
`C`, and the weighted average of `F` is at most `192 δ² / n`, then the normalized sum
`|∑ G / (C · 2 δ · s)|` is at most `100000 d² / n` (for `4 ≤ d`, `4 δ ≤ n`, `n d / 2 ≤ s`). -/
lemma mckayWormaldP1_weightedSignedDefect_normalized_le
    {α : Type*} [Fintype α]
    (w F G : α → ℝ) (n d δ C s : ℝ)
    (hn : 0 < n) (hd : 4 ≤ d) (hδ : 0 < δ) (hC : 0 < C)
    (hδle : 4 * δ ≤ n) (hs : 0 < s)
    (hhalf : n * d / 2 ≤ s)
    (hwsum : (∑ x : α, w x) = C)
    (hFsum : (∑ x : α, w x * F x) ≤ C * (192 * δ ^ 2 / n))
    (hterm : ∀ x : α,
      |G x| ≤
        w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ))) :
    |(∑ x : α, G x) / (C * (2 * δ) * s)| ≤
      100000 * d ^ 2 / n := by
  have hsum_eq :
      (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ))) =
        (16 * d + d ^ 3) * (∑ x : α, w x * F x) +
          d ^ 3 * (4 * δ) * (∑ x : α, w x) :=
    mckayWormaldP1_weightedResidualDefect_sum_fold w F d δ
  have hEabs :
      |∑ x : α, G x| ≤
        ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ)) := by
    calc
      |∑ x : α, G x| ≤
          ∑ x : α, |G x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ)) :=
        Finset.sum_le_sum (fun x hx => hterm x)
  have hsum_le :
      (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ))) ≤
        (16 * d + d ^ 3) * (C * (192 * δ ^ 2 / n)) +
          d ^ 3 * (4 * δ) * C := by
    rw [hsum_eq, hwsum]
    have hd0 : 0 ≤ d := by linarith
    have hcoef0 : 0 ≤ 16 * d + d ^ 3 :=
      add_nonneg (mul_nonneg (by norm_num) hd0) (pow_nonneg hd0 3)
    exact add_le_add
      (mul_le_mul_of_nonneg_left hFsum hcoef0)
      (le_refl _)
  have hδsq : δ ^ 2 / n ≤ δ / 4 := by
    apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_left hδle hδ.le
    nlinarith [h]
  have hd16 : 16 * d ≤ d ^ 3 := by
    have hd2 : (16 : ℝ) ≤ d ^ 2 := by
      nlinarith [sq_nonneg (d - 4)]
    have hd0 : 0 ≤ d := by linarith
    have h := mul_le_mul_of_nonneg_left hd2 hd0
    nlinarith [h]
  have hcoef : 16 * d + d ^ 3 ≤ 2 * d ^ 3 := by
    nlinarith [hd16]
  have hinside :
      C * (192 * δ ^ 2 / n) ≤ C * (192 * (δ / 4)) := by
    have hscaled : 192 * δ ^ 2 / n ≤ 192 * (δ / 4) := by
      calc
        192 * δ ^ 2 / n = 192 * (δ ^ 2 / n) := by ring
        _ ≤ 192 * (δ / 4) :=
          mul_le_mul_of_nonneg_left hδsq (by norm_num : (0 : ℝ) ≤ 192)
    exact mul_le_mul_of_nonneg_left hscaled hC.le
  have hFpart :
      (16 * d + d ^ 3) * (C * (192 * δ ^ 2 / n)) ≤
        96 * C * δ * d ^ 3 := by
    have hd0 : 0 ≤ d := by linarith
    have hA0 : 0 ≤ 16 * d + d ^ 3 :=
      add_nonneg (mul_nonneg (by norm_num) hd0) (pow_nonneg hd0 3)
    have hδ4 : 0 ≤ δ / 4 := div_nonneg hδ.le (by norm_num)
    have hB0 : 0 ≤ C * (192 * (δ / 4)) :=
      mul_nonneg hC.le (mul_nonneg (by norm_num) hδ4)
    calc
      (16 * d + d ^ 3) * (C * (192 * δ ^ 2 / n)) ≤
          (16 * d + d ^ 3) * (C * (192 * (δ / 4))) :=
        mul_le_mul_of_nonneg_left hinside hA0
      _ ≤ (2 * d ^ 3) * (C * (192 * (δ / 4))) :=
        mul_le_mul_of_nonneg_right hcoef hB0
      _ = 96 * C * δ * d ^ 3 := by ring
  have hEbound : |∑ x : α, G x| ≤
      100 * C * δ * d ^ 3 := by
    calc
      |∑ x : α, G x| ≤
          ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ)) := hEabs
      _ ≤ (16 * d + d ^ 3) * (C * (192 * δ ^ 2 / n)) +
          d ^ 3 * (4 * δ) * C := hsum_le
      _ ≤ 96 * C * δ * d ^ 3 + d ^ 3 * (4 * δ) * C :=
        add_le_add hFpart (le_refl _)
      _ = 100 * C * δ * d ^ 3 := by ring
  have hden : 0 < C * (2 * δ) * s := by
    have h2δ : 0 < 2 * δ := mul_pos (by norm_num) hδ
    exact mul_pos (mul_pos hC h2δ) hs
  have htarget :
      100 * C * δ * d ^ 3 ≤
        (100000 * d ^ 2 / n) * (C * (2 * δ) * s) := by
    have hd0 : 0 ≤ d := by linarith
    have hcoef_num : 0 ≤ 200000 * C * δ * d ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hδ.le)
        (sq_nonneg d)
    have hcoef_target : 0 ≤ 200000 * C * δ * d ^ 2 / n :=
      div_nonneg hcoef_num hn.le
    have hmul := mul_le_mul_of_nonneg_left hhalf hcoef_target
    have hprod : 0 ≤ C * δ * d ^ 3 :=
      mul_nonneg (mul_nonneg hC.le hδ.le) (pow_nonneg hd0 3)
    have h100 : (100 : ℝ) ≤ 100000 := by norm_num
    calc
      100 * C * δ * d ^ 3 = 100 * (C * δ * d ^ 3) := by ring
      _ ≤ 100000 * (C * δ * d ^ 3) :=
        mul_le_mul_of_nonneg_right h100 hprod
      _ = (200000 * C * δ * d ^ 2 / n) * (n * d / 2) := by
        field_simp [ne_of_gt hn]
        ring
      _ ≤ (200000 * C * δ * d ^ 2 / n) * s := hmul
      _ = (100000 * d ^ 2 / n) * (C * (2 * δ) * s) := by
        ring
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  exact hEbound.trans htarget

/-- The variant of `mckayWormaldP1_weightedSignedDefect_normalized_le` in which the `d³` term
carries the residual denominator `s`: the normalized sum is then at most
`3072 δ / n² + 104 d / n²`. The first term comes from the averaged factorial moment and the
second from the invalid part. -/
lemma mckayWormaldP1_weightedSignedDefect_normalized_le_source_scale
    {α : Type*} [Fintype α]
    (w F G : α → ℝ) (n d δ C s : ℝ)
    (hn : 0 < n) (hd : 4 ≤ d) (hδ : 0 < δ) (hC : 0 < C)
    (hδle : 4 * δ ≤ n) (hs : 0 < s)
    (hhalf : n * d / 2 ≤ s)
    (hwsum : (∑ x : α, w x) = C)
    (hFsum : (∑ x : α, w x * F x) ≤ C * (192 * δ ^ 2 / n))
    (hterm : ∀ x : α,
      |G x| ≤
        w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s)) :
    |(∑ x : α, G x) / (C * (2 * δ) * s)| ≤
      3072 * δ / n ^ 2 + 104 * d / n ^ 2 := by
  have hsum_eq :
      (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s)) =
        (16 * d + d ^ 3 / s) * (∑ x : α, w x * F x) +
          (d ^ 3 / s) * (4 * δ) * (∑ x : α, w x) :=
    mckayWormaldP1_weightedResidualDefect_sourceScale_sum_fold w F d δ s
  have hEabs :
      |∑ x : α, G x| ≤
        ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s) := by
    calc
      |∑ x : α, G x| ≤ ∑ x : α, |G x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s) :=
        Finset.sum_le_sum (fun x hx => hterm x)
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 ≤ s := hs.le
  have hcoef0 : 0 ≤ 16 * d + d ^ 3 / s := by
    exact add_nonneg (mul_nonneg (by norm_num) hd0)
      (div_nonneg (pow_nonneg hd0 3) hs0)
  have hsum_le :
      (∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s)) ≤
        (16 * d + d ^ 3 / s) * (C * (192 * δ ^ 2 / n)) +
          (d ^ 3 / s) * (4 * δ) * C := by
    rw [hsum_eq, hwsum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hFsum hcoef0) (le_refl _)
  have hδsq : δ ^ 2 / n ≤ δ / 4 := by
    apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_left hδle hδ.le
    nlinarith [h]
  have hinside : C * (192 * δ ^ 2 / n) ≤ C * (48 * δ) := by
    have hscaled : 192 * δ ^ 2 / n ≤ 48 * δ := by
      calc
        192 * δ ^ 2 / n = 192 * (δ ^ 2 / n) := by ring
        _ ≤ 192 * (δ / 4) :=
          mul_le_mul_of_nonneg_left hδsq (by norm_num : (0 : ℝ) ≤ 192)
        _ = 48 * δ := by ring
    exact mul_le_mul_of_nonneg_left hscaled hC.le
  have hcoefF0 : 0 ≤ d ^ 3 / s :=
    div_nonneg (pow_nonneg hd0 3) hs0
  have hFpart :
      (16 * d + d ^ 3 / s) * (C * (192 * δ ^ 2 / n)) ≤
        3072 * C * d * δ ^ 2 / n + 48 * C * δ * d ^ 3 / s := by
    calc
      (16 * d + d ^ 3 / s) * (C * (192 * δ ^ 2 / n)) =
          16 * d * (C * (192 * δ ^ 2 / n)) +
            (d ^ 3 / s) * (C * (192 * δ ^ 2 / n)) := by ring
      _ ≤ 3072 * C * d * δ ^ 2 / n +
          (d ^ 3 / s) * (C * (48 * δ)) := by
        exact add_le_add (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left hinside hcoefF0)
      _ = 3072 * C * d * δ ^ 2 / n + 48 * C * δ * d ^ 3 / s := by ring
  have hEbound :
      |∑ x : α, G x| ≤
        3072 * C * d * δ ^ 2 / n + 52 * C * δ * d ^ 3 / s := by
    calc
      |∑ x : α, G x| ≤
          ∑ x : α, w x * (16 * d * F x + d ^ 3 * (F x + 4 * δ) / s) := hEabs
      _ ≤ (16 * d + d ^ 3 / s) * (C * (192 * δ ^ 2 / n)) +
          (d ^ 3 / s) * (4 * δ) * C := hsum_le
      _ ≤ (3072 * C * d * δ ^ 2 / n + 48 * C * δ * d ^ 3 / s) +
          (d ^ 3 / s) * (4 * δ) * C :=
        add_le_add hFpart (le_refl _)
      _ = 3072 * C * d * δ ^ 2 / n + 52 * C * δ * d ^ 3 / s := by ring
  have hden : 0 < C * (2 * δ) * s := by
    have h2δ : 0 < 2 * δ := mul_pos (by norm_num) hδ
    exact mul_pos (mul_pos hC h2δ) hs
  have hfirst :
      3072 * C * d * δ ^ 2 / n ≤
        (3072 * δ / n ^ 2) * (C * (2 * δ) * s) := by
    have hcoef : 0 ≤ 6144 * C * δ ^ 2 / n ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hhalf hcoef
    calc
      3072 * C * d * δ ^ 2 / n =
          (6144 * C * δ ^ 2 / n ^ 2) * (n * d / 2) := by
            field_simp [ne_of_gt hn]
            ring
      _ ≤ (6144 * C * δ ^ 2 / n ^ 2) * s := hmul
      _ = (3072 * δ / n ^ 2) * (C * (2 * δ) * s) := by ring
  have hhalf_sq : (n * d / 2) ^ 2 ≤ s ^ 2 := by
    have ha0 : 0 ≤ n * d / 2 := by positivity
    have hprod := mul_nonneg (sub_nonneg.mpr hhalf)
      (add_nonneg hs0 ha0)
    nlinarith [hprod]
  have hsecond :
      52 * C * δ * d ^ 3 / s ≤
        (104 * d / n ^ 2) * (C * (2 * δ) * s) := by
    have hcoef : 0 ≤ 208 * C * δ * d / n ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hhalf_sq hcoef
    apply (div_le_iff₀ hs).2
    convert hmul using 1 <;> field_simp [ne_of_gt hn] <;> ring
  have hscale :
      3072 * C * d * δ ^ 2 / n + 52 * C * δ * d ^ 3 / s ≤
        (3072 * δ / n ^ 2 + 104 * d / n ^ 2) * (C * (2 * δ) * s) := by
    calc
      3072 * C * d * δ ^ 2 / n + 52 * C * δ * d ^ 3 / s ≤
          (3072 * δ / n ^ 2) * (C * (2 * δ) * s) +
            (104 * d / n ^ 2) * (C * (2 * δ) * s) :=
        add_le_add hfirst hsecond
      _ = (3072 * δ / n ^ 2 + 104 * d / n ^ 2) *
          (C * (2 * δ) * s) := by ring
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  exact hEbound.trans hscale

lemma mckayWormaldP1_normalize_baseline_sub
    {C δ s P B E : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hs : 0 < s) :
    (C * (P * B / s) + E) / (C * (2 * δ) * s) -
        P * B / (2 * δ * s ^ 2) = E / (C * (2 * δ) * s) := by
  field_simp [ne_of_gt hC, ne_of_gt hδ, ne_of_gt hs]
  ring

/-- The normalized class-level cross-degree sum is within `3072 δ / n² + 104 d / n²` of its
baseline, for a class with no loops and no triple links, `δ > 0`, `4 ≤ d`, `4 δ ≤ n`, and averaged
factorial moment at most `192 δ² / n`. -/
theorem mckayWormaldP1_crossWeightedClassSum_normalized_defect_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hdelta : 0 < (i.2.1.1 : ℕ))
    (hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hn : 0 < n) (hd : 4 ≤ d)
    (hres : 4 * (i.2.1.1 : ℕ) ≤ n)
    (hfactor :
      ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) :
    |mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (2 * ((i.2.1.1 : ℕ) : ℝ)) *
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
        ((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2)) *
            ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
              4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2))) /
          (2 * ((i.2.1.1 : ℕ) : ℝ) *
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2)| ≤
      3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
        104 * (d : ℝ) / (n : ℝ) ^ 2 := by
  let C : ℝ := (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)
  let δ : ℝ := ((i.2.1.1 : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)
  let P₀ : ℝ := 2 * δ * ((d : ℝ) - 2)
  let B₀ : ℝ := (d : ℝ) * s - 4 * δ * ((d : ℝ) - 2)
  let F : SimpleGraph (Fin n) → ℝ := fun D =>
    ∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)
  let w : SimpleGraph (Fin n) → ℝ := fun D =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)
  let Q : SimpleGraph (Fin n) → ℝ := fun D =>
    4 * P₀ - 2 * B₀ - 8 * F D
  let I : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldP1_crossWeightedDInvalid (d := d) D
  let G : SimpleGraph (Fin n) → ℝ := fun D =>
    w D * (F D * Q D / s) - w D * I D
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hclass
  have hδ : 0 < δ := by
    dsimp [δ]
    exact_mod_cast hdelta
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hndstrict : n < n * d := by
    have hdm : 1 < d := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hdm (show 0 < n by omega)
    simpa using hmul
  have hstrict : 4 * (i.2.1.1 : ℕ) < n * d :=
    lt_of_le_of_lt hres hndstrict
  have hsNpos : 0 < n * d - 4 * (i.2.1.1 : ℕ) :=
    Nat.sub_pos_of_lt hstrict
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast hsNpos
  have hs_eq : s = (n : ℝ) * (d : ℝ) - 4 * δ := by
    dsimp [s, δ]
    rw [Nat.cast_sub (le_of_lt hstrict)]
    push_cast
    ring
  have hδle : 4 * δ ≤ (n : ℝ) := by
    dsimp [δ]
    exact_mod_cast hres
  have hNpos : 0 < (n : ℝ) * (d : ℝ) := by positivity
  have h2n_le_nd : 2 * (n : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (d : ℝ) by linarith) hnR.le
    simpa [mul_comm] using h
  have h8δ_le_nd : 8 * δ ≤ (n : ℝ) * (d : ℝ) := by
    have h4δ : 8 * δ ≤ 2 * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hδle (show (0 : ℝ) ≤ 2 by norm_num)
      calc
        8 * δ = 2 * (4 * δ) := by ring
        _ ≤ 2 * (n : ℝ) := h
    exact h4δ.trans h2n_le_nd
  have hhalf : ((n : ℝ) * (d : ℝ)) / 2 ≤ s := by
    rw [hs_eq]
    linarith [h8δ_le_nd]
  have hsleN : s ≤ (n : ℝ) * (d : ℝ) := by
    rw [hs_eq]
    have hδ0 : 0 ≤ δ := hδ.le
    linarith
  have hcardSum :
      (∑ D : SimpleGraph (Fin n), w D) = C := by
    dsimp [w, C]
    exact_mod_cast
      (mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i).symm
  have hFsum :
      (∑ D : SimpleGraph (Fin n), w D * F D) =
        ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) := by
    have hmoment :=
      mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum i
    have hmomentR :
        ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) =
          ((∑ D : SimpleGraph (Fin n),
              Fintype.card (mckayWormaldDoubleLinkFiber i D) *
                ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
      change
        ((∑ p : mckayWormaldConfigurationClass i,
            ∑ v : Fin n,
              mckayWormaldDoubleLinkCellDegree p.1.1 v *
                (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) = _
      exact congrArg (fun x : ℕ => (x : ℝ)) hmoment
    calc
      (∑ D : SimpleGraph (Fin n), w D * F D) =
          ∑ D : SimpleGraph (Fin n),
            ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℕ) : ℝ) *
              ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro D hD
        dsimp [w, F]
        rw [Nat.cast_sum]
      _ = ((∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber i D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro D hD
        rw [Nat.cast_mul]
      _ = ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) :=
        hmomentR.symm
  have hfactor' :
      ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) / C ≤
        192 * δ ^ 2 / (n : ℝ) := by
    dsimp [C, δ]
    exact hfactor
  have hFsum_le :
      (∑ D : SimpleGraph (Fin n), w D * F D) ≤
        C * (192 * δ ^ 2 / (n : ℝ)) := by
    have h := (div_le_iff₀ hC).mp hfactor'
    calc
      (∑ D : SimpleGraph (Fin n), w D * F D) =
          ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) :=
        hFsum
      _ ≤ (192 * δ ^ 2 / (n : ℝ)) * C := h
      _ = C * (192 * δ ^ 2 / (n : ℝ)) := by ring
  have hds : (d : ℝ) * s ≤ (n : ℝ) * (d : ℝ) ^ 2 := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h := mul_le_mul_of_nonneg_left hsleN hd0
    calc
      (d : ℝ) * s ≤ (d : ℝ) * ((n : ℝ) * (d : ℝ)) := h
      _ = (n : ℝ) * (d : ℝ) ^ 2 := by ring
  have hδd : 4 * δ * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h := mul_le_mul_of_nonneg_right hδle hd0
    calc
      4 * δ * (d : ℝ) = (4 * δ) * (d : ℝ) := by ring
      _ ≤ (n : ℝ) * (d : ℝ) := h
  have hnd4 : 4 * (n : ℝ) * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hnd0 : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) := mul_nonneg hnR.le hd0
    have h := mul_le_mul_of_nonneg_left hdR hnd0
    calc
      4 * (n : ℝ) * (d : ℝ) = ((n : ℝ) * (d : ℝ)) * 4 := by ring
      _ ≤ ((n : ℝ) * (d : ℝ)) * (d : ℝ) := h
      _ = (n : ℝ) * (d : ℝ) ^ 2 := by ring
  have h16δ : 16 * δ * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hδd (show (0 : ℝ) ≤ 4 by norm_num)
    calc
      16 * δ * (d : ℝ) = 4 * (4 * δ * (d : ℝ)) := by ring
      _ ≤ 4 * ((n : ℝ) * (d : ℝ)) := h
      _ = 4 * (n : ℝ) * (d : ℝ) := by ring
      _ ≤ (n : ℝ) * (d : ℝ) ^ 2 := hnd4
  have hndsq0 : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 :=
    mul_nonneg hnR.le (sq_nonneg (d : ℝ))
  have hP0nonneg : 0 ≤ P₀ := by
    dsimp [P₀]
    have hdm2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
    exact mul_nonneg (mul_nonneg (by norm_num) hδ.le) hdm2
  have hP0upper : P₀ ≤ 2 * δ * (d : ℝ) := by
    dsimp [P₀]
    have hdm2 : (d : ℝ) - 2 ≤ (d : ℝ) := by linarith
    have h2δ : (0 : ℝ) ≤ 2 * δ := mul_nonneg (by norm_num) hδ.le
    exact mul_le_mul_of_nonneg_left hdm2 h2δ
  have hB0lower : -4 * δ * (d : ℝ) ≤ B₀ := by
    dsimp [B₀]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hds0 : (0 : ℝ) ≤ (d : ℝ) * s := mul_nonneg hd0 hs.le
    have h8δ : (0 : ℝ) ≤ 8 * δ := mul_nonneg (by norm_num) hδ.le
    calc
      -4 * δ * (d : ℝ) ≤ -4 * δ * (d : ℝ) +
          ((d : ℝ) * s + 8 * δ) := by linarith
      _ = (d : ℝ) * s - 4 * δ * ((d : ℝ) - 2) := by ring
  have hB0upper : B₀ ≤ (d : ℝ) * s := by
    dsimp [B₀]
    have hdm2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
    have h4δ : (0 : ℝ) ≤ 4 * δ := mul_nonneg (by norm_num) hδ.le
    have hnonneg : (0 : ℝ) ≤ 4 * δ * ((d : ℝ) - 2) :=
      mul_nonneg h4δ hdm2
    exact sub_le_self _ hnonneg
  have hterm : ∀ D : SimpleGraph (Fin n),
      |w D * (F D * Q D / s - I D)| ≤
        w D * (16 * (d : ℝ) * F D +
          (d : ℝ) ^ 3 * (F D + 4 * δ) / s) := by
    intro D
    by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
    · have hwzero : w D = 0 := by
        dsimp [w]
        exact_mod_cast hzero
      rw [hwzero]
      simp
    · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
        Nat.pos_of_ne_zero hzero
      have hcap : ∀ v : Fin n, 2 * D.degree v ≤ d :=
        mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
          i D hiell hit hpos
      obtain ⟨p⟩ := Fintype.card_pos_iff.mp hpos
      have hcountGraph :
          D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
        rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
        rw [p.2]
      have hcountClass :
          mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
        mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
      have hedge : D.edgeFinset.card = i.2.1.1 :=
        hcountGraph.trans hcountClass
      have hdenD : 0 < ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ) := by
        rw [hedge]
        simpa [s] using hs
      have hF0 : 0 ≤ F D := by
        dsimp [F]
        exact Finset.sum_nonneg fun v hv => Nat.cast_nonneg _
      have hFmax0 := mckayWormaldP1_doubleLinkFactorialMoment_le_edge_capacity D hcap
      have hFmax : F D ≤ 2 * δ * (d : ℝ) := by
        dsimp [F, δ] at hFmax0 ⊢
        rw [hedge] at hFmax0
        exact hFmax0
      have hI := mckayWormaldP1_crossWeightedDInvalid_nonneg_le D hdenD
      have hI0 : 0 ≤ I D := by
        simpa [I] using hI.1
      have hIupper : I D ≤ (d : ℝ) ^ 3 * (F D + 4 * δ) / s := by
        have hIsharp :=
          mckayWormaldP1_crossWeightedDInvalid_le_with_residual_denominator D hdenD
        rw [hedge] at hIsharp
        change mckayWormaldP1_crossWeightedDInvalid (d := d) D ≤
          (d : ℝ) ^ 3 *
            ((∑ v : Fin n, ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) +
              4 * ((i.2.1.1 : ℕ) : ℝ)) /
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)
        exact hIsharp
      have hQlower : -(8 * (n : ℝ) * (d : ℝ) ^ 2) ≤ Q D := by
        dsimp [Q]
        linarith only [hP0nonneg, hB0upper, hFmax, hds, h16δ, hndsq0]
      have hQupper : Q D ≤ 8 * (n : ℝ) * (d : ℝ) ^ 2 := by
        dsimp [Q]
        linarith only [hP0upper, hB0lower, hF0, h16δ, hndsq0]
      have hQabs : |Q D| ≤ 8 * (n : ℝ) * (d : ℝ) ^ 2 := by
        exact abs_le.mpr ⟨hQlower, hQupper⟩
      have hQdiv : |Q D| / s ≤ 16 * (d : ℝ) := by
        apply (div_le_iff₀ hs).2
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have h16d : (0 : ℝ) ≤ 16 * (d : ℝ) := mul_nonneg (by norm_num) hd0
        have h := mul_le_mul_of_nonneg_left hhalf h16d
        calc
          |Q D| ≤ 8 * (n : ℝ) * (d : ℝ) ^ 2 := hQabs
          _ = (16 * (d : ℝ)) * ((n : ℝ) * (d : ℝ) / 2) := by ring
          _ ≤ (16 * (d : ℝ)) * s := h
      have hFQ : |F D * Q D / s| ≤ 16 * (d : ℝ) * F D := by
        calc
          |F D * Q D / s| = F D * (|Q D| / s) := by
            rw [abs_div, abs_mul, abs_of_nonneg hF0, abs_of_pos hs]
            ring
          _ ≤ F D * (16 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hQdiv hF0
          _ = 16 * (d : ℝ) * F D := by ring
      have hw0 : 0 ≤ w D := by
        dsimp [w]
        exact Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hw0]
      calc
        w D * |F D * Q D / s - I D| ≤
            w D * (|F D * Q D / s| + |I D|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hw0
        _ ≤ w D * (16 * (d : ℝ) * F D +
            (d : ℝ) ^ 3 * (F D + 4 * δ) / s) := by
          apply mul_le_mul_of_nonneg_left _ hw0
          rw [abs_of_nonneg hI0]
          exact add_le_add hFQ hIupper
  have htermSource : ∀ D : SimpleGraph (Fin n),
      |G D| ≤
        w D * (16 * (d : ℝ) * F D +
          (d : ℝ) ^ 3 * (F D + 4 * δ) / s) := by
    intro D
    change |w D * (F D * Q D / s) - w D * I D| ≤ _
    rw [← mul_sub]
    exact hterm D
  have hratio :
      |(∑ D : SimpleGraph (Fin n), G D) /
          (C * (2 * δ) * s)| ≤
        3072 * δ / (n : ℝ) ^ 2 + 104 * (d : ℝ) / (n : ℝ) ^ 2 := by
    exact mckayWormaldP1_weightedSignedDefect_normalized_le_source_scale
      w F G (n : ℝ) (d : ℝ) δ C s hnR hdR hδ hC hδle hs hhalf hcardSum
        hFsum_le htermSource
  have hdecomp :
      mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i =
        C * (P₀ * B₀ / s) + ∑ D : SimpleGraph (Fin n), G D := by
    rw [mckayWormaldP1_crossWeightedClassSum_eq_baseline_add_signedDefect
      i hiell hit]
  have hnorm :
      mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s) - P₀ * B₀ / (2 * δ * s ^ 2) =
        (∑ D : SimpleGraph (Fin n), G D) / (C * (2 * δ) * s) := by
    rw [hdecomp]
    exact mckayWormaldP1_normalize_baseline_sub hC hδ hs
  have hfinal :
      |mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s) - P₀ * B₀ / (2 * δ * s ^ 2)| ≤
        3072 * δ / (n : ℝ) ^ 2 + 104 * (d : ℝ) / (n : ℝ) ^ 2 := by
    rw [hnorm]
    exact hratio
  dsimp [C, δ, s, P₀, B₀] at hfinal ⊢
  exact hfinal

/-- A lower bound for the normalized four-branch `P₁` aggregate. If the four-branch class
aggregate equals `8 (n d - 4 δ)` times the cross-degree sum times `1 + R` with `|R| ≤ B ≤ 1`,
and the defect bound of `mckayWormaldP1_crossWeightedClassSum_normalized_defect_le` is below the
baseline, then the normalized aggregate is at least `(baseline - defect bound) (1 - B)`. -/
theorem mckayWormaldP1_normalizedFourBranch_lower_of_sourceScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hdelta : 0 < (i.2.1.1 : ℕ))
    (hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hn : 0 < n) (hd : 4 ≤ d)
    (hres : 4 * (i.2.1.1 : ℕ) ≤ n)
    (hfactor :
      ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ))
    {R B : ℝ}
    (haggregate :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i * (1 + R))
    (hR : |R| ≤ B) (hB : B ≤ 1)
    (hbase :
      3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
          104 * (d : ℝ) / (n : ℝ) ^ 2 ≤
        ((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2)) *
            ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
              4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2))) /
          (2 * ((i.2.1.1 : ℕ) : ℝ) *
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2)) :
    (((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2)) *
          ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
            4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2))) /
          (2 * ((i.2.1.1 : ℕ) : ℝ) *
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2) -
      (3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
        104 * (d : ℝ) / (n : ℝ) ^ 2)) * (1 - B) ≤
      mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := by
  let C : ℝ := (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)
  let δ : ℝ := ((i.2.1.1 : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)
  let X₀ : ℝ :=
    (2 * δ * ((d : ℝ) - 2) * ((d : ℝ) * s - 4 * δ * ((d : ℝ) - 2))) /
      (2 * δ * s ^ 2)
  let E : ℝ := 3072 * δ / (n : ℝ) ^ 2 + 104 * (d : ℝ) / (n : ℝ) ^ 2
  have hstrict : 4 * (i.2.1.1 : ℕ) < n * d := by
    have hdm : 1 < d := by omega
    have hnd : n < n * d := by
      have h := Nat.mul_lt_mul_of_pos_left hdm hn
      simpa using h
    exact lt_of_le_of_lt hres hnd
  have hcross :=
    mckayWormaldP1_crossWeightedClassSum_normalized_defect_le
      i hiell hit hdelta hclass hn hd hres hfactor
  have hcross' :
      |mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s) - X₀| ≤ E := by
    change
      |mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (2 * ((i.2.1.1 : ℕ) : ℝ)) *
            ((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) -
          ((2 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2)) *
            ((d : ℝ) * ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) -
              4 * ((i.2.1.1 : ℕ) : ℝ) * ((d : ℝ) - 2))) /
            (2 * ((i.2.1.1 : ℕ) : ℝ) *
              ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) ^ 2)| ≤
        3072 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ^ 2 +
          104 * (d : ℝ) / (n : ℝ) ^ 2
    exact hcross
  have hnorm :=
    mckayWormaldDSwitchingForwardP1_normalizedClassAggregate_eq_crossWeightedClassSum_mul
      i hclass hdelta hstrict haggregate
  have hXlower :
      X₀ - E ≤
        mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s) := by
    have hcrossLower := (abs_le.mp hcross').1
    linarith
  have hbaseMinus_nonneg : 0 ≤ X₀ - E := by
    have hbase' : E ≤ X₀ := by
      simpa [X₀, E, δ, s] using hbase
    linarith
  have hXnonneg : 0 ≤
      mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
        (C * (2 * δ) * s) := by
    exact le_trans hbaseMinus_nonneg hXlower
  have hfactor_nonneg : 0 ≤ 1 - B := by linarith
  have hRlower : 1 - B ≤ 1 + R := by
    have hRlower' := (abs_le.mp hR).1
    linarith
  have hfirst :
      (X₀ - E) * (1 - B) ≤
        (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s)) * (1 - B) :=
    mul_le_mul_of_nonneg_right hXlower hfactor_nonneg
  have hsecond :
      (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s)) * (1 - B) ≤
        (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s)) * (1 + R) :=
    mul_le_mul_of_nonneg_left hRlower hXnonneg
  have hnorm' :
      (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s)) * (1 + R) =
        mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := by
    calc
      (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
          (C * (2 * δ) * s)) * (1 + R) =
          (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
            (2 * δ * s * C)) * (1 + R) := by
        congr 2
        ring
      _ = mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := hnorm.symm
  have hproduct :
      (X₀ - E) * (1 - B) ≤
        mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := by
    calc
      (X₀ - E) * (1 - B) ≤
          (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
            (C * (2 * δ) * s)) * (1 - B) := hfirst
      _ ≤ (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
            (C * (2 * δ) * s)) * (1 + R) := hsecond
      _ = mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i := hnorm'
  simpa [X₀, E, C, δ, s] using hproduct

/-- Replacing the residual denominator `s = N - 4 δ` by `N = n d` changes `d (d - 2) / s` by at
most `100 δ / n²`. -/
lemma mckayWormaldP1_baseline_capacity_shift_le
    {n d δ N s : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d) (hδ : 0 < δ)
    (hN : N = n * d) (hs : s = N - 4 * δ)
    (hsHalf : N / 2 ≤ s) :
    d * (d - 2) / s - d * (d - 2) / N ≤ 100 * δ / n ^ 2 := by
  have hd0 : 0 ≤ d := by linarith
  have hdm2 : 0 ≤ d - 2 := by linarith
  have hNpos : 0 < N := by rw [hN]; positivity
  have hspos : 0 < s := by nlinarith [hsHalf, hNpos]
  have hshift :
      d * (d - 2) / s - d * (d - 2) / N =
        4 * δ * d * (d - 2) / (s * N) := by
    field_simp [ne_of_gt hNpos, ne_of_gt hspos]
    nlinarith [hs]
  have hsq : N ^ 2 / 4 ≤ s ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ N / 2)
      (le_of_lt hspos)).2 hsHalf
    nlinarith
  have hden : N ^ 2 / 2 ≤ s * N := by
    have h := mul_le_mul_of_nonneg_right hsHalf (le_of_lt hNpos)
    nlinarith
  have hfirst :
      4 * δ * d * (d - 2) / (s * N) ≤
        (4 * δ * d * (d - 2)) / (N ^ 2 / 2) := by
    exact div_le_div_of_nonneg_left
      (by positivity) (by positivity) hden
  have hsecond :
      (4 * δ * d * (d - 2)) / (N ^ 2 / 2) ≤
        100 * δ / n ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < N ^ 2 / 2)).2
    rw [hN]
    field_simp [ne_of_gt hn]
    nlinarith [hd]
  rw [hshift]
  exact hfirst.trans hsecond

/-- Replacing `d (d - 2)` by `(d - 1)(d - 2)` over `N = n d` changes the value by a nonnegative
amount at most `100 / n`. -/
lemma mckayWormaldP1_baseline_degree_shift_le
    {n d N : ℝ} (hn : 0 < n) (hd : 4 ≤ d) (hN : N = n * d) :
    0 ≤ d * (d - 2) / N - (d - 1) * (d - 2) / N ∧
      d * (d - 2) / N - (d - 1) * (d - 2) / N ≤ 100 / n := by
  have hd0 : 0 ≤ d := by linarith
  have hdm2 : 0 ≤ d - 2 := by linarith
  have hNpos : 0 < N := by rw [hN]; positivity
  have hshift :
      d * (d - 2) / N - (d - 1) * (d - 2) / N = (d - 2) / N := by
    field_simp [ne_of_gt hNpos]
    ring
  rw [hshift]
  constructor
  · exact div_nonneg (by linarith) (le_of_lt hNpos)
  · apply (div_le_iff₀ hNpos).2
    rw [hN]
    field_simp [ne_of_gt hn]
    nlinarith [hd]

/-- The residual correction `-4 δ (d - 2)² / s²` has absolute value at most `100 δ / n²`. -/
lemma mckayWormaldP1_baseline_residual_correction_le
    {n d δ N s : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d) (hδ : 0 < δ)
    (hN : N = n * d) (hs : s = N - 4 * δ)
    (hsHalf : N / 2 ≤ s) :
    |(-4 * δ * (d - 2) ^ 2 / s ^ 2)| ≤ 100 * δ / n ^ 2 := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hspos : 0 < s := by nlinarith [hsHalf, hNpos]
  have hsq : N ^ 2 / 4 ≤ s ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ N / 2)
      (le_of_lt hspos)).2 hsHalf
    nlinarith
  have habs :
      |(-4 * δ * (d - 2) ^ 2 / s ^ 2)| =
        4 * δ * (d - 2) ^ 2 / s ^ 2 := by
    have hneg : -4 * δ * (d - 2) ^ 2 =
        -(4 * δ * (d - 2) ^ 2) := by ring
    rw [hneg, abs_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * δ * (d - 2) ^ 2),
      abs_of_pos (sq_pos_of_pos hspos)]
  rw [habs]
  have hfirst :
      4 * δ * (d - 2) ^ 2 / s ^ 2 ≤
        (4 * δ * (d - 2) ^ 2) / (N ^ 2 / 4) := by
    exact div_le_div_of_nonneg_left
      (by positivity) (by positivity) hsq
  have hsecond :
      (4 * δ * (d - 2) ^ 2) / (N ^ 2 / 4) ≤
        100 * δ / n ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < N ^ 2 / 4)).2
    rw [hN]
    field_simp [ne_of_gt hn]
    nlinarith [hd]
  exact hfirst.trans hsecond

/-- The baseline of the cross-degree sum is within `10000 (1/n + δ/n²)` of the regular value
`(d - 1)(d - 2) / N`, where `N = n d`, `s = N - 4 δ` and `N / 2 ≤ s`. The constant is not
optimized; only the scale `O(1/n + δ/n²)` is used. -/
theorem mckayWormaldP1_baseline_residual_square_normalized_close
    {n d δ N s : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d) (hδ : 0 < δ)
    (hN : N = n * d) (hs : s = N - 4 * δ)
    (hsHalf : N / 2 ≤ s) :
    |(2 * δ * (d - 2) * (d * s - 4 * δ * (d - 2)) /
        (2 * δ * s ^ 2)) - ((d - 1) * (d - 2) / N)| ≤
      10000 * (1 / n + δ / n ^ 2) := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hspos : 0 < s := by nlinarith [hsHalf, hNpos]
  have hYeq :
      2 * δ * (d - 2) * (d * s - 4 * δ * (d - 2)) /
          (2 * δ * s ^ 2) =
        d * (d - 2) / s - 4 * δ * (d - 2) ^ 2 / s ^ 2 := by
    field_simp [ne_of_gt hδ, ne_of_gt hspos]
  let U : ℝ := d * (d - 2) / s - d * (d - 2) / N
  let V : ℝ := d * (d - 2) / N - (d - 1) * (d - 2) / N
  let W : ℝ := -4 * δ * (d - 2) ^ 2 / s ^ 2
  have hdecomp :
      2 * δ * (d - 2) * (d * s - 4 * δ * (d - 2)) /
          (2 * δ * s ^ 2) - ((d - 1) * (d - 2) / N) = U + V + W := by
    rw [hYeq]
    dsimp [U, V, W]
    ring
  have hU : U ≤ 100 * δ / n ^ 2 := by
    dsimp [U]
    exact mckayWormaldP1_baseline_capacity_shift_le
      hn hd hδ hN hs hsHalf
  have hV := mckayWormaldP1_baseline_degree_shift_le hn hd hN
  have hW : |W| ≤ 100 * δ / n ^ 2 := by
    dsimp [W]
    exact mckayWormaldP1_baseline_residual_correction_le
      hn hd hδ hN hs hsHalf
  rw [hdecomp]
  have hU0 : 0 ≤ U := by
    have hcoef : 0 ≤ d * (d - 2) := by
      exact mul_nonneg (by linarith) (by linarith)
    have hinv : 1 / N ≤ 1 / s := by
      apply (div_le_div_iff₀ hNpos hspos).2
      nlinarith [show s ≤ N by nlinarith [hs, hδ]]
    have hidentity :
        U = d * (d - 2) * (1 / s - 1 / N) := by
      dsimp [U]
      ring
    rw [hidentity]
    exact mul_nonneg hcoef (sub_nonneg.mpr hinv)
  have hV0 : 0 ≤ V := hV.1
  have hVbound : V ≤ 100 / n := hV.2
  have hWlower : -|W| ≤ W := neg_abs_le W
  have hWupper : W ≤ |W| := le_abs_self W
  have hU' : U ≤ 100 * (δ / n ^ 2) := by
    calc
      U ≤ 100 * δ / n ^ 2 := hU
      _ = 100 * (δ / n ^ 2) := by ring
  have hV' : V ≤ 100 * (1 / n) := by
    calc
      V ≤ 100 / n := hVbound
      _ = 100 * (1 / n) := by ring
  have hW' : |W| ≤ 100 * (δ / n ^ 2) := by
    calc
      |W| ≤ 100 * δ / n ^ 2 := hW
      _ = 100 * (δ / n ^ 2) := by ring
  have hninv : 0 ≤ 1 / n := by positivity
  have hδinv : 0 ≤ δ / n ^ 2 := by positivity
  have hlower : -(100 * (δ / n ^ 2)) ≤ U + V + W := by
    nlinarith [hU0, hV0, hWlower, hW']
  have hupper : U + V + W ≤ 100 * (1 / n) + 200 * (δ / n ^ 2) := by
    nlinarith [hU', hV', hWupper, hW']
  apply (abs_le).2
  constructor
  · nlinarith [hlower, hninv, hδinv]
  · nlinarith [hupper, hninv, hδinv]

end
end
end Games.FeigeKilian
