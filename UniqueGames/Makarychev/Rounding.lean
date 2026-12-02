import UniqueGames.Makarychev.Normalization

/-!
# The ball-cutting rounding: its deterministic core

Reference: arXiv:0903.0367, §2 ("Algorithm"): the paragraph defining `σ_vw`, Lemma 2.2,
Corollary 2.3, and the geometric parts of Lemmas 2.5 and 2.9.

The rounding picks a random initial vertex `u`, a random initial label `i`, a random threshold
`t ∈ [0, ‖uᵢ‖²]` and a random radius `r ∈ [R, 2R]`, and assigns to `v` the unique element of

`S_v = {p : ‖v_p‖² ≥ t and ‖ṽ_p − ũᵢ‖² ≤ r}`

when there is one. Two facts about this rounding do **not** involve the randomness at all, and
they are the ones proved here:

* `ballSet_subsingleton` / `eq_of_mem_ballSet` (Corollary 2.3): `S_v` never has two elements,
  and if `p ∈ S_v` and `q ∈ S_w` then `q` is determined by `p`. This is where the `ℓ₂²`
  triangle inequalities of Lemma 2.1 are used: two labels of the same vertex are at squared
  distance exactly `2`, and `S_v` has diameter at most `4R < 2`.
* `normSq_sub_half_le` (the geometric step of Lemma 2.9): a mismatched label is expensive:
  if `π_{vw}(p)` is far from `p` in the normalized picture, then `‖v_p − w_{π(p)}‖² ≥ ‖v_p‖²/2`
  in the original one.

The probabilistic accounting (Lemmas 2.4, 2.5, 2.7 and 2.8) is in
`UniqueGames.Makarychev.Sampling`, which draws `t` and `r` from finite grids rather than from
intervals; see the deviation recorded there.

Throughout, `R` is the paper's fixed radius scale, subject to `R < 1/4`.
-/

namespace UniqueGames.Makarychev

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H K : Type*}
variable [Fintype V] [Fintype Lab]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

namespace NormalizedLabeling

variable (N : NormalizedLabeling V Lab K)

/-- **Two labels of the same vertex are at squared distance exactly `2`.** They are orthogonal
unit vectors: this is the quantitative content of Lemma 2.1(3) and (4), and everything the
rounding knows about how far apart labels are.

Both must be non-zero: Lemma 2.1(3) is a statement about the non-zero vectors of the solution,
and a vanishing one normalizes to `0` (`IsNormalizationOf.eq_zero_iff`). In the rounding this
costs nothing: every label in a ball `S_v` has `‖v_p‖² ≥ t > 0`, see
`ne_zero_of_mem_ballSet`. -/
theorem dist2_same_vertex (u : V) (i j : Lab) (hij : i ≠ j)
    (hi : N.vec u i ≠ 0) (hj : N.vec u j ≠ 0) : N.dist2 (u, i) (u, j) = 2 := by
  unfold dist2
  rw [norm_sub_sq_eq, N.norm_eq_one_of_ne_zero hi, N.norm_eq_one_of_ne_zero hj,
    N.orthogonal u i j hij]
  norm_num

/-- **`σ_vw` is well defined** (arXiv:0903.0367, the paragraph after the algorithm).  A label of
`v` has at most one label of `w` within squared distance `4R`, as soon as `8R < 2`: two such
would be at distance at most `8R` from each other, but distinct labels are at distance `2`. -/
theorem eq_of_dist2_le {R : ℝ} (hR : 8 * R < 2) {v w : V} {p q q' : Lab}
    (hq : N.vec w q ≠ 0) (hq' : N.vec w q' ≠ 0)
    (h1 : N.dist2 (v, p) (w, q) ≤ 4 * R) (h2 : N.dist2 (v, p) (w, q') ≤ 4 * R) : q = q' := by
  by_contra hne
  have htri : N.dist2 (w, q) (w, q') ≤ N.dist2 (w, q) (v, p) + N.dist2 (v, p) (w, q') :=
    N.dist2_triangle _ _ _
  rw [N.dist2_same_vertex w q q' hne hq hq', N.dist2_comm (w, q) (v, p)] at htri
  linarith

/-- **The far-apart bound behind Lemma 2.9.** If `q'` is the label matched to `p` (squared
distance at most `4R`) and `q ≠ q'`, then `q` is at squared distance at least `2 − 4R` from
`p`. This is the inequality
`‖ṽ_p − w̃_{π(p)}‖² ≥ ‖w̃_{π(p)} − w̃_{σ(p)}‖² − ‖ṽ_p − w̃_{σ(p)}‖² ≥ 2 − 4R` of the paper. -/
theorem dist2_ge_of_ne {R : ℝ} {v w : V} {p q q' : Lab} (hne : q ≠ q')
    (hq : N.vec w q ≠ 0) (hq' : N.vec w q' ≠ 0)
    (h : N.dist2 (v, p) (w, q') ≤ 4 * R) : 2 - 4 * R ≤ N.dist2 (v, p) (w, q) := by
  have htri : N.dist2 (w, q) (w, q') ≤ N.dist2 (w, q) (v, p) + N.dist2 (v, p) (w, q') :=
    N.dist2_triangle _ _ _
  rw [N.dist2_same_vertex w q q' hne hq hq', N.dist2_comm (w, q) (v, p)] at htri
  linarith

/-! ## The ball `S_v` -/

/-- **`S_v`** of the algorithm: the labels of `v` that are heavy enough (`‖v_p‖² ≥ t`) and close
enough to the initial pair `(u, i)` in the normalized picture (`‖ṽ_p − ũᵢ‖² ≤ r`). -/
def ballSet (N : NormalizedLabeling V Lab K) (L : VectorLabeling V Lab H) (u : V) (i : Lab)
    (t r : ℝ) (v : V) : Set Lab :=
  {p | t ≤ ‖L.vec v p‖ ^ 2 ∧ N.dist2 (v, p) (u, i) ≤ r}

variable {L : VectorLabeling V Lab H} {u : V} {i : Lab} {t r : ℝ}

theorem mem_ballSet {v : V} {p : Lab} :
    p ∈ ballSet N L u i t r v ↔ t ≤ ‖L.vec v p‖ ^ 2 ∧ N.dist2 (v, p) (u, i) ≤ r := Iff.rfl

/-- **Every label in a ball has a non-zero normalized vector.** Membership forces
`‖v_p‖² ≥ t > 0`, so `v_p ≠ 0` and Lemma 2.1(3) applies to it.

This is what makes the restriction of property 3 to the non-zero vectors harmless for the
rounding: the algorithm never looks at a label whose vector vanishes. (`t` is drawn uniformly
from `[0, ‖uᵢ‖²]`, so `t > 0` almost surely.) -/
theorem ne_zero_of_mem_ballSet (hN : IsNormalizationOf N L) (ht : 0 < t) {v : V} {p : Lab}
    (hp : p ∈ ballSet N L u i t r v) : N.vec v p ≠ 0 := by
  have hpos : (0 : ℝ) < ‖L.vec v p‖ ^ 2 := lt_of_lt_of_le ht hp.1
  refine fun h => absurd ((hN.eq_zero_iff v p).mp h) ?_
  intro h0
  rw [h0] at hpos
  simp at hpos

/-- **Balls at two vertices are close** (Lemma 2.2): if `p ∈ S_v` and `q ∈ S_w` then both are within
`r ≤ 2R` of the initial pair, hence within `4R` of each other. -/
theorem dist2_le_of_mem_ballSet {R : ℝ} (hr : r ≤ 2 * R) {v w : V} {p q : Lab}
    (hp : p ∈ ballSet N L u i t r v) (hq : q ∈ ballSet N L u i t r w) :
    N.dist2 (v, p) (w, q) ≤ 4 * R := by
  have htri : N.dist2 (v, p) (w, q) ≤ N.dist2 (v, p) (u, i) + N.dist2 (u, i) (w, q) :=
    N.dist2_triangle _ _ _
  rw [N.dist2_comm (u, i) (w, q)] at htri
  have h1 := hp.2
  have h2 := hq.2
  linarith

/-- **Corollary 2.3, second half**: if `p ∈ S_v` then any `q ∈ S_w` is *determined* by `p`:
`S_w` is either empty or the singleton `{σ_vw(p)}`. Hence every `S_w` has at most one element,
and the labels the rounding hands out at different vertices are matched to one another. -/
theorem eq_of_mem_ballSet (hN : IsNormalizationOf N L) (ht : 0 < t) {R : ℝ} (hr : r ≤ 2 * R)
    (hR : 8 * R < 2) {v w : V} {p q q' : Lab}
    (hp : p ∈ ballSet N L u i t r v) (hq : q ∈ ballSet N L u i t r w)
    (hq' : q' ∈ ballSet N L u i t r w) : q = q' :=
  N.eq_of_dist2_le hR (N.ne_zero_of_mem_ballSet hN ht hq) (N.ne_zero_of_mem_ballSet hN ht hq')
    (N.dist2_le_of_mem_ballSet (L := L) hr hp hq)
    (N.dist2_le_of_mem_ballSet (L := L) hr hp hq')

/-- **Corollary 2.3, first half**: `S_v` never contains two labels, so "if `S_v` contains
exactly one element" is the only interesting case of the algorithm. -/
theorem ballSet_subsingleton (hN : IsNormalizationOf N L) (ht : 0 < t) {R : ℝ} (hr : r ≤ 2 * R)
    (hR : 8 * R < 2) (v : V) : (ballSet N L u i t r v).Subsingleton :=
  fun _p hp _q hq => N.eq_of_mem_ballSet hN ht hr hR hp hp hq

end NormalizedLabeling

/-! ## The geometric step of Lemma 2.9

A label that the rounding matches wrongly is expensive for the SDP: Lemma 2.1(5) converts a
*large* normalized distance into a *large* original distance, measured against `‖v_p‖²`. -/

/-- **Lemma 2.9, geometric step.** If `p` and `q` are at normalized squared distance at least
`1`, then `‖v_p − w_q‖² ≥ ‖v_p‖²/2`.

Together with `NormalizedLabeling.dist2_ge_of_ne` and `R ≤ 1/4` (so that `2 − 4R ≥ 1`), this is
the paper's "hence, by Lemma 2.1(5), `‖v_p − w_{π(p)}‖² ≥ ‖v_p‖²/2`". -/
theorem normSq_sub_half_le {N : NormalizedLabeling V Lab K} {L : VectorLabeling V Lab H}
    (hN : IsNormalizationOf N L) {v w : V} {p q : Lab} (h : 1 ≤ N.dist2 (v, p) (w, q)) :
    ‖L.vec v p‖ ^ 2 / 2 ≤ ‖L.vec v p - L.vec w q‖ ^ 2 := by
  set M := max (‖L.vec w q‖ ^ 2) (‖L.vec v p‖ ^ 2) with hM
  have hdist := hN.dist_le w v q p
  have h1 : (1 : ℝ) ≤ 2 * ‖L.vec v p - L.vec w q‖ ^ 2 / M := le_trans h hdist
  have hMnn : 0 ≤ M := le_max_of_le_left (by positivity)
  -- `M = 0` would make the right-hand side `0`, contradicting `1 ≤ ·`.
  rcases eq_or_lt_of_le hMnn with hM0 | hMpos
  · rw [← hM0, div_zero] at h1
    linarith
  · rw [le_div_iff₀ hMpos, one_mul] at h1
    have hle : ‖L.vec v p‖ ^ 2 ≤ M := le_max_right _ _
    linarith

/-! ## The geometric steps of Lemma 2.5

Lemma 2.5 estimates the probability that `v` gets a label at all. Its two displayed
inequalities are deterministic consequences of Lemma 2.1(5) and of the SDP constraint (5); the
surrounding averaging argument is not. -/

/-- **Lemma 2.5, first display.** If some label `q` of `u` is within `‖v_p‖²·R/2` of `v_p` in
the *original* solution, then it is within `R` of it in the *normalized* one:

`‖ũ_q − ṽ_p‖² ≤ 2‖u_q − v_p‖² / max(‖u_q‖², ‖v_p‖²) ≤ R`.

So `q` is matched to `p`, and the radius test `‖ṽ_p − ũ_q‖² ≤ r` passes with probability one
(the random radius `r` is at least `R`). -/
theorem dist2_le_of_close {N : NormalizedLabeling V Lab K} {L : VectorLabeling V Lab H}
    (hN : IsNormalizationOf N L) {R : ℝ} (hR : 0 ≤ R) {u v : V} {q p : Lab}
    (hp : L.vec v p ≠ 0)
    (h : ‖L.vec v p - L.vec u q‖ ^ 2 ≤ ‖L.vec v p‖ ^ 2 * R / 2) :
    N.dist2 (v, p) (u, q) ≤ R := by
  have ha : (0 : ℝ) < ‖L.vec v p‖ ^ 2 := by
    have := norm_pos_iff.mpr hp; positivity
  have hM : ‖L.vec v p‖ ^ 2 ≤ max (‖L.vec u q‖ ^ 2) (‖L.vec v p‖ ^ 2) := le_max_right _ _
  have hMpos : (0 : ℝ) < max (‖L.vec u q‖ ^ 2) (‖L.vec v p‖ ^ 2) := lt_of_lt_of_le ha hM
  have hdist := hN.dist_le u v q p
  have hnum : 2 * ‖L.vec v p - L.vec u q‖ ^ 2 ≤ ‖L.vec v p‖ ^ 2 * R := by linarith
  have hstep : 2 * ‖L.vec v p - L.vec u q‖ ^ 2 /
      max (‖L.vec u q‖ ^ 2) (‖L.vec v p‖ ^ 2) ≤ R := by
    rw [div_le_iff₀ hMpos]
    nlinarith [mul_nonneg hR (sub_nonneg.2 hM)]
  exact le_trans hdist hstep

/-- **Lemma 2.5, second display.** `min(‖v_p‖², ‖u_q‖²) ≥ ‖v_p‖² − ‖u_q − v_p‖² ≥ ‖v_p‖²/2`.
The first inequality is the SDP constraint (5), the second the closeness hypothesis. -/
theorem half_normSq_le_min {L : VectorLabeling V Lab H} (hfeas : SDPFeasible L) {R : ℝ}
    (hR : R ≤ 1) {u v : V} {q p : Lab}
    (h : ‖L.vec v p - L.vec u q‖ ^ 2 ≤ ‖L.vec v p‖ ^ 2 * R / 2) :
    ‖L.vec v p‖ ^ 2 / 2 ≤ min (‖L.vec v p‖ ^ 2) (‖L.vec u q‖ ^ 2) := by
  have ha : (0 : ℝ) ≤ ‖L.vec v p‖ ^ 2 := by positivity
  refine le_min (by linarith) ?_
  have hfe := hfeas.normSq_le v u p q
  nlinarith [mul_nonneg ha (sub_nonneg.2 hR)]

/-- The form in which Lemma 2.9 uses `NormalizedLabeling.dist2_ge_of_ne` and
`normSq_sub_half_le`: a label `q` different from the one matched to `p` costs the SDP at least
`‖v_p‖²/2` on the edge `(v, w)`. -/
theorem normSq_sub_half_le_of_ne {N : NormalizedLabeling V Lab K} {L : VectorLabeling V Lab H}
    (hN : IsNormalizationOf N L) {R : ℝ} (hR : R ≤ 1 / 4) {v w : V} {p q q' : Lab}
    (hne : q ≠ q') (hq' : N.vec w q' ≠ 0) (h : N.dist2 (v, p) (w, q') ≤ 4 * R) :
    ‖L.vec v p‖ ^ 2 / 2 ≤ ‖L.vec v p - L.vec w q‖ ^ 2 := by
  -- If `w_q` vanishes the claim is immediate: the distance to it is `‖v_p‖²` itself.
  by_cases hq0 : N.vec w q = 0
  · have h0 : L.vec w q = 0 := (hN.eq_zero_iff w q).mp hq0
    rw [h0, sub_zero]
    have : (0 : ℝ) ≤ ‖L.vec v p‖ ^ 2 := by positivity
    linarith
  refine normSq_sub_half_le hN ?_
  have := N.dist2_ge_of_ne hne hq0 hq' h
  linarith

end

end UniqueGames.Makarychev
