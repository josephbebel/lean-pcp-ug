import UniqueGames.AKKSTV.Basic

/-!
# How to play unique games on expanders: definitions

Reference: Konstantin Makarychev, Yury Makarychev, *How to Play Unique Games on Expanders*,
arXiv:0903.0367.

This paper improves Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV, formalized in
`UniqueGames.AKKSTV`): on a `(1−ε)`-satisfiable unique game whose constraint graph is an expander,
it produces a labeling of value `1 − C·ε/h_G`, where `h_G` is the **edge expansion**, in place of
AKKSTV's `1 − C·(ε/λ_G)·log(λ_G/ε)` in terms of the **spectral gap**. Since Cheeger gives
`h_G²/8 ≤ λ_G ≤ h_G`, the new bound is never worse and can be much better.

Two ingredients:

* the *normalization* of Chlamtac–Makarychev–Makarychev (CMM; Lemma 2.1 of the paper, proved in a
  different paper), which replaces the SDP vectors by unit vectors satisfying `ℓ₂²` triangle
  inequalities;
* a random-radius ball-cutting rounding, analysed against the edge expansion.

This file defines edge expansion, normalized vector labelings and the two extra SDP constraints.
It uses the vector relaxation of `UniqueGames.VectorRelaxation` and the unique-game instances of
`UniqueGames.AKKSTV`.
-/

namespace UniqueGames.Makarychev

open SDP AKKSTV
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Edge expansion -/

/-- The edge mass leaving a set of vertices, under the instance's edge distribution. -/
def cutMass [DecidableEq V] (U : UGInstance V Lab) (S : Finset V) : ℝ := by
  classical
  exact U.edges.prob fun e => e.1 ∈ S ∧ e.2 ∉ S

theorem cutMass_nonneg [DecidableEq V] (U : UGInstance V Lab) (S : Finset V) :
    0 ≤ cutMass U S := by
  classical
  exact U.edges.prob_nonneg _

/-- **`h`-edge-expansion.** The probability of an ordered edge leaving a cut is at least
`h · min(|S|, |Sᶜ|)/|V|`. For uniform symmetric orientations of an undirected graph, the
optimal `h` is half the paper's undirected-edge `h_G`. See E17 in `ERRATA.md`.

Recorded as a property of the instance rather than derived from eigenvalues: the rounding
argument only ever uses this inequality. -/
def HasEdgeExpansion [DecidableEq V] (U : UGInstance V Lab) (h : ℝ) : Prop :=
  ∀ S : Finset V,
    h * (min (S.card : ℝ) ((Sᶜ).card : ℝ) / (Fintype.card V : ℝ)) ≤ cutMass U S

/-- Edge expansion weakens as the constant shrinks. -/
theorem HasEdgeExpansion.mono [DecidableEq V] {U : UGInstance V Lab} {h h' : ℝ}
    (hexp : HasEdgeExpansion U h) (hh : h' ≤ h) :
    HasEdgeExpansion U h' := by
  intro S
  have hnn : 0 ≤ min (S.card : ℝ) ((Sᶜ).card : ℝ) / (Fintype.card V : ℝ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_right hh hnn) (hexp S)

/-! ## Normalized vector labelings (Chlamtac–Makarychev–Makarychev)

Lemma 2.1 of the paper (the CMM normalization) replaces an SDP solution `{uᵢ}` by *normalized*
vectors `{ũᵢ}` that are unit, orthogonal within a vertex, satisfy `ℓ₂²` triangle inequalities across
the whole instance, and distort squared distances by a controlled factor. The triangle inequalities
are what make the ball-cutting rounding work. -/

/-- **A normalized vector labeling**: the output of the CMM normalization.

Properties 1, 3, 4 of Lemma 2.1; properties 2 and 5 relate it back to the original solution and
are carried separately by `IsNormalizationOf`. -/
structure NormalizedLabeling (V Lab H : Type*) [Fintype V] [Fintype Lab]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The normalized vector for a (vertex, label) pair. -/
  vec : V → Lab → H
  /-- **Property 3**, in the paper's form: Lemma 2.1(3) reads "for all **non-zero** vectors
  `uᵢ`, `‖ũᵢ‖² = 1`", and the restriction is necessary (see `not_forall_norm_eq_one_of_zero_vec`).

  A `NormalizedLabeling` does not itself mention the solution it normalizes, so it cannot say
  *which* pairs are the non-zero ones; it records the dichotomy instead, with the convention that
  a vanishing vector normalizes to `0`. `IsNormalizationOf.norm_eq_one` and
  `IsNormalizationOf.eq_zero` determine which alternative holds at which pair, and together they
  say that this dichotomy is the paper's property 3. -/
  unit : ∀ u i, ‖vec u i‖ = 1 ∨ vec u i = 0
  /-- Property 4: distinct labels at a vertex are orthogonal. -/
  orthogonal : ∀ u i j, i ≠ j → ⟪vec u i, vec u j⟫_ℝ = 0
  /-- Property 1: `ℓ₂²` triangle inequalities across the whole instance. -/
  triangle : ∀ u v w i p q,
    ‖vec u i - vec w q‖ ^ 2 ≤ ‖vec u i - vec v p‖ ^ 2 + ‖vec v p - vec w q‖ ^ 2

namespace NormalizedLabeling

variable (N : NormalizedLabeling V Lab H)

/-- The squared `ℓ₂` distance between two (vertex, label) pairs: the pseudometric along which the
ball-cutting rounding cuts. -/
def dist2 (p q : V × Lab) : ℝ := ‖N.vec p.1 p.2 - N.vec q.1 q.2‖ ^ 2

theorem dist2_nonneg (p q : V × Lab) : 0 ≤ N.dist2 p q := by
  unfold dist2
  positivity

theorem dist2_self (p : V × Lab) : N.dist2 p p = 0 := by
  simp [dist2]

theorem dist2_comm (p q : V × Lab) : N.dist2 p q = N.dist2 q p := by
  unfold dist2
  rw [← norm_neg, neg_sub]

/-- **`dist2` satisfies the triangle inequality.** This is property 1 of Lemma 2.1, and it is the
property the ball-cutting rounding needs: squared `ℓ₂` distances are usually *not* a metric, and
normalizing is what makes them one. -/
theorem dist2_triangle (p q r : V × Lab) : N.dist2 p r ≤ N.dist2 p q + N.dist2 q r :=
  N.triangle p.1 q.1 r.1 p.2 q.2 r.2

/-- The half of `unit` that the rounding uses: a normalized vector that is not `0` is a unit
vector.  Combined with `IsNormalizationOf.eq_zero_iff`, "not `0`" is the same as "the original
vector did not vanish". -/
theorem norm_eq_one_of_ne_zero {u : V} {i : Lab} (h : N.vec u i ≠ 0) : ‖N.vec u i‖ = 1 :=
  (N.unit u i).resolve_right h

/-- Normalized vectors lie in the closed unit ball (on the sphere, except where the original
vector vanished). -/
theorem norm_le_one (u : V) (i : Lab) : ‖N.vec u i‖ ≤ 1 := by
  rcases N.unit u i with h | h
  · exact le_of_eq h
  · rw [h]; simp

/-- Normalized vectors lie in the unit ball, so distances are at most `4`. -/
theorem dist2_le_four (p q : V × Lab) : N.dist2 p q ≤ 4 := by
  unfold dist2
  have h : ‖N.vec p.1 p.2 - N.vec q.1 q.2‖ ≤ ‖N.vec p.1 p.2‖ + ‖N.vec q.1 q.2‖ :=
    norm_sub_le _ _
  have h1 := N.norm_le_one p.1 p.2
  have h2 := N.norm_le_one q.1 q.2
  nlinarith [norm_nonneg (N.vec p.1 p.2 - N.vec q.1 q.2), h]

end NormalizedLabeling

/-- **The CMM normalization is faithful to the original solution**: properties 2 and 5 of
Lemma 2.1. Inner products are rescaled by the larger squared norm, and squared distances grow by
at most that same factor (times two).

The normalized vectors may live in a Hilbert space `K` *different* from the space `H` carrying the
original solution, and in general they must: the construction behind Lemma 2.1 tensors `H` with
`L²[0,1]`, and the Gram matrix it prescribes generally has rank larger than `dim H`. (Take
`|Lab| = 1`: then `‖u_i‖ = 1` for every vertex, so `ũ = u` is forced, and the normalized vectors
must satisfy `ℓ₂²` triangle inequalities that `H`'s vectors need not.) -/
structure IsNormalizationOf {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (N : NormalizedLabeling V Lab K)
    (L : VectorLabeling V Lab H) : Prop where
  /-- Property 2. -/
  inner_eq : ∀ u v i j,
    ⟪N.vec u i, N.vec v j⟫_ℝ =
      ⟪L.vec u i, L.vec v j⟫_ℝ / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)
  /-- Property 5. -/
  dist_le : ∀ u v i j,
    ‖N.vec v j - N.vec u i‖ ^ 2 ≤
      2 * ‖L.vec v j - L.vec u i‖ ^ 2 / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)

namespace IsNormalizationOf

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {N : NormalizedLabeling V Lab K} {L : VectorLabeling V Lab H}

/-- **The normalized squared norm is `‖uᵢ‖²/‖uᵢ‖²`** — property 2 at `(u, i, u, i)`. -/
theorem normSq_eq (hN : IsNormalizationOf N L) (u : V) (i : Lab) :
    ‖N.vec u i‖ ^ 2 = ‖L.vec u i‖ ^ 2 / ‖L.vec u i‖ ^ 2 := by
  have h := hN.inner_eq u u i i
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, max_self] at h

/-- **Lemma 2.1(3)**: a **non-zero** vector of the solution normalizes to a *unit* vector. -/
theorem norm_eq_one (hN : IsNormalizationOf N L) {u : V} {i : Lab} (h0 : L.vec u i ≠ 0) :
    ‖N.vec u i‖ = 1 := by
  have hpos : (0 : ℝ) < ‖L.vec u i‖ ^ 2 := by
    have := norm_pos_iff.mpr h0; positivity
  have h := hN.normSq_eq u i
  rw [div_self hpos.ne'] at h
  nlinarith [norm_nonneg (N.vec u i), h]

/-- A **zero** vector of the solution normalizes to `0`.  This is the convention that makes
`NormalizedLabeling.unit`'s dichotomy the paper's property 3: the vectors that are not unit are
exactly those the paper's property 3 says nothing about. -/
theorem eq_zero (hN : IsNormalizationOf N L) {u : V} {i : Lab} (h0 : L.vec u i = 0) :
    N.vec u i = 0 := by
  have h := hN.normSq_eq u i
  rw [h0] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero] at h
  have : ‖N.vec u i‖ = 0 := by nlinarith [norm_nonneg (N.vec u i)]
  exact norm_eq_zero.mp this

/-- `N.vec u i` vanishes exactly where `L.vec u i` does. -/
theorem eq_zero_iff (hN : IsNormalizationOf N L) (u : V) (i : Lab) :
    N.vec u i = 0 ↔ L.vec u i = 0 := by
  refine ⟨fun h => ?_, hN.eq_zero⟩
  by_contra h0
  have := hN.norm_eq_one h0
  rw [h, norm_zero] at this
  exact zero_ne_one this

end IsNormalizationOf

/-- **The *unrestricted* form of property 3 is unsatisfiable when the solution has a zero
vector.**

Property 2 at `(u, i, u, i)` reads `⟪ũᵢ, ũᵢ⟫ = ‖uᵢ‖²/‖uᵢ‖²`, which Lean's `0/0 = 0` turns into
`0` when `uᵢ = 0`; "every `ũᵢ` is a unit vector" says the left-hand side is `1`.

This is not a Lean artefact but the paper's own restriction: Lemma 2.1(3) reads "for **all
non-zero** vectors `uᵢ`, `‖ũᵢ‖² = 1`". A vector labeling of a unique game with `|Lab| ≥ 2`
essentially always has zero vectors (the intended integral solution has exactly one non-zero
vector per vertex), so this is the typical case, not a corner one. It is why
`NormalizedLabeling.unit` is a dichotomy rather than an equation. -/
theorem not_forall_norm_eq_one_of_zero_vec {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {N : NormalizedLabeling V Lab K} {L : VectorLabeling V Lab H}
    {u : V} {i : Lab} (h0 : L.vec u i = 0) (hN : IsNormalizationOf N L) :
    ¬ ∀ u i, ‖N.vec u i‖ = 1 := by
  intro hall
  have := hall u i
  rw [hN.eq_zero h0, norm_zero] at this
  exact zero_ne_one this

/-! ## The SDP constraints the normalization needs

A `VectorLabeling` (`UniqueGames.VectorRelaxation`) carries only the constraints
`⟪uᵢ, u_j⟫ = 0` for `i ≠ j` and `∑ᵢ ‖uᵢ‖² = 1` (constraints (1) and (2) of the SDP in §1.3 of the
paper), and constraint (4), `‖uᵢ − v_j‖² ≤ ‖uᵢ‖² + ‖v_j‖²`, in the equivalent form `⟪uᵢ, v_j⟫ ≥ 0`.

The Makarychev–Makarychev SDP has two more constraints, (3) and (5), and Lemma 2.1 needs both.
They are recorded here as a hypothesis of the normalization theorem: they hold in the intended
integral solution, so imposing them keeps the program a relaxation. -/

/-- **The two extra `ℓ₂²` constraints of the Makarychev–Makarychev SDP.**

`triangle` is constraint (3) and `normSq_le` is constraint (5) of the SDP in §1.3 of
arXiv:0903.0367. Both hold in the intended integral solution (where every `uᵢ` is `0` or a fixed
unit vector), so this is still a relaxation. -/
structure SDPFeasible (L : VectorLabeling V Lab H) : Prop where
  /-- Constraint (3): `ℓ₂²` triangle inequalities on the original vectors. -/
  triangle : ∀ u v w i j l,
    ‖L.vec u i - L.vec w l‖ ^ 2 ≤ ‖L.vec u i - L.vec v j‖ ^ 2 + ‖L.vec v j - L.vec w l‖ ^ 2
  /-- Constraint (5): `‖uᵢ‖² ≤ ‖uᵢ − v_j‖² + ‖v_j‖²`. -/
  normSq_le : ∀ u v i j,
    ‖L.vec u i‖ ^ 2 ≤ ‖L.vec u i - L.vec v j‖ ^ 2 + ‖L.vec v j‖ ^ 2

namespace SDPFeasible

variable {L : VectorLabeling V Lab H}

/-- Expansion of a squared distance in `H`. -/
theorem _root_.UniqueGames.Makarychev.norm_sub_sq_eq (x y : H) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_sub_self, real_inner_comm y x]
  ring

/-- Constraint (5) in inner-product form: `⟪uᵢ, v_j⟫ ≤ ‖v_j‖²`. Together with the
symmetric instance this says `⟪uᵢ, v_j⟫ ≤ min(‖uᵢ‖², ‖v_j‖²)`. -/
theorem inner_le_normSq (h : SDPFeasible L) (u v : V) (i j : Lab) :
    ⟪L.vec u i, L.vec v j⟫_ℝ ≤ ‖L.vec v j‖ ^ 2 := by
  have := h.normSq_le u v i j
  rw [norm_sub_sq_eq] at this
  linarith

/-- Constraint (3) in inner-product form: `⟪uᵢ, v_j⟫ + ⟪v_j, w_l⟫ ≤ ‖v_j‖² + ⟪uᵢ, w_l⟫`. -/
theorem inner_add_inner_le (h : SDPFeasible L) (u v w : V) (i j l : Lab) :
    ⟪L.vec u i, L.vec v j⟫_ℝ + ⟪L.vec v j, L.vec w l⟫_ℝ ≤
      ‖L.vec v j‖ ^ 2 + ⟪L.vec u i, L.vec w l⟫_ℝ := by
  have := h.triangle u v w i j l
  rw [norm_sub_sq_eq, norm_sub_sq_eq, norm_sub_sq_eq] at this
  linarith

end SDPFeasible

end

end UniqueGames.Makarychev
