import Expanders.ZigZag.TensorGraph
import Expanders.ZigZag.Product

/-!
# The RVW recursion (RVW §3.2): per-step composition bound and the analytic recurrence

This file formalizes the eigenvalue analysis of the expander recursion of Reingold, Vadhan and
Wigderson (RVW, "Entropy waves, the zig-zag graph product, and new constant-degree expanders"),
and defines `SpectralExpanderFamily`, the constant-degree expander families with a uniform
spectral gap that the recursion produces.

## Main results

* `lambda2_zigzag_sq_tensor_le` — **the per-step composition bound.**  For one level of the
  recursion, where the new graph is `zigzag (sq (tensorGraph Ga Gb)) H`, the second
  eigenvalue is bounded by `(max (lambda2 Ga) (lambda2 Gb))^2 + lambda2 H + (lambda2 H)^2`.
  This chains the three bounds
  `lambda2_tensorGraph_le`, `lambda2_sq_le` and `zigzag_lambda2_bound`.

* `rvw_recurrence_invariant` — **the analytic recurrence solution.**  For `0 ≤ λ ≤ 1/5`,
  any nonnegative real sequence `μ` with `μ 0 ≤ 2/5` obeying
  `μ (t+1) ≤ max (μ t) (μ t ^ 2 + λ + λ^2)` stays `≤ 2/5` forever, because the interval
  `[0, 2/5]` is invariant under `f(x) = x^2 + λ + λ^2`.

* `rvw_recurrence_gap` — the threshold corollary: `μ t < 1` for all `t`, a constant gap.

* `SpectralExpanderFamily` — a structure capturing "a constant-degree expander family with a
  uniform spectral gap `lam < 1`", the object the recursion produces and the input of the
  conversion to Dinur's edge expanders.
-/

open scoped BigOperators

namespace Expanders.ZigZag

/-! ## The per-step composition bound -/

section Composition

variable {Va Vb : Type*} [Fintype Va] [DecidableEq Va] [Fintype Vb] [DecidableEq Vb]

/-- Monotonicity of the squaring step on `lambda2`: since `lambda2` is nonnegative and
`lambda2 (sq G) ≤ (lambda2 G)^2`, and `lambda2 G ≤ b`, we get `lambda2 (sq G) ≤ b^2`. -/
lemma lambda2_sq_le_sq_of_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) {b : ℝ} (hb : lambda2 G ≤ b) :
    lambda2 (sq G) ≤ b ^ 2 := by
  have h1 : lambda2 (sq G) ≤ lambda2 G ^ 2 := lambda2_sq_le hD G
  have h2 : lambda2 G ^ 2 ≤ b ^ 2 := by
    have hnn : 0 ≤ lambda2 G := lambda2_nonneg G
    nlinarith [hnn, hb]
  exact le_trans h1 h2

set_option maxHeartbeats 1000000 in
/-- **Per-step composition bound** (one level of the RVW recursion).

For one recursion level the new graph is `zigzag (sq (tensorGraph Ga Gb)) H`, where
`Ga, Gb` have the same degree `Dsq` and `H` is indexed by the edge-label type of the
square `(Ga ⊗ Gb)²`, i.e. `Fin ((Dsq*Dsq)*(Dsq*Dsq))`.  Its second eigenvalue obeys
`λ ≤ (max (lambda2 Ga) (lambda2 Gb))^2 + lambda2 H + (lambda2 H)^2`.

The proof chains three spectral bounds:
`lambda2_tensorGraph_le`, then `lambda2_sq_le` (through `lambda2_sq_le_sq_of_le`), then
`zigzag_lambda2_bound`. -/
theorem lambda2_zigzag_sq_tensor_le [Nonempty Vb] {Dsq Dh : ℕ}
    (hDsq : 0 < Dsq) (hDh : 0 < Dh)
    (Ga : RotationGraph Va Dsq) (Gb : RotationGraph Vb Dsq)
    (H : RotationGraph (Fin ((Dsq * Dsq) * (Dsq * Dsq))) Dh) :
    lambda2 (zigzag (sq (tensorGraph Ga Gb)) H)
      ≤ (max (lambda2 Ga) (lambda2 Gb)) ^ 2 + lambda2 H + (lambda2 H) ^ 2 := by
  have hDsqDsq : 0 < Dsq * Dsq := Nat.mul_pos hDsq hDsq
  -- Step 1: tensor bound.
  have htensor : lambda2 (tensorGraph Ga Gb) ≤ max (lambda2 Ga) (lambda2 Gb) :=
    lambda2_tensorGraph_le hDsq hDsq Ga Gb
  -- Step 2: monotone squaring of the tensor graph.
  have hsq : lambda2 (sq (tensorGraph Ga Gb))
      ≤ (max (lambda2 Ga) (lambda2 Gb)) ^ 2 :=
    lambda2_sq_le_sq_of_le hDsqDsq (tensorGraph Ga Gb) htensor
  -- Step 3: zig-zag bound, with `lam₁ := (max ..)^2` and `lam₂ := lambda2 H`; the first
  -- factor `sq (tensorGraph Ga Gb)` has degree `(Dsq*Dsq)*(Dsq*Dsq)`.
  have hD1 : 0 < (Dsq * Dsq) * (Dsq * Dsq) := Nat.mul_pos hDsqDsq hDsqDsq
  exact zigzag_lambda2_bound hD1 hDh (sq (tensorGraph Ga Gb)) H hsq le_rfl

end Composition

/-! ## The analytic recurrence solution -/

section Analytic

/-- **Interval invariance** for the RVW recurrence.

For `0 ≤ x ≤ 2/5` and `0 ≤ λ ≤ 1/5` the map `f(x) = x^2 + λ + λ^2` keeps `x` in `[0, 2/5]`:
`x^2 + λ + λ^2 ≤ (2/5)^2 + 1/5 + 1/25 = 4/25 + 5/25 + 1/25 = 10/25 = 2/5`. -/
lemma rvw_step_le {x lam : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 5)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5) :
    x ^ 2 + lam + lam ^ 2 ≤ 2 / 5 := by
  nlinarith [hx0, hx, hlam0, hlam]

/-- **One inductive step of the recurrence invariant.**

If `0 ≤ a ≤ 2/5`, `0 ≤ λ ≤ 1/5` and `b ≤ max a (a ^ 2 + λ + λ^2)`, then `b ≤ 2/5`. -/
lemma rvw_next_le {a b lam : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5)
    (hb : b ≤ max a (a ^ 2 + lam + lam ^ 2)) :
    b ≤ 2 / 5 := by
  refine le_trans hb (max_le ha ?_)
  exact rvw_step_le ha0 ha hlam0 hlam

/-- **The analytic recurrence solution.**

For `0 ≤ λ ≤ 1/5`, any *nonnegative* real sequence `μ` with `μ 0 ≤ 2/5` obeying the
RVW recurrence `μ (t+1) ≤ max (μ t) (μ t ^ 2 + λ + λ^2)` stays `≤ 2/5` for all `t`.

The nonnegativity hypothesis `hμnn` holds in the application (`μ t` is a maximum of
nonnegative second eigenvalues) and is needed to control `μ t ^ 2`: without it the statement
is false, since a large negative `μ t` makes `μ t ^ 2` large. -/
theorem rvw_recurrence_invariant {lam : ℝ} {μ : ℕ → ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5)
    (hμnn : ∀ t, 0 ≤ μ t) (hμ0 : μ 0 ≤ 2 / 5)
    (hrec : ∀ t, μ (t + 1) ≤ max (μ t) (μ t ^ 2 + lam + lam ^ 2)) :
    ∀ t, μ t ≤ 2 / 5 := by
  intro t
  induction t with
  | zero => exact hμ0
  | succ n ih => exact rvw_next_le (hμnn n) ih hlam0 hlam (hrec n)

/-- **Threshold corollary**: under the hypotheses of `rvw_recurrence_invariant`, `μ t < 1`
for all `t` (from `μ t ≤ 2/5`), a constant spectral gap. -/
theorem rvw_recurrence_gap {lam : ℝ} {μ : ℕ → ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 5)
    (hμnn : ∀ t, 0 ≤ μ t) (hμ0 : μ 0 ≤ 2 / 5)
    (hrec : ∀ t, μ (t + 1) ≤ max (μ t) (μ t ^ 2 + lam + lam ^ 2)) :
    ∀ t, μ t < 1 := by
  intro t
  have h := rvw_recurrence_invariant hlam0 hlam hμnn hμ0 hrec t
  linarith

end Analytic

/-! ## Expander families with a uniform spectral gap -/

/-- **A constant-degree expander family with a uniform spectral gap.**

This is the object the RVW recursion produces and the conversion to Dinur's edge expanders
starts from:

* a fixed degree `deg > 0`;
* a uniform second-eigenvalue bound `lam < 1` (the spectral gap, e.g. `lam = 2/5`);
* a family of rotation graphs `graph i` of that degree, indexed by `i : ℕ`;
* with vertex counts that grow without bound (`card_unbounded`), so the family is infinite;
* each member satisfying `lambda2 (graph i) ≤ lam`. -/
structure SpectralExpanderFamily where
  /-- The common (constant) degree of every graph in the family. -/
  deg : ℕ
  /-- The uniform bound on the second eigenvalue of every graph in the family. -/
  lam : ℝ
  /-- The degree is positive. -/
  deg_pos : 0 < deg
  /-- The spectral bound is below `1`: a constant gap. -/
  lam_lt_one : lam < 1
  /-- The vertex type of the `i`-th graph in the family. -/
  vtype : ℕ → Type
  /-- Each vertex type is finite. -/
  vtypeFintype : ∀ i, Fintype (vtype i)
  /-- Each vertex type has decidable equality (needed for `RotationGraph`). -/
  vtypeDecEq : ∀ i, DecidableEq (vtype i)
  /-- The `i`-th rotation graph of the family, of the common degree `deg`. -/
  graph : ∀ i, @RotationGraph (vtype i) (vtypeFintype i) (vtypeDecEq i) deg
  /-- The family is infinite: vertex counts grow without bound. -/
  card_unbounded : ∀ N, ∃ i, N ≤ @Fintype.card (vtype i) (vtypeFintype i)
  /-- Every member satisfies the uniform second-eigenvalue bound. -/
  lambda2_le : ∀ i,
    @lambda2 (vtype i) (vtypeFintype i) (vtypeDecEq i) deg (graph i) ≤ lam

end Expanders.ZigZag
