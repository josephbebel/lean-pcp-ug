import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# From non-unique games to Boolean unique games: the construction

Reference: Ronen Eldan, Dana Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique
Games*, ECCC TR20-093.

The paper reduces a "Boolean Unique Games Conjecture" (gap `1 − δ` vs. `1 − Cδ`) to a PCP theorem
for the Subspaces Near-Intersection problem (Definition 1.6): label each vertex of a graph with a
unit vector `σ(v)` in the kernel of a prescribed matrix `A_v`, maximizing the number of edges on
which the two labels agree after projecting orthogonally to the edge's vector `Θ_e`.

The Boolean unique game is obtained by replacing each unit vector by its half-space encoding
`x ↦ sign⟨σ, x⟩` on Gaussian space (Definition 3.1), folded so that the encodings are
anti-symmetric, `0`-homogeneous, and constant along the constraint directions
(Definitions 3.2–3.4).

This file gives the geometry: orthogonal projection away from a unit vector, the half-space
encoding, the two foldings that are geometric rather than analytic, the Subspaces
Near-Intersection instance (`SNIInstance`), and the completeness of the consistency test (§3.1):
if two labels agree after projection, their half-space encodings agree on the whole orthogonal
complement (`halfspaceEnc_eq_of_projPerp_eq`).

The analytic core (Theorem 1.8, concentration of the degree-`d` part under restriction to a
random hyperplane) is `concentration_degree_d` in `UniqueGames.EldanMoshkovitz.ConcentrationFinal`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Projection orthogonal to a unit vector -/

/-- Orthogonal projection away from `θ`: `Proj_{θ^⊥}(x) = x − ⟨θ, x⟩ θ`. -/
def projPerp (θ x : H) : H := x - ⟪θ, x⟫_ℝ • θ

@[simp]
theorem projPerp_apply (θ x : H) : projPerp θ x = x - ⟪θ, x⟫_ℝ • θ := rfl

/-- The projection lands in `θ^⊥`, for a unit vector `θ`. -/
theorem inner_projPerp_self {θ : H} (hθ : ‖θ‖ = 1) (x : H) :
    ⟪θ, projPerp θ x⟫_ℝ = 0 := by
  have hnorm : ⟪θ, θ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hθ]
    norm_num
  rw [projPerp, inner_sub_right, real_inner_smul_right, hnorm]
  ring

/-- `projPerp` is idempotent on a unit vector's orthogonal complement. -/
theorem projPerp_idem {θ : H} (hθ : ‖θ‖ = 1) (x : H) :
    projPerp θ (projPerp θ x) = projPerp θ x := by
  show projPerp θ x - ⟪θ, projPerp θ x⟫_ℝ • θ = projPerp θ x
  rw [inner_projPerp_self hθ x, zero_smul, sub_zero]

/-- Against a test vector `x` orthogonal to `θ`, a vector and its projection are indistinguishable:

`⟨a, x⟩ = ⟨Proj_{θ^⊥} a, x⟩`  whenever  `⟨θ, x⟩ = 0`.

This is why the consistency test of §3 depends only on the projections of the labels. -/
theorem inner_projPerp_left_of_mem_perp {θ x : H} (hx : ⟪θ, x⟫_ℝ = 0) (a : H) :
    ⟪projPerp θ a, x⟫_ℝ = ⟪a, x⟫_ℝ := by
  show ⟪a - ⟪θ, a⟫_ℝ • θ, x⟫_ℝ = ⟪a, x⟫_ℝ
  rw [inner_sub_left, real_inner_smul_left, hx]
  ring

/-! ## The half-space encoding -/

/-- **The half-space encoding** (TR20-093 Definition 3.1): the `±1` function
`x ↦ sign⟨σ, x⟩` on Gaussian space, which is what replaces a unit-vector label in the Boolean
unique game. -/
def halfspaceEnc (σ : H) (x : H) : ℝ := if 0 < ⟪σ, x⟫_ℝ then 1 else -1

theorem halfspaceEnc_sq (σ x : H) : halfspaceEnc σ x * halfspaceEnc σ x = 1 := by
  unfold halfspaceEnc
  by_cases h : 0 < ⟪σ, x⟫_ℝ <;> simp [h]

/-- **Folding, `0`-homogeneity** (TR20-093 Definition 3.3): `f(cx) = f(x)` for every
`c > 0`. Half-space encodings satisfy it, so the construction may fold the proof tables by it. -/
theorem halfspaceEnc_smul (σ x : H) {c : ℝ} (hc : 0 < c) :
    halfspaceEnc σ (c • x) = halfspaceEnc σ x := by
  unfold halfspaceEnc
  rw [real_inner_smul_right]
  by_cases h : 0 < ⟪σ, x⟫_ℝ
  · have : 0 < c * ⟪σ, x⟫_ℝ := mul_pos hc h
    simp [h, this]
  · have : ¬ (0 < c * ⟪σ, x⟫_ℝ) := by
      push Not at h ⊢
      exact mul_nonpos_of_nonneg_of_nonpos hc.le h
    simp [h, this]

/-- **Folding, anti-symmetry** (TR20-093 Definition 3.2): `f(−x) = −f(x)`, away from the
hyperplane `⟨σ, x⟩ = 0`. On that hyperplane `halfspaceEnc` is defined to be `-1`, so
antisymmetry requires the stated nonzero hypothesis. -/
theorem halfspaceEnc_neg (σ x : H) (hx : ⟪σ, x⟫_ℝ ≠ 0) :
    halfspaceEnc σ (- x) = - halfspaceEnc σ x := by
  unfold halfspaceEnc
  rw [inner_neg_right]
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ¬ (0 < ⟪σ, x⟫_ℝ) := not_lt.mpr h.le
    have h2 : 0 < -⟪σ, x⟫_ℝ := by linarith
    simp [h1, h2]
  · have h1 : 0 < ⟪σ, x⟫_ℝ := h
    have h2 : ¬ (0 < -⟪σ, x⟫_ℝ) := by linarith
    rw [ite_eq_right h2, ite_eq_left h1]

/-! ## Completeness of the consistency test (TR20-093 §3.1)

The consistency test on the edge `e = (u, v)` picks `x` in `Θ_e^⊥` and checks
`f_u(x) = f_v(x)`.  If the labels satisfy the Subspaces Near-Intersection constraint exactly —
that is, if their projections agree — then the half-space encodings agree on **all** of
`Θ_e^⊥`, so the test never rejects. -/

/-- **Completeness.**  If two unit-vector labels have the same projection orthogonal to `Θ`, then
their half-space encodings agree at every test point orthogonal to `Θ`. -/
theorem halfspaceEnc_eq_of_projPerp_eq {θ σu σv : H}
    (hproj : projPerp θ σu = projPerp θ σv) {x : H} (hx : ⟪θ, x⟫_ℝ = 0) :
    halfspaceEnc σu x = halfspaceEnc σv x := by
  have hinner : ⟪σu, x⟫_ℝ = ⟪σv, x⟫_ℝ := by
    rw [← inner_projPerp_left_of_mem_perp hx σu, ← inner_projPerp_left_of_mem_perp hx σv, hproj]
  unfold halfspaceEnc
  rw [hinner]

/-! ## The Subspaces Near-Intersection problem (TR20-093 Definition 1.6) -/

variable {V E : Type*} [Fintype V] [Fintype E]

/-- **A Subspaces Near-Intersection instance**: a graph with a linear constraint at each vertex
(recorded as the subspace of admissible labels) and a unit vector on each edge. -/
structure SNIInstance (V E H : Type*) [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The endpoints of each edge. -/
  ends : E → V × V
  /-- The edge vector `Θ_e`. -/
  theta : E → H
  /-- Each `Θ_e` is a unit vector. -/
  theta_unit : ∀ e, ‖theta e‖ = 1
  /-- The admissible labels at `v` (those with `A_v σ(v) = 0`), as a predicate. -/
  admissible : V → H → Prop

namespace SNIInstance

variable (I : SNIInstance V E H)

/-- A labeling is *admissible* when each label is a unit vector in the vertex's constraint
subspace. -/
def IsAdmissible (σ : V → H) : Prop :=
  ∀ v, ‖σ v‖ = 1 ∧ I.admissible v (σ v)

/-- An edge is **satisfied** when the two labels have the same projection orthogonal to `Θ_e`. -/
def Satisfied (σ : V → H) (e : E) : Prop :=
  projPerp (I.theta e) (σ (I.ends e).1) = projPerp (I.theta e) (σ (I.ends e).2)

/-- An edge is **`α`-satisfied** when those projections differ by at most `α`. -/
def AlphaSatisfied (α : ℝ) (σ : V → H) (e : E) : Prop :=
  ‖projPerp (I.theta e) (σ (I.ends e).1) - projPerp (I.theta e) (σ (I.ends e).2)‖ ≤ α

/-- Exact satisfaction is `α`-satisfaction for every `α ≥ 0`. -/
theorem alphaSatisfied_of_satisfied {α : ℝ} (hα : 0 ≤ α) {σ : V → H} {e : E}
    (h : I.Satisfied σ e) : I.AlphaSatisfied α σ e := by
  unfold AlphaSatisfied
  unfold SNIInstance.Satisfied at h
  rw [h, sub_self, norm_zero]
  exact hα

end SNIInstance

end

end UniqueGames.EldanMoshkovitz
