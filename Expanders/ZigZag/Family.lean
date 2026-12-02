import Expanders.ZigZag.Recurrence
import Expanders.ZigZag.Dinur.SignedEigenvalue
import Expanders.ZigZag.Dinur.PerronTop

/-!
# The RVW expander family (linear recursion)

This file constructs the Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the zig-zag graph
product, and new constant-degree expanders") constant-degree expander **family** from a fixed
base graph, proves it has a uniform spectral gap (`lambda2_Gfam_le`), and
converts that into a uniform lower bound on edge expansion (`edgeExpansion_Gfam_ge`).

We use the *introductory* (non-tensored) RVW recursion
`G_{t+1} = (G_t)² ⓩ H`,
rather than the tensored recursion `G_t = (G_{⌈⌉} ⊗ G_{⌊⌋})² ⓩ H` of RVW's expander-family
theorem.  RVW tensor only to make the rotation map computable in *polylog time*;
for showing that a constant-degree expander family exists (`exists_edgeExpanderSupply`) the
linear recursion suffices, and it is structurally recursive (no well-founded recursion, no
nested binary-split vertex types).

Given a base graph `H` that is a `(D⁴, D, λ)`-graph (i.e. `H : RotationGraph
(Fin ((D*D)*(D*D))) D` with `lambda2 H ≤ 1/5`), every graph `G_t` in the family has
uniform degree `D²` and second eigenvalue `lambda2 (G_t) ≤ 2/5 < 1` — a uniform
spectral gap.  The number of vertices grows as `(D⁴)^{t+1}`, so the family is infinite.

The base graph `H` (a small fixed expander with `lambda2 H ≤ 1/5`) is a parameter of
the results in this file.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

section Family

variable {D : ℕ}

/-- The vertex type of the `t`-th graph in the linear RVW family.  `Vtype D 0`
is the base graph's vertex type `Fin(D⁴)`; each recursion step adjoins a `Fin(D⁴)`
cloud coordinate (the second factor of the zig-zag product). -/
def Vtype (D : ℕ) : ℕ → Type
  | 0 => Fin ((D * D) * (D * D))
  | (t + 1) => Vtype D t × Fin ((D * D) * (D * D))

instance instFintypeVtype (D : ℕ) : ∀ t, Fintype (Vtype D t)
  | 0 => inferInstanceAs (Fintype (Fin _))
  | (t + 1) =>
      @instFintypeProd _ _ (instFintypeVtype D t) (inferInstanceAs (Fintype (Fin _)))

instance instDecidableEqVtype (D : ℕ) : ∀ t, DecidableEq (Vtype D t)
  | 0 => inferInstanceAs (DecidableEq (Fin _))
  | (t + 1) =>
      @instDecidableEqProd _ _ (instDecidableEqVtype D t)
        (inferInstanceAs (DecidableEq (Fin _)))

/-- **The RVW expander family** (linear recursion).  `G_0 = H²`; `G_{t+1} = (G_t)² ⓩ H`.
Every member has uniform degree `D*D = D²`. -/
noncomputable def Gfam (H : RotationGraph (Fin ((D * D) * (D * D))) D) :
    (t : ℕ) → RotationGraph (Vtype D t) (D * D)
  | 0 => sq H
  | (t + 1) => zigzag (sq (Gfam H t)) H

@[simp] lemma Gfam_zero (H : RotationGraph (Fin ((D * D) * (D * D))) D) :
    Gfam H 0 = sq H := rfl

@[simp] lemma Gfam_succ (H : RotationGraph (Fin ((D * D) * (D * D))) D) (t : ℕ) :
    Gfam H (t + 1) = zigzag (sq (Gfam H t)) H := rfl

/-! ### Cardinality: the family is infinite -/

/-- The `t`-th member has `((D*D)*(D*D))^{t+1} = (D⁴)^{t+1}` vertices. -/
theorem Vtype_card (D : ℕ) (t : ℕ) :
    Fintype.card (Vtype D t) = ((D * D) * (D * D)) ^ (t + 1) := by
  induction t with
  | zero =>
      show Fintype.card (Fin ((D * D) * (D * D))) = _
      rw [Fintype.card_fin]; ring
  | succ t IH =>
      show Fintype.card (Vtype D t × Fin ((D * D) * (D * D))) = _
      rw [Fintype.card_prod, IH, Fintype.card_fin]; ring

/-- The vertex counts grow without bound (for `D ≥ 2`), so the family is infinite. -/
theorem card_Vtype_unbounded (hD : 2 ≤ D) (N : ℕ) :
    ∃ t, N ≤ Fintype.card (Vtype D t) := by
  refine ⟨N, ?_⟩
  rw [Vtype_card]
  have h0 : 0 < D := by omega
  have hDsq : 2 ≤ D * D := le_trans hD (Nat.le_mul_of_pos_right D h0)
  have h2 : 2 ≤ (D * D) * (D * D) :=
    le_trans hDsq (Nat.le_mul_of_pos_right (D * D) (Nat.mul_pos h0 h0))
  calc N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
    _ ≤ ((D * D) * (D * D)) ^ (N + 1) := Nat.pow_le_pow_left h2 (N + 1)

/-! ### The uniform spectral gap -/

/-- **The uniform second-eigenvalue bound** (RVW expander-family theorem, linear recursion).
Given a base graph `H` with `lambda2 H ≤ 1/5`, every member of the family satisfies
`lambda2 (G_t) ≤ 2/5 < 1`.  Proven by induction: the base `G_0 = H²` gives
`lambda2 ≤ (lambda2 H)² ≤ 1/25`, and the step combines `zigzag_lambda2_bound`,
`lambda2_sq_le`, and the interval-invariance `rvw_step_le`. -/
theorem lambda2_Gfam_le (hD : 0 < D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5) (t : ℕ) :
    lambda2 (Gfam H t) ≤ 2 / 5 := by
  induction t with
  | zero =>
      rw [Gfam_zero]
      have h1 : lambda2 (sq H) ≤ lambda2 H ^ 2 := lambda2_sq_le hD H
      have h2 : lambda2 H ^ 2 ≤ 1 / 25 := by nlinarith [lambda2_nonneg H, hH]
      calc lambda2 (sq H) ≤ lambda2 H ^ 2 := h1
        _ ≤ 1 / 25 := h2
        _ ≤ 2 / 5 := by norm_num
  | succ t IH =>
      have hdd : 0 < D * D := Nat.mul_pos hD hD
      have hdddd : 0 < (D * D) * (D * D) := Nat.mul_pos hdd hdd
      have hz : lambda2 (Gfam H (t + 1))
          ≤ lambda2 (sq (Gfam H t)) + lambda2 H + lambda2 H ^ 2 := by
        rw [Gfam_succ]
        exact zigzag_lambda2_bound hdddd hD (sq (Gfam H t)) H le_rfl le_rfl
      have hsq : lambda2 (sq (Gfam H t)) ≤ lambda2 (Gfam H t) ^ 2 :=
        lambda2_sq_le hdd (Gfam H t)
      have hstep : lambda2 (Gfam H t) ^ 2 + lambda2 H + lambda2 H ^ 2 ≤ 2 / 5 :=
        rvw_step_le (lambda2_nonneg _) IH (lambda2_nonneg H) hH
      linarith [hz, hsq, hstep]

/-! ### Assembling the `SpectralExpanderFamily` -/

/-- **The RVW expander family as a `SpectralExpanderFamily`.**  Given any base graph `H`
that is a `(D⁴, D, λ)`-graph with `D ≥ 2` and `lambda2 H ≤ 1/5`, the linear-recursion
family is a constant-degree (`D²`) infinite family with uniform spectral gap
`lambda2 ≤ 2/5 < 1`. -/
noncomputable def rvwExpanderFamily (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5) :
    SpectralExpanderFamily where
  deg := D * D
  lam := 2 / 5
  deg_pos := Nat.mul_pos (by omega) (by omega)
  lam_lt_one := by norm_num
  vtype := Vtype D
  vtypeFintype := instFintypeVtype D
  vtypeDecEq := instDecidableEqVtype D
  graph := Gfam H
  card_unbounded := card_Vtype_unbounded hD
  lambda2_le := lambda2_Gfam_le (by omega) H hH

/-! ### Uniform positive edge expansion -/

/-- Every member of the family has at least `2` vertices (for `D ≥ 2`). -/
theorem two_le_card_Vtype (hD : 2 ≤ D) (t : ℕ) : 2 ≤ Fintype.card (Vtype D t) := by
  rw [Vtype_card]
  have h0 : 0 < D := by omega
  have hDsq : 2 ≤ D * D := le_trans hD (Nat.le_mul_of_pos_right D h0)
  have h2 : 2 ≤ (D * D) * (D * D) :=
    le_trans hDsq (Nat.le_mul_of_pos_right (D * D) (Nat.mul_pos h0 h0))
  calc 2 ≤ (D * D) * (D * D) := h2
    _ = ((D * D) * (D * D)) ^ 1 := (pow_one _).symm
    _ ≤ ((D * D) * (D * D)) ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Every member's vertex type is nonempty (for `D ≥ 2`). -/
theorem nonempty_Vtype (hD : 2 ≤ D) (t : ℕ) : Nonempty (Vtype D t) := by
  rw [← Fintype.card_pos_iff]
  exact lt_of_lt_of_le (by norm_num) (two_le_card_Vtype hD t)

/-- **Uniform edge expansion of the family.**  For `D ≥ 2` and every member `G_t` of the RVW
family, given the connectivity (`hirr`) and sign (`hsign`) hypotheses of its conversion to a
Dinur constraint graph, the edge expansion is at least the uniform positive constant
`(D²)·(3/5)`, and in particular positive.

This composes the uniform spectral gap (`lambda2_Gfam_le`: `lambda2 (G_t) ≤ 2/5`) with the
spectral-to-edge-expansion conversion `edgeExpansion_ge_of_connected`.  Together with
`card_Vtype_unbounded` (the family is infinite) this gives a constant-degree edge-expander
family, as used in `exists_edgeExpanderSupply`. -/
theorem edgeExpansion_Gfam_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5) (t : ℕ)
    (hirr : (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Vtype D t) (c : ℝ),
      ((toConstraintGraph (Gfam H t)).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Vtype D t))
        = c • indicatorVec (Finset.univ : Finset (Vtype D t)) → 0 ≤ c) :
    ((D * D : ℕ) : ℝ) * (3 / 5) ≤ (toConstraintGraph (Gfam H t)).edgeExpansion ∧
      0 < (toConstraintGraph (Gfam H t)).edgeExpansion := by
  have : Nonempty (Vtype D t) := nonempty_Vtype hD t
  have hddpos : 0 < D * D := Nat.mul_pos (by omega) (by omega)
  have hV2 : 2 ≤ Fintype.card (Vtype D t) := two_le_card_Vtype hD t
  have hlam2 : lambda2 (Gfam H t) ≤ 2 / 5 := lambda2_Gfam_le (by omega) H hH t
  have hlam : lambda2 (Gfam H t) < 1 := lt_of_le_of_lt hlam2 (by norm_num)
  obtain ⟨hbound, hpos⟩ :=
    edgeExpansion_ge_of_connected hddpos (Gfam H t) hV2 hirr hsign hlam
  refine ⟨?_, hpos⟩
  -- `(D²)·(3/5) ≤ (D²)·(1 - lambda2) ≤ edgeExpansion`, using `lambda2 ≤ 2/5`.
  have hmono : ((D * D : ℕ) : ℝ) * (3 / 5)
      ≤ ((D * D : ℕ) : ℝ) * (1 - lambda2 (Gfam H t)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hlam2]
  exact le_trans hmono hbound

end Family

end Expanders.ZigZag
