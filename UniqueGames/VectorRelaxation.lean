import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Probability.FDist.Basic

/-!
# The vector relaxation of Unique Games

This file defines the feasible points of the vector part of the standard semidefinite relaxation
of Unique Games, as used by the rounding arguments of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi
[AKKSTV] and Makarychev–Makarychev [MM], together with the correlation `corr` and the distance
`rho` evaluated at such a point.

A `VectorLabeling` is a family of vectors satisfying the relaxation's constraints; semidefinite
programming itself (matrices, duality, solving the program) is not formalized. The rounding
lemmas only need the constraints, inner-product algebra and probability.

## Normalization

The papers normalize `∑ᵢ ‖uᵢ‖² = k` and average over labels with `E_{i ∈ [k]}`. Here the
equivalent normalization `∑ᵢ ‖uᵢ‖² = 1` with plain sums is used, which removes every `1/k` from
the statements and makes `corr ≤ 1` immediate. Under it, `ρ(u,v) = 1 − corr(u,v)` is
`½ ∑ᵢ ‖uᵢ − v_{σ(i)}‖²`, equation (6) of [AKKSTV, §2.2].

## References

* [AKKSTV] Arora, Khot, Kolla, Steurer, Tulsiani, Vishnoi, *Unique Games on Expanding Constraint
  Graphs are Easy*.
* [MM] Makarychev, Makarychev, *How to Play Unique Games on Expanders* (arXiv:0903.0367).
-/

namespace UniqueGames.SDP

open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A vector labeling**: the feasible points of the standard vector relaxation of Unique Games.

Each vertex `v` receives one vector per label; the vectors at a vertex are pairwise orthogonal
and their squared norms sum to `1`, and all inner products across the instance are nonnegative. -/
structure VectorLabeling (V Lab H : Type*) [Fintype V] [Fintype Lab]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The vector assigned to the pair (vertex, label). -/
  vec : V → Lab → H
  /-- Each vertex's vectors carry unit total squared norm. -/
  unit : ∀ v, ∑ i, ‖vec v i‖ ^ 2 = 1
  /-- Distinct labels at the same vertex are orthogonal. -/
  orthogonal : ∀ v, ∀ i j, i ≠ j → ⟪vec v i, vec v j⟫_ℝ = 0
  /-- All inner products in the instance are nonnegative. -/
  nonneg : ∀ u v i j, 0 ≤ ⟪vec u i, vec v j⟫_ℝ

namespace VectorLabeling

variable (L : VectorLabeling V Lab H)

/-- **Correlation of two vertices along a relabelling `σ`**:
`corr L u v σ = ∑ᵢ ⟨uᵢ, v_{σ(i)}⟩`. -/
def corr (u v : V) (σ : Equiv.Perm Lab) : ℝ :=
  ∑ i, ⟪L.vec u i, L.vec v (σ i)⟫_ℝ

/-- Reindexing along a permutation does not change the total squared norm at a vertex. -/
theorem sum_norm_sq_perm (v : V) (σ : Equiv.Perm Lab) :
    ∑ i, ‖L.vec v (σ i)‖ ^ 2 = 1 := by
  rw [← L.unit v]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- Equation (6) of [AKKSTV, §2.2], `½ E_i ‖uᵢ − v_{σ(i)}‖² = 1 − E_i ⟨uᵢ, v_{σ(i)}⟩`: half
the sum of squared distances along `σ` is exactly `1 − corr`. -/
theorem half_sum_dist_sq (u v : V) (σ : Equiv.Perm Lab) :
    (1 / 2 : ℝ) * ∑ i, ‖L.vec u i - L.vec v (σ i)‖ ^ 2 = 1 - L.corr u v σ := by
  have hexpand : ∀ i : Lab,
      ‖L.vec u i - L.vec v (σ i)‖ ^ 2 =
        ‖L.vec u i‖ ^ 2 + ‖L.vec v (σ i)‖ ^ 2 - 2 * ⟪L.vec u i, L.vec v (σ i)⟫_ℝ := by
    intro i
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_sub_sub_self]
    rw [real_inner_comm (L.vec v (σ i)) (L.vec u i)]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hexpand i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, L.unit u, L.sum_norm_sq_perm v σ,
    ← Finset.mul_sum]
  unfold corr
  ring

/-- Correlation never exceeds `1`: the deficit is half a sum of squares. -/
theorem corr_le_one (u v : V) (σ : Equiv.Perm Lab) : L.corr u v σ ≤ 1 := by
  have h := L.half_sum_dist_sq u v σ
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ‖L.vec u i - L.vec v (σ i)‖ ^ 2 := by positivity
  linarith

/-- Correlation is nonnegative, since all inner products of the labeling are. -/
theorem corr_nonneg (u v : V) (σ : Equiv.Perm Lab) : 0 ≤ L.corr u v σ :=
  Finset.sum_nonneg fun i _ => L.nonneg u v i (σ i)

/-! ## The distance `ρ`

[AKKSTV] takes the *best* relabelling `σ_{uv}` (a maximum-weight bipartite matching) and sets
`ρ(u,v) = 1 − corr(u, v, σ_{uv})`. The maximum is over the finite group `Equiv.Perm Lab`. -/

variable [DecidableEq Lab] [Nonempty Lab]

/-- The best correlation achievable between two vertices by relabelling: the value of the
maximum-weight matching `σ_{uv}` of [AKKSTV]. -/
def bestCorr (u v : V) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm Lab)).sup' Finset.univ_nonempty (L.corr u v)

omit [Nonempty Lab] in
theorem corr_le_bestCorr (u v : V) (σ : Equiv.Perm Lab) : L.corr u v σ ≤ L.bestCorr u v :=
  Finset.le_sup' _ (Finset.mem_univ σ)

omit [Nonempty Lab] in
theorem bestCorr_le_one (u v : V) : L.bestCorr u v ≤ 1 :=
  Finset.sup'_le _ _ fun σ _ => L.corr_le_one u v σ

/-- A relabelling attaining `bestCorr`, the maximum-weight bipartite matching `σ_{uv}` of
[AKKSTV], chosen by `Classical.choose`. -/
def bestPerm (u v : V) : Equiv.Perm Lab :=
  Classical.choose (Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (L.corr u v))

omit [Nonempty Lab] in
theorem corr_bestPerm (u v : V) : L.corr u v (L.bestPerm u v) = L.bestCorr u v :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (L.corr u v))).2.symm

/-- The correlation distance `ρ` of [AKKSTV, §2.2, equation (6)]:
`ρ(u,v) = 1 − corr(u,v,σ_{uv})`, where `σ_{uv}` maximizes the correlation. Two vertices
are "highly correlated" when `ρ` is small. -/
def rho (u v : V) : ℝ := 1 - L.bestCorr u v

omit [Nonempty Lab] in
theorem rho_nonneg (u v : V) : 0 ≤ L.rho u v := by
  have := L.bestCorr_le_one u v
  unfold rho
  linarith

omit [Nonempty Lab] in
/-- `ρ` is dominated by the defect along any fixed relabelling, in particular along the
constraint permutation of an edge. This is the inequality `ρ(u,v) ≤ η_e` of [AKKSTV, §2.2]. -/
theorem rho_le_defect (u v : V) (σ : Equiv.Perm Lab) : L.rho u v ≤ 1 - L.corr u v σ := by
  have := L.corr_le_bestCorr u v σ
  unfold rho
  linarith

omit [Nonempty Lab] in
/-- `ρ` is at most half the sum of squared distances along any fixed relabelling, the form in
which the low-distortion embedding lemma of [AKKSTV] (Lemma 2.2) is stated. -/
theorem rho_le_half_sum_dist_sq (u v : V) (σ : Equiv.Perm Lab) :
    L.rho u v ≤ (1 / 2 : ℝ) * ∑ i, ‖L.vec u i - L.vec v (σ i)‖ ^ 2 := by
  rw [L.half_sum_dist_sq u v σ]
  exact L.rho_le_defect u v σ

end VectorLabeling

end

end UniqueGames.SDP
