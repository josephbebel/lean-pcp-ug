import Probability.FDist.Conditioning
import UniqueGames.AKKSTV.Section2.Claim27
import UniqueGames.AKKSTV.Section2.Main

/-!
# Lemma 2.1 and Theorem 2.4: global correlation implies high value

Reference: Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi, *Unique Games on Expanding Constraint
Graphs are Easy*, §2.3.

Lemma 2.1 (`UGInstance.lemma_2_1_of_regular`):

`E_{Λ ← 𝓡}[val(Λ)] ≥ 1 − 3η − 6·E_{u,v ∈ V}[ρ(u,v)]`.

The proof applies `claim_2_7` to each (pivot, edge) pair and then averages.  Averaging uses the
paper's standing assumption that the constraint graph is **regular**, recorded here as
`HasUniformVertexMarginals`: both endpoint marginals of the edge distribution are uniform on
vertices.  That is exactly the step where the paper says "since `G` is a regular graph, both
`(u,v)` and `(w,u)` are uniformly distributed over all pairs of vertices".

Combining Lemma 2.1 with `corollary_2_3` and derandomization gives Theorem 2.4
(`theorem_2_4`).
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace
open Probability

noncomputable section

universe u v w

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Regularity of the constraint graph.**  Both endpoint marginals of the edge distribution are
uniform on the vertex set.

The paper assumes `G` regular throughout and notes that "using standard arguments, all results can
be generalized to the case of non-regular graphs". -/
structure HasUniformVertexMarginals (U : UGInstance V Lab) : Prop where
  /-- Averaging a function of the left endpoint over edges is averaging it over vertices. -/
  left : ∀ f : V → ℝ,
    ∑ e : V × V, (U.edges.p e : ℝ) * f e.1 = (∑ v : V, f v) / (Fintype.card V : ℝ)
  /-- Likewise for the right endpoint. -/
  right : ∀ f : V → ℝ,
    ∑ e : V × V, (U.edges.p e : ℝ) * f e.2 = (∑ v : V, f v) / (Fintype.card V : ℝ)

namespace UGInstance

variable (U : UGInstance V Lab) (L : VectorLabeling V Lab H)
variable [DecidableEq Lab] [Nonempty Lab] [Nonempty V]

omit [Nonempty Lab] [Nonempty V] in
/-- The value of the labeling chosen at pivot `(u, i)` is `1` minus the probability, over edges,
that the rounding violates the constraint. -/
theorem value_roundedLabeling (u : V) (i : Lab) :
    U.value (roundedLabeling L u i) =
      1 - U.edges.prob (fun e => ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i)) := by
  classical
  have h : U.edges.prob (fun e =>
        ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i)) =
      1 - U.edges.prob (fun e => U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i) :=
    FDist.prob_not_eq_one_sub_prob _ _
  have hval : U.value (roundedLabeling L u i) =
      U.edges.prob (fun e => U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i) := rfl
  rw [h, hval]
  ring

omit [Nonempty V] [Nonempty Lab] in
/-- **The per-pivot bound.**  Averaging `claim_2_7` over the edge distribution bounds the
rounding's failure probability at a fixed pivot `u`. -/
theorem failProb_le (u : V) :
    (∑ i : Lab, ‖L.vec u i‖ ^ 2 *
        U.edges.prob (fun e =>
          ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i))) ≤
      3 * ((∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) + U.sdpDefect L +
        (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2)) := by
  classical
  -- Swap the label and edge sums, then apply Claim 2.7 edgewise.
  have hswap :
      (∑ i : Lab, ‖L.vec u i‖ ^ 2 *
          U.edges.prob (fun e =>
            ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i))) =
        ∑ e : V × V, (U.edges.p e : ℝ) *
          (∑ i : Lab,
            if U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i then (0 : ℝ)
            else ‖L.vec u i‖ ^ 2) := by
    have hexp : ∀ i : Lab,
        ‖L.vec u i‖ ^ 2 *
            U.edges.prob (fun e =>
              ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i)) =
          ∑ e : V × V, (U.edges.p e : ℝ) *
            (if U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i then (0 : ℝ)
              else ‖L.vec u i‖ ^ 2) := by
      intro i
      unfold FDist.prob FDist.probNNReal
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e _he
      by_cases h : U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i
      · simp [h]
      · simp [h]; ring
    rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _he
    rw [Finset.mul_sum]
  rw [hswap]
  -- Edgewise, Claim 2.7.
  have hterm : ∀ e : V × V,
      (U.edges.p e : ℝ) *
          (∑ i : Lab,
            if U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i then (0 : ℝ)
            else ‖L.vec u i‖ ^ 2) ≤
        (U.edges.p e : ℝ) * (3 * (L.rho u e.1 + U.edgeDefect L e + L.rho u e.2)) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := claim_2_7 L u e.1 e.2 (U.perm e.1 e.2)
    unfold edgeDefect
    linarith [this]
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  -- Distribute the edge average over the three terms.
  have hdist :
      (∑ e : V × V, (U.edges.p e : ℝ) * (3 * (L.rho u e.1 + U.edgeDefect L e + L.rho u e.2))) =
        3 * ((∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) +
          (∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect L e) +
          (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2)) := by
    have hstep : ∀ e : V × V,
        (U.edges.p e : ℝ) * (3 * (L.rho u e.1 + U.edgeDefect L e + L.rho u e.2)) =
          3 * ((U.edges.p e : ℝ) * L.rho u e.1) + 3 * ((U.edges.p e : ℝ) * U.edgeDefect L e) +
            3 * ((U.edges.p e : ℝ) * L.rho u e.2) := by
      intro e; ring
    rw [Finset.sum_congr rfl (fun e _ => hstep e), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hdist]
  unfold sdpDefect
  linarith

/-- **AKKSTV Lemma 2.1 (Global correlation ⟹ high value).**

`E_{Λ ← 𝓡}[val(Λ)] ≥ 1 − 3η − 6·E_{u,v ∈ V}[ρ(u,v)]`.

This is stated under the paper's standing regularity assumption `HasUniformVertexMarginals`. -/
theorem lemma_2_1_of_regular (hreg : HasUniformVertexMarginals U) :
    1 - 3 * U.sdpDefect L - 6 * globalRho L ≤ U.roundedValue L := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Expand the rounded value into `1 −` the averaged failure probability.
  have hexpand :
      U.roundedValue L =
        1 - ∑ u : V, (1 / (Fintype.card V : ℝ)) *
          (∑ i : Lab, ‖L.vec u i‖ ^ 2 *
            U.edges.prob (fun e =>
              ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i))) := by
    unfold roundedValue
    have hrow : ∀ u : V,
        (∑ i : Lab, roundWeight L u i * U.value (roundedLabeling L u i)) =
          (1 / (Fintype.card V : ℝ)) -
            (1 / (Fintype.card V : ℝ)) *
              (∑ i : Lab, ‖L.vec u i‖ ^ 2 *
                U.edges.prob (fun e =>
                  ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i))) := by
      intro u
      have hstep :
          (∑ i : Lab, roundWeight L u i * U.value (roundedLabeling L u i)) =
            ∑ i : Lab, ((1 / (Fintype.card V : ℝ)) * ‖L.vec u i‖ ^ 2 -
              (1 / (Fintype.card V : ℝ)) *
                (‖L.vec u i‖ ^ 2 *
                  U.edges.prob (fun e =>
                    ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i)))) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [U.value_roundedLabeling L u i]
        unfold roundWeight
        ring
      rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.unit u]
      ring
    rw [Finset.sum_congr rfl (fun u _ => hrow u), Finset.sum_sub_distrib]
    have hconst : (∑ _u : V, (1 / (Fintype.card V : ℝ))) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [hconst]
  rw [hexpand]
  -- Bound the averaged failure probability pivot by pivot.
  have hbound :
      (∑ u : V, (1 / (Fintype.card V : ℝ)) *
        (∑ i : Lab, ‖L.vec u i‖ ^ 2 *
          U.edges.prob (fun e =>
            ¬ (U.perm e.1 e.2 (L.bestPerm u e.1 i) = L.bestPerm u e.2 i)))) ≤
        ∑ u : V, (1 / (Fintype.card V : ℝ)) *
          (3 * ((∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) + U.sdpDefect L +
            (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2))) := by
    refine Finset.sum_le_sum ?_
    intro u _hu
    exact mul_le_mul_of_nonneg_left (U.failProb_le L u) (by positivity)
  -- Regularity converts the edge averages into vertex averages.
  have hleft : ∀ u : V,
      (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) =
        (∑ v : V, L.rho u v) / (Fintype.card V : ℝ) := fun u => hreg.left (fun v => L.rho u v)
  have hright : ∀ u : V,
      (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2) =
        (∑ v : V, L.rho u v) / (Fintype.card V : ℝ) := fun u => hreg.right (fun v => L.rho u v)
  have hfinal :
      (∑ u : V, (1 / (Fintype.card V : ℝ)) *
        (3 * ((∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) + U.sdpDefect L +
          (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2)))) =
        3 * U.sdpDefect L + 6 * globalRho L := by
    have hstep : ∀ u : V,
        (1 / (Fintype.card V : ℝ)) *
            (3 * ((∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.1) + U.sdpDefect L +
              (∑ e : V × V, (U.edges.p e : ℝ) * L.rho u e.2))) =
          (1 / (Fintype.card V : ℝ)) * (3 * U.sdpDefect L) +
            6 * ((∑ v : V, L.rho u v) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) := by
      intro u
      rw [hleft u, hright u]
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun u _ => hstep u), Finset.sum_add_distrib]
    have hc : (∑ _u : V, (1 / (Fintype.card V : ℝ)) * (3 * U.sdpDefect L)) =
        3 * U.sdpDefect L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hg : (∑ u : V, 6 * ((∑ v : V, L.rho u v) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)))) = 6 * globalRho L := by
      unfold globalRho
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_div]
    rw [hc, hg]
  rw [hfinal] at hbound
  linarith

end UGInstance

/-- **AKKSTV Theorem 2.4** (which implies Theorem 1.1).

If the vector relaxation has defect `η` and the constraint graph is regular with spectral gap
`λ`, there is a labeling of value at least

`1 − 3η − 6(2tη/λ + C·2^{−t/2})`

for every positive **even** integer `t` (the parity is Lemma 2.2's hypothesis, inherited through
Corollary 2.3).  Choosing `t ≈ 2 log(λ/η)` gives the stated `1 − O((η/λ) log(λ/η))`; this choice
is made in `theorem_2_4_logarithmic`.

The constant `C` is Corollary 2.3's (`C = 2`); it is absolute, chosen before the instance, the
labeling, the spectral gap and `t`. -/
theorem theorem_2_4 :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type u} {Lab : Type v} {H : Type w} [Fintype V] [Fintype Lab]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
        (U : UGInstance V Lab) (L : VectorLabeling V Lab H) {lam : ℝ},
        HasUniformVertexMarginals U → 0 < lam → HasScalarSpectralGap U lam →
        ∀ t : ℕ, 0 < t → Even t →
          ∃ Λ : V → Lab,
            1 - 3 * U.sdpDefect L -
                6 * (2 * t * U.sdpDefect L / lam + C * (2 : ℝ) ^ (-(t : ℝ) / 2)) ≤ U.value Λ := by
  obtain ⟨C, hC, hcor⟩ := corollary_2_3
  refine ⟨C, hC, ?_⟩
  intro V Lab H _ _ _ _ _ _ _ U L lam hreg hlam hexp t ht hteven
  obtain ⟨Λ, hΛ⟩ := U.exists_labeling_ge_roundedValue L
  refine ⟨Λ, ?_⟩
  have h1 := U.lemma_2_1_of_regular L hreg
  have h3 := hcor U L hlam hexp t ht hteven
  linarith

end

end UniqueGames.AKKSTV
