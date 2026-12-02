import Games.Rao.Edge.Sampling
import Games.Rao.Averages
import Probability.FDist.TotalVariation.Triangle

/-!
# Averaged total-variation reductions for Rao's main lemma on edge-sampled games

In the proof of the main lemma of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, for edge-sampled projection games, Alice and Bob at coordinate `i` sample
auxiliary variables from laws that depend on their own endpoint of the hidden edge (Alice's law
`edgeRaoReferenceDA`, Bob's `edgeRaoReferenceDB`, and their `(A, R_{-i})` versions). Correlated
sampling then costs the total variation distance between the two laws, averaged over the edge
(`edgeRaoReferenceTvError`, `edgeRaoARMinusReferenceTvError`). This file bounds the average of that
cost over the coordinates `i ∉ S`: by the triangle inequality through a common law for each edge,
two average bounds of `18β` give `36β`. The heavy-answer estimates supply these hypotheses on
average over `i ∉ S`, as in Rao's proof. The file also records the `26β` average bounds on the
ideal-kernel errors `edgeRaoIdealErrorLeft` and `edgeRaoIdealErrorRight` from a bound `cIdeal γ`.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.EdgeProjectionGame

universe uX uY uA uB uE

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Triangle inequality at a coordinate `j`: for any family of laws `trueRef e` indexed by edges,
the total variation distance between Alice's and Bob's endpoint laws, averaged over the conditioned
edge marginal at `j`, is at most the averaged distance from Alice's law to `trueRef e` plus the
averaged distance from `trueRef e` to Bob's law. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoReferenceTvError_le_weighted_trueReference
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n)
    (trueRef : E → FDist (EdgeRaoSample G n)) :
    G.edgeRaoReferenceTvError n σ S hS j ≤
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
        FDist.tv
          (G.edgeRaoReferenceDA n σ S hS j (G.left e)).val
          (trueRef e)) +
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
        FDist.tv
          (trueRef e)
          (G.edgeRaoReferenceDB n σ S hS j (G.right e)).val) := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let aliceErr : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoReferenceDA n σ S hS j (G.left e)).val
      (trueRef e)
  let bobErr : E → ℝ := fun e =>
    FDist.tv
      (trueRef e)
      (G.edgeRaoReferenceDB n σ S hS j (G.right e)).val
  let refErr : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoReferenceDA n σ S hS j (G.left e)).val
      (G.edgeRaoReferenceDB n σ S hS j (G.right e)).val
  have hpoint : ∀ e : E, refErr e ≤ aliceErr e + bobErr e := by
    intro e
    exact FDist.tv_triangle
      (G.edgeRaoReferenceDA n σ S hS j (G.left e)).val
      (trueRef e)
      (G.edgeRaoReferenceDB n σ S hS j (G.right e)).val
  unfold edgeRaoReferenceTvError
  change (∑ e, (Pe.p e : ℝ) * refErr e) ≤
    (∑ e, (Pe.p e : ℝ) * aliceErr e) + ∑ e, (Pe.p e : ℝ) * bobErr e
  calc
    (∑ e, (Pe.p e : ℝ) * refErr e)
        ≤ ∑ e, (Pe.p e : ℝ) * (aliceErr e + bobErr e) := by
          exact Finset.sum_le_sum (by
            intro e _he
            exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
    _ = (∑ e, (Pe.p e : ℝ) * aliceErr e) +
          ∑ e, (Pe.p e : ℝ) * bobErr e := by
          rw [show
            (∑ e, (Pe.p e : ℝ) * (aliceErr e + bobErr e)) =
              ∑ e, ((Pe.p e : ℝ) * aliceErr e + (Pe.p e : ℝ) * bobErr e) by
                refine Finset.sum_congr rfl ?_
                intro e _he
                ring]
          rw [Finset.sum_add_distrib]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If, on average over `i ∉ S`, both Alice's and Bob's endpoint laws are within `18β` (averaged
over the conditioned edge marginal) of a common family `trueRef i e`, then the average over `i ∉ S`
of `edgeRaoReferenceTvError` is at most `36β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceTvError_le_of_trueReference
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (trueRef : Fin n → E → FDist (EdgeRaoSample G n))
    {β : ℝ}
    (halice :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
              (trueRef i e))
        ≤ 18 * β)
    (hbob :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (trueRef i e)
              (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val)
        ≤ 18 * β) :
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ 36 * β := by
  let aliceErr : Fin n → ℝ := fun i =>
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
        (trueRef i e)
  let bobErr : Fin n → ℝ := fun i =>
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (trueRef i e)
        (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val
  calc
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i)
        ≤ avgOutside S (fun i => aliceErr i + bobErr i) := by
          exact avgOutside_le_avgOutside_of_forall_le S
            (fun i => G.edgeRaoReferenceTvError n σ S hS i)
            (fun i => aliceErr i + bobErr i)
            (by
              intro i _hi
              exact G.edgeRaoReferenceTvError_le_weighted_trueReference n σ S hS i
                (trueRef i))
    _ = avgOutside S aliceErr + avgOutside S bobErr := by
          rw [avgOutside_add]
    _ ≤ 18 * β + 18 * β := by
          exact add_le_add halice hbob
    _ = 36 * β := by
          ring

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The case `trueRef = edgeRaoTrueReferenceLaw`, the auxiliary law conditioned on the full hidden
edge, of `avgOutside_edgeRaoReferenceTvError_le_of_trueReference`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceTvError_le_of_trueReferenceLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ}
    (halice :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
              (G.edgeRaoTrueReferenceLaw n σ S hS i e))
        ≤ 18 * β)
    (hbob :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val)
        ≤ 18 * β) :
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ 36 * β :=
  G.avgOutside_edgeRaoReferenceTvError_le_of_trueReference n σ S hS
    (fun i e => G.edgeRaoTrueReferenceLaw n σ S hS i e) halice hbob

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The triangle inequality of `edgeRaoReferenceTvError_le_weighted_trueReference` for the
`(A, R_{-i})` laws. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceTvError_le_weighted_trueReference
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n)
    (trueRef : E → FDist ((Fin n → Option A) × EdgeRaoR G n)) :
    G.edgeRaoARMinusReferenceTvError n σ S hS j ≤
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
        FDist.tv
          (G.edgeRaoARMinusReferenceDA n σ S hS j (G.left e)).val
          (trueRef e)) +
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
        FDist.tv
          (trueRef e)
          (G.edgeRaoARMinusReferenceDB n σ S hS j (G.right e)).val) := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let aliceErr : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoARMinusReferenceDA n σ S hS j (G.left e)).val
      (trueRef e)
  let bobErr : E → ℝ := fun e =>
    FDist.tv
      (trueRef e)
      (G.edgeRaoARMinusReferenceDB n σ S hS j (G.right e)).val
  let refErr : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoARMinusReferenceDA n σ S hS j (G.left e)).val
      (G.edgeRaoARMinusReferenceDB n σ S hS j (G.right e)).val
  have hpoint : ∀ e : E, refErr e ≤ aliceErr e + bobErr e := by
    intro e
    exact FDist.tv_triangle
      (G.edgeRaoARMinusReferenceDA n σ S hS j (G.left e)).val
      (trueRef e)
      (G.edgeRaoARMinusReferenceDB n σ S hS j (G.right e)).val
  unfold edgeRaoARMinusReferenceTvError
  change (∑ e, (Pe.p e : ℝ) * refErr e) ≤
    (∑ e, (Pe.p e : ℝ) * aliceErr e) + ∑ e, (Pe.p e : ℝ) * bobErr e
  calc
    (∑ e, (Pe.p e : ℝ) * refErr e)
        ≤ ∑ e, (Pe.p e : ℝ) * (aliceErr e + bobErr e) := by
          exact Finset.sum_le_sum (by
            intro e _he
            exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
    _ = (∑ e, (Pe.p e : ℝ) * aliceErr e) +
          ∑ e, (Pe.p e : ℝ) * bobErr e := by
          rw [show
            (∑ e, (Pe.p e : ℝ) * (aliceErr e + bobErr e)) =
              ∑ e, ((Pe.p e : ℝ) * aliceErr e + (Pe.p e : ℝ) * bobErr e) by
                refine Finset.sum_congr rfl ?_
                intro e _he
                ring]
          rw [Finset.sum_add_distrib]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The `36β` average bound of `avgOutside_edgeRaoReferenceTvError_le_of_trueReference` for the
`(A, R_{-i})` laws. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusReferenceTvError_le_of_trueReference
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (trueRef : Fin n → E → FDist ((Fin n → Option A) × EdgeRaoR G n))
    {β : ℝ}
    (halice :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusReferenceDA n σ S hS i (G.left e)).val
              (trueRef i e))
        ≤ 18 * β)
    (hbob :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (trueRef i e)
              (G.edgeRaoARMinusReferenceDB n σ S hS i (G.right e)).val)
        ≤ 18 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ 36 * β := by
  let aliceErr : Fin n → ℝ := fun i =>
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusReferenceDA n σ S hS i (G.left e)).val
        (trueRef i e)
  let bobErr : Fin n → ℝ := fun i =>
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (trueRef i e)
        (G.edgeRaoARMinusReferenceDB n σ S hS i (G.right e)).val
  calc
    avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i)
        ≤ avgOutside S (fun i => aliceErr i + bobErr i) := by
          exact avgOutside_le_avgOutside_of_forall_le S
            (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i)
            (fun i => aliceErr i + bobErr i)
            (by
              intro i _hi
              exact G.edgeRaoARMinusReferenceTvError_le_weighted_trueReference n σ S hS i
                (trueRef i))
    _ = avgOutside S aliceErr + avgOutside S bobErr := by
          rw [avgOutside_add]
    _ ≤ 18 * β + 18 * β := by
          exact add_le_add halice hbob
    _ = 36 * β := by
          ring

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The case `trueRef = edgeRaoARMinusTrueReferenceLaw` of
`avgOutside_edgeRaoARMinusReferenceTvError_le_of_trueReference`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusReferenceTvError_le_of_trueReferenceLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ}
    (halice :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusReferenceDA n σ S hS i (G.left e)).val
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
        ≤ 18 * β)
    (hbob :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoARMinusReferenceDB n σ S hS i (G.right e)).val)
        ≤ 18 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ 36 * β :=
  G.avgOutside_edgeRaoARMinusReferenceTvError_le_of_trueReference n σ S hS
    (fun i e => G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e) halice hbob

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If `edgeRaoReferenceTvError` at each `i ∉ S` is at most `aliceErr i + bobErr i`, both errors
average to at most `6γ` over `i ∉ S`, and `γ ≤ 3β`, then the average of `edgeRaoReferenceTvError`
over `i ∉ S` is at most `36β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceTvError_le_of_reference_closeness
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (aliceErr bobErr : Fin n → ℝ)
    {γ β : ℝ}
    (hpoint :
      ∀ i : Fin n, i ∉ S →
        G.edgeRaoReferenceTvError n σ S hS i ≤ aliceErr i + bobErr i)
    (halice : avgOutside S aliceErr ≤ 6 * γ)
    (hbob : avgOutside S bobErr ≤ 6 * γ)
    (hγβ : γ ≤ 3 * β) :
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ 36 * β := by
  calc
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i)
        ≤ avgOutside S (fun i => aliceErr i + bobErr i) := by
          exact avgOutside_le_avgOutside_of_forall_le S
            (fun i => G.edgeRaoReferenceTvError n σ S hS i)
            (fun i => aliceErr i + bobErr i)
            hpoint
    _ = avgOutside S aliceErr + avgOutside S bobErr := by
          rw [avgOutside_add]
    _ ≤ 6 * γ + 6 * γ := add_le_add halice hbob
    _ ≤ 36 * β := by
          nlinarith

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If the average over `i ∉ S` of `edgeRaoIdealErrorLeft` is at most `cIdeal γ` and
`cIdeal γ ≤ 26β`, it is at most `26β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorLeft_le_of_sameSampleKernel_close
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ β cIdeal : ℝ}
    (hclose :
      avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ cIdeal * γ)
    (hbudget : cIdeal * γ ≤ 26 * β) :
    avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ 26 * β :=
  le_trans hclose hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If the average over `i ∉ S` of `edgeRaoIdealErrorRight` is at most `cIdeal γ` and
`cIdeal γ ≤ 26β`, it is at most `26β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorRight_le_of_sameSampleKernel_close
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ β cIdeal : ℝ}
    (hclose :
      avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ cIdeal * γ)
    (hbudget : cIdeal * γ ≤ 26 * β) :
    avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ 26 * β :=
  le_trans hclose hbudget

end

end

end Games.Rao
