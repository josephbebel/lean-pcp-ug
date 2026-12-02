import Probability.FDist.TotalVariation.BoundedExpectation
import Probability.FDist.TotalVariation.DataProcessing
import Games.Rao.Edge.MainLemma
import Games.Rao.Edge.Claim30.ThirdPlayer

/-!
# Sampling from fresh questions after Rao's Claim 30

In the protocol built in the proof of Lemma 28 (Section 6.2 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*), the players receive a fresh edge `e ~ q` at coordinate
`i`, whereas the target law after winning `S` has the conditioned edge marginal `E_i | W_S`. The
definitions with suffix `Base` are the laws and events of `Games.Rao.Edge.Claim30.ThirdPlayer` with
the hidden edge drawn from `q` instead. Changing the edge law costs a total variation (TV) term
between `q` and the conditioned edge marginal, which Claim 29 bounds by `β` on average over `j ∉ S`.

## Main results

* `avgOutside_edgeRaoARMinusTriplePairOutputBase_trueDiagonal_tv_le_of_paperClaim30`: under the
  hypotheses of Lemma 17, the law of Alice's and Bob's samples from fresh questions is within total
  variation distance `75β + 2η`, on average over `j ∉ S`, of the third player's diagonal law with
  the conditioned edge.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The probability that the pair (Alice's sample, Bob's sample) differs from the third player's
diagonal pair, with the hidden edge `e` of coordinate `j` drawn from `q`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairMismatchBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) : ℝ :=
  ∑ e, ((G.q.p e : ℝ)) *
    P.ρ.prob
      (fun r =>
        (P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r) ≠
        (P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r))

/-- The joint law of a fresh edge `e ~ q` and the pair of `(A, R_{-i})` samples Alice and Bob
produce from `left e` and `right e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairOutputBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × EdgeRaoARMinusSamplePair G n) :=
  G.q.bind fun e =>
    P.ρ.map fun r =>
      (e,
        (P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r))

/-- The joint law of a fresh edge `e ~ q` and the diagonal pair `(ζ, ζ)`, where `ζ` is the third
player's `(A, R_{-i})` sample from the law given the full edge `e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalOutputBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × EdgeRaoARMinusSamplePair G n) :=
  G.q.bind fun e =>
    P.ρ.map fun r =>
      let ζ := P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r
      (e, (ζ, ζ))

/-- Replacing the conditioned edge marginal by `q` changes the probability that the three samples
are not all equal by at most twice the TV distance between the two edge laws. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairMismatchBase_le_conditioned_add_edgeTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j P
      ≤ G.edgeRaoARMinusTriplePairMismatch n σ S hS j P +
        2 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS j) G.q := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let pairBad : E → ℝ := fun e =>
    P.ρ.prob
      (fun r =>
        (P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r) ≠
        (P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r))
  have hsource :
      (∑ e, (G.q.p e : ℝ) * pairBad e) ≤
        (∑ e, (Pe.p e : ℝ) * pairBad e) + 2 * FDist.tv G.q Pe :=
    FDist.expect_le_expect_add_two_tv_of_unit_interval G.q Pe pairBad
      (fun e => P.ρ.prob_nonneg _)
      (fun e => P.ρ.prob_le_one _)
  calc
    G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j P =
        ∑ e, (G.q.p e : ℝ) * pairBad e := by
          rfl
    _ ≤ (∑ e, (Pe.p e : ℝ) * pairBad e) + 2 * FDist.tv G.q Pe := hsource
    _ = G.edgeRaoARMinusTriplePairMismatch n σ S hS j P +
          2 * FDist.tv Pe G.q := by
          rw [FDist.tv_comm G.q Pe]
          rfl

/-- With fresh edges from `q`, the TV distance between the two players' joint law and the third
player's diagonal law is at most `edgeRaoARMinusTriplePairMismatchBase`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairOutputBase_trueDiagonalBase_tv_le_pairMismatchBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j P)
      ≤ G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j P := by
  classical
  let DA : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)
  let DB : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)
  let DT : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e
  let Kpair : E → FDist (E × EdgeRaoARMinusSamplePair G n) := fun e =>
    P.ρ.map fun r => (e, (P.sample (DA e) r, P.sample (DB e) r))
  let Ktrue : E → FDist (E × EdgeRaoARMinusSamplePair G n) := fun e =>
    P.ρ.map fun r =>
      let ζ := P.sample (DT e) r
      (e, (ζ, ζ))
  let pairBad : E → ℝ := fun e =>
    P.ρ.prob
      (fun r =>
        (P.sample (DA e) r, P.sample (DB e) r) ≠
          (P.sample (DT e) r, P.sample (DT e) r))
  have hbind :
      FDist.tv (G.q.bind Kpair) (G.q.bind Ktrue) ≤
        ∑ e, (G.q.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv G.q Kpair Ktrue
  have hpoint :
      ∀ e : E, FDist.tv (Kpair e) (Ktrue e) ≤ pairBad e := by
    intro e
    let joint : FDist ((E × EdgeRaoARMinusSamplePair G n) ×
        (E × EdgeRaoARMinusSamplePair G n)) :=
      P.ρ.map fun r =>
        ((e, (P.sample (DA e) r, P.sample (DB e) r)),
          (e,
            let ζ := P.sample (DT e) r
            (ζ, ζ)))
    have hleft : joint.map Prod.fst = Kpair e := by
      unfold joint Kpair
      rw [FDist.map_map]
    have hright : joint.map Prod.snd = Ktrue e := by
      unfold joint Ktrue
      rw [FDist.map_map]
    calc
      FDist.tv (Kpair e) (Ktrue e)
          ≤ joint.prob (fun z => z.1 ≠ z.2) :=
            FDist.tv_of_coupling_mismatch joint hleft hright
      _ = pairBad e := by
          unfold joint pairBad
          rw [FDist.prob_map_preimage]
          apply FDist.prob_congr
          intro r
          simp
  have hsum :
      (∑ e, (G.q.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e)) ≤
        ∑ e, (G.q.p e : ℝ) * pairBad e := by
    exact Finset.sum_le_sum (by
      intro e _he
      exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
  calc
    FDist.tv
        (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j P)
        = FDist.tv (G.q.bind Kpair) (G.q.bind Ktrue) := by
          rfl
    _ ≤ ∑ e, (G.q.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e) := hbind
    _ ≤ ∑ e, (G.q.p e : ℝ) * pairBad e := hsum
    _ = G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j P := by
          rfl

/-- Under the hypotheses of Lemma 17, the probability that the three samples are not all equal,
with fresh edges from `q`, averages to at most `74β + 2η` over `j ∉ S`: `72β + 2η` from
Claim 30 and `2β` from Claim 29. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairMismatchBase_le_of_paperClaim30
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S (fun j =>
      G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j (P j))
      ≤ 74 * β + 2 * η := by
  let baseBad : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j (P j)
  let condBad : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j)
  let edgeTv : Fin n → ℝ := fun j =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS j) G.q
  have hpoint : ∀ j : Fin n, j ∉ S → baseBad j ≤ condBad j + 2 * edgeTv j := by
    intro j _hj
    exact G.edgeRaoARMinusTriplePairMismatchBase_le_conditioned_add_edgeTv n σ S hS j (P j)
  have hdom :
      avgOutside S baseBad ≤ avgOutside S (fun j => condBad j + 2 * edgeTv j) :=
    avgOutside_le_avgOutside_of_forall_le S baseBad (fun j => condBad j + 2 * edgeTv j)
      hpoint
  have hcond :
      avgOutside S condBad ≤ 72 * β + 2 * η := by
    simpa [condBad] using
      G.avgOutside_edgeRaoARMinusTriplePairMismatch_le_of_paperClaim30
        n σ S hβ hη hS hsize hdense P
  have hedge : avgOutside S edgeTv ≤ β := by
    simpa [edgeTv] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S (le_of_lt hβ) hS hdense
  calc
    avgOutside S (fun j =>
      G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j (P j)) =
        avgOutside S baseBad := by
          rfl
    _ ≤ avgOutside S (fun j => condBad j + 2 * edgeTv j) := hdom
    _ = avgOutside S condBad + 2 * avgOutside S edgeTv := by
          rw [avgOutside_add, avgOutside_const_mul]
    _ ≤ 74 * β + 2 * η := by
          nlinarith

/-- Under the hypotheses of Lemma 17, with fresh edges from `q`, the two players' joint law is
within TV distance `74β + 2η` of the third player's diagonal law (also with fresh edges), on
average over `j ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairOutputBase_trueDiagonalBase_tv_le_of_paperClaim30
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j)))
      ≤ 74 * β + 2 * η := by
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
              (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j)))
        ≤ avgOutside S
            (fun j => G.edgeRaoARMinusTriplePairMismatchBase n σ S hS j (P j)) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.edgeRaoARMinusTriplePairOutputBase_trueDiagonalBase_tv_le_pairMismatchBase
        n σ S hS j (P j))
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusTriplePairMismatchBase_le_of_paperClaim30
      n σ S hβ hη hS hsize hdense P)

/-- The third player's diagonal law with a fresh edge from `q` is within TV distance
`tv(q, E_j | W_S)` of the same law with the conditioned edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalOutputBase_conditioned_tv_le_edgeTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
      ≤ FDist.tv G.q (G.conditionedCoordinateEdgeMarginal n σ S hS j) := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let Ktrue : E → FDist (E × EdgeRaoARMinusSamplePair G n) := fun e =>
    P.ρ.map fun r =>
      let ζ := P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r
      (e, (ζ, ζ))
  change FDist.tv (G.q.bind Ktrue) (Pe.bind Ktrue) ≤ FDist.tv G.q Pe
  exact FDist.tv_bind_le G.q Pe Ktrue

/-- Claim 29 applied to the third player's diagonal law: if `Pr[W_S] ≥ 2^{-β²|[n] \ S|}`, the
laws with fresh and with conditioned edges are within TV distance `β` on average over `j ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTripleTrueDiagonalOutputBase_conditioned_tv_le_beta
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
      ≤ β := by
  let diagTv : Fin n → ℝ := fun j =>
    FDist.tv
      (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
      (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))
  let edgeTv : Fin n → ℝ := fun j =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS j) G.q
  have hpoint : ∀ j : Fin n, j ∉ S → diagTv j ≤ edgeTv j := by
    intro j _hj
    have h :=
      G.edgeRaoARMinusTripleTrueDiagonalOutputBase_conditioned_tv_le_edgeTv
        n σ S hS j (P j)
    rw [FDist.tv_comm G.q (G.conditionedCoordinateEdgeMarginal n σ S hS j)] at h
    exact h
  have hdom : avgOutside S diagTv ≤ avgOutside S edgeTv :=
    avgOutside_le_avgOutside_of_forall_le S diagTv edgeTv hpoint
  have hedge : avgOutside S edgeTv ≤ β := by
    simpa [edgeTv] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S (le_of_lt hβ) hS hdense
  calc
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))) =
        avgOutside S diagTv := by
          rfl
    _ ≤ avgOutside S edgeTv := hdom
    _ ≤ β := hedge

/-- Under the hypotheses of Lemma 17, the law of Alice's and Bob's `(A, R_{-i})` samples from
fresh questions is within TV distance `75β + 2η`, on average over `j ∉ S`, of the third player's
diagonal law with the hidden edge conditioned on winning `S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairOutputBase_trueDiagonal_tv_le_of_paperClaim30
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
      ≤ 75 * β + 2 * η := by
  let pairBaseTv : Fin n → ℝ := fun j =>
    FDist.tv
      (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
      (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
  let diagSourceTv : Fin n → ℝ := fun j =>
    FDist.tv
      (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
      (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))
  have hpoint :
      ∀ j : Fin n, j ∉ S →
        FDist.tv
            (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))
          ≤ pairBaseTv j + diagSourceTv j := by
    intro j _hj
    exact FDist.tv_triangle
      (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
      (G.edgeRaoARMinusTripleTrueDiagonalOutputBase n σ S hS j (P j))
      (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
              (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
        ≤ avgOutside S (fun j => pairBaseTv j + diagSourceTv j) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ hpoint
  have hpair : avgOutside S pairBaseTv ≤ 74 * β + 2 * η := by
    simpa [pairBaseTv] using
      G.avgOutside_edgeRaoARMinusTriplePairOutputBase_trueDiagonalBase_tv_le_of_paperClaim30
        n σ S hβ hη hS hsize hdense P
  have hdiag : avgOutside S diagSourceTv ≤ β := by
    simpa [diagSourceTv] using
      G.avgOutside_edgeRaoARMinusTripleTrueDiagonalOutputBase_conditioned_tv_le_beta
        n σ S hβ hS hdense P
  calc
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
        ≤ avgOutside S (fun j => pairBaseTv j + diagSourceTv j) := hdom
    _ = avgOutside S pairBaseTv + avgOutside S diagSourceTv := by
          rw [avgOutside_add]
    _ ≤ 75 * β + 2 * η := by
          nlinarith

end

end

end Games.Rao
