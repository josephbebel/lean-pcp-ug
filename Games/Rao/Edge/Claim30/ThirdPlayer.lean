import Probability.FDist.CorrelatedSampling.AllSame
import Games.Rao.Edge.Claim30.SamplingPaper

/-!
# The third player in Rao's sampling step after Claim 30

In the proof of Lemma 28 (Section 6.2 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*), after Claim 30 the two players and an imaginary third player who sees both
questions `(X_i, Y_i)` each sample `(A, R_{-i})` with a shared correlated-sampling protocol
(Lemma 19). This file compares the joint law of the two players' samples with the diagonal law
`(ζ, ζ)` of the third player's sample `ζ`. The total variation (TV) distance between them is at
most the probability that the three samples are not all equal, and that probability is bounded,
on average over the coordinates `j ∉ S`, by `72β + 2η` using the two endpoint estimates of
Claim 30.

## Main definitions

* `EdgeRaoARMinusSamplePair`: the type of a pair of `(A, R_{-i})` samples.
* `edgeRaoARMinusTriplePairMismatch`: the probability that the two players' pair differs from the
  third player's diagonal pair, with the hidden edge drawn from its law conditioned on winning `S`.
* `edgeRaoARMinusTriplePairOutput`, `edgeRaoARMinusTripleTrueDiagonalOutput`: the two joint laws.

## Main results

* `avgOutside_edgeRaoARMinusTriplePairOutput_trueDiagonal_tv_le_of_paperClaim30`: on average over
  `j ∉ S`, the two joint laws are within TV distance `72β + 2η`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- A pair of `(A, R_{-i})` values: the samples of Alice and of Bob in the correlated-sampling
step after Claim 30. -/
abbrev _root_.Games.EdgeProjectionGame.EdgeRaoARMinusSamplePair
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :=
  ((Fin n → Option A) × EdgeRaoR G n) × ((Fin n → Option A) × EdgeRaoR G n)

/-- The probability that the pair (Alice's sample, Bob's sample) differs from the pair
(third player's sample, third player's sample), where the hidden edge `e` of coordinate `j` is
drawn from its law conditioned on winning `S` and all three run the protocol `P` on the same seed:
Alice on her law given `X_j = left e`, Bob on his law given `Y_j = right e`, the third player on
the law given the full edge `e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairMismatch
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS j).p e : ℝ) *
    P.ρ.prob
      (fun r =>
        (P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r) ≠
        (P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r))

/-- The joint law of the hidden edge `e` of coordinate `j` (conditioned on winning `S`) and the
pair of samples Alice and Bob produce with the protocol `P` from their own questions. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × EdgeRaoARMinusSamplePair G n) :=
  (G.conditionedCoordinateEdgeMarginal n σ S hS j).bind fun e =>
    P.ρ.map fun r =>
      (e,
        (P.sample (G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)) r,
          P.sample (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)) r))

/-- The joint law of the hidden edge `e` of coordinate `j` (conditioned on winning `S`) and the
diagonal pair `(ζ, ζ)`, where `ζ` is the third player's sample from the law given the full
edge `e`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × EdgeRaoARMinusSamplePair G n) :=
  (G.conditionedCoordinateEdgeMarginal n σ S hS j).bind fun e =>
    P.ρ.map fun r =>
      let ζ := P.sample (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e) r
      (e, (ζ, ζ))

/-- At one coordinate `j`, the probability that the three samples are not all equal is at most
twice the Alice-to-third-player TV term plus twice the third-player-to-Bob TV term, plus `2η`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairMismatch_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeRaoARMinusTriplePairMismatch n σ S hS j P
      ≤ 2 * G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j +
        2 * G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let DA : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDA n σ S hS j (G.left e)
  let DB : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)
  let DT : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e
  let pairBad : E → ℝ := fun e =>
    P.ρ.prob
      (fun r =>
        (P.sample (DA e) r, P.sample (DB e) r) ≠
          (P.sample (DT e) r, P.sample (DT e) r))
  let leftTv : E → ℝ := fun e => FDist.tv (DA e).val (DT e).val
  let rightTv : E → ℝ := fun e => FDist.tv (DT e).val (DB e).val
  have hpoint :
      ∀ e : E, pairBad e ≤ 2 * leftTv e + 2 * rightTv e + 2 * η := by
    intro e
    have h := P.pair_to_third_sample_disagree_prob_le (DA e) (DB e) (DT e)
    dsimp [pairBad, leftTv, rightTv, DA, DB, DT] at h
    rw [FDist.tv_comm
      (G.edgeRaoARMinusTripleReferenceDB n σ S hS j (G.right e)).val
      (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e).val] at h
    exact h
  have hsum :
      (∑ e, (Pe.p e : ℝ) * pairBad e) ≤
        ∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η) := by
    exact Finset.sum_le_sum (by
      intro e _he
      exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := by
    exact_mod_cast Pe.mass_one
  calc
    G.edgeRaoARMinusTriplePairMismatch n σ S hS j P =
        ∑ e, (Pe.p e : ℝ) * pairBad e := by
          rfl
    _ ≤ ∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η) := hsum
    _ = 2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
          2 * (∑ e, (Pe.p e : ℝ) * rightTv e) + 2 * η := by
          calc
            (∑ e, (Pe.p e : ℝ) * (2 * leftTv e + 2 * rightTv e + 2 * η))
                =
              ∑ e,
                (2 * ((Pe.p e : ℝ) * leftTv e) +
                  2 * ((Pe.p e : ℝ) * rightTv e) +
                  (2 * η) * (Pe.p e : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro e _he
                ring
            _ =
              (∑ e, 2 * ((Pe.p e : ℝ) * leftTv e)) +
                (∑ e, 2 * ((Pe.p e : ℝ) * rightTv e)) +
                ∑ e, (2 * η) * (Pe.p e : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ =
              2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
                2 * (∑ e, (Pe.p e : ℝ) * rightTv e) +
                (2 * η) * (∑ e, (Pe.p e : ℝ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            _ = 2 * (∑ e, (Pe.p e : ℝ) * leftTv e) +
                  2 * (∑ e, (Pe.p e : ℝ) * rightTv e) + 2 * η := by
                rw [hmass]
                ring
    _ = 2 * G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j +
          2 * G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j + 2 * η := by
          rfl

/-- The TV distance between the two players' joint law and the third player's diagonal law is
at most the probability that the three samples are not all equal (coupling through the shared
seed). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairOutput_trueDiagonal_tv_le_pairMismatch
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.edgeRaoARMinusTriplePairOutput n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
      ≤ G.edgeRaoARMinusTriplePairMismatch n σ S hS j P := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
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
      FDist.tv (Pe.bind Kpair) (Pe.bind Ktrue) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv Pe Kpair Ktrue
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
      (∑ e, (Pe.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e)) ≤
        ∑ e, (Pe.p e : ℝ) * pairBad e := by
    exact Finset.sum_le_sum (by
      intro e _he
      exact mul_le_mul_of_nonneg_left (hpoint e) (NNReal.coe_nonneg _))
  calc
    FDist.tv
        (G.edgeRaoARMinusTriplePairOutput n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
        = FDist.tv (Pe.bind Kpair) (Pe.bind Ktrue) := by
          rfl
    _ ≤ ∑ e, (Pe.p e : ℝ) * FDist.tv (Kpair e) (Ktrue e) := hbind
    _ ≤ ∑ e, (Pe.p e : ℝ) * pairBad e := hsum
    _ = G.edgeRaoARMinusTriplePairMismatch n σ S hS j P := by
          rfl

/-- If the averages over `j ∉ S` of the Alice and Bob TV terms are at most `γ₁` and `γ₂`, then
the average probability that the three samples are not all equal is at most
`2γ₁ + 2γ₂ + 2η`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairMismatch_le_of_trueReference_bounds
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂) :
    avgOutside S (fun j => G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  let pairBad : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j)
  let leftErr : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusLeftTrueReferenceTvError n σ S hS j
  let rightErr : Fin n → ℝ := fun j =>
    G.edgeRaoARMinusRightTrueReferenceTvError n σ S hS j
  have hpoint :
      ∀ j : Fin n, j ∉ S → pairBad j ≤ 2 * η + (2 * leftErr j + 2 * rightErr j) := by
    intro j _hj
    have h := G.edgeRaoARMinusTriplePairMismatch_le n σ S hS j (P j)
    linarith
  have hη2 : 0 ≤ 2 * η := by nlinarith
  have havg :
      avgOutside S pairBad ≤
        2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) :=
    avgOutside_le_const_add_avgOutside_of_forall_le S pairBad
      (fun j => 2 * leftErr j + 2 * rightErr j) hη2 hpoint
  have hcombine :
      2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j)
        ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
    rw [avgOutside_add, avgOutside_const_mul, avgOutside_const_mul]
    nlinarith
  calc
    avgOutside S (fun j => G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j)) =
        avgOutside S pairBad := by
          rfl
    _ ≤ 2 * η + avgOutside S (fun j => 2 * leftErr j + 2 * rightErr j) := havg
    _ ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := hcombine

/-- Under the size and density hypotheses of Lemma 17 (`|[n] \ S| ≥ log₂(1/(5β²))/(2β²)` and
`Pr[W_S] ≥ 2^{-β²|[n] \ S|}`), the average over `j ∉ S` of the probability that the three
samples are not all equal is at most `72β + 2η`; the two Claim 30 estimates contribute `18β`
each. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairMismatch_le_of_paperClaim30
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
    avgOutside S (fun j => G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j))
      ≤ 72 * β + 2 * η := by
  have hleft :=
    G.avgOutside_edgeRaoARMinusLeftTrueReferenceTvError_le n σ S hβ hS hsize hdense
  have hright :=
    G.avgOutside_edgeRaoARMinusRightTrueReferenceTvError_le n σ S hβ hS hsize hdense
  have h :=
    G.avgOutside_edgeRaoARMinusTriplePairMismatch_le_of_trueReference_bounds
      n σ S hS hη P hleft hright
  nlinarith

/-- Under the size and density hypotheses of Lemma 17, the two players' joint law and the third
player's diagonal law are within TV distance `72β + 2η` on average over `j ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairOutput_trueDiagonal_tv_le_of_paperClaim30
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
            (G.edgeRaoARMinusTriplePairOutput n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
      ≤ 72 * β + 2 * η := by
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.edgeRaoARMinusTriplePairOutput n σ S hS j (P j))
              (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j)))
        ≤ avgOutside S
            (fun j => G.edgeRaoARMinusTriplePairMismatch n σ S hS j (P j)) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.edgeRaoARMinusTriplePairOutput_trueDiagonal_tv_le_pairMismatch
        n σ S hS j (P j))
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusTriplePairMismatch_le_of_paperClaim30
      n σ S hβ hη hS hsize hdense P)

end

end

end Games.Rao
