import Probability.FDist.Information.RelativeEntropy
import Games.Projection.Edge.CorrelatedSamplingKernel
import Games.Rao.Edge.Average
import Games.Rao.Edge.ConditionalFiber
import Games.Rao.Edge.Sampling
import Games.Rao.Averages

/-!
# Main Lemma for edge-sampled projection games

This file proves Lemma 17 (the Main Lemma for projection games) of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for edge-sampled projection games
(`EdgeProjectionGame`), with error `100β` in place of the paper's `75β`: if
`n - |S| ≥ log₂(1/(5β²)) / (2β²)` and `Pr[W_S] ≥ 2^(-β²(n - |S|))`, then the average over `i ∉ S`
of `Pr[W_i | W_S]` is at most `1 - ε + 100β`.

The argument follows Section 6 of the paper. Claim 29 (conditioning on `W_S` moves the average
question marginal by at most `β`) comes from the relative-entropy bound for conditioned product
distributions and Pinsker's inequality. The players then use correlated sampling (Lemma 19) to
agree on a sample of the auxiliary variable, and complete their questions locally; this gives, at
each coordinate `i ∉ S`, a local embedding of the conditioned coordinate views whose error is a
sum of a question-marginal term, twice a reference-distribution term, the sampling tolerance and
an ideal-kernel term. An embedding with error `δ` shows that the conditional winning probability
is at most `val(G) + δ`, and averaging the errors gives the lemma.

Two versions of the auxiliary variable appear:

* the paper's variable `(A, R_{-i})` (the "AR-minus" declarations, ending in
  `mainLemma_edge_arMinus`), which use the class `RaoPaperFixedEventSmallSupportTv`; an instance of
  that class is proved in `Games.Rao.Edge.Paper.FixedEventProductLaw`, so these results hold
  unconditionally;
* a completed auxiliary sample (ending in `mainLemma_edge`), which uses the class
  `RaoFixedEventSampleCompletionTv`. The library provides no instance of that class, so these
  results are conditional on it.

The sharper error `75β + 2η` is proved in `Games.Rao.Edge.MainLemmaSharp`.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame Probability

universe uX uY uA uB uE

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The number of coordinates outside the selected set. -/
def _root_.Games.EdgeProjectionGame.outsideCard {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)) \ S).card

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.outsideCard_empty {n : ℕ} :
    outsideCard (n := n) (∅ : Finset (Fin n)) = n := by
  simp [outsideCard]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.outsideCard_univ {n : ℕ} :
    outsideCard (n := n) (Finset.univ : Finset (Fin n)) = 0 := by
  simp [outsideCard]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- `outsideCard` is the usual `n - S.card` because every `S : Finset (Fin n)` is a subset of
all coordinates. -/
theorem _root_.Games.EdgeProjectionGame.outsideCard_eq_sub {n : ℕ} (S : Finset (Fin n)) :
    outsideCard S = n - S.card := by
  unfold outsideCard
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro i _hi
    simp

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If fewer than `n` coordinates have been selected, at least one coordinate remains outside. -/
theorem _root_.Games.EdgeProjectionGame.outsideCard_pos_of_card_lt {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < n) :
    0 < outsideCard S := by
  rw [outsideCard_eq_sub]
  omega

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If `S` has at most `k` selected coordinates, then at least `n - k` coordinates remain
outside. -/
theorem _root_.Games.EdgeProjectionGame.sub_le_outsideCard_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    n - k ≤ outsideCard S := by
  rw [outsideCard_eq_sub]
  omega

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Strict-cardinality version of `sub_le_outsideCard_of_card_le`. -/
theorem _root_.Games.EdgeProjectionGame.sub_le_outsideCard_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    n - k ≤ outsideCard S :=
  sub_le_outsideCard_of_card_le (Nat.le_of_lt hcard)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Real-valued version of `sub_le_outsideCard_of_card_le`. -/
theorem _root_.Games.EdgeProjectionGame.sub_le_outsideCard_cast_of_card_le {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_le hcard

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Real-valued version of `sub_le_outsideCard_of_card_lt`. -/
theorem _root_.Games.EdgeProjectionGame.sub_le_outsideCard_cast_of_card_lt {n k : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < k) :
    ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
  exact_mod_cast sub_le_outsideCard_of_card_lt hcard

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The KL cost of conditioning the repeated hidden-edge distribution, restricted to coordinates
outside `S`, is bounded by the logarithmic cost of the conditioning event. -/
theorem _root_.Games.EdgeProjectionGame.sumOutside_conditionedEdgeCoordRelEnt_le_log_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.relEnt
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.q)
      ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
  classical
  have htotal :=
    FDist.conditioned_iid_coord_relEnt_sum_bound
      G.q n (fun es => G.rawWinsOn n σ S es) hS
  have hsubset :
      (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
        FDist.relEnt
          (((FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ S es) hS).map
            fun es => es i)
          G.q)
        ≤
          ∑ i : Fin n,
            FDist.relEnt
              (((FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ S es) hS).map
                fun es => es i)
              G.q := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i _hi
      simp
    · intro i _hi _houtside
      exact FDist.relEnt_conditioned_iid_coord_nonneg
        G.q n (fun es => G.rawWinsOn n σ S es) hS i
  change
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.relEnt
        (((FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ S es) hS).map
          fun es => es i)
        G.q)
      ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹)
  exact le_trans hsubset (by
    convert htotal using 1
    · rfl)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The TV distances from the `W_S`-conditioned edge marginal at `i` to `q` sum over `i ∉ S` to at
most `√((n - |S|) · log₂(1/Pr[W_S]))` (Pinsker's inequality, Cauchy–Schwarz and
`sumOutside_conditionedEdgeCoordRelEnt_le_log_inv`). -/
theorem _root_.Games.EdgeProjectionGame.sumOutside_conditionedEdgeCoordTv_le_sqrt_log_inv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
      ≤ Real.sqrt
        ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  let klErr : Fin n → ℝ := fun i =>
    FDist.relEnt (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  have hsq : ∀ i : Fin n, i ∈ U → tvErr i ^ 2 ≤ klErr i := by
    intro i _hi
    have hpin :=
      FDist.pinsker_loose
        (((FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ S es) hS).map
          fun es => es i)
        G.q
        (FDist.conditioned_iid_coord_ac G.q n (fun es => G.rawWinsOn n σ S es) hS i)
    change tvErr i ^ 2 ≤ klErr i
    exact hpin
  have htv :=
    sumOnFinset_le_sqrt_card_mul_sum_of_sq_le U tvErr klErr hsq
  have hkl : (∑ i ∈ U, klErr i) ≤ log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
    simpa [U, klErr] using G.sumOutside_conditionedEdgeCoordRelEnt_le_log_inv n σ S hS
  have hcard : (U.card : ℝ) = (outsideCard S : ℝ) := by
    rfl
  have hprod :
      (U.card : ℝ) * ∑ i ∈ U, klErr i ≤
        (outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (outsideCard S))
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin n)) \ S,
      FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
        = ∑ i ∈ U, tvErr i := by rfl
    _ ≤ Real.sqrt ((U.card : ℝ) * ∑ i ∈ U, klErr i) := htv
    _ ≤ Real.sqrt
        ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) :=
      Real.sqrt_le_sqrt hprod

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The density hypothesis `Pr[W_S] ≥ 2^(-β²(n - |S|))` of Rao's Main Lemma gives
`log₂(1/Pr[W_S]) ≤ β²(n - |S|)`. -/
theorem _root_.Games.EdgeProjectionGame.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    log2 ((G.rawWinsOnProb n σ S)⁻¹) ≤ β ^ 2 * (outsideCard S : ℝ) := by
  have hprob_pos := G.rawWinsOnProb_pos_of_ne_zero n σ S hS
  have hdense' :
      pow2 (-(β ^ 2 * (outsideCard S : ℝ))) ≤ G.rawWinsOnProb n σ S := by
    convert hdense using 1
    ring_nf
  exact log2_inv_le_of_pow2_neg_le hprob_pos hdense'

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Claim 29 of Rao for the edge marginal: under the density hypothesis, the TV distance from the
`W_S`-conditioned edge marginal at `i` to `q` averages to at most `β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedEdgeCoordTv_le_beta
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
      ≤ β := by
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  by_cases hzero : outsideCard S = 0
  · have hcard : U.card = 0 := by
      simpa [U, outsideCard] using hzero
    simp [avgOutside, avgOnFinset, U, hcard, hβ]
  · have hsout : U.Nonempty := by
      apply Finset.card_ne_zero.mp
      intro hcard
      exact hzero (by simpa [U, outsideCard] using hcard)
    have hcard_pos_nat : 0 < outsideCard S := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (outsideCard S : ℝ) := by exact_mod_cast hcard_pos_nat
    have hcard_nonneg : 0 ≤ (outsideCard S : ℝ) := le_of_lt hcard_pos
    have hsumTv :
        (∑ i ∈ U, tvErr i) ≤
          Real.sqrt
            ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) := by
      simpa [U, tvErr] using G.sumOutside_conditionedEdgeCoordTv_le_sqrt_log_inv n σ S hS
    have hlog :=
      G.logInv_rawWinsOnProb_le_beta_sq_mul_outsideCard n σ S hS hdense
    have hsqrt :
        Real.sqrt ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)) ≤
          β * (outsideCard S : ℝ) := by
      calc
        Real.sqrt ((outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹))
            ≤ Real.sqrt ((β * (outsideCard S : ℝ)) ^ 2) := by
              apply Real.sqrt_le_sqrt
              calc
                (outsideCard S : ℝ) * log2 ((G.rawWinsOnProb n σ S)⁻¹)
                    ≤ (outsideCard S : ℝ) * (β ^ 2 * (outsideCard S : ℝ)) := by
                      exact mul_le_mul_of_nonneg_left hlog hcard_nonneg
                _ = (β * (outsideCard S : ℝ)) ^ 2 := by
                      ring
        _ = β * (outsideCard S : ℝ) := by
              exact Real.sqrt_sq (mul_nonneg hβ hcard_nonneg)
    have havg :
        avgOutside S tvErr =
          (∑ i ∈ U, tvErr i) / (outsideCard S : ℝ) := by
      unfold avgOutside outsideCard U
      rw [avgOnFinset_eq_div_of_nonempty hsout tvErr]
    rw [show
      avgOutside S
        (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q) =
          avgOutside S tvErr by rfl]
    rw [havg]
    calc
      (∑ i ∈ U, tvErr i) / (outsideCard S : ℝ)
          ≤ (β * (outsideCard S : ℝ)) / (outsideCard S : ℝ) := by
            exact div_le_div_of_nonneg_right (le_trans hsumTv hsqrt) hcard_pos.le
      _ = β := by
            field_simp [ne_of_gt hcard_pos]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Claim 29 of Rao, with the mask bit included: the average over `i ∉ S` of the TV distance from
the `W_S`-conditioned law of the pair (target edge `E_i`, mask bit `V_i`) to `q × fair` is at most
`β`.

Conditioning on `W_S` moves only the target edge marginal; the mask bit stays an independent fair
bit, so the pair is as close to `q × fair` as the conditioned target edge is to `q`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedTargetEdgeMaskTv_le_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
            (edgeRaoTargetEdge (E := E) i rv, edgeRaoTargetMask (E := E) i rv))
          (G.q.prod edgeRaoFairBool))
      ≤ β := by
  classical
  let fullTv : Fin n → ℝ := fun i =>
    FDist.tv
      ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
        (edgeRaoTargetEdge (E := E) i rv, edgeRaoTargetMask (E := E) i rv))
      (G.q.prod edgeRaoFairBool)
  let edgeTv : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  have hpoint : ∀ i, i ∉ S → fullTv i ≤ edgeTv i := by
    intro i _hi
    dsimp [fullTv, edgeTv]
    rw [G.edgeRaoConditionedSource_targetEdgeMask_marginal n σ S hS i]
    exact
      FDist.tv_prod_right_le
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        G.q
        edgeRaoFairBool
  have hfull_edge :
      avgOutside S fullTv ≤ avgOutside S edgeTv :=
    avgOutside_le_avgOutside_of_forall_le S fullTv edgeTv hpoint
  have hedge :
      avgOutside S edgeTv ≤ β := by
    simpa [edgeTv] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense
  calc
    avgOutside S
        (fun i =>
          FDist.tv
            ((G.edgeRaoConditionedSource n σ S hS).map fun rv =>
              (edgeRaoTargetEdge (E := E) i rv, edgeRaoTargetMask (E := E) i rv))
            (G.q.prod edgeRaoFairBool))
        = avgOutside S fullTv := by
          rfl
    _ ≤ avgOutside S edgeTv := hfull_edge
    _ ≤ β := hedge

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Rao Claim 29 after fixing a target mask branch.

For either value of `V_i`, the product form of the `W_S`-conditioned source has the same target
edge marginal as the unbranched `W_S` source, hence its average TV from `q` is still at most
`β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedTargetEdge_givenTargetMaskTv_le_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (b : Bool) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((((G.conditionedEdgesOnWins n σ S hS).prod
              (FDist.iid edgeRaoFairBool n)).cond
              (fun rv => rv.2 i = b)
              (by
                rw [FDist.probNNReal_prod_snd_event
                  (μ := G.conditionedEdgesOnWins n σ S hS)
                  (ν := FDist.iid edgeRaoFairBool n)
                  (F := fun ms : Fin n → Bool => ms i = b)]
                rw [← FDist.map_apply (FDist.iid edgeRaoFairBool n) (fun ms => ms i) b]
                rw [FDist.iid_map_coord]
                simp [edgeRaoFairBool, FDist.uniform_apply])).map fun rv => rv.1 i)
          G.q)
      ≤ β := by
  classical
  let branchTv : Fin n → ℝ := fun i =>
    FDist.tv
      ((((G.conditionedEdgesOnWins n σ S hS).prod
          (FDist.iid edgeRaoFairBool n)).cond
          (fun rv => rv.2 i = b)
          (by
            rw [FDist.probNNReal_prod_snd_event
              (μ := G.conditionedEdgesOnWins n σ S hS)
              (ν := FDist.iid edgeRaoFairBool n)
              (F := fun ms : Fin n → Bool => ms i = b)]
            rw [← FDist.map_apply (FDist.iid edgeRaoFairBool n) (fun ms => ms i) b]
            rw [FDist.iid_map_coord]
            simp [edgeRaoFairBool, FDist.uniform_apply])).map fun rv => rv.1 i)
      G.q
  let edgeTv : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  have hpoint : ∀ i, i ∉ S → branchTv i = edgeTv i := by
    intro i _hi
    dsimp [branchTv, edgeTv]
    rw [G.conditionedEdgesOnWins_prod_mask_condTargetMask_targetEdge_marginal n σ S hS i b]
  have hbranch_edge :
      avgOutside S branchTv ≤ avgOutside S edgeTv :=
    avgOutside_le_avgOutside_of_forall_le S branchTv edgeTv (by
      intro i hi
      rw [hpoint i hi])
  have hedge :
      avgOutside S edgeTv ≤ β := by
    simpa [edgeTv] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense
  calc
    avgOutside S
        (fun i =>
          FDist.tv
            ((((G.conditionedEdgesOnWins n σ S hS).prod
                (FDist.iid edgeRaoFairBool n)).cond
                (fun rv => rv.2 i = b)
                (by
                  rw [FDist.probNNReal_prod_snd_event
                    (μ := G.conditionedEdgesOnWins n σ S hS)
                    (ν := FDist.iid edgeRaoFairBool n)
                    (F := fun ms : Fin n → Bool => ms i = b)]
                  rw [← FDist.map_apply (FDist.iid edgeRaoFairBool n) (fun ms => ms i) b]
                  rw [FDist.iid_map_coord]
                  simp [edgeRaoFairBool, FDist.uniform_apply])).map fun rv => rv.1 i)
            G.q)
        = avgOutside S branchTv := by
          rfl
    _ ≤ avgOutside S edgeTv := hbranch_edge
    _ ≤ β := hedge

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Claim 29 of Rao in the case `V_i = b`, for the `W_S`-conditioned source: after conditioning
further on the mask bit `V_i` stored in `edgeRaoARMinusVar` being `b`, the average over `i ∉ S` of
the TV distance from the target edge marginal to `q` is at most `β`. This is the point where
Rao's proof splits on `V_i = 0` or `V_i = 1` before comparing with an endpoint. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedTargetEdge_givenArMinusTargetMaskTv_le_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (b : Bool) :
    avgOutside S
      (fun i =>
        FDist.tv
          (((G.edgeRaoConditionedSource n σ S hS).cond
              (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
              (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
                n σ S hS i b)).map (edgeRaoTargetEdge (E := E) i))
          G.q)
      ≤ β := by
  classical
  let branchTv : Fin n → ℝ := fun i =>
    FDist.tv
      (((G.edgeRaoConditionedSource n σ S hS).cond
          (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
          (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
            n σ S hS i b)).map (edgeRaoTargetEdge (E := E) i))
      G.q
  let edgeTv : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  have hpoint : ∀ i, i ∉ S → branchTv i = edgeTv i := by
    intro i _hi
    dsimp [branchTv, edgeTv]
    rw [G.edgeRaoConditionedSource_condArMinusTargetMask_targetEdge_marginal n σ S hS i b]
  have hbranch_edge :
      avgOutside S branchTv ≤ avgOutside S edgeTv :=
    avgOutside_le_avgOutside_of_forall_le S branchTv edgeTv (by
      intro i hi
      rw [hpoint i hi])
  have hedge :
      avgOutside S edgeTv ≤ β := by
    simpa [edgeTv] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense
  calc
    avgOutside S
        (fun i =>
          FDist.tv
            (((G.edgeRaoConditionedSource n σ S hS).cond
                (fun rv => (G.edgeRaoARMinusVar n σ S i rv).2.mask i = b)
                (G.edgeRaoConditionedSource_arMinusTargetMask_probNNReal_ne_zero
                  n σ S hS i b)).map (edgeRaoTargetEdge (E := E) i))
            G.q)
        = avgOutside S branchTv := by
          rfl
    _ ≤ avgOutside S edgeTv := hbranch_edge
    _ ≤ β := hedge

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Under Rao's density hypothesis `Pr[W_S] ≥ 2^(-β²(n - |S|))`, the error
`20 · TV(question marginal at i, q) + 80β` averages to at most `100β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_linearConditionedEdgeCoordTvError_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q + 80 * β)
      ≤ 100 * β := by
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  have htv : avgOutside S tvErr ≤ β := by
    simpa [tvErr] using G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense
  have hconst : 0 ≤ 80 * β := by nlinarith
  have havg :
      avgOutside S (fun i => 20 * tvErr i + 80 * β)
        ≤ 80 * β + avgOutside S (fun i => 20 * tvErr i) := by
    exact avgOutside_le_const_add_avgOutside_of_forall_le S
      (fun i => 20 * tvErr i + 80 * β)
      (fun i => 20 * tvErr i)
      hconst
      (by
        intro i _hi
        ring_nf
        exact le_rfl)
  have hscaled : avgOutside S (fun i => 20 * tvErr i) ≤ 20 * β := by
    rw [avgOutside_const_mul]
    nlinarith
  change avgOutside S (fun i => 20 * tvErr i + 80 * β) ≤ 100 * β
  linarith

omit [DecidableEq A] in
/-- If every outside hidden-edge coordinate transcript has a local embedding with error
`errors i`, then the average outside conditional win probability is at most the base edge-game
value plus the average embedding error. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeEmbedding G (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ G.value + avgOutside S errors := by
  exact avgOutside_le_const_add_avgOutside_of_forall_le S
    (fun i => G.conditionedCoordinateWinProb n σ S hS i)
    errors
    (G.value_nonneg)
    (by
      intro i hi
      exact G.conditionedCoordinateWinProb_le_value_add_error n σ S hS i (hemb i hi))

omit [DecidableEq A] in
/-- If every coordinate `i ∉ S` has a transcript embedding with error `errors i`, and these errors
average to at most `100β`, then the average over `i ∉ S` of `Pr[W_i | W_S]` is at most
`1 - ε + 100β` for a game of value at most `1 - ε`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 100 * β)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeEmbedding G (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError n σ S hS errors hemb
  linarith

omit [DecidableEq A] in
/-- Version of `avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError` where the
available embeddings target the richer edge-coordinate view distribution. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 100 * β)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β :=
  G.avgOutside_conditionedCoordinateWinProb_le_of_avgEmbeddingError n σ S hval hS errors havg
    (fun i hi =>
      G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ S hS i (hemb i hi))

omit [DecidableEq A] in
/-- Embeddings of the conditioned views with error `20 · TV(question marginal at i, q) + 80β` at
every `i ∉ S`, together with the bound `100β` on the average of these errors, give the average
conditional win estimate `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S
        (fun i =>
          20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)
        ≤ 100 * β)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
          (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  let errors : Fin n → ℝ := fun i =>
    20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q + 80 * β
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors (by simpa [errors] using havg) (by
      intro i hi
      exact hemb i hi)

omit [DecidableEq A] in
/-- Under the density hypothesis `Pr[W_S] ≥ 2^(-β²(n - |S|))`, embeddings of the conditioned views
with error `20 · TV(question marginal at i, q) + 80β` at every `i ∉ S` give the average conditional
win estimate `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings_of_density
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
          (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β :=
  G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings n σ S hval hS
    (G.avgOutside_linearConditionedEdgeCoordTvError_le n σ S hβ hS hdense)
    hemb

omit [DecidableEq A] in
/-- The proposition that every coordinate `i ∉ S` admits correlated-local embedding data
(`EdgeCorrLocalEmbeddingData`) for the conditioned views with source the conditioned question
marginal and error `19 · TV(question marginal at i, q) + 80β`.

This pointwise form is not used by the main lemma: Rao's proof bounds the correlated-sampling and
ideal-kernel errors only on average over `i ∉ S`, and `mainLemma_edge` uses
`avgOutside_edgeRaoReferenceTvError_le` and `avgOutside_edgeRaoIdealErrorLeft_le`. -/
def _root_.Games.EdgeProjectionGame.edgeCorrLocalEmbeddingData_of_rao_conditions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (EdgeCorrLocalEmbeddingData.{max uX uY, max uX uY} G n
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q + 80 * β))

omit [DecidableEq A] in
/-- The proposition that every coordinate `i ∉ S` admits a source embedding
(`EdgeViewSourceEmbedding`) of the conditioned views from the conditioned question marginal, with
error `19 · TV(question marginal at i, q) + 80β`. Like
`edgeCorrLocalEmbeddingData_of_rao_conditions`, this pointwise form is not used by the main
lemma. -/
def _root_.Games.EdgeProjectionGame.conditionedMarginalEdgeViewEmbeddings_of_rao_conditions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (EdgeViewSourceEmbedding G n
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q + 80 * β))

omit [DecidableEq A] in
/-- Alice-reference correlated-local data at every `i ∉ S` gives source embeddings of the
conditioned views from the conditioned question marginal, with the same error. -/
def _root_.Games.EdgeProjectionGame.conditionedMarginalEdgeViewEmbeddings_of_corrLocalEmbeddingData
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        EdgeCorrLocalEmbeddingData.{max uX uY, max uX uY} G n
          (G.conditionedCoordinateEdgeMarginal n σ S hS i)
          (G.conditionedCoordinateViews n σ S hS i)
          (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      EdgeViewSourceEmbedding G n
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
          80 * β) := by
  intro i hi
  exact (hdata i hi).toEmbedding

omit [DecidableEq A] in
/-- Alice-reference correlated-local data with error `19 · TV(question marginal at i, q) + 80β` at
every `i ∉ S`, together with the density hypothesis, give the average conditional win estimate
`1 - ε + 100β`. The source is changed from the conditioned question marginal to `q` at the cost of
one more TV term. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_corrLocalEmbeddingData
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        EdgeCorrLocalEmbeddingData.{max uX uY, max uX uY} G n
          (G.conditionedCoordinateEdgeMarginal n σ S hS i)
          (G.conditionedCoordinateViews n σ S hS i)
          (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings_of_density
    n σ S hval hβ hS hdense
    (fun i hi =>
      G.conditionedCoordinateViews_embedding_changeSource_linear n σ S hS i
        ((G.conditionedMarginalEdgeViewEmbeddings_of_corrLocalEmbeddingData n σ S hS
          hdata) i hi))

omit [DecidableEq A] in
/-- Bob-reference version of
`conditionedMarginalEdgeViewEmbeddings_of_corrLocalEmbeddingData`. -/
def _root_.Games.EdgeProjectionGame.conditionedMarginalEdgeViewEmbeddings_of_rightCorrLocalEmbeddingData
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        EdgeCorrLocalEmbeddingDataRight.{max uX uY, max uX uY} G n
          (G.conditionedCoordinateEdgeMarginal n σ S hS i)
          (G.conditionedCoordinateViews n σ S hS i)
          (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    ∀ i : Fin n, i ∉ S →
      EdgeViewSourceEmbedding G n
        (G.conditionedCoordinateEdgeMarginal n σ S hS i)
        (G.conditionedCoordinateViews n σ S hS i)
        (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
          80 * β) := by
  intro i hi
  exact (hdata i hi).toEmbedding

omit [DecidableEq A] in
/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_of_corrLocalEmbeddingData`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_rightCorrLocalEmbeddingData
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        EdgeCorrLocalEmbeddingDataRight.{max uX uY, max uX uY} G n
          (G.conditionedCoordinateEdgeMarginal n σ S hS i)
          (G.conditionedCoordinateViews n σ S hS i)
          (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings_of_density
    n σ S hval hβ hS hdense
    (fun i hi =>
      G.conditionedCoordinateViews_embedding_changeSource_linear n σ S hS i
        ((G.conditionedMarginalEdgeViewEmbeddings_of_rightCorrLocalEmbeddingData n σ S hS
          hdata) i hi))

omit [DecidableEq A] in
/-- The proposition that every coordinate `i ∉ S` admits an embedding of the conditioned views
with error `20 · TV(question marginal at i, q) + 80β`. This pointwise form is not used by
`mainLemma_edge`, which uses the averaged estimates and
`edgeViewEmbeddings_of_rao_conditions_avg`. -/
def _root_.Games.EdgeProjectionGame.linearViewEmbeddings_of_rao_conditions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (_hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (_hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (_hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) : Prop :=
    ∀ i : Fin n, i ∉ S →
      Nonempty
        (EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
        (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
          80 * β))

omit [DecidableEq A] in
/-- Data for the averaged form of the Main Lemma: an error function `errors` on coordinates, the
bound `100β` on its average over `i ∉ S`, and, at every `i ∉ S`, an embedding of the conditioned
views with error `errors i`. -/
structure _root_.Games.EdgeProjectionGame.AvgEdgeViewEmbeddingData
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (β : ℝ) where
  errors : Fin n → ℝ
  avg_le : avgOutside S errors ≤ 100 * β
  embedding :
    ∀ i : Fin n, i ∉ S →
      EdgeViewEmbedding G n
        (G.conditionedCoordinateViews n σ S hS i)
        (errors i)

omit [DecidableEq A] in
/-- Average embedding data built from correlated-sampling protocols (of tolerance `β`) for the
reference distributions of the auxiliary sample at each `i ∉ S`, given that the Alice-reference
error `edgeRaoErrorLeft` averages to at most `100β`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_raoProtocols_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (EdgeRaoSample G n)
          (G.edgeRaoReferenceDistributions n σ S hS i)
          β)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  refine ⟨fun i => G.edgeRaoErrorLeft n σ S hS β i, havg, ?_⟩
  intro i hi
  exact G.edgeRaoViewEmbeddingLeft_of_protocol n σ S hS i (P i hi)

omit [DecidableEq A] in
/-- Per-coordinate finite correlated-sampling protocols for Rao's auxiliary laws, obtained from
the finite correlated-sampling theorem. -/
def _root_.Games.EdgeProjectionGame.edgeRaoProtocols_of_pos_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    ∀ i : Fin n, i ∉ S →
      FDist.CorrProtocolApprox
        (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ S hS i)
        β := by
  intro i _hi
  exact Classical.choice
    (FDist.CorrProtocolApprox.exists_corrProtocolApprox
      (EdgeRaoSample G n)
      (G.edgeRaoReferenceDistributions n σ S hS i)
      hβ)

omit [DecidableEq A] in
/-- At one coordinate `i ∉ S`: if the Alice-reference error `edgeRaoErrorLeft` is at most `ε`, then
finite correlated sampling yields correlated-local embedding data for the conditioned views with
error `ε`. -/
def _root_.Games.EdgeProjectionGame.edgeCorrLocalEmbeddingData_of_edgeRaoErrorLeft_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (hi : i ∉ S)
    {β ε : ℝ}
    (hβ : 0 < β)
    (herror : G.edgeRaoErrorLeft n σ S hS β i ≤ ε) :
    EdgeCorrLocalEmbeddingData G n
      (G.conditionedCoordinateEdgeMarginal n σ S hS i)
      (G.conditionedCoordinateViews n σ S hS i) ε := by
  let P := G.edgeRaoProtocols_of_pos_beta n σ S hβ hS i hi
  refine G.edgeCorrLocalEmbeddingData_of_raoProtocol
    (n := n) (σ := σ) (I := S) (hI := hS) (j := i)
    (η := β)
    (δ := 2 * G.edgeRaoReferenceTvError n σ S hS i + β)
    (ideal := G.edgeRaoIdealErrorLeft n σ S hS i)
    (ε := ε)
    P ?_ (le_refl _) ?_
  · rw [G.edgeRaoMismatchSum_eq n σ S hS i β]
  · unfold edgeRaoErrorLeft at herror
    have hbase :
        0 ≤ FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q :=
      FDist.tv_nonneg _ _
    nlinarith

omit [DecidableEq A] in
/-- Bob-reference version of
`edgeCorrLocalEmbeddingData_of_edgeRaoErrorLeft_le`. -/
def _root_.Games.EdgeProjectionGame.edgeCorrLocalEmbeddingDataRight_of_edgeRaoErrorRight_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (hi : i ∉ S)
    {β ε : ℝ}
    (hβ : 0 < β)
    (herror : G.edgeRaoErrorRight n σ S hS β i ≤ ε) :
    EdgeCorrLocalEmbeddingDataRight G n
      (G.conditionedCoordinateEdgeMarginal n σ S hS i)
      (G.conditionedCoordinateViews n σ S hS i) ε := by
  let P := G.edgeRaoProtocols_of_pos_beta n σ S hβ hS i hi
  refine G.edgeCorrLocalEmbeddingDataRight_of_raoProtocol
    (n := n) (σ := σ) (I := S) (hI := hS) (j := i)
    (η := β)
    (δ := 2 * G.edgeRaoReferenceTvError n σ S hS i + β)
    (ideal := G.edgeRaoIdealErrorRight n σ S hS i)
    (ε := ε)
    P ?_ (le_refl _) ?_
  · rw [G.edgeRaoMismatchSum_eq n σ S hS i β]
  · unfold edgeRaoErrorRight at herror
    have hbase :
        0 ≤ FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q :=
      FDist.tv_nonneg _ _
    nlinarith

omit [DecidableEq A] in
/-- If the Alice-reference error `edgeRaoErrorLeft` averages to at most `100β` over `i ∉ S`, then
finite correlated sampling yields the average embedding data. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoErrorLeft_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β :=
  G.edgeViewEmbeddings_of_raoProtocols_avg n σ S hS
    (G.edgeRaoProtocols_of_pos_beta n σ S hβ hS) havg

omit [DecidableEq A] in
/-- Bob-reference version of `edgeViewEmbeddings_of_raoProtocols_avg`, using Bob's
endpoint-reference ideal kernel. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_raoProtocolsRight_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (EdgeRaoSample G n)
          (G.edgeRaoReferenceDistributions n σ S hS i)
          β)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  refine ⟨fun i => G.edgeRaoErrorRight n σ S hS β i, havg, ?_⟩
  intro i hi
  exact G.edgeRaoViewEmbeddingRight_of_protocol n σ S hS i (P i hi)

omit [DecidableEq A] in
/-- Bob-reference version of `edgeViewEmbeddings_of_edgeRaoErrorLeft_avg`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoErrorRight_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β :=
  G.edgeViewEmbeddings_of_raoProtocolsRight_avg n σ S hS
    (G.edgeRaoProtocols_of_pos_beta n σ S hβ hS) havg

omit [DecidableEq A] in
/-- For `β > 0`, a finite correlated-sampling protocol of tolerance `β` for the reference
distributions of `(A, R_{-i})` at each `i ∉ S`, chosen from
`FDist.CorrProtocolApprox.exists_corrProtocolApprox`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusProtocols_of_pos_beta
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    ∀ i : Fin n, i ∉ S →
      FDist.CorrProtocolApprox
        ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusReferenceDistributions n σ S hS i)
        β := by
  intro i _hi
  exact Classical.choice
    (FDist.CorrProtocolApprox.exists_corrProtocolApprox
      ((Fin n → Option A) × EdgeRaoR G n)
      (G.edgeRaoARMinusReferenceDistributions n σ S hS i)
      hβ)

omit [DecidableEq A] in
/-- Average embedding data built from correlated-sampling protocols for the reference distributions
of `(A, R_{-i})` followed by local completion kernels, given that the Alice-reference error
`edgeRaoARMinusErrorLeft` averages to at most `100β`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoARMinusProtocolsLeft_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusReferenceDistributions n σ S hS i)
          β)
    (havg :
      avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  refine ⟨fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i, havg, ?_⟩
  intro i hi
  exact G.edgeRaoARMinusViewEmbeddingLeft_of_protocol n σ S hS i (P i hi)

omit [DecidableEq A] in
/-- If the Alice-reference error `edgeRaoARMinusErrorLeft` averages to at most `100β` over `i ∉ S`,
then finite correlated sampling for `(A, R_{-i})` yields the average embedding data. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoARMinusErrorLeft_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β :=
  G.edgeViewEmbeddings_of_edgeRaoARMinusProtocolsLeft_avg n σ S hS
    (G.edgeRaoARMinusProtocols_of_pos_beta n σ S hβ hS) havg

omit [DecidableEq A] in
/-- Bob-reference version of `edgeViewEmbeddings_of_edgeRaoARMinusProtocolsLeft_avg`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoARMinusProtocolsRight_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusReferenceDistributions n σ S hS i)
          β)
    (havg :
      avgOutside S (fun i => G.edgeRaoARMinusErrorRight n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  refine ⟨fun i => G.edgeRaoARMinusErrorRight n σ S hS β i, havg, ?_⟩
  intro i hi
  exact G.edgeRaoARMinusViewEmbeddingRight_of_protocol n σ S hS i (P i hi)

omit [DecidableEq A] in
/-- Bob-reference version of `edgeViewEmbeddings_of_edgeRaoARMinusErrorLeft_avg`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_edgeRaoARMinusErrorRight_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoARMinusErrorRight n σ S hS β i) ≤ 100 * β) :
    AvgEdgeViewEmbeddingData G n σ S hS β :=
  G.edgeViewEmbeddings_of_edgeRaoARMinusProtocolsRight_avg n σ S hS
    (G.edgeRaoARMinusProtocols_of_pos_beta n σ S hβ hS) havg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If `baseErr`, `refErr` and `idealErr` average over `i ∉ S` to at most `base`, `ref` and `ideal`,
and `base + 2 ref + β + ideal ≤ 100β`, then `baseErr i + 2 refErr i + β + idealErr i` averages to
at most `100β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_errorBudget_le_of_avg_components
    {n : ℕ}
    (S : Finset (Fin n))
    (baseErr refErr idealErr : Fin n → ℝ)
    {β base ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hbase : avgOutside S baseErr ≤ base)
    (href : avgOutside S refErr ≤ ref)
    (hideal : avgOutside S idealErr ≤ ideal)
    (hbudget : base + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => baseErr i + 2 * refErr i + β + idealErr i) ≤
      100 * β := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let totalErr : Fin n → ℝ := fun i => baseErr i + 2 * refErr i + β + idealErr i
  by_cases hzero : U.card = 0
  · have havg : avgOutside S totalErr = 0 := by
      simp [avgOutside, avgOnFinset, U, hzero]
    simpa [totalErr] using le_of_eq_of_le havg (by nlinarith)
  · have hs : U.Nonempty := Finset.card_ne_zero.mp hzero
    have hcard_pos_nat : 0 < U.card := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (U.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hbase_div : (∑ i ∈ U, baseErr i) / (U.card : ℝ) ≤ base := by
      simpa [avgOutside, U, avgOnFinset_eq_div_of_nonempty hs] using hbase
    have href_div : (∑ i ∈ U, refErr i) / (U.card : ℝ) ≤ ref := by
      simpa [avgOutside, U, avgOnFinset_eq_div_of_nonempty hs] using href
    have hideal_div : (∑ i ∈ U, idealErr i) / (U.card : ℝ) ≤ ideal := by
      simpa [avgOutside, U, avgOnFinset_eq_div_of_nonempty hs] using hideal
    have hbase_sum : (∑ i ∈ U, baseErr i) ≤ base * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hbase_div
    have href_sum : (∑ i ∈ U, refErr i) ≤ ref * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp href_div
    have hideal_sum : (∑ i ∈ U, idealErr i) ≤ ideal * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hideal_div
    have hsum_total :
        (∑ i ∈ U, totalErr i) =
          (∑ i ∈ U, baseErr i) +
            2 * (∑ i ∈ U, refErr i) +
            (U.card : ℝ) * β +
            (∑ i ∈ U, idealErr i) := by
      unfold totalErr
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    have hsum_le :
        (∑ i ∈ U, totalErr i) ≤
          (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
      rw [hsum_total]
      calc
        (∑ i ∈ U, baseErr i) +
              2 * (∑ i ∈ U, refErr i) +
              (U.card : ℝ) * β +
              (∑ i ∈ U, idealErr i)
            ≤ base * (U.card : ℝ) +
                2 * (ref * (U.card : ℝ)) +
                (U.card : ℝ) * β +
                ideal * (U.card : ℝ) := by
              nlinarith
        _ = (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
              ring
    have hbudget_sum :
        (base + 2 * ref + β + ideal) * (U.card : ℝ) ≤
          (100 * β) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget hcard_pos.le
    have havg :
        avgOutside S totalErr = (∑ i ∈ U, totalErr i) / (U.card : ℝ) := by
      simp [avgOutside, U, avgOnFinset_eq_div_of_nonempty hs]
    rw [show avgOutside S (fun i => baseErr i + 2 * refErr i + β + idealErr i) =
      avgOutside S totalErr by rfl]
    rw [havg]
    calc
      (∑ i ∈ U, totalErr i) / (U.card : ℝ)
          ≤ ((100 * β) * (U.card : ℝ)) / (U.card : ℝ) := by
            exact div_le_div_of_nonneg_right
              (le_trans hsum_le hbudget_sum) hcard_pos.le
      _ = 100 * β := by
            field_simp [ne_of_gt hcard_pos]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bounds `base`, `ref`, `ideal` on the averages of the three terms of `edgeRaoARMinusErrorLeft`
with `base + 2 ref + β + ideal ≤ 100β` give the average bound `100β` for that error. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorLeft_le_of_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β base ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hbase :
      avgOutside S
        (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
        ≤ base)
    (href :
      avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorLeft n σ S hS i) ≤ ideal)
    (hbudget : base + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β := by
  simpa [edgeRaoARMinusErrorLeft] using
    avgOutside_errorBudget_le_of_avg_components S
      (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
      (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i)
      (fun i => G.edgeRaoARMinusIdealErrorLeft n σ S hS i)
      hβ hbase href hideal hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Version of `avgOutside_edgeRaoARMinusErrorLeft_le_of_avg_components` in which the density
hypothesis bounds the question-marginal term by `β` (Claim 29). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorLeft_le_of_density_and_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorLeft n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoARMinusErrorLeft_le_of_avg_components n σ S hβ hS
    (G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense)
    href hideal hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of `avgOutside_edgeRaoARMinusErrorLeft_le_of_avg_components`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorRight_le_of_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β base ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hbase :
      avgOutside S
        (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
        ≤ base)
    (href :
      avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorRight n σ S hS i) ≤ ideal)
    (hbudget : base + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorRight n σ S hS β i) ≤ 100 * β := by
  simpa [edgeRaoARMinusErrorRight] using
    avgOutside_errorBudget_le_of_avg_components S
      (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
      (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i)
      (fun i => G.edgeRaoARMinusIdealErrorRight n σ S hS i)
      hβ hbase href hideal hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of
`avgOutside_edgeRaoARMinusErrorLeft_le_of_density_and_avg_components`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorRight_le_of_density_and_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorRight n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorRight n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoARMinusErrorRight_le_of_avg_components n σ S hβ hS
    (G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense)
    href hideal hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bounds `base`, `ref`, `ideal` on the averages of the three terms of the Alice-reference error
`edgeRaoErrorLeft` (question-marginal TV, endpoint-reference TV, ideal-kernel error) with
`base + 2 ref + β + ideal ≤ 100β` give the average bound `100β` for that error. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorLeft_le_of_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β base ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hbase :
      avgOutside S
        (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
        ≤ base)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ ideal)
    (hbudget : base + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let baseErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  let refErr : Fin n → ℝ := fun i => G.edgeRaoReferenceTvError n σ S hS i
  let idealErr : Fin n → ℝ := fun i => G.edgeRaoIdealErrorLeft n σ S hS i
  let totalErr : Fin n → ℝ := fun i => G.edgeRaoErrorLeft n σ S hS β i
  by_cases hzero : U.card = 0
  · have havg :
        avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) = 0 := by
      simp [avgOutside, avgOnFinset, U, hzero]
    rw [havg]
    nlinarith
  · have hs : U.Nonempty := Finset.card_ne_zero.mp hzero
    have hcard_pos_nat : 0 < U.card := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (U.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hbase_div : (∑ i ∈ U, baseErr i) / (U.card : ℝ) ≤ base := by
      simpa [avgOutside, U, baseErr, avgOnFinset_eq_div_of_nonempty hs] using hbase
    have href_div : (∑ i ∈ U, refErr i) / (U.card : ℝ) ≤ ref := by
      simpa [avgOutside, U, refErr, avgOnFinset_eq_div_of_nonempty hs] using href
    have hideal_div : (∑ i ∈ U, idealErr i) / (U.card : ℝ) ≤ ideal := by
      simpa [avgOutside, U, idealErr, avgOnFinset_eq_div_of_nonempty hs] using hideal
    have hbase_sum : (∑ i ∈ U, baseErr i) ≤ base * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hbase_div
    have href_sum : (∑ i ∈ U, refErr i) ≤ ref * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp href_div
    have hideal_sum : (∑ i ∈ U, idealErr i) ≤ ideal * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hideal_div
    have hsum_total :
        (∑ i ∈ U, totalErr i) =
          (∑ i ∈ U, baseErr i) +
            2 * (∑ i ∈ U, refErr i) +
            (U.card : ℝ) * β +
            (∑ i ∈ U, idealErr i) := by
      unfold totalErr edgeRaoErrorLeft baseErr refErr idealErr
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    have hsum_le :
        (∑ i ∈ U, totalErr i) ≤
          (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
      rw [hsum_total]
      calc
        (∑ i ∈ U, baseErr i) +
              2 * (∑ i ∈ U, refErr i) +
              (U.card : ℝ) * β +
              (∑ i ∈ U, idealErr i)
            ≤ base * (U.card : ℝ) +
                2 * (ref * (U.card : ℝ)) +
                (U.card : ℝ) * β +
                ideal * (U.card : ℝ) := by
              nlinarith
        _ = (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
              ring
    have hbudget_sum :
        (base + 2 * ref + β + ideal) * (U.card : ℝ) ≤
          (100 * β) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget hcard_pos.le
    have havg :
        avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) =
          (∑ i ∈ U, totalErr i) / (U.card : ℝ) := by
      simp [avgOutside, U, totalErr, avgOnFinset_eq_div_of_nonempty hs]
    rw [havg]
    calc
      (∑ i ∈ U, totalErr i) / (U.card : ℝ)
          ≤ ((100 * β) * (U.card : ℝ)) / (U.card : ℝ) := by
            exact div_le_div_of_nonneg_right
              (le_trans hsum_le hbudget_sum) hcard_pos.le
      _ = 100 * β := by
            field_simp [ne_of_gt hcard_pos]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Version of `avgOutside_edgeRaoErrorLeft_le_of_avg_components` in which the density hypothesis
bounds the question-marginal term by `β` (Claim 29), leaving the endpoint-reference TV and
ideal-kernel bounds as hypotheses. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorLeft_le_of_density_and_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoErrorLeft_le_of_avg_components n σ S hβ hS
    (G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense)
    href hideal hbudget

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of `avgOutside_edgeRaoErrorLeft_le_of_avg_components`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorRight_le_of_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β base ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hbase :
      avgOutside S
        (fun i => FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q)
        ≤ base)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ ideal)
    (hbudget : base + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
  let baseErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  let refErr : Fin n → ℝ := fun i => G.edgeRaoReferenceTvError n σ S hS i
  let idealErr : Fin n → ℝ := fun i => G.edgeRaoIdealErrorRight n σ S hS i
  let totalErr : Fin n → ℝ := fun i => G.edgeRaoErrorRight n σ S hS β i
  by_cases hzero : U.card = 0
  · have havg :
        avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) = 0 := by
      simp [avgOutside, avgOnFinset, U, hzero]
    rw [havg]
    nlinarith
  · have hs : U.Nonempty := Finset.card_ne_zero.mp hzero
    have hcard_pos_nat : 0 < U.card := Nat.pos_of_ne_zero hzero
    have hcard_pos : 0 < (U.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hbase_div : (∑ i ∈ U, baseErr i) / (U.card : ℝ) ≤ base := by
      simpa [avgOutside, U, baseErr, avgOnFinset_eq_div_of_nonempty hs] using hbase
    have href_div : (∑ i ∈ U, refErr i) / (U.card : ℝ) ≤ ref := by
      simpa [avgOutside, U, refErr, avgOnFinset_eq_div_of_nonempty hs] using href
    have hideal_div : (∑ i ∈ U, idealErr i) / (U.card : ℝ) ≤ ideal := by
      simpa [avgOutside, U, idealErr, avgOnFinset_eq_div_of_nonempty hs] using hideal
    have hbase_sum : (∑ i ∈ U, baseErr i) ≤ base * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hbase_div
    have href_sum : (∑ i ∈ U, refErr i) ≤ ref * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp href_div
    have hideal_sum : (∑ i ∈ U, idealErr i) ≤ ideal * (U.card : ℝ) := by
      exact (div_le_iff₀ hcard_pos).mp hideal_div
    have hsum_total :
        (∑ i ∈ U, totalErr i) =
          (∑ i ∈ U, baseErr i) +
            2 * (∑ i ∈ U, refErr i) +
            (U.card : ℝ) * β +
            (∑ i ∈ U, idealErr i) := by
      unfold totalErr edgeRaoErrorRight baseErr refErr idealErr
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.mul_sum]
    have hsum_le :
        (∑ i ∈ U, totalErr i) ≤
          (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
      rw [hsum_total]
      calc
        (∑ i ∈ U, baseErr i) +
              2 * (∑ i ∈ U, refErr i) +
              (U.card : ℝ) * β +
              (∑ i ∈ U, idealErr i)
            ≤ base * (U.card : ℝ) +
                2 * (ref * (U.card : ℝ)) +
                (U.card : ℝ) * β +
                ideal * (U.card : ℝ) := by
              nlinarith
        _ = (base + 2 * ref + β + ideal) * (U.card : ℝ) := by
              ring
    have hbudget_sum :
        (base + 2 * ref + β + ideal) * (U.card : ℝ) ≤
          (100 * β) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget hcard_pos.le
    have havg :
        avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) =
          (∑ i ∈ U, totalErr i) / (U.card : ℝ) := by
      simp [avgOutside, U, totalErr, avgOnFinset_eq_div_of_nonempty hs]
    rw [havg]
    calc
      (∑ i ∈ U, totalErr i) / (U.card : ℝ)
          ≤ ((100 * β) * (U.card : ℝ)) / (U.card : ℝ) := by
            exact div_le_div_of_nonneg_right
              (le_trans hsum_le hbudget_sum) hcard_pos.le
      _ = 100 * β := by
            field_simp [ne_of_gt hcard_pos]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of `avgOutside_edgeRaoErrorLeft_le_of_density_and_avg_components`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorRight_le_of_density_and_avg_components
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β ref ideal : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoErrorRight_le_of_avg_components n σ S hβ hS
    (G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ hS hdense)
    href hideal hbudget

/-- If the Alice-reference error `edgeRaoErrorLeft` averages to at most `100β` over `i ∉ S`, then
the average over `i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + 100β`. The correlated-sampling
protocols come from the finite correlated-sampling theorem. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_of_edgeRaoErrorLeft_avg
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  rcases G.edgeViewEmbeddings_of_edgeRaoErrorLeft_avg n σ S hβ hS havg with
    ⟨errors, havg', hemb⟩
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors havg' hemb

/-- The Main Lemma bound `1 - ε + 100β`, assuming the density hypothesis and average bounds `ref`
and `ideal` on the endpoint-reference TV error and the Alice ideal-kernel error with
`2β + 2 ref + ideal ≤ 100β`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_of_density_and_avg_components
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β ref ideal : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β :=
  G.mainLemma_edge_of_edgeRaoErrorLeft_avg n σ S hval hβ hS
    (G.avgOutside_edgeRaoErrorLeft_le_of_density_and_avg_components
      n σ S (le_of_lt hβ) hS hdense href hideal hbudget)

/-- Bob-reference version of `mainLemma_edge_of_edgeRaoErrorLeft_avg`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_of_edgeRaoErrorRight_avg
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  rcases G.edgeViewEmbeddings_of_edgeRaoErrorRight_avg n σ S hβ hS havg with
    ⟨errors, havg', hemb⟩
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors havg' hemb

/-- Bob-reference version of `mainLemma_edge_of_density_and_avg_components`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_of_density_and_avg_right_components
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β ref ideal : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (href :
      avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ ref)
    (hideal :
      avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ ideal)
    (hbudget : β + 2 * ref + β + ideal ≤ 100 * β) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β :=
  G.mainLemma_edge_of_edgeRaoErrorRight_avg n σ S hval hβ hS
    (G.avgOutside_edgeRaoErrorRight_le_of_density_and_avg_components
      n σ S (le_of_lt hβ) hS hdense href hideal hbudget)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- At a coordinate `i`, the edge-weighted TV distance from Alice's endpoint reference law to the
true reference law is at most the edge-weighted TV distance between the corresponding raw
conditional fibers (the laws before Rao's independent mask is added and the auxiliary sample is
formed). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoReferenceLeft_true_sum_le_rawFiber_sum
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
        (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.conditionedRawEdgesGivenLeftCoord n σ S hS i (G.left e))
        (G.conditionedRawEdgesGivenEdgeCoord n σ S hS i e) := by
  classical
  refine Finset.sum_le_sum ?_
  intro e _he
  exact mul_le_mul_of_nonneg_left
    (by
      simpa [edgeRaoReferenceDA] using
        G.edgeRaoSampleGivenLeftCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS i e)
    (NNReal.coe_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of `edgeRaoReferenceLeft_true_sum_le_rawFiber_sum`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoReferenceRight_true_sum_le_rawFiber_sum
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.edgeRaoTrueReferenceLaw n σ S hS i e)
        (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val)
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
      FDist.tv
        (G.conditionedRawEdgesGivenEdgeCoord n σ S hS i e)
        (G.conditionedRawEdgesGivenRightCoord n σ S hS i (G.right e)) := by
  classical
  refine Finset.sum_le_sum ?_
  intro e _he
  have hraw :=
    G.edgeRaoSampleGivenRightCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS i e
  have hsymm :
      FDist.tv
          (G.edgeRaoTrueReferenceLaw n σ S hS i e)
          (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val
        ≤
      FDist.tv
          (G.conditionedRawEdgesGivenEdgeCoord n σ S hS i e)
          (G.conditionedRawEdgesGivenRightCoord n σ S hS i (G.right e)) := by
    simpa [edgeRaoReferenceDB, FDist.tv_comm] using hraw
  exact mul_le_mul_of_nonneg_left hsymm (NNReal.coe_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the edge-weighted raw conditional-fiber TV distances average to at most `18β` over `i ∉ S`,
so do the edge-weighted TV distances from Alice's endpoint reference law to the true reference
law. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceLeft_true_le_of_rawFiber
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ}
    (hraw :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.conditionedRawEdgesGivenLeftCoord n σ S hS i (G.left e))
              (G.conditionedRawEdgesGivenEdgeCoord n σ S hS i e))
        ≤ 18 * β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
            (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  exact le_trans
    (avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoReferenceLeft_true_sum_le_rawFiber_sum n σ S hS i))
    hraw

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference version of `avgOutside_edgeRaoReferenceLeft_true_le_of_rawFiber`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceRight_true_le_of_rawFiber
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ}
    (hraw :
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.conditionedRawEdgesGivenEdgeCoord n σ S hS i e)
              (G.conditionedRawEdgesGivenRightCoord n σ S hS i (G.right e)))
        ≤ 18 * β) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val)
      ≤ 18 * β := by
  exact le_trans
    (avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoReferenceRight_true_sum_le_rawFiber_sum n σ S hS i))
    hraw

/-- Under the hypotheses of the Main Lemma, the edge-weighted TV distance from Alice's endpoint
reference law of the auxiliary sample to the true reference law averages to at most `18β` over
`i ∉ S`. It follows from `avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le` and assumes the
class `RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceLeft_true_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoReferenceDA n σ S hS i (G.left e)).val
            (G.edgeRaoTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  simpa [edgeRaoReferenceDA, outsideCard] using
    G.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)

/-- Bob-reference version of `avgOutside_edgeRaoReferenceLeft_true_le`; it assumes the class
`RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceRight_true_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoReferenceDB n σ S hS i (G.right e)).val)
      ≤ 18 * β := by
  simpa [edgeRaoReferenceDB, outsideCard] using
    G.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)

/-- Under the hypotheses of the Main Lemma, the edge-weighted TV distance from Alice's endpoint
reference law of `(A, R_{-i})` to the true reference law averages to at most `18β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusReferenceLeft_true_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusReferenceDA n σ S hS i (G.left e)).val
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e))
      ≤ 18 * β := by
  simpa [edgeRaoARMinusReferenceDA, outsideCard] using
    G.avgOutside_edgeRaoARMinusGivenLeft_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)

/-- Bob-reference version of `avgOutside_edgeRaoARMinusReferenceLeft_true_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusReferenceRight_true_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
          FDist.tv
            (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
            (G.edgeRaoARMinusReferenceDB n σ S hS i (G.right e)).val)
      ≤ 18 * β := by
  simpa [edgeRaoARMinusReferenceDB, outsideCard] using
    G.avgOutside_edgeRaoARMinusGivenRight_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)

/-- Under the hypotheses of the Main Lemma, the endpoint-reference TV error
`edgeRaoReferenceTvError` of the auxiliary sample averages to at most `36β` over `i ∉ S`. Rao
proves this closeness only on average over coordinates. It assumes the class
`RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoReferenceTvError_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoReferenceTvError n σ S hS i) ≤ 36 * β := by
  exact G.avgOutside_edgeRaoReferenceTvError_le_of_trueReferenceLaw n σ S hS
    (G.avgOutside_edgeRaoReferenceLeft_true_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoReferenceRight_true_le n σ S hβ hS hsize hdense)

/-- Under the hypotheses of the Main Lemma, the endpoint-reference TV error
`edgeRaoARMinusReferenceTvError` of `(A, R_{-i})` averages to at most `36β` over `i ∉ S`. It
assumes only the class `RaoPaperFixedEventSmallSupportTv` (Rao's statement for `(A, R_{-i})`), not
`RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusReferenceTvError_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoARMinusReferenceTvError n σ S hS i) ≤
      36 * β := by
  exact G.avgOutside_edgeRaoARMinusReferenceTvError_le_of_trueReferenceLaw n σ S hS
    (G.avgOutside_edgeRaoARMinusReferenceLeft_true_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoARMinusReferenceRight_true_le n σ S hβ hS hsize hdense)

/-- The output of Alice's local completion of `(A, R_{-i})` and the output of the same completion
applied to the true `(A, R_{-i})` law given the full edge are at TV distance at most `18β` on
average over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusAliceCompletion_trueCompletion_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          (G.edgeRaoARMinusAliceCompletionSameSampleOutput n σ S hS i)
          (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i))
      ≤ 18 * β := by
  have hdom :
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoARMinusAliceCompletionSameSampleOutput n σ S hS i)
            (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i))
        ≤
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusReferenceDA n σ S hS i (G.left e)).val
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoARMinusAliceCompletion_trueCompletion_tv_le_arMinus n σ S hS i)
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusReferenceLeft_true_le n σ S hβ hS hsize hdense)

/-- Bob-reference version of `avgOutside_edgeRaoARMinusAliceCompletion_trueCompletion_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusBobCompletion_trueCompletion_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          (G.edgeRaoARMinusBobCompletionSameSampleOutput n σ S hS i)
          (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i))
      ≤ 18 * β := by
  have hdom :
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoARMinusBobCompletionSameSampleOutput n σ S hS i)
            (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i))
        ≤
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoARMinusTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoARMinusReferenceDB n σ S hS i (G.right e)).val) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoARMinusBobCompletion_trueCompletion_tv_le_arMinus n σ S hS i)
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusReferenceRight_true_le n σ S hβ hS hsize hdense)

/-- The Alice ideal-kernel error `edgeRaoARMinusIdealErrorLeft` averages to at most `18β` over
`i ∉ S`. The proof rewrites the conditioned views as the completion of the true `(A, R_{-i})` law
(`edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusIdealErrorLeft_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoARMinusIdealErrorLeft n σ S hS i) ≤
      18 * β := by
  have hdom :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorLeft n σ S hS i) ≤
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoARMinusAliceCompletionSameSampleOutput n σ S hS i)
            (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      unfold edgeRaoARMinusIdealErrorLeft
      rw [← G.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views n σ S hS i])
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusAliceCompletion_trueCompletion_le
      n σ S hβ hS hsize hdense)

/-- Bob-reference version of `avgOutside_edgeRaoARMinusIdealErrorLeft_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusIdealErrorRight_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoARMinusIdealErrorRight n σ S hS i) ≤
      18 * β := by
  have hdom :
      avgOutside S (fun i => G.edgeRaoARMinusIdealErrorRight n σ S hS i) ≤
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoARMinusBobCompletionSameSampleOutput n σ S hS i)
            (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS i)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      unfold edgeRaoARMinusIdealErrorRight
      rw [← G.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views n σ S hS i])
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusBobCompletion_trueCompletion_le
      n σ S hβ hS hsize hdense)

/-- Under the hypotheses of the Main Lemma, the Alice-reference error `edgeRaoARMinusErrorLeft`
averages to at most `100β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorLeft_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β := by
  exact G.avgOutside_edgeRaoARMinusErrorLeft_le_of_density_and_avg_components
    n σ S (le_of_lt hβ) hS hdense
    (G.avgOutside_edgeRaoARMinusReferenceTvError_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoARMinusIdealErrorLeft_le
      n σ S hβ hS hsize hdense)
    (by
      ring_nf
      nlinarith [hβ])

/-- Bob-reference version of `avgOutside_edgeRaoARMinusErrorLeft_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusErrorRight_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoARMinusErrorRight n σ S hS β i) ≤ 100 * β := by
  exact G.avgOutside_edgeRaoARMinusErrorRight_le_of_density_and_avg_components
    n σ S (le_of_lt hβ) hS hdense
    (G.avgOutside_edgeRaoARMinusReferenceTvError_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoARMinusIdealErrorRight_le
      n σ S hβ hS hsize hdense)
    (by
      ring_nf
      nlinarith [hβ])

/-- Average embedding data for the Main Lemma built from the variable `(A, R_{-i})`, under the
hypotheses of the Main Lemma. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_rao_arMinus_conditions_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    AvgEdgeViewEmbeddingData G n σ S hS β :=
  G.edgeViewEmbeddings_of_edgeRaoARMinusErrorLeft_avg n σ S hβ hS
    (G.avgOutside_edgeRaoARMinusErrorLeft_le
      n σ S hβ hS hsize hdense)

/-- If the Alice-reference error `edgeRaoARMinusErrorLeft` averages to at most `100β` over
`i ∉ S`, then the average over `i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_of_edgeRaoARMinusErrorLeft_avg
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (havg :
      avgOutside S (fun i => G.edgeRaoARMinusErrorLeft n σ S hS β i) ≤ 100 * β) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  rcases G.edgeViewEmbeddings_of_edgeRaoARMinusErrorLeft_avg n σ S hβ hS havg with
    ⟨errors, havg', hemb⟩
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS errors havg' hemb

/-- Lemma 17 of Rao (Main Lemma for projection games) for edge-sampled projection games, with
error `100β`: if `G` has value at most `1 - ε`, `β > 0`, `n - |S| ≥ log₂(1/(5β²)) / (2β²)` and
`Pr[W_S] ≥ 2^(-β²(n - |S|))`, then the average over `i ∉ S` of `Pr[W_i | W_S]` is at most
`1 - ε + 100β`. The proof samples the paper's variable `(A, R_{-i})`; it uses the class
`RaoPaperFixedEventSmallSupportTv`, an instance of which is in
`Games.Rao.Edge.Paper.FixedEventProductLaw`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    [RaoPaperFixedEventSmallSupportTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  exact G.mainLemma_edge_of_edgeRaoARMinusErrorLeft_avg n σ S hval hβ hS
    (G.avgOutside_edgeRaoARMinusErrorLeft_le
      n σ S hβ hS hsize hdense)

/-- Under the hypotheses of the Main Lemma, Alice's same-sample reference output is at TV distance
at most `26β` from the exact hidden-edge completion, on average over `i ∉ S`. This bounds the Alice
ideal-kernel term; it assumes the class `RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorLeft_trueCompletion_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          (G.edgeRaoAliceReferenceSameSampleOutput n σ S hS i)
          (G.conditionedTrueEdgeSameSampleOutput n σ S hS i))
      ≤ 26 * β := by
  have hdom :
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoAliceReferenceSameSampleOutput n σ S hS i)
            (G.conditionedTrueEdgeSameSampleOutput n σ S hS i))
        ≤
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoSampleGivenLeftCoord n σ S hS i (G.left e))
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoAliceReferenceSameSampleOutput_trueCompletion_tv_le_sample n σ S hS i)
  have hsample :=
    G.avgOutside_edgeRaoSampleGivenLeft_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)
  have hbudget : 18 * β ≤ 26 * β := by nlinarith [hβ]
  exact le_trans hdom (le_trans hsample hbudget)

/-- Under the hypotheses of the Main Lemma, the Alice ideal-kernel error `edgeRaoIdealErrorLeft`
averages to at most `26β` over `i ∉ S`; it assumes the class `RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorLeft_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) ≤ 26 * β := by
  have hrewrite :
      (fun i => G.edgeRaoIdealErrorLeft n σ S hS i) =
        fun i =>
          FDist.tv
            (G.edgeRaoAliceReferenceSameSampleOutput n σ S hS i)
            (G.conditionedTrueEdgeSameSampleOutput n σ S hS i) := by
    funext i
    exact G.edgeRaoIdealErrorLeft_eq_trueSameSampleTv n σ S hS i
  rw [hrewrite]
  exact G.avgOutside_edgeRaoIdealErrorLeft_trueCompletion_le n σ S hβ hS hsize hdense

/-- Bob-reference version of `avgOutside_edgeRaoIdealErrorLeft_trueCompletion_le`; it assumes the
class `RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorRight_trueCompletion_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i =>
        FDist.tv
          (G.edgeRaoBobReferenceSameSampleOutput n σ S hS i)
          (G.conditionedTrueEdgeSameSampleOutput n σ S hS i))
      ≤ 26 * β := by
  have hdom :
      avgOutside S
        (fun i =>
          FDist.tv
            (G.edgeRaoBobReferenceSameSampleOutput n σ S hS i)
            (G.conditionedTrueEdgeSameSampleOutput n σ S hS i))
        ≤
      avgOutside S
        (fun i =>
          ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ S hS i).p e : ℝ) *
            FDist.tv
              (G.edgeRaoTrueReferenceLaw n σ S hS i e)
              (G.edgeRaoSampleGivenRightCoord n σ S hS i (G.right e))) := by
    exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoBobReferenceSameSampleOutput_trueCompletion_tv_le_sample n σ S hS i)
  have hsample :=
    G.avgOutside_edgeRaoSampleGivenRight_trueReferenceLaw_tv_le n σ S hβ hS
      (by simpa [outsideCard] using hsize)
      (by simpa [outsideCard] using hdense)
  have hbudget : 18 * β ≤ 26 * β := by nlinarith [hβ]
  exact le_trans hdom (le_trans hsample hbudget)

/-- Bob-reference version of `avgOutside_edgeRaoIdealErrorLeft_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoIdealErrorRight_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoIdealErrorRight n σ S hS i) ≤ 26 * β := by
  have hrewrite :
      (fun i => G.edgeRaoIdealErrorRight n σ S hS i) =
        fun i =>
          FDist.tv
            (G.edgeRaoBobReferenceSameSampleOutput n σ S hS i)
            (G.conditionedTrueEdgeSameSampleOutput n σ S hS i) := by
    funext i
    exact G.edgeRaoIdealErrorRight_eq_trueSameSampleTv n σ S hS i
  rw [hrewrite]
  exact G.avgOutside_edgeRaoIdealErrorRight_trueCompletion_le n σ S hβ hS hsize hdense

/-- Under the hypotheses of the Main Lemma, the Alice-reference error `edgeRaoErrorLeft` averages to
at most `100β` over `i ∉ S`; it assumes the class `RaoFixedEventSampleCompletionTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorLeft_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoErrorLeft n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoErrorLeft_le_of_density_and_avg_components
    n σ S (le_of_lt hβ) hS hdense
    (G.avgOutside_edgeRaoReferenceTvError_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoIdealErrorLeft_le n σ S hβ hS hsize hdense)
    (by
      ring_nf
      exact le_rfl)

/-- Bob-reference version of `avgOutside_edgeRaoErrorLeft_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoErrorRight_le
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S (fun i => G.edgeRaoErrorRight n σ S hS β i) ≤ 100 * β :=
  G.avgOutside_edgeRaoErrorRight_le_of_density_and_avg_components
    n σ S (le_of_lt hβ) hS hdense
    (G.avgOutside_edgeRaoReferenceTvError_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoIdealErrorRight_le n σ S hβ hS hsize hdense)
    (by
      ring_nf
      exact le_rfl)

/-- Average embedding data for the Main Lemma built from the completed auxiliary sample, under the
hypotheses of the Main Lemma and the class `RaoFixedEventSampleCompletionTv`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_rao_conditions_avg
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  classical
  exact G.edgeViewEmbeddings_of_edgeRaoErrorLeft_avg n σ S hβ hS
    (G.avgOutside_edgeRaoErrorLeft_le n σ S hβ hS hsize hdense)

/-- Lemma 17 of Rao for edge-sampled projection games, with error `100β`, conditional on the class
`RaoFixedEventSampleCompletionTv` (for which the library has no instance): under the hypotheses of
the Main Lemma, the average over `i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + 100β`. The
unconditional version is `mainLemma_edge_arMinus`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  classical
  exact G.mainLemma_edge_of_density_and_avg_components n σ S hval hβ hS hdense
    (G.avgOutside_edgeRaoReferenceTvError_le n σ S hβ hS hsize hdense)
    (G.avgOutside_edgeRaoIdealErrorLeft_le n σ S hβ hS hsize hdense)
    (by
      ring_nf
      exact le_rfl)

end

end

end Games.Rao
