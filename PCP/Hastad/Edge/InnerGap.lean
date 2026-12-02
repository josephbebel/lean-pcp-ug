import PCP.Hastad.Edge.FoldedMax3Lin
import PCP.Hastad.NoiseDecay

/-!
# Soundness and gap theorems for the edge-sampled Håstad verifier

The fixed-edge Fourier analysis of the ordinary projection-game verifier is reused by attaching to
each hidden edge `e` the local projection game with projection `G.proj e`.  This file averages it
over hidden edges: for a folded proof and `0 < ρ ≤ 1/2`,
`ρ·(acceptance - 1/2)² ≤ G.value` (`edge_rho_mul_verifierAdvantage_sq_le_value_of_folded`),
by bounding each fixed-edge advantage by the satisfaction of the Fourier-decoded randomized
strategy and applying Cauchy–Schwarz over edges.  Consequently the folded edge MAX-3LIN instance
has value at most `1/2 + δ` when `G.value ≤ ρδ²`, and `edgeFoldedMax3Lin_inner_bitGap_correct`
and `edgeUnique_foldedMax3Lin_inner_bitGap_correct` state the completeness/soundness gaps.
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- The advantage `acceptance - 1/2` of the edge-sampled verifier conditioned on the hidden edge
`e`. -/
def edgeFixedEdgeAdvantage
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1) (e : E) : ℝ :=
  edgeFixedEdgeAcceptance G P ρ hρ e - 1 / 2

/-- The probability that the Fourier-decoded labels at the endpoints of the hidden edge `e`
satisfy its projection constraint (computed in the local projection game of `e`). -/
def edgeFixedEdgeDecodedSatisfaction
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G) (e : E)
    (hleft : BoolCube.Folded (P.left (G.left e)))
    (hright : BoolCube.Folded (P.right (G.right e))) : ℝ :=
  fixedEdgeDecodedSatisfaction (edgeLocalProjectionGame G e) (P.toLocal e)
    (G.left e) (G.right e) hleft hright

/-- The average over hidden edges `e ~ G.q` of `edgeFixedEdgeDecodedSatisfaction`. -/
def edgeGlobalDecodedSatisfaction
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) : ℝ :=
  ∑ e : E,
    (G.q.p e : ℝ) *
      edgeFixedEdgeDecodedSatisfaction G P e (hleft (G.left e)) (hright (G.right e))

/-- The randomized strategy that labels each vertex independently by Fourier decoding of its
folded long-code table (`Fourier.decodedLabelDist`). -/
def edgeDecodedStrategyDist
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    FDist (Strategy X Y A B) := by
  classical
  exact
    (FDist.pi fun u : X => Fourier.decodedLabelDist (P.left u) (hleft u)).prod
      (FDist.pi fun v : Y => Fourier.decodedLabelDist (P.right v) (hright v))

/-- The expected winning probability in `G` of a strategy drawn from `edgeDecodedStrategyDist`. -/
def edgeDecodedStrategyWinAverage
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) : ℝ :=
  ∑ σ : Strategy X Y A B,
    ((edgeDecodedStrategyDist G P hleft hright).p σ : ℝ) * G.winProb σ

/-- The decoded randomized strategy has the fixed-edge decoded satisfaction as its edge marginal. -/
theorem edgeDecodedStrategyDist_edgeProb
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (e : E) :
    (edgeDecodedStrategyDist G P hleft hright).prob
        (fun σ : Strategy X Y A B =>
          σ.1 (G.left e) = G.proj e (σ.2 (G.right e))) =
      edgeFixedEdgeDecodedSatisfaction G P e (hleft (G.left e)) (hright (G.right e)) := by
  classical
  let μL : FDist (X → A) :=
    FDist.pi fun u : X => Fourier.decodedLabelDist (P.left u) (hleft u)
  let μR : FDist (Y → B) :=
    FDist.pi fun v : Y => Fourier.decodedLabelDist (P.right v) (hright v)
  have hmap :
      (edgeDecodedStrategyDist G P hleft hright).map
          (fun σ : Strategy X Y A B => (σ.1 (G.left e), σ.2 (G.right e))) =
        (Fourier.decodedLabelDist (P.left (G.left e)) (hleft (G.left e))).prod
          (Fourier.decodedLabelDist (P.right (G.right e)) (hright (G.right e))) := by
    unfold edgeDecodedStrategyDist
    change (μL.prod μR).map
        (fun σ : Strategy X Y A B => (σ.1 (G.left e), σ.2 (G.right e))) =
      (Fourier.decodedLabelDist (P.left (G.left e)) (hleft (G.left e))).prod
        (Fourier.decodedLabelDist (P.right (G.right e)) (hright (G.right e)))
    calc
      (μL.prod μR).map
          (fun σ : Strategy X Y A B => (σ.1 (G.left e), σ.2 (G.right e)))
          = (μL.map (fun l : X → A => l (G.left e))).prod
              (μR.map fun r : Y → B => r (G.right e)) := by
            simpa using
              fdist_prod_map_pair μL μR (fun l : X → A => l (G.left e))
                (fun r : Y → B => r (G.right e))
      _ =
        (Fourier.decodedLabelDist (P.left (G.left e)) (hleft (G.left e))).prod
          (Fourier.decodedLabelDist (P.right (G.right e)) (hright (G.right e))) := by
          rw [FDist.pi_map_coord, FDist.pi_map_coord]
  rw [← FDist.prob_map_preimage
    (edgeDecodedStrategyDist G P hleft hright)
    (fun σ : Strategy X Y A B => (σ.1 (G.left e), σ.2 (G.right e)))
    (fun ab : A × B => ab.1 = G.proj e ab.2)]
  rw [hmap]
  unfold edgeFixedEdgeDecodedSatisfaction fixedEdgeDecodedSatisfaction
    Fourier.decodedEdgeSatisfaction edgeLocalProjectionGame
  rfl

/-- The decoded edge average equals the win average of the randomized decoded strategy. -/
theorem edgeGlobalDecodedSatisfaction_eq_edgeDecodedStrategyWinAverage
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    edgeGlobalDecodedSatisfaction G P hleft hright =
      edgeDecodedStrategyWinAverage G P hleft hright := by
  classical
  let μ : FDist (Strategy X Y A B) := edgeDecodedStrategyDist G P hleft hright
  have hedge : ∀ e : E,
      μ.prob (fun σ : Strategy X Y A B =>
          σ.1 (G.left e) = G.proj e (σ.2 (G.right e))) =
        edgeFixedEdgeDecodedSatisfaction G P e (hleft (G.left e)) (hright (G.right e)) := by
    intro e
    simpa [μ] using edgeDecodedStrategyDist_edgeProb G P hleft hright e
  unfold edgeGlobalDecodedSatisfaction edgeDecodedStrategyWinAverage
  calc
    ∑ e : E,
      (G.q.p e : ℝ) *
        edgeFixedEdgeDecodedSatisfaction G P e (hleft (G.left e)) (hright (G.right e))
        =
      ∑ e : E,
        (G.q.p e : ℝ) *
          μ.prob
            (fun σ : Strategy X Y A B =>
              σ.1 (G.left e) = G.proj e (σ.2 (G.right e))) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          rw [hedge e]
    _ =
      ∑ e : E,
        (G.q.p e : ℝ) *
          (∑ σ : Strategy X Y A B,
            if σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) then (μ.p σ : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          unfold FDist.prob FDist.probNNReal
          rw [NNReal.coe_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          by_cases hwin : σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) <;> simp [hwin]
    _ =
      ∑ e : E, ∑ σ : Strategy X Y A B,
        (G.q.p e : ℝ) *
          (if σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) then (μ.p σ : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          rw [Finset.mul_sum]
    _ =
      ∑ σ : Strategy X Y A B, ∑ e : E,
        (G.q.p e : ℝ) *
          (if σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) then (μ.p σ : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ =
      ∑ σ : Strategy X Y A B,
        (μ.p σ : ℝ) *
          (∑ e : E,
            if σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) then (G.q.p e : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro e _he
          by_cases hwin : σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) <;>
            simp [hwin, mul_comm]
    _ =
      ∑ σ : Strategy X Y A B, (μ.p σ : ℝ) * G.winProb σ := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          congr 1
          unfold EdgeProjectionGame.winProb FDist.prob FDist.probNNReal
          rw [NNReal.coe_sum]
          refine Finset.sum_congr rfl ?_
          intro e _he
          by_cases hwin : σ.1 (G.left e) = G.proj e (σ.2 (G.right e)) <;>
            simp [EdgeProjectionGame.wins, hwin]
    _ = ∑ σ : Strategy X Y A B,
        ((edgeDecodedStrategyDist G P hleft hright).p σ : ℝ) * G.winProb σ := by
          rfl

/-- Decoded edge satisfaction is bounded by the deterministic edge-game value. -/
theorem edgeGlobalDecodedSatisfaction_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    edgeGlobalDecodedSatisfaction G P hleft hright ≤ G.value := by
  classical
  rw [edgeGlobalDecodedSatisfaction_eq_edgeDecodedStrategyWinAverage]
  exact G.randomized_strategies_do_not_help
    (edgeDecodedStrategyDist G P hleft hright)
    (fun σ : Strategy X Y A B => σ.1) (fun σ : Strategy X Y A B => σ.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- The edge verifier's global advantage is the hidden-edge average of fixed-edge advantages. -/
theorem edgeVerifierAdvantage_eq_edgeAdvantageAverage
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeVerifierAcceptance G P ρ hρ - 1 / 2 =
      ∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAdvantage G P ρ hρ e := by
  classical
  have hmass : (∑ e : E, (G.q.p e : ℝ)) = 1 := by
    exact_mod_cast G.q.mass_one
  rw [edgeVerifierAcceptance_eq_edgeAverage]
  unfold edgeFixedEdgeAdvantage
  calc
    (∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAcceptance G P ρ hρ e) - 1 / 2
        =
      (∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAcceptance G P ρ hρ e) -
        (1 / 2) * (∑ e : E, (G.q.p e : ℝ)) := by
          rw [hmass]
          ring
    _ =
      ∑ e : E,
        ((G.q.p e : ℝ) * edgeFixedEdgeAcceptance G P ρ hρ e -
          (1 / 2) * (G.q.p e : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ =
      ∑ e : E, (G.q.p e : ℝ) * (edgeFixedEdgeAcceptance G P ρ hρ e - 1 / 2) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          ring

omit [DecidableEq X] [DecidableEq Y] in
/-- For folded proofs and a noise rate `ρ > 0` satisfying the scalar noise estimate `hnoise`,
`ρ · E_e[advantage(e)²]` is at most the edge average of decoded satisfaction (the fixed-edge
soundness bound averaged over hidden edges). -/
theorem edge_rho_mul_edgeAdvantageSqAverage_le_globalDecodedSatisfaction_of_noise
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) *
        (∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAdvantage G P ρ hρ e ^ 2) ≤
      edgeGlobalDecodedSatisfaction G P hleft hright := by
  classical
  unfold edgeGlobalDecodedSatisfaction edgeFixedEdgeAdvantage edgeFixedEdgeAcceptance
    edgeFixedEdgeDecodedSatisfaction
  calc
    (ρ : ℝ) *
        (∑ e : E,
          (G.q.p e : ℝ) *
            (fixedEdgeAcceptance (edgeLocalProjectionGame G e) (P.toLocal e) ρ hρ
              (G.left e) (G.right e) - 1 / 2) ^ 2)
        =
      ∑ e : E,
        (G.q.p e : ℝ) *
          ((ρ : ℝ) *
            (fixedEdgeAcceptance (edgeLocalProjectionGame G e) (P.toLocal e) ρ hρ
              (G.left e) (G.right e) - 1 / 2) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro e _he
          ring
    _ ≤
      ∑ e : E,
        (G.q.p e : ℝ) *
          fixedEdgeDecodedSatisfaction (edgeLocalProjectionGame G e) (P.toLocal e)
            (G.left e) (G.right e) (hleft (G.left e)) (hright (G.right e)) := by
          refine Finset.sum_le_sum ?_
          intro e _he
          exact mul_le_mul_of_nonneg_left
            (rho_mul_fixedEdgeAdvantage_sq_le_decodedSatisfaction_of_folded_of_noise
              (edgeLocalProjectionGame G e) (P.toLocal e) ρ hρ (G.left e) (G.right e)
              (hleft (G.left e)) (hright (G.right e)) hρpos hnoise)
            (NNReal.coe_nonneg (G.q.p e))

omit [DecidableEq X] [DecidableEq Y] in
/-- Under the hypotheses of
`edge_rho_mul_edgeAdvantageSqAverage_le_globalDecodedSatisfaction_of_noise`,
`ρ·(acceptance - 1/2)²` is at most the average decoded satisfaction: the global advantage is the
edge average of the fixed-edge advantages, and the weighted Cauchy–Schwarz inequality bounds its
square by the average square. -/
theorem edge_rho_mul_verifierAdvantage_sq_le_globalDecodedSatisfaction_of_noise
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * (edgeVerifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤
      edgeGlobalDecodedSatisfaction G P hleft hright := by
  classical
  let w : E → ℝ := fun e => (G.q.p e : ℝ)
  let c : E → ℝ := fun e => edgeFixedEdgeAdvantage G P ρ hρ e
  have hw : ∀ e, 0 ≤ w e := by
    intro e
    exact NNReal.coe_nonneg (G.q.p e)
  have hsum : (∑ e : E, w e) = 1 := by
    simpa [w] using (show (∑ e : E, (G.q.p e : ℝ)) = 1 by
      exact_mod_cast G.q.mass_one)
  have hjensen : (∑ e : E, w e * c e) ^ 2 ≤ ∑ e : E, w e * c e ^ 2 :=
    weighted_cauchy_sum_sq_le_sum_weight_mul_sq w c hw hsum
  have hedge :=
    edge_rho_mul_edgeAdvantageSqAverage_le_globalDecodedSatisfaction_of_noise
      G P ρ hρ hleft hright hρpos hnoise
  calc
    (ρ : ℝ) * (edgeVerifierAcceptance G P ρ hρ - 1 / 2) ^ 2
        =
      (ρ : ℝ) * (∑ e : E, w e * c e) ^ 2 := by
          rw [edgeVerifierAdvantage_eq_edgeAdvantageAverage]
    _ ≤ (ρ : ℝ) * (∑ e : E, w e * c e ^ 2) := by
          exact mul_le_mul_of_nonneg_left hjensen hρpos.le
    _ =
      (ρ : ℝ) *
        (∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAdvantage G P ρ hρ e ^ 2) := by
          rfl
    _ ≤ edgeGlobalDecodedSatisfaction G P hleft hright := hedge

/-- Soundness for folded edge proofs, with the scalar noise estimate as a hypothesis:
`ρ·(acceptance - 1/2)² ≤ G.value`. -/
theorem edge_rho_mul_verifierAdvantage_sq_le_value_of_folded_of_noise
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (P : EdgeInnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * (edgeVerifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤ G.value := by
  exact
    (edge_rho_mul_verifierAdvantage_sq_le_globalDecodedSatisfaction_of_noise
      G P ρ hρ hleft hright hρpos hnoise).trans
      (edgeGlobalDecodedSatisfaction_le_value G P hleft hright)

/-- Soundness for folded edge proofs: for `0 < ρ ≤ 1/2`, `ρ·(acceptance - 1/2)² ≤ G.value`. -/
theorem edge_rho_mul_verifierAdvantage_sq_le_value_of_folded
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (P : EdgeInnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * (edgeVerifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤ G.value := by
  exact
    edge_rho_mul_verifierAdvantage_sq_le_value_of_folded_of_noise
      G P ρ hρ hleft hright hρpos
      (fun S hS => scalarNoiseDecay_finset ρ hρpos hρhalf S hS)

/-- Soundness of the folded edge MAX-3LIN instance: for `0 < ρ ≤ 1/2`,
`ρ·(value - 1/2)² ≤ G.value`. -/
theorem edge_rho_mul_foldedMax3Lin_value_advantage_sq_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((edgeFoldedMax3Lin G ρ hρ).value - 1 / 2) ^ 2 ≤ G.value := by
  rw [edgeFoldedMax3Lin_value_eq_edgeFoldedVerifierValue]
  unfold edgeFoldedVerifierValue
  let S : Finset ℝ :=
    ((Finset.univ : Finset (EdgeFoldedProof G)).image
      fun P => edgeVerifierAcceptance G P.1 ρ hρ)
  have hS : S.Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  change (ρ : ℝ) * (S.max' hS - 1 / 2) ^ 2 ≤ G.value
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨P, _hP, hP⟩
  rw [← hP]
  exact edge_rho_mul_verifierAdvantage_sq_le_value_of_folded
    G P.1 ρ hρ P.2.1 P.2.2 hρpos hρhalf

/-- The same bound with the advantage replaced by its positive part `max 0 (value - 1/2)`. -/
theorem edge_rho_mul_foldedMax3Lin_value_posPart_advantage_sq_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((max 0 ((edgeFoldedMax3Lin G ρ hρ).value - 1 / 2)) ^ 2) ≤
      G.value := by
  let adv : ℝ := (edgeFoldedMax3Lin G ρ hρ).value - 1 / 2
  change (ρ : ℝ) * ((max 0 adv) ^ 2) ≤ G.value
  by_cases hadv : 0 ≤ adv
  · rw [max_eq_right hadv]
    simpa [adv] using
      edge_rho_mul_foldedMax3Lin_value_advantage_sq_le_value G ρ hρ hρpos hρhalf
  · have hnonpos : adv ≤ 0 := le_of_not_ge hadv
    rw [max_eq_left hnonpos]
    have hnonneg : 0 ≤ G.value := EdgeProjectionGame.value_nonneg G
    simpa using hnonneg

/-- The positive-part soundness bound for `bitValue`, the Boolean (XOR-form) optimum. -/
theorem edge_rho_mul_foldedMax3Lin_bitValue_posPart_advantage_sq_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((max 0 ((edgeFoldedMax3Lin G ρ hρ).bitValue - 1 / 2)) ^ 2) ≤
      G.value := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact edge_rho_mul_foldedMax3Lin_value_posPart_advantage_sq_le_value
    G ρ hρ hρpos hρhalf

/-- If the edge game has value at most `ρ * δ^2` (with `0 < ρ ≤ 1/2`, `0 ≤ δ`), the folded edge
MAX-3LIN value is at most `1/2 + δ`. -/
theorem edgeFoldedMax3Lin_value_le_half_add_of_value_le
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (houter : G.value ≤ (ρ : ℝ) * δ ^ 2) :
    (edgeFoldedMax3Lin G ρ hρ).value ≤ 1 / 2 + δ := by
  let adv : ℝ := (edgeFoldedMax3Lin G ρ hρ).value - 1 / 2
  have hmain : (ρ : ℝ) * adv ^ 2 ≤ G.value := by
    simpa [adv] using edge_rho_mul_foldedMax3Lin_value_advantage_sq_le_value
      G ρ hρ hρpos hρhalf
  have hscaled : (ρ : ℝ) * adv ^ 2 ≤ (ρ : ℝ) * δ ^ 2 := hmain.trans houter
  have hsq : adv ^ 2 ≤ δ ^ 2 := (mul_le_mul_iff_right₀ hρpos).mp hscaled
  have habs_sq : |adv| ^ 2 ≤ δ ^ 2 := by
    rw [sq_abs]
    exact hsq
  have habs_le : |adv| ≤ δ := (sq_le_sq₀ (abs_nonneg adv) hδ).mp habs_sq
  have hadv_le : adv ≤ δ := (le_abs_self adv).trans habs_le
  dsimp [adv] at hadv_le
  linarith

/-- The gap of the edge-sampled Håstad reduction, for `bitValue`: for `0 < ρ ≤ 1/2` and
`0 ≤ δ`, the folded edge MAX-3LIN instance has value at least `1 - ρ` if `G.value = 1`, and at
most `1/2 + δ` if `G.value ≤ ρδ²`. -/
theorem edgeFoldedMax3Lin_inner_bitGap_correct
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (G.value = 1 → 1 - (ρ : ℝ) ≤ (edgeFoldedMax3Lin G ρ hρ).bitValue) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (edgeFoldedMax3Lin G ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    rw [WeightedMax3Lin.bitValue_eq_value]
    calc
      1 - (ρ : ℝ) = 1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value := by
        rw [hyes]
        ring
      _ ≤ (edgeFoldedMax3Lin G ρ hρ).value :=
        edgeFoldedMax3Lin_value_ge_completeness G ρ hρ
  · intro hno
    rw [WeightedMax3Lin.bitValue_eq_value]
    exact edgeFoldedMax3Lin_value_le_half_add_of_value_le
      G ρ hρ hρpos hρhalf δ hδ hno

variable {S : Type*}
variable [Fintype S] [DecidableEq S]

/-- The gap for an edge-sampled unique game: the folded edge MAX-3LIN instance has `bitValue` at
least `1/2 + (1/2 - ρ)(1 - ζ)` if `1 - ζ ≤ G.value`, and at most `1/2 + δ` if
`G.value ≤ ρδ²`. -/
theorem edgeUnique_foldedMax3Lin_inner_bitGap_correct
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ζ δ : ℝ} (hδ : 0 ≤ δ) :
    (1 - ζ ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ) ≤
          (edgeFoldedMax3Lin G.toEdgeProjectionGame ρ hρ).bitValue) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (edgeFoldedMax3Lin G.toEdgeProjectionGame ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    rw [WeightedMax3Lin.bitValue_eq_value]
    have hyes' : 1 - ζ ≤ G.toEdgeProjectionGame.value := by
      simpa [EdgeUniqueGame.value] using hyes
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * G.toEdgeProjectionGame.value := by
      nlinarith
    exact hmono.trans (edgeFoldedMax3Lin_value_ge_completeness G.toEdgeProjectionGame ρ hρ)
  · intro hno
    have hno' : G.toEdgeProjectionGame.value ≤ (ρ : ℝ) * δ ^ 2 := by
      simpa [EdgeUniqueGame.value] using hno
    exact (edgeFoldedMax3Lin_inner_bitGap_correct
      G.toEdgeProjectionGame ρ hρ hρpos hρhalf δ hδ).2 hno'

end

end

end PCP.Hastad
