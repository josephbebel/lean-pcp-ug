import PCP.Hastad.Completeness
import PCP.Hastad.NoiseSoundness

/-!
# Global soundness of Håstad's verifier

This file averages the fixed-edge estimate of `PCP.Hastad.NoiseSoundness` over the edge
distribution of the projection game.  Decoding every long code independently by its Fourier
weights gives a randomized strategy `decodedStrategyDist`; its expected win probability equals the
edge average of the fixed-edge decoded satisfaction, and is at most the game's value.  Jensen's
inequality for the squared advantage then gives
`ρ · (verifierAcceptance - 1/2)² ≤ G.value` for folded proofs
(`rho_mul_verifierAdvantage_sq_le_value_of_folded_of_noise`), assuming the scalar noise estimate
`|(1 - 2ρ)^k| ≤ 2 / sqrt(ρ k)` for odd `k`, which `PCP.Hastad.NoiseDecay` proves.
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- Product distributions commute with pushing forward each coordinate separately. -/
theorem fdist_prod_map_pair
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : FDist α) (ν : FDist β) (f : α → γ) (g : β → δ) :
    (μ.prod ν).map (fun z : α × β => (f z.1, g z.2)) =
      (μ.map f).prod (ν.map g) := by
  classical
  ext cd
  rw [FDist.map_apply, FDist.prod_apply, FDist.map_apply, FDist.map_apply]
  unfold FDist.probNNReal
  exact_mod_cast (by
    rw [Fintype.sum_prod_type]
    calc
      (∑ a : α, ∑ b : β, if (f a, g b) = cd then (μ.prod ν).p (a, b) else 0)
          =
        ∑ a : α, ∑ b : β,
          (if f a = cd.1 then μ.p a else 0) * (if g b = cd.2 then ν.p b else 0) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            refine Finset.sum_congr rfl ?_
            intro b _hb
            rw [FDist.prod_apply]
            by_cases hf : f a = cd.1
            · by_cases hg : g b = cd.2
              · have hpair : (f a, g b) = cd := Prod.ext hf hg
                simp [hf, hg]
              · have hpair : (f a, g b) ≠ cd := by
                  intro h
                  exact hg (Prod.ext_iff.mp h).2
                have hpair' : (cd.1, g b) ≠ cd := by
                  simpa [hf] using hpair
                simp [hf, hg, hpair']
            · have hpair : (f a, g b) ≠ cd := by
                intro h
                exact hf (Prod.ext_iff.mp h).1
              simp [hf, hpair]
      _ =
        ∑ a : α,
          (if f a = cd.1 then μ.p a else 0) *
            (∑ b : β, if g b = cd.2 then ν.p b else 0) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            rw [Finset.mul_sum]
      _ =
        (∑ a : α, if f a = cd.1 then μ.p a else 0) *
          (∑ b : β, if g b = cd.2 then ν.p b else 0) := by
            rw [Finset.sum_mul])

/-- The edge average, over the projection game's edge distribution, of the probability that
independent Fourier decodings of the two endpoint long codes satisfy the edge. -/
def globalDecodedSatisfaction
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) : ℝ :=
  ∑ uv : X × Y,
    (G.q.p uv : ℝ) *
      fixedEdgeDecodedSatisfaction G P uv.1 uv.2 (hleft uv.1) (hright uv.2)

/-- The randomized projection-game strategy obtained by independently Fourier-decoding every
left and right long code in the proof. -/
def decodedStrategyDist
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    FDist (Strategy X Y A B) := by
  classical
  exact
    (FDist.pi fun u : X => Fourier.decodedLabelDist (P.left u) (hleft u)).prod
      (FDist.pi fun v : Y => Fourier.decodedLabelDist (P.right v) (hright v))

/-- The expected win probability of a strategy drawn from `decodedStrategyDist`. -/
def decodedStrategyWinAverage
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) : ℝ :=
  ∑ σ : Strategy X Y A B,
    ((decodedStrategyDist G P hleft hright).p σ : ℝ) * G.winProb σ

/-- Under `decodedStrategyDist`, the probability that edge `(u, v)` is satisfied equals the
fixed-edge decoded satisfaction `fixedEdgeDecodedSatisfaction G P u v`. -/
theorem decodedStrategyDist_edgeProb
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (u : X) (v : Y) :
    (decodedStrategyDist G P hleft hright).prob
        (fun σ : Strategy X Y A B => σ.1 u = G.proj u v (σ.2 v)) =
      fixedEdgeDecodedSatisfaction G P u v (hleft u) (hright v) := by
  classical
  let μL : FDist (X → A) :=
    FDist.pi fun u : X => Fourier.decodedLabelDist (P.left u) (hleft u)
  let μR : FDist (Y → B) :=
    FDist.pi fun v : Y => Fourier.decodedLabelDist (P.right v) (hright v)
  have hmap :
      (decodedStrategyDist G P hleft hright).map
          (fun σ : Strategy X Y A B => (σ.1 u, σ.2 v)) =
        (Fourier.decodedLabelDist (P.left u) (hleft u)).prod
          (Fourier.decodedLabelDist (P.right v) (hright v)) := by
    unfold decodedStrategyDist
    change (μL.prod μR).map (fun σ : Strategy X Y A B => (σ.1 u, σ.2 v)) =
      (Fourier.decodedLabelDist (P.left u) (hleft u)).prod
        (Fourier.decodedLabelDist (P.right v) (hright v))
    calc
      (μL.prod μR).map (fun σ : Strategy X Y A B => (σ.1 u, σ.2 v))
          = (μL.map (fun l : X → A => l u)).prod (μR.map fun r : Y → B => r v) := by
            simpa using
              fdist_prod_map_pair μL μR (fun l : X → A => l u) (fun r : Y → B => r v)
      _ =
        (Fourier.decodedLabelDist (P.left u) (hleft u)).prod
          (Fourier.decodedLabelDist (P.right v) (hright v)) := by
          rw [FDist.pi_map_coord, FDist.pi_map_coord]
  rw [← FDist.prob_map_preimage
    (decodedStrategyDist G P hleft hright)
    (fun σ : Strategy X Y A B => (σ.1 u, σ.2 v))
    (fun ab : A × B => ab.1 = G.proj u v ab.2)]
  rw [hmap]
  unfold fixedEdgeDecodedSatisfaction Fourier.decodedEdgeSatisfaction
  rfl

/-- The edge-average decoded satisfaction equals the win average of the randomized decoded
projection-game strategy. -/
theorem globalDecodedSatisfaction_eq_decodedStrategyWinAverage
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    globalDecodedSatisfaction G P hleft hright =
      decodedStrategyWinAverage G P hleft hright := by
  classical
  let μ : FDist (Strategy X Y A B) := decodedStrategyDist G P hleft hright
  have hedge : ∀ uv : X × Y,
      μ.prob (fun σ : Strategy X Y A B => σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2)) =
        fixedEdgeDecodedSatisfaction G P uv.1 uv.2 (hleft uv.1) (hright uv.2) := by
    intro uv
    simpa [μ] using decodedStrategyDist_edgeProb G P hleft hright uv.1 uv.2
  unfold globalDecodedSatisfaction decodedStrategyWinAverage
  calc
    ∑ uv : X × Y,
      (G.q.p uv : ℝ) *
        fixedEdgeDecodedSatisfaction G P uv.1 uv.2 (hleft uv.1) (hright uv.2)
        =
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) *
          μ.prob
            (fun σ : Strategy X Y A B => σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2)) := by
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          rw [hedge uv]
    _ =
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) *
          (∑ σ : Strategy X Y A B,
            if σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) then (μ.p σ : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          unfold FDist.prob FDist.probNNReal
          rw [NNReal.coe_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          by_cases hwin : σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) <;> simp [hwin]
    _ =
      ∑ uv : X × Y, ∑ σ : Strategy X Y A B,
        (G.q.p uv : ℝ) *
          (if σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) then (μ.p σ : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          rw [Finset.mul_sum]
    _ =
      ∑ σ : Strategy X Y A B, ∑ uv : X × Y,
        (G.q.p uv : ℝ) *
          (if σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) then (μ.p σ : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ =
      ∑ σ : Strategy X Y A B,
        (μ.p σ : ℝ) *
          (∑ uv : X × Y,
            if σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) then (G.q.p uv : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          by_cases hwin : σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) <;> simp [hwin, mul_comm]
    _ =
      ∑ σ : Strategy X Y A B, (μ.p σ : ℝ) * G.winProb σ := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          congr 1
          unfold ProjectionGame.winProb FDist.prob FDist.probNNReal
          rw [NNReal.coe_sum]
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          by_cases hwin : σ.1 uv.1 = G.proj uv.1 uv.2 (σ.2 uv.2) <;>
            simp [ProjectionGame.wins, hwin]
    _ = ∑ σ : Strategy X Y A B,
        ((decodedStrategyDist G P hleft hright).p σ : ℝ) * G.winProb σ := by
          rfl

/-- The decoded edge-satisfaction average is at most the projection-game value: it is the win
probability of a randomized strategy, and randomized strategies do no better than deterministic
ones. -/
theorem globalDecodedSatisfaction_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    globalDecodedSatisfaction G P hleft hright ≤ G.value := by
  classical
  rw [globalDecodedSatisfaction_eq_decodedStrategyWinAverage]
  exact G.randomized_strategies_do_not_help
    (decodedStrategyDist G P hleft hright)
    (fun σ : Strategy X Y A B => σ.1) (fun σ : Strategy X Y A B => σ.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- The verifier's global advantage is the outer-edge average of fixed-edge advantages. -/
theorem verifierAdvantage_eq_edgeAdvantageAverage
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G P ρ hρ - 1 / 2 =
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) * fixedEdgeAdvantage G P ρ hρ uv.1 uv.2 := by
  classical
  have hmass : (∑ uv : X × Y, (G.q.p uv : ℝ)) = 1 := by
    exact_mod_cast G.q.mass_one
  rw [verifierAcceptance_eq_edgeAverage]
  unfold fixedEdgeAdvantage
  calc
    (∑ uv : X × Y, (G.q.p uv : ℝ) * fixedEdgeAcceptance G P ρ hρ uv.1 uv.2) - 1 / 2
        =
      (∑ uv : X × Y, (G.q.p uv : ℝ) * fixedEdgeAcceptance G P ρ hρ uv.1 uv.2) -
        (1 / 2) * (∑ uv : X × Y, (G.q.p uv : ℝ)) := by
          rw [hmass]
          ring
    _ =
      ∑ uv : X × Y,
        ((G.q.p uv : ℝ) * fixedEdgeAcceptance G P ρ hρ uv.1 uv.2 -
          (1 / 2) * (G.q.p uv : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ =
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) * (fixedEdgeAcceptance G P ρ hρ uv.1 uv.2 - 1 / 2) := by
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          ring

omit [DecidableEq X] [DecidableEq Y] in
/-- Averaging the fixed-edge estimate over edges: assuming the scalar noise estimate `hnoise`,
`ρ · E_{uv}[fixedEdgeAdvantage²] ≤ globalDecodedSatisfaction`. -/
theorem rho_mul_edgeAdvantageSqAverage_le_globalDecodedSatisfaction_of_noise
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) *
        (∑ uv : X × Y,
          (G.q.p uv : ℝ) * fixedEdgeAdvantage G P ρ hρ uv.1 uv.2 ^ 2) ≤
      globalDecodedSatisfaction G P hleft hright := by
  classical
  unfold globalDecodedSatisfaction
  calc
    (ρ : ℝ) *
        (∑ uv : X × Y,
          (G.q.p uv : ℝ) * fixedEdgeAdvantage G P ρ hρ uv.1 uv.2 ^ 2)
        =
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) *
          ((ρ : ℝ) * fixedEdgeAdvantage G P ρ hρ uv.1 uv.2 ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          ring
    _ ≤
      ∑ uv : X × Y,
        (G.q.p uv : ℝ) *
          fixedEdgeDecodedSatisfaction G P uv.1 uv.2 (hleft uv.1) (hright uv.2) := by
          refine Finset.sum_le_sum ?_
          intro uv _huv
          exact mul_le_mul_of_nonneg_left
            (rho_mul_fixedEdgeAdvantage_sq_le_decodedSatisfaction_of_folded_of_noise
              G P ρ hρ uv.1 uv.2 (hleft uv.1) (hright uv.2) hρpos hnoise)
            (NNReal.coe_nonneg (G.q.p uv))

omit [DecidableEq X] [DecidableEq Y] in
/-- Jensen's inequality for the square: assuming the scalar noise estimate `hnoise`,
`ρ · (verifierAcceptance - 1/2)² ≤ globalDecodedSatisfaction`. -/
theorem rho_mul_verifierAdvantage_sq_le_globalDecodedSatisfaction_of_noise
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * (verifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤
      globalDecodedSatisfaction G P hleft hright := by
  classical
  let w : X × Y → ℝ := fun uv => (G.q.p uv : ℝ)
  let c : X × Y → ℝ := fun uv => fixedEdgeAdvantage G P ρ hρ uv.1 uv.2
  have hw : ∀ uv, 0 ≤ w uv := by
    intro uv
    exact NNReal.coe_nonneg (G.q.p uv)
  have hsum : (∑ uv : X × Y, w uv) = 1 := by
    simpa [w] using (show (∑ uv : X × Y, (G.q.p uv : ℝ)) = 1 by
      exact_mod_cast G.q.mass_one)
  have hjensen : (∑ uv : X × Y, w uv * c uv) ^ 2 ≤ ∑ uv : X × Y, w uv * c uv ^ 2 :=
    weighted_cauchy_sum_sq_le_sum_weight_mul_sq w c hw hsum
  have hedge :=
    rho_mul_edgeAdvantageSqAverage_le_globalDecodedSatisfaction_of_noise
      G P ρ hρ hleft hright hρpos hnoise
  calc
    (ρ : ℝ) * (verifierAcceptance G P ρ hρ - 1 / 2) ^ 2
        =
      (ρ : ℝ) * (∑ uv : X × Y, w uv * c uv) ^ 2 := by
          rw [verifierAdvantage_eq_edgeAdvantageAverage]
    _ ≤ (ρ : ℝ) * (∑ uv : X × Y, w uv * c uv ^ 2) := by
          exact mul_le_mul_of_nonneg_left hjensen hρpos.le
    _ =
      (ρ : ℝ) *
        (∑ uv : X × Y,
          (G.q.p uv : ℝ) * fixedEdgeAdvantage G P ρ hρ uv.1 uv.2 ^ 2) := by
          rfl
    _ ≤ globalDecodedSatisfaction G P hleft hright := hedge

/-- Soundness for folded proofs, assuming the scalar noise estimate `hnoise` for odd set sizes:
`ρ · (verifierAcceptance - 1/2)² ≤ G.value`. -/
theorem rho_mul_verifierAdvantage_sq_le_value_of_folded_of_noise
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ))
    (hnoise : ∀ S : Finset B, Odd S.card →
      |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
        (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ))) :
    (ρ : ℝ) * (verifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤ G.value := by
  exact
    (rho_mul_verifierAdvantage_sq_le_globalDecodedSatisfaction_of_noise
      G P ρ hρ hleft hright hρpos hnoise).trans
      (globalDecodedSatisfaction_le_value G P hleft hright)

end

end

end PCP.Hastad
