import PCP.Max3Lin.Basic
import Games.Projection.Basic

/-!
# Håstad's MAX-3LIN inner verifier: algebraic core

The three-query long-code test of Håstad (*Some optimal inapproximability results*) on a
projection game, and the completeness identity for dictator proofs.

This library's `ProjectionGame` uses the orientation `leftLabel = proj x y rightLabel`, i.e.
projections `B → A`.  The verifier below is Håstad's test written in this orientation: it queries
the right long code twice and the left long code once, at `x`, `y` and
`x · (y ∘ π) · z`, and accepts when the product of the three signs is `1`.

## Main results

* `testProduct_dictator_of_wins`: on a satisfied edge the dictator test product is the noise sign.
* `dictatorAcceptance_eq`: the dictator acceptance formula averages to
  `1/2 + (1/2 - ρ) · winProb σ`.
* `exists_dictatorAcceptance_eq_one_sub_noise`: if the game has value `1`, some dictator proof
  has acceptance `1 - ρ`.
-/

namespace PCP.Hastad

open scoped BigOperators

noncomputable section

section

open Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A long-code proof for a projection game: a Boolean function on `BoolCube A` for every left
question and on `BoolCube B` for every right question.  Folding is not part of the structure; it
is assumed separately where needed. -/
structure InnerProof (G : ProjectionGame X Y A B) where
  left : X → BoolCube A → Bool
  right : Y → BoolCube B → Bool

namespace InnerProof

/-- The dictator proof induced by a projection-game labeling. -/
def dictator (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) : InnerProof G where
  left x := BoolCube.dictator (σ.1 x)
  right y := BoolCube.dictator (σ.2 y)

theorem dictator_left_folded (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (x : X) :
    BoolCube.Folded ((dictator G σ).left x) :=
  BoolCube.folded_dictator (σ.1 x)

theorem dictator_right_folded (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (y : Y) :
    BoolCube.Folded ((dictator G σ).right y) :=
  BoolCube.folded_dictator (σ.2 y)

end InnerProof

/-- The third query `x · (y ∘ π_{uv}) · z` of the verifier, a point of the right cube
`BoolCube B`; here `π_{uv} = G.proj u v`, the product is pointwise XOR and `z` is the noise. -/
def thirdRightQuery
    (G : ProjectionGame X Y A B) (u : X) (v : Y)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : BoolCube B :=
  BoolCube.mul (BoolCube.mul x (BoolCube.pullback (G.proj u v) y)) z

/-- The product of the three `±1` signs read by the verifier on edge `(u, v)` with queries `x`,
`y` and `z`: right code at `x`, left code at `y`, right code at `thirdRightQuery`. -/
def testProduct
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : ℝ :=
  BoolCube.signEval (P.right v) x *
    BoolCube.signEval (P.left u) y *
      BoolCube.signEval (P.right v) (thirdRightQuery G u v x y z)

/-- The verifier accepts on a fixed edge and fixed queries when the test product equals `1`. -/
def accepts
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : Prop :=
  testProduct G P u v x y z = 1

/-- Real `{0,1}` indicator of fixed-sample verifier acceptance. -/
def acceptsIndicator
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : ℝ :=
  by
    classical
    exact if accepts G P u v x y z then 1 else 0

/-- The verifier product is always a sign. -/
theorem testProduct_sq
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    testProduct G P u v x y z ^ 2 = 1 := by
  unfold testProduct BoolCube.signEval
  cases P.right v x <;>
    cases P.left u y <;>
      cases P.right v (thirdRightQuery G u v x y z) <;>
        norm_num [Boolean.Cube.sgn]

/-- The `{0,1}` acceptance indicator is `1/2 + product/2`. -/
theorem accepts_indicator_eq
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    acceptsIndicator G P u v x y z =
      (1 + testProduct G P u v x y z) / 2 := by
  classical
  unfold acceptsIndicator accepts testProduct BoolCube.signEval
  cases P.right v x <;>
    cases P.left u y <;>
      cases P.right v (thirdRightQuery G u v x y z) <;>
        norm_num [Boolean.Cube.sgn]

/-- For a dictator proof, the test product is `sgn (y (σ₁ u)) · sgn (y (π (σ₂ v))) ·
sgn (z (σ₂ v))`: two signs of the left query and the noise sign at the right label. -/
theorem testProduct_dictator
    (G : ProjectionGame X Y A B)
    (σ : Strategy X Y A B)
    (u : X) (v : Y)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    testProduct G (InnerProof.dictator G σ) u v x y z =
      Boolean.Cube.sgn (y (σ.1 u)) * Boolean.Cube.sgn (y (G.proj u v (σ.2 v))) *
        Boolean.Cube.sgn (z (σ.2 v)) := by
  unfold testProduct InnerProof.dictator BoolCube.signEval thirdRightQuery
  cases hx : x (σ.2 v) <;>
    cases hyu : y (σ.1 u) <;>
      cases hyp : y (G.proj u v (σ.2 v)) <;>
        cases hz : z (σ.2 v) <;>
          norm_num [BoolCube.dictator, BoolCube.mul, BoolCube.pullback, Bool.xor, hx,
            hyu, hyp, hz, Boolean.Cube.sgn]

/-- On a satisfied projection edge, the dictator test product is exactly the relevant noise sign. -/
theorem testProduct_dictator_of_wins
    (G : ProjectionGame X Y A B)
    (σ : Strategy X Y A B)
    (u : X) (v : Y)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B)
    (hwin : G.wins u v (σ.1 u) (σ.2 v)) :
    testProduct G (InnerProof.dictator G σ) u v x y z =
      Boolean.Cube.sgn (z (σ.2 v)) := by
  rw [testProduct_dictator]
  unfold ProjectionGame.wins at hwin
  rw [hwin]
  cases y (G.proj u v (σ.2 v)) <;> norm_num [Boolean.Cube.sgn]

/-- On a satisfied edge, the dictator verifier accepts iff the selected noise coordinate is `+1`
(`false` in the Boolean encoding). -/
theorem accepts_dictator_of_wins_iff
    (G : ProjectionGame X Y A B)
    (σ : Strategy X Y A B)
    (u : X) (v : Y)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B)
    (hwin : G.wins u v (σ.1 u) (σ.2 v)) :
    accepts G (InnerProof.dictator G σ) u v x y z ↔ z (σ.2 v) = false := by
  unfold accepts
  rw [testProduct_dictator_of_wins G σ u v x y z hwin]
  cases z (σ.2 v) <;> norm_num [Boolean.Cube.sgn]

/-- Edge-level dictator acceptance: `1 - ρ` if the strategy satisfies the edge `(u, v)` and `1/2`
otherwise.  This is the verifier's acceptance probability on that edge for the dictator proof,
over uniform queries and noise of bias `ρ` (`fixedEdgeAcceptance_dictator_eq_edgeAcceptance`). -/
def dictatorEdgeAcceptance
    (G : ProjectionGame X Y A B) (ρ : ℝ) (σ : Strategy X Y A B) (u : X) (v : Y) : ℝ :=
  by
    classical
    exact if G.wins u v (σ.1 u) (σ.2 v) then 1 - ρ else (1 / 2 : ℝ)

/-- Dictator acceptance averaged over the edge distribution `G.q` of the projection game. -/
def dictatorAcceptance
    (G : ProjectionGame X Y A B) (ρ : ℝ) (σ : Strategy X Y A B) : ℝ :=
  ∑ uv : X × Y, (G.q.p uv : ℝ) * dictatorEdgeAcceptance G ρ σ uv.1 uv.2

/-- The completeness identity: averaging `1 - ρ` on satisfied edges and `1/2` on the others gives
`dictatorAcceptance G ρ σ = 1/2 + (1/2 - ρ) · G.winProb σ`. -/
theorem dictatorAcceptance_eq
    (G : ProjectionGame X Y A B) (ρ : ℝ) (σ : Strategy X Y A B) :
    dictatorAcceptance G ρ σ =
      1 / 2 + (1 / 2 - ρ) * G.winProb σ := by
  classical
  let W : X × Y → Prop := fun uv => G.wins uv.1 uv.2 (σ.1 uv.1) (σ.2 uv.2)
  have hmass : (∑ uv : X × Y, (G.q.p uv : ℝ)) = 1 := by
    exact_mod_cast G.q.mass_one
  have hwin :
      (∑ uv : X × Y, (G.q.p uv : ℝ) * (if W uv then (1 : ℝ) else 0)) =
        G.winProb σ := by
    unfold ProjectionGame.winProb Probability.FDist.prob
      Probability.FDist.probNNReal W
    simp only
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl ?_
    intro uv _huv
    by_cases h : W uv <;> simp [W, h]
  calc
    dictatorAcceptance G ρ σ
        = ∑ uv : X × Y,
            (G.q.p uv : ℝ) *
              ((1 / 2 : ℝ) + (1 / 2 - ρ) * (if W uv then (1 : ℝ) else 0)) := by
          unfold dictatorAcceptance
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          by_cases h : W uv
          · simp [dictatorEdgeAcceptance, W, h]
            left
            ring
          · simp [dictatorEdgeAcceptance, W, h]
    _ = ∑ uv : X × Y,
            ((1 / 2 : ℝ) * (G.q.p uv : ℝ) +
              (1 / 2 - ρ) *
                ((G.q.p uv : ℝ) * (if W uv then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro uv _huv
          ring
    _ =
        (1 / 2 : ℝ) * (∑ uv : X × Y, (G.q.p uv : ℝ)) +
          (1 / 2 - ρ) *
            (∑ uv : X × Y, (G.q.p uv : ℝ) * (if W uv then (1 : ℝ) else 0)) := by
          rw [Finset.sum_add_distrib]
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
    _ = 1 / 2 + (1 / 2 - ρ) * G.winProb σ := by
          rw [hmass, hwin]
          ring

/-- A finite projection game has an optimal deterministic strategy. -/
theorem exists_strategy_winProb_eq_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    ∃ σ : Strategy X Y A B, G.winProb σ = G.value := by
  classical
  unfold ProjectionGame.value
  let S : Finset ℝ := ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb)
  have hS : S.Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨σ, _hσ, hσ⟩
  exact ⟨σ, by simpa [S] using hσ⟩

/-- Some strategy `σ` has `dictatorAcceptance G ρ σ = 1/2 + (1/2 - ρ) · G.value`. -/
theorem exists_dictatorAcceptance_eq_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : ℝ) :
    ∃ σ : Strategy X Y A B,
      dictatorAcceptance G ρ σ = 1 / 2 + (1 / 2 - ρ) * G.value := by
  rcases exists_strategy_winProb_eq_value (G := G) with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [dictatorAcceptance_eq, hσ]

/-- If the projection game has value `1`, some strategy's dictator proof has acceptance `1 - ρ`. -/
theorem exists_dictatorAcceptance_eq_one_sub_noise
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : ℝ)
    (hval : G.value = 1) :
    ∃ σ : Strategy X Y A B, dictatorAcceptance G ρ σ = 1 - ρ := by
  rcases exists_dictatorAcceptance_eq_value (G := G) (ρ := ρ) with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [hσ, hval]
  ring

end

end

end PCP.Hastad
