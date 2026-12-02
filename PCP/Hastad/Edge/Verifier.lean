import PCP.Hastad.Completeness
import Games.Unique.Basic

/-!
# Edge-sampled Håstad verifier

This module defines the Håstad long-code verifier for `EdgeProjectionGame`, where the sampled
constraint is a hidden edge `e` with visible endpoints.  The provers still receive only the
visible left and right vertices, but the projection map `G.proj e` may depend on the hidden edge.
On a sample `(e, x, y, z)` the verifier reads the right table at `x`, the left table at `y`, and
the right table at `x · (y ∘ G.proj e) · z`, with `z` from the `ρ`-noise cube, and accepts iff the
product of the three signs is `1`.

For computations at a fixed edge, the module reuses the projection-game verifier by viewing one
hidden edge as a local projection game whose projection is constantly `G.proj e`.  Dictator proofs
of a strategy `σ` are accepted with probability `1/2 + (1/2 - ρ)·G.winProb σ`
(`edgeDictatorAcceptance_eq`), which gives completeness.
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

/-- A long-code proof family for an edge-sampled projection game. -/
structure EdgeInnerProof (G : EdgeProjectionGame X Y A B E) where
  left : X → BoolCube A → Bool
  right : Y → BoolCube B → Bool

namespace EdgeInnerProof

/-- Edge inner proofs are pairs of families of Boolean functions on the long-code cubes. -/
def equivFns (G : EdgeProjectionGame X Y A B E) :
    EdgeInnerProof G ≃ (X → BoolCube A → Bool) × (Y → BoolCube B → Bool) where
  toFun P := (P.left, P.right)
  invFun p := { left := p.1, right := p.2 }
  left_inv := by
    intro P
    cases P
    rfl
  right_inv := by
    intro p
    cases p
    rfl

instance instFintype (G : EdgeProjectionGame X Y A B E) : Fintype (EdgeInnerProof G) :=
  Fintype.ofEquiv ((X → BoolCube A → Bool) × (Y → BoolCube B → Bool)) (equivFns G).symm

/-- The dictator proof induced by an edge-projection-game labeling. -/
def dictator (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) : EdgeInnerProof G where
  left x := BoolCube.dictator (σ.1 x)
  right y := BoolCube.dictator (σ.2 y)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem dictator_left_folded (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B)
    (x : X) :
    BoolCube.Folded ((dictator G σ).left x) :=
  BoolCube.folded_dictator (σ.1 x)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem dictator_right_folded (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B)
    (y : Y) :
    BoolCube.Folded ((dictator G σ).right y) :=
  BoolCube.folded_dictator (σ.2 y)

end EdgeInnerProof

/-- The local projection game attached to a hidden edge `e`: the visible-pair distribution of `G`
with the projection `G.proj e` on every pair. -/
def edgeLocalProjectionGame (G : EdgeProjectionGame X Y A B E) (e : E) :
    ProjectionGame X Y A B where
  q := G.q.map fun e' => (G.left e', G.right e')
  proj := fun _ _ => G.proj e

/-- View an edge-sampled proof as a proof for the local projection game attached to `e`. -/
def EdgeInnerProof.toLocal
    {G : EdgeProjectionGame X Y A B E} (P : EdgeInnerProof G) (e : E) :
    InnerProof (edgeLocalProjectionGame G e) where
  left := P.left
  right := P.right

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem edgeLocalProjectionGame_proj
    (G : EdgeProjectionGame X Y A B E) (e : E) (u : X) (v : Y) :
    (edgeLocalProjectionGame G e).proj u v = G.proj e :=
  rfl

/-- The third query `x · (y ∘ G.proj e) · z` of the edge-sampled Håstad verifier. -/
def edgeThirdRightQuery
    (G : EdgeProjectionGame X Y A B E) (e : E)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : BoolCube B :=
  BoolCube.mul (BoolCube.mul x (BoolCube.pullback (G.proj e) y)) z

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem edgeThirdRightQuery_eq_local
    (G : EdgeProjectionGame X Y A B E) (e : E)
    (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    edgeThirdRightQuery G e x y z =
      thirdRightQuery (edgeLocalProjectionGame G e) (G.left e) (G.right e) x y z :=
  rfl

/-- The product of the three `±1` answers read by the edge-sampled Håstad verifier on the sample
`(e, x, y, z)`. -/
def edgeTestProduct
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : ℝ :=
  BoolCube.signEval (P.right (G.right e)) x *
    BoolCube.signEval (P.left (G.left e)) y *
      BoolCube.signEval (P.right (G.right e)) (edgeThirdRightQuery G e x y z)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem edgeTestProduct_eq_local
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    edgeTestProduct G P e x y z =
      testProduct (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e) x y z :=
  rfl

/-- The edge-sampled verifier accepts the sample `(e, x, y, z)` iff the sign product is `1`. -/
def edgeAccepts
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : Prop :=
  edgeTestProduct G P e x y z = 1

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem edgeAccepts_eq_local
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    edgeAccepts G P e x y z ↔
      accepts (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e) x y z := by
  rfl

/-- Real `{0,1}` indicator of fixed-sample edge-verifier acceptance. -/
def edgeAcceptsIndicator
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) : ℝ :=
  by
    classical
    exact if edgeAccepts G P e x y z then 1 else 0

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- The edge verifier product is always a sign. -/
theorem edgeTestProduct_sq
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    edgeTestProduct G P e x y z ^ 2 = 1 := by
  simpa using
    testProduct_sq (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e) x y z

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- The `{0,1}` edge-acceptance indicator is `1/2 + product/2`. -/
theorem edgeAccepts_indicator_eq
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (e : E) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    edgeAcceptsIndicator G P e x y z =
      (1 + edgeTestProduct G P e x y z) / 2 := by
  change acceptsIndicator (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e) x y z =
    (1 + testProduct (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e) x y z) / 2
  exact
    accepts_indicator_eq (edgeLocalProjectionGame G e) (P.toLocal e) (G.left e) (G.right e)
      x y z

/-- Random choices of the edge-sampled verifier. -/
structure EdgeSample (X Y A B E : Type*) where
  edge : E
  x : BoolCube B
  y : BoolCube A
  z : BoolCube B

namespace EdgeSample

variable {X Y A B E : Type*}

/-- An edge sample is equivalent to the nested product sampled by `edgeSampleDist`. -/
def equivProduct : EdgeSample X Y A B E ≃ (((E × BoolCube B) × BoolCube A) × BoolCube B) where
  toFun s := (((s.edge, s.x), s.y), s.z)
  invFun t :=
    { edge := t.1.1.1
      x := t.1.1.2
      y := t.1.2
      z := t.2 }
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro t
    rcases t with ⟨⟨⟨edge, x⟩, y⟩, z⟩
    rfl

instance : DecidableEq (EdgeSample X Y A B E) :=
  Classical.decEq _

instance [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] :
    Fintype (EdgeSample X Y A B E) :=
  Fintype.ofEquiv (((E × BoolCube B) × BoolCube A) × BoolCube B)
    (equivProduct (X := X) (Y := Y) (A := A) (B := B) (E := E)).symm

end EdgeSample

/-- The edge verifier's sample distribution: hidden edge from `G.q`, `x` and `y` uniform, and `z`
from the `ρ`-noise cube, independently. -/
def edgeSampleDist
    (G : EdgeProjectionGame X Y A B E) (ρ : NNReal) (hρ : ρ ≤ 1) :
    FDist (EdgeSample X Y A B E) :=
  ((((G.q.prod (FDist.uniform (BoolCube B))).prod (FDist.uniform (BoolCube A))).prod
        (PCP.FDist.noiseCube B ρ hρ)).map
      fun t =>
        { edge := t.1.1.1
          x := t.1.1.2
          y := t.1.2
          z := t.2 })

/-- Acceptance probability of an edge-sampled proof. -/
def edgeVerifierAcceptance
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1) : ℝ :=
  by
    classical
    exact
      (edgeSampleDist G ρ hρ).prob fun s =>
        edgeAccepts G P s.edge s.x s.y s.z

/-- Acceptance probability of the verifier on a fixed hidden edge. -/
def edgeFixedEdgeAcceptance
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1) (e : E) : ℝ :=
  fixedEdgeAcceptance (edgeLocalProjectionGame G e) (P.toLocal e) ρ hρ (G.left e) (G.right e)

omit [DecidableEq X] [DecidableEq Y] in
/-- Global edge-verifier acceptance is the hidden-edge average of fixed-edge acceptance. -/
theorem edgeVerifierAcceptance_eq_edgeAverage
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeVerifierAcceptance G P ρ hρ =
      ∑ e : E, (G.q.p e : ℝ) * edgeFixedEdgeAcceptance G P ρ hρ e := by
  classical
  simp [edgeVerifierAcceptance, edgeSampleDist, edgeFixedEdgeAcceptance, fixedEdgeAcceptance,
    fixedEdgeSampleDist, fdist_prob_prod_eq_sum_fst, FDist.prob_map_preimage,
    FDist.prod_apply, mul_assoc]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro e _he
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [Finset.mul_sum]

/-- The acceptance probability of a dictator proof on the hidden edge `e`, by formula: `1 - ρ` if
`σ` satisfies `e`, and `1/2` otherwise. -/
def edgeDictatorEdgeAcceptance
    (G : EdgeProjectionGame X Y A B E) (ρ : ℝ) (σ : Strategy X Y A B) (e : E) : ℝ :=
  by
    classical
    exact if G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)) then 1 - ρ else (1 / 2 : ℝ)

/-- The average over hidden edges of `edgeDictatorEdgeAcceptance`. -/
def edgeDictatorAcceptance
    (G : EdgeProjectionGame X Y A B E) (ρ : ℝ) (σ : Strategy X Y A B) : ℝ :=
  ∑ e : E, (G.q.p e : ℝ) * edgeDictatorEdgeAcceptance G ρ σ e

omit [DecidableEq X] [DecidableEq Y] in
/-- At a fixed hidden edge, the dictator proof of `σ` is accepted with probability
`edgeDictatorEdgeAcceptance G ρ σ e`. -/
theorem edgeFixedEdgeAcceptance_dictator_eq_edgeAcceptance
    (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B)
    (ρ : NNReal) (hρ : ρ ≤ 1) (e : E) :
    edgeFixedEdgeAcceptance G (EdgeInnerProof.dictator G σ) ρ hρ e =
      edgeDictatorEdgeAcceptance G (ρ : ℝ) σ e := by
  classical
  unfold edgeFixedEdgeAcceptance edgeDictatorEdgeAcceptance
  have hdict :
      (EdgeInnerProof.dictator G σ).toLocal e =
        InnerProof.dictator (edgeLocalProjectionGame G e) σ := by
    rfl
  rw [hdict]
  change
    fixedEdgeAcceptance (edgeLocalProjectionGame G e)
        (InnerProof.dictator (edgeLocalProjectionGame G e) σ) ρ hρ (G.left e) (G.right e) =
      if G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)) then (1 : ℝ) - ↑ρ else 1 / 2
  rw [fixedEdgeAcceptance_dictator_eq_edgeAcceptance]
  simp [dictatorEdgeAcceptance, EdgeProjectionGame.wins, ProjectionGame.wins,
    edgeLocalProjectionGame]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- The dictator acceptance formula equals `1/2 + (1/2 - ρ)·G.winProb σ`. -/
theorem edgeDictatorAcceptance_eq
    (G : EdgeProjectionGame X Y A B E) (ρ : ℝ) (σ : Strategy X Y A B) :
    edgeDictatorAcceptance G ρ σ =
      1 / 2 + (1 / 2 - ρ) * G.winProb σ := by
  classical
  let W : E → Prop := fun e => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))
  have hmass : (∑ e : E, (G.q.p e : ℝ)) = 1 := by
    exact_mod_cast G.q.mass_one
  have hwin :
      (∑ e : E, (G.q.p e : ℝ) * (if W e then (1 : ℝ) else 0)) =
        G.winProb σ := by
    unfold EdgeProjectionGame.winProb FDist.prob FDist.probNNReal W
    simp only
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl ?_
    intro e _he
    by_cases h : W e <;> simp [W, h]
  calc
    edgeDictatorAcceptance G ρ σ
        = ∑ e : E,
            (G.q.p e : ℝ) *
              ((1 / 2 : ℝ) + (1 / 2 - ρ) * (if W e then (1 : ℝ) else 0)) := by
          unfold edgeDictatorAcceptance
          refine Finset.sum_congr rfl ?_
          intro e _he
          by_cases h : W e
          · simp [edgeDictatorEdgeAcceptance, W, h]
            left
            ring
          · simp [edgeDictatorEdgeAcceptance, W, h]
    _ = ∑ e : E,
            ((1 / 2 : ℝ) * (G.q.p e : ℝ) +
              (1 / 2 - ρ) *
                ((G.q.p e : ℝ) * (if W e then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          ring
    _ =
        (1 / 2 : ℝ) * (∑ e : E, (G.q.p e : ℝ)) +
          (1 / 2 - ρ) *
            (∑ e : E, (G.q.p e : ℝ) * (if W e then (1 : ℝ) else 0)) := by
          rw [Finset.sum_add_distrib]
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
    _ = 1 / 2 + (1 / 2 - ρ) * G.winProb σ := by
          rw [hmass, hwin]
          ring

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- A finite edge-sampled projection game has an optimal deterministic strategy. -/
theorem exists_edgeStrategy_winProb_eq_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] :
    ∃ σ : Strategy X Y A B, G.winProb σ = G.value := by
  classical
  unfold EdgeProjectionGame.value
  let S : Finset ℝ := ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb)
  have hS : S.Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  change ∃ σ : Strategy X Y A B, G.winProb σ = S.max' hS
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨σ, _hσ, hσ⟩
  exact ⟨σ, hσ⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- Some strategy `σ` has `edgeDictatorAcceptance G ρ σ = 1/2 + (1/2 - ρ)·G.value`. -/
theorem exists_edgeDictatorAcceptance_eq_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (ρ : ℝ) :
    ∃ σ : Strategy X Y A B,
      edgeDictatorAcceptance G ρ σ = 1 / 2 + (1 / 2 - ρ) * G.value := by
  rcases exists_edgeStrategy_winProb_eq_value (G := G) with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [edgeDictatorAcceptance_eq, hσ]

omit [DecidableEq X] [DecidableEq Y] in
/-- Dictator proofs achieve exactly the edge-verifier acceptance formula. -/
theorem edgeVerifierAcceptance_dictator_eq_edgeDictatorAcceptance
    (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeVerifierAcceptance G (EdgeInnerProof.dictator G σ) ρ hρ =
      edgeDictatorAcceptance G (ρ : ℝ) σ := by
  classical
  rw [edgeVerifierAcceptance_eq_edgeAverage]
  unfold edgeDictatorAcceptance
  refine Finset.sum_congr rfl ?_
  intro e _he
  rw [edgeFixedEdgeAcceptance_dictator_eq_edgeAcceptance]

omit [DecidableEq X] [DecidableEq Y] in
/-- Completeness for the edge-sampled verifier: some strategy's dictator proof is accepted with
probability `1/2 + (1/2 - ρ)·G.value`. -/
theorem exists_edgeVerifierAcceptance_dictator_eq_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    ∃ σ : Strategy X Y A B,
      edgeVerifierAcceptance G (EdgeInnerProof.dictator G σ) ρ hρ =
        1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value := by
  rcases exists_edgeDictatorAcceptance_eq_value (G := G) (ρ := (ρ : ℝ)) with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [edgeVerifierAcceptance_dictator_eq_edgeDictatorAcceptance, hσ]

end

end

end PCP.Hastad
