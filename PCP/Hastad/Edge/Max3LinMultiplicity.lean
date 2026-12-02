import PCP.Hastad.Edge.FoldedMax3Lin
import PCP.Hastad.NoiseMultiplicity

/-!
# Multiplicity representations for the edge-sampled Håstad MAX-3LIN verifier

This file is the edge-sampled analogue of `PCP.Hastad.Max3LinMultiplicity`.  If the hidden-edge
distribution and the noise cube are both given by natural multiplicities
(`EdgeSampleMultiplicityData`), then the edge-sampled verifier distribution is given by natural
sample multiplicities, and the folded edge MAX-3LIN instance has a uniform cover with the same
Boolean optimum (`rational_edgeFoldedMax3Lin_has_uniform_cover`).
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A] [DecidableEq B]

/-- The nested product of the components (hidden edge, `x`, `y`, `z`) of an edge-sampled
verifier sample. -/
abbrev EdgeSampleProduct (A B E : Type*) :=
  (((E × BoolCube B) × BoolCube A) × BoolCube B)

/-- Convert the nested product sampled by `edgeSampleDist` into an `EdgeSample`. -/
def edgeSampleProductToSample (t : EdgeSampleProduct A B E) : EdgeSample X Y A B E :=
  { edge := t.1.1.1
    x := t.1.1.2
    y := t.1.2
    z := t.2 }

/-- Natural multiplicities for the random sources of the edge-sampled Håstad verifier: the hidden
edge distribution `G.q` is `multiplicityDist edgeMultiplicity`, and the noise cube is
`multiplicityDist noiseMultiplicity`.  These are the only non-uniform sources; the two long-code
query cubes use one copy per query point. -/
structure EdgeSampleMultiplicityData
    (G : EdgeProjectionGame X Y A B E) (ρ : NNReal) (hρ : ρ ≤ 1) where
  edgeMultiplicity : E → ℕ
  edge_pos : ∃ e, 0 < edgeMultiplicity e
  edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos
  noiseMultiplicity : BoolCube B → ℕ
  noise_pos : ∃ z, 0 < noiseMultiplicity z
  noise_weight_eq : PCP.FDist.noiseCube B ρ hρ = multiplicityDist noiseMultiplicity noise_pos

namespace EdgeSampleMultiplicityData

variable {G : EdgeProjectionGame X Y A B E} {ρ : NNReal} {hρ : ρ ≤ 1}

/-- Multiplicity data from hidden-edge multiplicities and a rational noise rate
`ρ = trueCopies/(falseCopies + trueCopies)`. -/
def ofNoiseCopies
    (edgeMultiplicity : E → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    EdgeSampleMultiplicityData G ρ hρ where
  edgeMultiplicity := edgeMultiplicity
  edge_pos := edge_pos
  edge_weight_eq := edge_weight_eq
  noiseMultiplicity := PCP.Hastad.FDist.noiseCubeMultiplicity (α := B) falseCopies trueCopies
  noise_pos := PCP.Hastad.FDist.noiseCubeMultiplicity_pos (α := B) hnoise_pos
  noise_weight_eq :=
    PCP.Hastad.FDist.noiseCube_eq_multiplicityDist B ρ hρ falseCopies trueCopies hnoise_pos hfalse
      htrue

/-- One copy of each right long-code query point. -/
def rightQueryMultiplicity (_ : BoolCube B) : ℕ := 1

/-- One copy of each left long-code query point. -/
def leftQueryMultiplicity (_ : BoolCube A) : ℕ := 1

omit [Fintype B] [DecidableEq B] in
theorem rightQueryMultiplicity_pos :
    ∃ x : BoolCube B, 0 < rightQueryMultiplicity (B := B) x := by
  classical
  exact ⟨Classical.choice inferInstance, by simp [rightQueryMultiplicity]⟩

omit [Fintype A] [DecidableEq A] in
theorem leftQueryMultiplicity_pos :
    ∃ y : BoolCube A, 0 < leftQueryMultiplicity (A := A) y := by
  classical
  exact ⟨Classical.choice inferInstance, by simp [leftQueryMultiplicity]⟩

/-- Multiplicity of the nested primitive product sample. -/
def productMultiplicity (D : EdgeSampleMultiplicityData G ρ hρ) :
    EdgeSampleProduct A B E → ℕ :=
  prodMultiplicity
    (prodMultiplicity
      (prodMultiplicity D.edgeMultiplicity (rightQueryMultiplicity (B := B)))
      (leftQueryMultiplicity (A := A)))
    D.noiseMultiplicity

omit [DecidableEq A] in
/-- Positive multiplicity for the nested primitive product sample. -/
theorem productMultiplicity_pos (D : EdgeSampleMultiplicityData G ρ hρ) :
    ∃ t, 0 < D.productMultiplicity t :=
  prodMultiplicity_pos
    (prodMultiplicity
      (prodMultiplicity D.edgeMultiplicity (rightQueryMultiplicity (B := B)))
      (leftQueryMultiplicity (A := A)))
    D.noiseMultiplicity
    (prodMultiplicity_pos
      (prodMultiplicity D.edgeMultiplicity (rightQueryMultiplicity (B := B)))
      (leftQueryMultiplicity (A := A))
      (prodMultiplicity_pos D.edgeMultiplicity (rightQueryMultiplicity (B := B))
        D.edge_pos rightQueryMultiplicity_pos)
      leftQueryMultiplicity_pos)
    D.noise_pos

/-- Multiplicity of a wrapped edge-verifier sample, obtained by pushing forward product samples. -/
def sampleMultiplicity (D : EdgeSampleMultiplicityData G ρ hρ) (s : EdgeSample X Y A B E) : ℕ :=
  pushMultiplicity D.productMultiplicity
    (edgeSampleProductToSample (X := X) (Y := Y) (A := A) (B := B) (E := E)) s

/-- Positive multiplicity for wrapped edge-verifier samples. -/
theorem sampleMultiplicity_pos (D : EdgeSampleMultiplicityData G ρ hρ) :
    ∃ s, 0 < D.sampleMultiplicity s :=
  pushMultiplicity_pos D.productMultiplicity D.productMultiplicity_pos
    (edgeSampleProductToSample (X := X) (Y := Y) (A := A) (B := B) (E := E))

/-- The primitive product edge-verifier distribution is represented by `productMultiplicity`. -/
theorem productDist_eq_multiplicityDist (D : EdgeSampleMultiplicityData G ρ hρ) :
    (((G.q.prod (FDist.uniform (BoolCube B))).prod (FDist.uniform (BoolCube A))).prod
        (PCP.FDist.noiseCube B ρ hρ)) =
      multiplicityDist D.productMultiplicity D.productMultiplicity_pos := by
  rw [D.edge_weight_eq, D.noise_weight_eq]
  rw [← multiplicityDist_one_eq_uniform (BoolCube B)]
  rw [← multiplicityDist_one_eq_uniform (BoolCube A)]
  rw [multiplicityDist_prod]
  rw [multiplicityDist_prod]
  rw [multiplicityDist_prod]
  rfl

/-- The wrapped edge-sampled Håstad verifier distribution is represented by `sampleMultiplicity`. -/
theorem sampleDist_eq_multiplicityDist (D : EdgeSampleMultiplicityData G ρ hρ) :
    edgeSampleDist G ρ hρ = multiplicityDist D.sampleMultiplicity D.sampleMultiplicity_pos := by
  unfold edgeSampleDist sampleMultiplicity
  rw [D.productDist_eq_multiplicityDist]
  rw [multiplicityDist_map]
  rfl

/--
The folded edge MAX-3LIN instance inherits the edge-sample multiplicities because its constraint
distribution is exactly `edgeSampleDist`.
-/
theorem edgeFoldedMax3Lin_weight_eq_multiplicityDist
    (D : EdgeSampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (edgeFoldedMax3Lin G ρ hρ).weight =
      multiplicityDist D.sampleMultiplicity D.sampleMultiplicity_pos := by
  unfold edgeFoldedMax3Lin
  exact D.sampleDist_eq_multiplicityDist

/-- Exact uniform cover of the folded edge Håstad MAX-3LIN instance from sample multiplicities. -/
def edgeFoldedMax3LinUniformConstraintCover
    (D : EdgeSampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    WeightedMax3Lin.UniformConstraintCover (edgeFoldedMax3Lin G ρ hρ) :=
  WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
    (edgeFoldedMax3Lin G ρ hρ)
    D.sampleMultiplicity
    D.sampleMultiplicity_pos
    D.edgeFoldedMax3Lin_weight_eq_multiplicityDist

/--
Uniformizing the folded edge Håstad MAX-3LIN instance via sample multiplicities preserves its
Boolean optimum.
-/
theorem edgeFoldedMax3LinUniformConstraintCover_bitValue_eq
    (D : EdgeSampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (D.edgeFoldedMax3LinUniformConstraintCover.toUniform).bitValue =
      (edgeFoldedMax3Lin G ρ hρ).bitValue :=
  D.edgeFoldedMax3LinUniformConstraintCover.toUniform_bitValue_eq

/-- Alternative name for value preservation under the edge sample-multiplicity uniform cover. -/
theorem edgeFoldedMax3Lin_uniformCover_bitValue_eq
    (D : EdgeSampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (D.edgeFoldedMax3LinUniformConstraintCover.toUniform).bitValue =
      (edgeFoldedMax3Lin G ρ hρ).bitValue :=
  D.edgeFoldedMax3LinUniformConstraintCover_bitValue_eq

/-- Hidden-edge multiplicities and a rational noise rate give a uniform cover of the folded edge
Håstad MAX-3LIN instance with the same Boolean optimum. -/
theorem edgeFoldedMax3LinUniformConstraintCover_bitValue_eq_ofNoiseCopies
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (edgeMultiplicity : E → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    ((EdgeSampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue)
      |>.edgeFoldedMax3LinUniformConstraintCover |>.toUniform).bitValue =
      (edgeFoldedMax3Lin G ρ hρ).bitValue := by
  exact
    (EdgeSampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue)
    |>.edgeFoldedMax3LinUniformConstraintCover_bitValue_eq

universe uX uY uA uB uE

/-- If the hidden-edge distribution is given by natural multiplicities and the noise rate is
rational, `ρ = trueCopies/(falseCopies + trueCopies)`, then the folded edge Håstad MAX-3LIN instance
has a uniform cover with the same `bitValue`. -/
theorem rational_edgeFoldedMax3Lin_has_uniform_cover
    {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B]
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (edgeMultiplicity : E → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    ∃ C : WeightedMax3Lin.UniformConstraintCover.{
        max (max (max uB uA) uY) uX,
        max (max uA uB) uE,
        max (max uE uB) uA} (edgeFoldedMax3Lin G ρ hρ),
      C.toUniform.bitValue = (edgeFoldedMax3Lin G ρ hρ).bitValue := by
  let D : EdgeSampleMultiplicityData G ρ hρ :=
    EdgeSampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue
  exact ⟨D.edgeFoldedMax3LinUniformConstraintCover, D.edgeFoldedMax3LinUniformConstraintCover_bitValue_eq⟩

end EdgeSampleMultiplicityData

end

end

end PCP.Hastad
