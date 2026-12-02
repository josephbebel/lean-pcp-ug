import PCP.Hastad.FoldedMax3Lin
import PCP.Hastad.NoiseMultiplicity

/-!
# Multiplicity representation of the Håstad MAX-3LIN instance

This file applies the multiplicity lemmas of `PCP.Max3Lin.UniformCover` to the sample distribution
of Håstad's verifier.  If the edge distribution of the projection game and the noise cube are both
given by natural-number multiplicities (for the noise, when `ρ` is rational), then so is the
verifier's sample distribution `sampleDist`.  Copying each constraint of the folded MAX-3LIN
instance according to its multiplicity then gives an instance with uniform weights and the same
Boolean value (`rational_foldedMax3Lin_has_uniform_cover`).
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- The nested product type `(((X × Y) × BoolCube B) × BoolCube A) × BoolCube B` on which the
verifier's product distribution lives, before it is mapped to `Sample`. -/
abbrev SampleProduct (X Y A B : Type*) :=
  ((((X × Y) × BoolCube B) × BoolCube A) × BoolCube B)

/-- Convert the nested product sampled by `sampleDist` into a `Sample`. -/
def sampleProductToSample (t : SampleProduct X Y A B) : Sample X Y A B :=
  { edge := t.1.1.1
    x := t.1.1.2
    y := t.1.2
    z := t.2 }

/--
Multiplicities for the verifier's non-uniform random sources: natural weights
`edgeMultiplicity` whose normalization is the edge distribution `G.q`, and natural weights
`noiseMultiplicity` whose normalization is the noise cube.  The two query cubes are uniform and
need no data (one copy per point).
-/
structure SampleMultiplicityData
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) where
  edgeMultiplicity : X × Y → ℕ
  edge_pos : ∃ e, 0 < edgeMultiplicity e
  edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos
  noiseMultiplicity : BoolCube B → ℕ
  noise_pos : ∃ z, 0 < noiseMultiplicity z
  noise_weight_eq : PCP.FDist.noiseCube B ρ hρ = multiplicityDist noiseMultiplicity noise_pos

namespace SampleMultiplicityData

variable {G : ProjectionGame X Y A B} {ρ : NNReal} {hρ : ρ ≤ 1}

/--
Multiplicity data from edge multiplicities and a rational noise parameter
`ρ = trueCopies / (falseCopies + trueCopies)`, with noise multiplicities
`noiseCubeMultiplicity falseCopies trueCopies`.
-/
def ofNoiseCopies
    (edgeMultiplicity : X × Y → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    SampleMultiplicityData G ρ hρ where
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

/-- Multiplicities on `SampleProduct`: the product of the edge, query and noise multiplicities. -/
def productMultiplicity (D : SampleMultiplicityData G ρ hρ) :
    SampleProduct X Y A B → ℕ :=
  prodMultiplicity
    (prodMultiplicity
      (prodMultiplicity D.edgeMultiplicity (rightQueryMultiplicity (B := B)))
      (leftQueryMultiplicity (A := A)))
    D.noiseMultiplicity

omit [DecidableEq A] in
/-- Some point of `SampleProduct` has positive `productMultiplicity`. -/
theorem productMultiplicity_pos (D : SampleMultiplicityData G ρ hρ) :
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

/-- Multiplicity of a verifier sample: the push-forward of `productMultiplicity` along
`sampleProductToSample`. -/
def sampleMultiplicity (D : SampleMultiplicityData G ρ hρ) (s : Sample X Y A B) : ℕ :=
  pushMultiplicity D.productMultiplicity (sampleProductToSample (X := X) (Y := Y) (A := A) (B := B)) s

/-- Some verifier sample has positive `sampleMultiplicity`. -/
theorem sampleMultiplicity_pos (D : SampleMultiplicityData G ρ hρ) :
    ∃ s, 0 < D.sampleMultiplicity s :=
  pushMultiplicity_pos D.productMultiplicity D.productMultiplicity_pos
    (sampleProductToSample (X := X) (Y := Y) (A := A) (B := B))

/-- The verifier's product distribution of edge, queries and noise equals the multiplicity
distribution of `productMultiplicity`. -/
theorem productDist_eq_multiplicityDist (D : SampleMultiplicityData G ρ hρ) :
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

/-- The verifier's sample distribution `sampleDist` equals the multiplicity distribution of
`sampleMultiplicity`. -/
theorem sampleDist_eq_multiplicityDist (D : SampleMultiplicityData G ρ hρ) :
    sampleDist G ρ hρ = multiplicityDist D.sampleMultiplicity D.sampleMultiplicity_pos := by
  unfold sampleDist sampleMultiplicity
  rw [D.productDist_eq_multiplicityDist]
  rw [multiplicityDist_map]
  rfl

/--
The folded MAX-3LIN instance inherits the sample multiplicities because its constraint
distribution is exactly `sampleDist`.
-/
theorem foldedMax3Lin_weight_eq_multiplicityDist
    (D : SampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (foldedMax3Lin G ρ hρ).weight =
      multiplicityDist D.sampleMultiplicity D.sampleMultiplicity_pos := by
  unfold foldedMax3Lin
  exact D.sampleDist_eq_multiplicityDist

/-- The uniform constraint cover of the folded MAX-3LIN instance with one copy of each constraint
per unit of `sampleMultiplicity`. -/
def foldedMax3LinUniformConstraintCover
    (D : SampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    WeightedMax3Lin.UniformConstraintCover (foldedMax3Lin G ρ hρ) :=
  WeightedMax3Lin.UniformConstraintCover.ofMultiplicity
    (foldedMax3Lin G ρ hρ)
    D.sampleMultiplicity
    D.sampleMultiplicity_pos
    D.foldedMax3Lin_weight_eq_multiplicityDist

/--
The uniform-weight instance obtained from `foldedMax3LinUniformConstraintCover` has the same Boolean
value as the folded MAX-3LIN instance.
-/
theorem foldedMax3LinUniformConstraintCover_bitValue_eq
    (D : SampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (D.foldedMax3LinUniformConstraintCover.toUniform).bitValue =
      (foldedMax3Lin G ρ hρ).bitValue :=
  D.foldedMax3LinUniformConstraintCover.toUniform_bitValue_eq

/-- The same statement as `foldedMax3LinUniformConstraintCover_bitValue_eq`. -/
theorem foldedMax3Lin_uniformCover_bitValue_eq
    (D : SampleMultiplicityData G ρ hρ) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] :
    (D.foldedMax3LinUniformConstraintCover.toUniform).bitValue =
      (foldedMax3Lin G ρ hρ).bitValue :=
  D.foldedMax3LinUniformConstraintCover_bitValue_eq

/--
For edge multiplicities and a rational noise parameter given by `falseCopies` and `trueCopies`, the
uniform cover built from `ofNoiseCopies` preserves the Boolean value of the folded MAX-3LIN
instance.
-/
theorem foldedMax3LinUniformConstraintCover_bitValue_eq_ofNoiseCopies
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (edgeMultiplicity : X × Y → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    ((SampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue)
      |>.foldedMax3LinUniformConstraintCover |>.toUniform).bitValue =
      (foldedMax3Lin G ρ hρ).bitValue := by
  exact
    (SampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue)
    |>.foldedMax3LinUniformConstraintCover_bitValue_eq

universe uX uY uA uB

/--
If the edge distribution is given by natural multiplicities and the noise parameter is
`ρ = trueCopies / (falseCopies + trueCopies)`, the folded MAX-3LIN instance has a uniform
constraint cover whose uniform instance has the same Boolean value.
-/
theorem rational_foldedMax3Lin_has_uniform_cover
    {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (edgeMultiplicity : X × Y → ℕ) (edge_pos : ∃ e, 0 < edgeMultiplicity e)
    (edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos)
    (falseCopies trueCopies : ℕ)
    (hnoise_pos : 0 < falseCopies + trueCopies)
    (hfalse : 1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal))
    (htrue : ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)) :
    ∃ C : WeightedMax3Lin.UniformConstraintCover.{
        max (max (max uB uA) uY) uX,
        max (max (max uX uY) uA) uB,
        max (max (max uB uA) uY) uX} (foldedMax3Lin G ρ hρ),
      C.toUniform.bitValue = (foldedMax3Lin G ρ hρ).bitValue := by
  let D : SampleMultiplicityData G ρ hρ :=
    SampleMultiplicityData.ofNoiseCopies (G := G) (ρ := ρ) (hρ := hρ)
      edgeMultiplicity edge_pos edge_weight_eq falseCopies trueCopies hnoise_pos hfalse htrue
  exact ⟨D.foldedMax3LinUniformConstraintCover, D.foldedMax3LinUniformConstraintCover_bitValue_eq⟩

end SampleMultiplicityData

end

end

end PCP.Hastad
