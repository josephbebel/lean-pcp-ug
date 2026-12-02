import PCP.Hastad.Edge.InnerGap
import PCP.Hastad.InnerGap
import PCP.Max3Lin.UniformCover

/-!
# Håstad's weighted MAX-3LIN theorem from a projection-game PCP

This file composes Håstad's folded long-code verifier (`PCP.Hastad.InnerGap`) with an outer
reduction to games.  The outer reduction is a hypothesis: a structure such as
`SourceProjectionGamePCPCertificate` asserts that a decision problem maps, for every `γ > 0`, to
projection games of value `1` on yes-instances and at most `γ` on no-instances.  Choosing the noise
`ρ` from the target gap `η` and the outer soundness `γ = ρ η²` gives weighted MAX-3LIN instances of
value at least `1 - η` on yes-instances and at most `1/2 + η` on no-instances
(`SourceProjectionGamePCPCertificate.toWeightedMax3LINPCPTheorem`).  The same composition is given
for edge-sampled projection games and for unique games with completeness `1 - ζ`.

The structures `...Bundle` package a game or an instance with its finite types and the instances
the verifier needs.  The maps `reduce` in these structures carry no efficiency requirement.

The MAX-3LIN instances here are weighted; the unweighted, bounded-occurrence form of Håstad's
theorem is not treated in this file.
-/

namespace PCP.Hastad
open Games

noncomputable section

section

open Probability

universe u v w

/-- A finite projection game bundled with the typeclass data needed by the Håstad verifier. -/
structure ProjectionGameBundle where
  X : Type u
  Y : Type u
  A : Type u
  B : Type u
  [xFintype : Fintype X]
  [yFintype : Fintype Y]
  [aFintype : Fintype A]
  [bFintype : Fintype B]
  [xDecEq : DecidableEq X]
  [yDecEq : DecidableEq Y]
  [aDecEq : DecidableEq A]
  [bDecEq : DecidableEq B]
  [aNonempty : Nonempty A]
  [bNonempty : Nonempty B]
  G : ProjectionGame X Y A B

attribute [instance] ProjectionGameBundle.xFintype
attribute [instance] ProjectionGameBundle.yFintype
attribute [instance] ProjectionGameBundle.aFintype
attribute [instance] ProjectionGameBundle.bFintype
attribute [instance] ProjectionGameBundle.xDecEq
attribute [instance] ProjectionGameBundle.yDecEq
attribute [instance] ProjectionGameBundle.aDecEq
attribute [instance] ProjectionGameBundle.bDecEq
attribute [instance] ProjectionGameBundle.aNonempty
attribute [instance] ProjectionGameBundle.bNonempty

namespace ProjectionGameBundle

/-- The value of the bundled projection game. -/
def value (P : ProjectionGameBundle.{u}) : ℝ :=
  P.G.value

end ProjectionGameBundle

/-- A finite edge-sampled projection game bundled with the typeclass data needed by the edge
version of Håstad's verifier. -/
structure EdgeProjectionGameBundle where
  X : Type u
  Y : Type u
  A : Type u
  B : Type u
  E : Type u
  [xFintype : Fintype X]
  [yFintype : Fintype Y]
  [aFintype : Fintype A]
  [bFintype : Fintype B]
  [eFintype : Fintype E]
  [xDecEq : DecidableEq X]
  [yDecEq : DecidableEq Y]
  [aDecEq : DecidableEq A]
  [bDecEq : DecidableEq B]
  [eDecEq : DecidableEq E]
  [aNonempty : Nonempty A]
  [bNonempty : Nonempty B]
  G : EdgeProjectionGame X Y A B E

attribute [instance] EdgeProjectionGameBundle.xFintype
attribute [instance] EdgeProjectionGameBundle.yFintype
attribute [instance] EdgeProjectionGameBundle.aFintype
attribute [instance] EdgeProjectionGameBundle.bFintype
attribute [instance] EdgeProjectionGameBundle.eFintype
attribute [instance] EdgeProjectionGameBundle.xDecEq
attribute [instance] EdgeProjectionGameBundle.yDecEq
attribute [instance] EdgeProjectionGameBundle.aDecEq
attribute [instance] EdgeProjectionGameBundle.bDecEq
attribute [instance] EdgeProjectionGameBundle.eDecEq
attribute [instance] EdgeProjectionGameBundle.aNonempty
attribute [instance] EdgeProjectionGameBundle.bNonempty

namespace EdgeProjectionGameBundle

/-- The value of the bundled edge-projection game. -/
def value (P : EdgeProjectionGameBundle.{u}) : ℝ :=
  P.G.value

end EdgeProjectionGameBundle

/-- A weighted Boolean MAX-3LIN instance bundled with its variable type. -/
structure WeightedMax3LinBundle where
  Var : Type u
  [varFintype : Fintype Var]
  I : WeightedMax3Lin Var

attribute [instance] WeightedMax3LinBundle.varFintype

namespace WeightedMax3LinBundle

/-- The Boolean/XOR optimum of a bundled weighted MAX-3LIN instance. -/
def bitValue (M : WeightedMax3LinBundle.{u}) : ℝ :=
  M.I.bitValue

end WeightedMax3LinBundle

/-- A bundled MAX-3LIN instance whose constraint distribution is uniform. -/
structure UniformMax3LinBundle where
  Var : Type u
  [varFintype : Fintype Var]
  I : WeightedMax3Lin.{u, v} Var
  [constraintNonempty : Nonempty I.Constraint]
  isUniform : I.weight = FDist.uniform I.Constraint

attribute [instance] UniformMax3LinBundle.varFintype
attribute [instance] UniformMax3LinBundle.constraintNonempty

namespace UniformMax3LinBundle

/-- The Boolean/XOR optimum of a bundled uniform MAX-3LIN instance. -/
def bitValue (M : UniformMax3LinBundle.{u, v}) : ℝ :=
  M.I.bitValue

end UniformMax3LinBundle

namespace EdgeProjectionGameBundle

/-- The folded MAX-3LIN instance of Håstad's verifier on a bundled edge-sampled projection game. -/
def edgeFoldedMax3Lin (P : EdgeProjectionGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3LinBundle.{u} where
  Var := FoldedQueryVar P.X P.Y P.A P.B
  varFintype := inferInstance
  I := Hastad.edgeFoldedMax3Lin P.G ρ hρ

@[simp]
theorem edgeFoldedMax3Lin_bitValue
    (P : EdgeProjectionGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (P.edgeFoldedMax3Lin ρ hρ).bitValue =
      (Hastad.edgeFoldedMax3Lin P.G ρ hρ).bitValue :=
  rfl

end EdgeProjectionGameBundle

/-- A finite unique game bundled with the typeclass data needed by the Håstad verifier. -/
structure UniqueGameBundle where
  X : Type u
  Y : Type u
  S : Type u
  [xFintype : Fintype X]
  [yFintype : Fintype Y]
  [sFintype : Fintype S]
  [xDecEq : DecidableEq X]
  [yDecEq : DecidableEq Y]
  [sDecEq : DecidableEq S]
  [sNonempty : Nonempty S]
  G : UniqueGame X Y S

attribute [instance] UniqueGameBundle.xFintype
attribute [instance] UniqueGameBundle.yFintype
attribute [instance] UniqueGameBundle.sFintype
attribute [instance] UniqueGameBundle.xDecEq
attribute [instance] UniqueGameBundle.yDecEq
attribute [instance] UniqueGameBundle.sDecEq
attribute [instance] UniqueGameBundle.sNonempty

namespace UniqueGameBundle

/-- The value of the bundled unique game. -/
def value (U : UniqueGameBundle.{u}) : ℝ :=
  U.G.value

/-- The folded MAX-3LIN instance of Håstad's verifier on a bundled unique game, viewed as a
projection game. -/
def foldedMax3Lin (U : UniqueGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3LinBundle.{u} where
  Var := FoldedQueryVar U.X U.Y U.S U.S
  varFintype := inferInstance
  I := Hastad.foldedMax3Lin U.G.toProjectionGame ρ hρ

@[simp]
theorem foldedMax3Lin_bitValue (U : UniqueGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (U.foldedMax3Lin ρ hρ).bitValue =
      (Hastad.foldedMax3Lin U.G.toProjectionGame ρ hρ).bitValue :=
  rfl

end UniqueGameBundle

/-- A finite edge-sampled unique game bundled with the typeclass data needed by the edge version of
Håstad's verifier. -/
structure EdgeUniqueGameBundle where
  X : Type u
  Y : Type u
  S : Type u
  E : Type u
  [xFintype : Fintype X]
  [yFintype : Fintype Y]
  [sFintype : Fintype S]
  [eFintype : Fintype E]
  [xDecEq : DecidableEq X]
  [yDecEq : DecidableEq Y]
  [sDecEq : DecidableEq S]
  [eDecEq : DecidableEq E]
  [sNonempty : Nonempty S]
  G : EdgeUniqueGame X Y S E

attribute [instance] EdgeUniqueGameBundle.xFintype
attribute [instance] EdgeUniqueGameBundle.yFintype
attribute [instance] EdgeUniqueGameBundle.sFintype
attribute [instance] EdgeUniqueGameBundle.eFintype
attribute [instance] EdgeUniqueGameBundle.xDecEq
attribute [instance] EdgeUniqueGameBundle.yDecEq
attribute [instance] EdgeUniqueGameBundle.sDecEq
attribute [instance] EdgeUniqueGameBundle.eDecEq
attribute [instance] EdgeUniqueGameBundle.sNonempty

namespace EdgeUniqueGameBundle

/-- The value of the bundled edge-unique game. -/
def value (U : EdgeUniqueGameBundle.{u}) : ℝ :=
  U.G.value

/-- The folded MAX-3LIN instance of Håstad's verifier on a bundled edge-sampled unique game. -/
def edgeFoldedMax3Lin (U : EdgeUniqueGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3LinBundle.{u} where
  Var := FoldedQueryVar U.X U.Y U.S U.S
  varFintype := inferInstance
  I := Hastad.edgeFoldedMax3Lin U.G.toEdgeProjectionGame ρ hρ

@[simp]
theorem edgeFoldedMax3Lin_bitValue
    (U : EdgeUniqueGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (U.edgeFoldedMax3Lin ρ hρ).bitValue =
      (Hastad.edgeFoldedMax3Lin U.G.toEdgeProjectionGame ρ hρ).bitValue :=
  rfl

end EdgeUniqueGameBundle

/-- A bundled edge-sampled projection game whose edge distribution `G.q` is the normalization of
natural weights `edgeMultiplicity`. -/
structure EdgeProjectionGameBundleWithMultiplicity extends EdgeProjectionGameBundle where
  edgeMultiplicity : E → ℕ
  edge_pos : ∃ e, 0 < edgeMultiplicity e
  edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos

/-- A bundled edge-sampled unique game whose edge distribution `G.q` is the normalization of
natural weights `edgeMultiplicity`. -/
structure EdgeUniqueGameBundleWithMultiplicity extends EdgeUniqueGameBundle where
  edgeMultiplicity : E → ℕ
  edge_pos : ∃ e, 0 < edgeMultiplicity e
  edge_weight_eq : G.q = multiplicityDist edgeMultiplicity edge_pos

/-- A rational noise parameter `ρ = trueCopies / (falseCopies + trueCopies)` with `0 < ρ ≤ 1/2`,
recorded with its numerator and denominator. -/
structure NoiseCopySchedule where
  ρ : NNReal
  hρle_one : ρ ≤ 1
  falseCopies : ℕ
  trueCopies : ℕ
  hnoise_pos : 0 < falseCopies + trueCopies
  hfalse :
    1 - ρ = (falseCopies : NNReal) / (falseCopies + trueCopies : NNReal)
  htrue :
    ρ = (trueCopies : NNReal) / (falseCopies + trueCopies : NNReal)
  hρpos : 0 < (ρ : ℝ)
  hρhalf : (ρ : ℝ) ≤ 1 / 2

namespace ProjectionGameBundle

/-- The folded MAX-3LIN instance of Håstad's verifier on a bundled projection game. -/
def foldedMax3Lin (P : ProjectionGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3LinBundle.{u} where
  Var := FoldedQueryVar P.X P.Y P.A P.B
  varFintype := inferInstance
  I := Hastad.foldedMax3Lin P.G ρ hρ

@[simp]
theorem foldedMax3Lin_bitValue (P : ProjectionGameBundle.{u}) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (P.foldedMax3Lin ρ hρ).bitValue = (Hastad.foldedMax3Lin P.G ρ hρ).bitValue := by
  rfl

end ProjectionGameBundle

/-- The noise `ρ = min(η/2, 1/2)` for the target gap `η`: positive, at most `1/2`, and at most
`η`. -/
def rhoOfGap (η : ℝ) (hη : 0 < η) : NNReal :=
  ⟨min (η / 2) (1 / 2), by
    exact le_min (by linarith) (by norm_num)⟩

@[simp]
theorem rhoOfGap_coe (η : ℝ) (hη : 0 < η) :
    ((rhoOfGap η hη : NNReal) : ℝ) = min (η / 2) (1 / 2) :=
  rfl

theorem rhoOfGap_pos (η : ℝ) (hη : 0 < η) :
    0 < ((rhoOfGap η hη : NNReal) : ℝ) := by
  rw [rhoOfGap_coe]
  exact lt_min (by linarith) (by norm_num)

theorem rhoOfGap_le_half (η : ℝ) (hη : 0 < η) :
    ((rhoOfGap η hη : NNReal) : ℝ) ≤ 1 / 2 := by
  rw [rhoOfGap_coe]
  exact min_le_right _ _

theorem rhoOfGap_le_eta (η : ℝ) (hη : 0 < η) :
    ((rhoOfGap η hη : NNReal) : ℝ) ≤ η := by
  rw [rhoOfGap_coe]
  have hleft : min (η / 2) (1 / 2) ≤ η / 2 := min_le_left _ _
  linarith

theorem rhoOfGap_le_one (η : ℝ) (hη : 0 < η) :
    rhoOfGap η hη ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  exact (rhoOfGap_le_half η hη).trans (by norm_num)

/-- The outer soundness `ρ η²`, with `ρ = rhoOfGap η`, needed for the MAX-3LIN gap `η`. -/
def outerSoundnessForGap (η : ℝ) (hη : 0 < η) : ℝ :=
  ((rhoOfGap η hη : NNReal) : ℝ) * η ^ 2

theorem outerSoundnessForGap_pos (η : ℝ) (hη : 0 < η) :
    0 < outerSoundnessForGap η hη := by
  unfold outerSoundnessForGap
  have hρ := rhoOfGap_pos η hη
  have hηsq : 0 < η ^ 2 := by nlinarith
  exact mul_pos hρ hηsq

/-- The unique-game completeness loss `ζ = η / 2` used for the target gap `η`. -/
def uniqueCompletenessLossOfGap (η : ℝ) (_hη : 0 < η) : ℝ :=
  η / 2

theorem uniqueCompletenessLossOfGap_pos (η : ℝ) (hη : 0 < η) :
    0 < uniqueCompletenessLossOfGap η hη := by
  unfold uniqueCompletenessLossOfGap
  linarith

/-- The noise `ρ = min(η/4, 1/2)` used with unique games for the target gap `η`. -/
def rhoOfUniqueGap (η : ℝ) (hη : 0 < η) : NNReal :=
  ⟨min (η / 4) (1 / 2), by
    exact le_min (by linarith) (by norm_num)⟩

@[simp]
theorem rhoOfUniqueGap_coe (η : ℝ) (hη : 0 < η) :
    ((rhoOfUniqueGap η hη : NNReal) : ℝ) = min (η / 4) (1 / 2) :=
  rfl

theorem rhoOfUniqueGap_pos (η : ℝ) (hη : 0 < η) :
    0 < ((rhoOfUniqueGap η hη : NNReal) : ℝ) := by
  rw [rhoOfUniqueGap_coe]
  exact lt_min (by linarith) (by norm_num)

theorem rhoOfUniqueGap_le_half (η : ℝ) (hη : 0 < η) :
    ((rhoOfUniqueGap η hη : NNReal) : ℝ) ≤ 1 / 2 := by
  rw [rhoOfUniqueGap_coe]
  exact min_le_right _ _

theorem rhoOfUniqueGap_le_one (η : ℝ) (hη : 0 < η) :
    rhoOfUniqueGap η hη ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  exact (rhoOfUniqueGap_le_half η hη).trans (by norm_num)

theorem rhoOfUniqueGap_le_quarter (η : ℝ) (hη : 0 < η) :
    ((rhoOfUniqueGap η hη : NNReal) : ℝ) ≤ η / 4 := by
  rw [rhoOfUniqueGap_coe]
  exact min_le_left _ _

/-- The unique-game soundness `ρ η²`, with `ρ = rhoOfUniqueGap η`, needed for the target gap `η`. -/
def uniqueOuterSoundnessForGap (η : ℝ) (hη : 0 < η) : ℝ :=
  ((rhoOfUniqueGap η hη : NNReal) : ℝ) * η ^ 2

theorem uniqueOuterSoundnessForGap_pos (η : ℝ) (hη : 0 < η) :
    0 < uniqueOuterSoundnessForGap η hη := by
  unfold uniqueOuterSoundnessForGap
  have hρ := rhoOfUniqueGap_pos η hη
  have hηsq : 0 < η ^ 2 := by nlinarith
  exact mul_pos hρ hηsq

/--
For unique games the parameters suffice for completeness: with `ζ = η / 2` and `ρ ≤ η / 4`,
`1 - η ≤ 1/2 + (1/2 - ρ)(1 - ζ)`.
-/
theorem uniqueCompletenessTarget_le_innerLower (η : ℝ) (hη : 0 < η) :
    1 - η ≤
      1 / 2 + (1 / 2 - ((rhoOfUniqueGap η hη : NNReal) : ℝ)) *
        (1 - uniqueCompletenessLossOfGap η hη) := by
  unfold uniqueCompletenessLossOfGap
  have hρq := rhoOfUniqueGap_le_quarter η hη
  have hρnonneg : 0 ≤ ((rhoOfUniqueGap η hη : NNReal) : ℝ) := by positivity
  nlinarith

/-- A choice of noise `ρ(η)` for each target gap `η > 0`, with `0 < ρ(η) ≤ 1/2` and `ρ(η) ≤ η`. -/
structure GapNoiseSchedule where
  rho : (η : ℝ) → 0 < η → NNReal
  rho_le_one : ∀ (η : ℝ) (hη : 0 < η), rho η hη ≤ 1
  rho_pos : ∀ (η : ℝ) (hη : 0 < η), 0 < ((rho η hη : NNReal) : ℝ)
  rho_le_half : ∀ (η : ℝ) (hη : 0 < η), ((rho η hη : NNReal) : ℝ) ≤ 1 / 2
  rho_le_gap : ∀ (η : ℝ) (hη : 0 < η), ((rho η hη : NNReal) : ℝ) ≤ η

namespace GapNoiseSchedule

/-- The outer soundness `ρ(η) η²` for the noise choice `S` and target gap `η`. -/
def outerSoundness (S : GapNoiseSchedule) (η : ℝ) (hη : 0 < η) : ℝ :=
  ((S.rho η hη : NNReal) : ℝ) * η ^ 2

theorem outerSoundness_pos (S : GapNoiseSchedule) (η : ℝ) (hη : 0 < η) :
    0 < S.outerSoundness η hη := by
  unfold outerSoundness
  have hρ := S.rho_pos η hη
  have hηsq : 0 < η ^ 2 := by nlinarith
  exact mul_pos hρ hηsq

/-- The noise choice `rhoOfGap`. -/
def default : GapNoiseSchedule where
  rho := rhoOfGap
  rho_le_one := rhoOfGap_le_one
  rho_pos := rhoOfGap_pos
  rho_le_half := rhoOfGap_le_half
  rho_le_gap := rhoOfGap_le_eta

@[simp]
theorem default_rho (η : ℝ) (hη : 0 < η) :
    default.rho η hη = rhoOfGap η hη :=
  rfl

@[simp]
theorem default_outerSoundness (η : ℝ) (hη : 0 < η) :
    default.outerSoundness η hη = outerSoundnessForGap η hη :=
  rfl

end GapNoiseSchedule

/--
A reduction from a decision problem to projection games of arbitrarily small soundness.

For every `γ > 0`, `reduce γ` maps yes-instances to projection games of value `1` and no-instances
to projection games of value at most `γ`.  This is the outer PCP that Håstad's verifier is composed
with; it is a hypothesis of the composition theorems.
-/
structure SourceProjectionGamePCPCertificate
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (γ : ℝ) → 0 < γ → Source → ProjectionGameBundle.{u}
  completeness :
    ∀ (γ : ℝ) (hγ : 0 < γ) (φ : Source),
      IsYes φ →
        (reduce γ hγ φ).value = 1
  soundness :
    ∀ (γ : ℝ) (hγ : 0 < γ) (φ : Source),
      ¬ IsYes φ →
        (reduce γ hγ φ).value ≤ γ

/--
A reduction from a decision problem to edge-sampled projection games of arbitrarily small
soundness: for every `γ > 0`, yes-instances map to games of value `1` and no-instances to games
of value at most `γ`.
-/
structure SourceEdgeProjectionGamePCPCertificate
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (γ : ℝ) → 0 < γ → Source → EdgeProjectionGameBundle.{u}
  completeness :
    ∀ (γ : ℝ) (hγ : 0 < γ) (φ : Source),
      IsYes φ →
        (reduce γ hγ φ).value = 1
  soundness :
    ∀ (γ : ℝ) (hγ : 0 < γ) (φ : Source),
      ¬ IsYes φ →
        (reduce γ hγ φ).value ≤ γ

/--
A reduction from a decision problem to unique games, in the form of the Unique Games Conjecture:
for every completeness loss `ζ > 0` and soundness `γ > 0`, yes-instances map to unique games of
value at least `1 - ζ` and no-instances to unique games of value at most `γ`.
-/
structure SourceUniqueGamePCPCertificate
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (ζ γ : ℝ) → 0 < ζ → 0 < γ → Source → UniqueGameBundle.{u}
  completeness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      IsYes φ →
        1 - ζ ≤ (reduce ζ γ hζ hγ φ).value
  soundness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      ¬ IsYes φ →
        (reduce ζ γ hζ hγ φ).value ≤ γ

/--
The analogue of `SourceUniqueGamePCPCertificate` for edge-sampled unique games: for every
`ζ > 0` and `γ > 0`, yes-instances map to games of value at least `1 - ζ` and no-instances to games
of value at most `γ`.
-/
structure SourceEdgeUniqueGamePCPCertificate
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (ζ γ : ℝ) → 0 < ζ → 0 < γ → Source → EdgeUniqueGameBundle.{u}
  completeness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      IsYes φ →
        1 - ζ ≤ (reduce ζ γ hζ hγ φ).value
  soundness :
    ∀ (ζ γ : ℝ) (hζ : 0 < ζ) (hγ : 0 < γ) (φ : Source),
      ¬ IsYes φ →
        (reduce ζ γ hζ hγ φ).value ≤ γ

/--
A weighted MAX-3LIN gap reduction for a decision problem: for every `η > 0`, yes-instances map to
weighted MAX-3LIN instances of Boolean value at least `1 - η` and no-instances to instances of value
at most `1/2 + η`.  This is the conclusion of Håstad's theorem, with weights.
-/
structure SourceWeightedMax3LINPCPTheorem
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (η : ℝ) → 0 < η → Source → WeightedMax3LinBundle.{u}
  completenessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      IsYes φ →
        1 - η ≤ (reduce η hη φ).bitValue
  soundnessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ¬ IsYes φ →
        (reduce η hη φ).bitValue ≤ 1 / 2 + η

/--
The analogue of `SourceWeightedMax3LINPCPTheorem` with uniformly weighted MAX-3LIN instances.  No
bound on the number of occurrences of a variable is imposed.
-/
structure SourceUniformMax3LINPCPTheorem
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (η : ℝ) → 0 < η → Source → UniformMax3LinBundle.{u, v}
  completenessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      IsYes φ →
        1 - η ≤ (reduce η hη φ).bitValue
  soundnessValue :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ¬ IsYes φ →
        (reduce η hη φ).bitValue ≤ 1 / 2 + η

/--
A weighted MAX-3LIN gap reduction for one fixed gap: yes-instances map to instances of Boolean value
at least `1 - κ` and no-instances to instances of value at most `1/2 + δ`.
-/
structure SourceWeightedMax3LINFixedGapTheorem
    (Source : Type w) (IsYes : Source → Prop) (κ δ : ℝ) where
  reduce : Source → WeightedMax3LinBundle.{u}
  completenessValue :
    ∀ (φ : Source),
      IsYes φ →
        1 - κ ≤ (reduce φ).bitValue
  soundnessValue :
    ∀ (φ : Source),
      ¬ IsYes φ →
        (reduce φ).bitValue ≤ 1 / 2 + δ

namespace SourceProjectionGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- Håstad's composition with the noise choice `S`: the outer projection games are taken with
soundness `S.outerSoundness η`, and the folded verifier with noise `S.rho η` gives the gap
`1 - η` versus `1/2 + η`. -/
def toWeightedMax3LINPCPTheoremWithNoise
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ).foldedMax3Lin
      (S.rho η hη) (S.rho_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let P := H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ
    have hgap := foldedMax3Lin_inner_epsilon_bitGap_correct
      (G := P.G) (S.rho η hη) (S.rho_le_one η hη)
      (S.rho_pos η hη) (S.rho_le_half η hη)
      (le_of_lt hη) (S.rho_le_gap η hη)
    exact hgap.1 (H.completeness (S.outerSoundness η hη)
      (S.outerSoundness_pos η hη) φ hyes)
  soundnessValue := by
    intro η hη φ hno
    let P := H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ
    have hgap := foldedMax3Lin_inner_epsilon_bitGap_correct
      (G := P.G) (S.rho η hη) (S.rho_le_one η hη)
      (S.rho_pos η hη) (S.rho_le_half η hη)
      (le_of_lt hη) (S.rho_le_gap η hη)
    exact hgap.2 (H.soundness (S.outerSoundness η hη)
      (S.outerSoundness_pos η hη) φ hno)

/-- Håstad's theorem, weighted form: a reduction to projection games of arbitrarily small soundness
gives, with noise `rhoOfGap η`, weighted MAX-3LIN instances with gap `1 - η` versus `1/2 + η`. -/
def toWeightedMax3LINPCPTheorem
    (H : SourceProjectionGamePCPCertificate.{u, w} Source IsYes) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ).foldedMax3Lin
      (rhoOfGap η hη) (rhoOfGap_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let P := H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ
    have hgap := foldedMax3Lin_inner_epsilon_bitGap_correct
      (G := P.G) (rhoOfGap η hη) (rhoOfGap_le_one η hη)
      (rhoOfGap_pos η hη) (rhoOfGap_le_half η hη)
      (le_of_lt hη) (rhoOfGap_le_eta η hη)
    exact hgap.1 (H.completeness (outerSoundnessForGap η hη)
      (outerSoundnessForGap_pos η hη) φ hyes)
  soundnessValue := by
    intro η hη φ hno
    let P := H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ
    have hgap := foldedMax3Lin_inner_epsilon_bitGap_correct
      (G := P.G) (rhoOfGap η hη) (rhoOfGap_le_one η hη)
      (rhoOfGap_pos η hη) (rhoOfGap_le_half η hη)
      (le_of_lt hη) (rhoOfGap_le_eta η hη)
    exact hgap.2 (H.soundness (outerSoundnessForGap η hη)
      (outerSoundnessForGap_pos η hη) φ hno)

end SourceProjectionGamePCPCertificate

namespace SourceEdgeProjectionGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- `SourceProjectionGamePCPCertificate.toWeightedMax3LINPCPTheoremWithNoise` for edge-sampled
projection games and the edge version of the folded verifier. -/
def toWeightedMax3LINPCPTheoremWithNoise
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) (S : GapNoiseSchedule) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ).edgeFoldedMax3Lin
      (S.rho η hη) (S.rho_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let P := H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ
    have hgap := edgeFoldedMax3Lin_inner_bitGap_correct
      (G := P.G) (S.rho η hη) (S.rho_le_one η hη)
      (S.rho_pos η hη) (S.rho_le_half η hη) η (le_of_lt hη)
    have htarget : 1 - η ≤ 1 - ((S.rho η hη : NNReal) : ℝ) := by
      linarith [S.rho_le_gap η hη]
    exact htarget.trans (hgap.1 (H.completeness (S.outerSoundness η hη)
      (S.outerSoundness_pos η hη) φ hyes))
  soundnessValue := by
    intro η hη φ hno
    let P := H.reduce (S.outerSoundness η hη) (S.outerSoundness_pos η hη) φ
    have hgap := edgeFoldedMax3Lin_inner_bitGap_correct
      (G := P.G) (S.rho η hη) (S.rho_le_one η hη)
      (S.rho_pos η hη) (S.rho_le_half η hη) η (le_of_lt hη)
    exact hgap.2 (H.soundness (S.outerSoundness η hη)
      (S.outerSoundness_pos η hη) φ hno)

/-- `SourceProjectionGamePCPCertificate.toWeightedMax3LINPCPTheorem` for edge-sampled projection
games and the edge version of the folded verifier. -/
def toWeightedMax3LINPCPTheorem
    (H : SourceEdgeProjectionGamePCPCertificate.{u, w} Source IsYes) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ).edgeFoldedMax3Lin
      (rhoOfGap η hη) (rhoOfGap_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let P := H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ
    have hgap := edgeFoldedMax3Lin_inner_bitGap_correct
      (G := P.G) (rhoOfGap η hη) (rhoOfGap_le_one η hη)
      (rhoOfGap_pos η hη) (rhoOfGap_le_half η hη) η (le_of_lt hη)
    have htarget : 1 - η ≤ 1 - ((rhoOfGap η hη : NNReal) : ℝ) := by
      linarith [rhoOfGap_le_eta η hη]
    exact htarget.trans (hgap.1 (H.completeness (outerSoundnessForGap η hη)
      (outerSoundnessForGap_pos η hη) φ hyes))
  soundnessValue := by
    intro η hη φ hno
    let P := H.reduce (outerSoundnessForGap η hη) (outerSoundnessForGap_pos η hη) φ
    have hgap := edgeFoldedMax3Lin_inner_bitGap_correct
      (G := P.G) (rhoOfGap η hη) (rhoOfGap_le_one η hη)
      (rhoOfGap_pos η hη) (rhoOfGap_le_half η hη) η (le_of_lt hη)
    exact hgap.2 (H.soundness (outerSoundnessForGap η hη)
      (outerSoundnessForGap_pos η hη) φ hno)

end SourceEdgeProjectionGamePCPCertificate

namespace SourceUniqueGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
Composition of a unique-game reduction with Håstad's verifier for one fixed gap.

The unique-game reduction is used with completeness loss `ζ` and soundness `γ = ρ δ²`; if
`1 - κ ≤ 1/2 + (1/2 - ρ)(1 - ζ)`, the folded verifier gives the gap `1 - κ` versus `1/2 + δ`.
-/
def toWeightedMax3LINPCPTheoremWithParams
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes)
    {ζ δ κ : ℝ}
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ))
    (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (hζpos : 0 < ζ)
    (hδnonneg : 0 ≤ δ)
    (hγpos : 0 < (ρ : ℝ) * δ ^ 2)
    (hcomp :
      1 - κ ≤ 1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ)) :
    SourceWeightedMax3LINFixedGapTheorem.{u, w} Source IsYes κ δ where
  reduce := fun φ =>
    (H.reduce ζ ((ρ : ℝ) * δ ^ 2) hζpos hγpos φ).foldedMax3Lin ρ hρ
  completenessValue := by
    intro φ hyes
    let U := H.reduce ζ ((ρ : ℝ) * δ ^ 2) hζpos hγpos φ
    have hgap := unique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) ρ hρ hρpos hρhalf (ζ := ζ) (δ := δ) hδnonneg
    exact hcomp.trans (hgap.1
      (H.completeness ζ ((ρ : ℝ) * δ ^ 2) hζpos hγpos φ hyes))
  soundnessValue := by
    intro φ hno
    let U := H.reduce ζ ((ρ : ℝ) * δ ^ 2) hζpos hγpos φ
    have hgap := unique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) ρ hρ hρpos hρhalf (ζ := ζ) (δ := δ) hδnonneg
    exact hgap.2 (H.soundness ζ ((ρ : ℝ) * δ ^ 2) hζpos hγpos φ hno)

/--
Composition of a unique-game reduction with Håstad's folded verifier, giving the weighted MAX-3LIN
gap `1 - η` versus `1/2 + η`.

The parameters are `ζ = η / 2`, `ρ = min (η / 4) (1 / 2)` and `γ = ρ η²`.  No parallel repetition
is needed, since the unique-game reduction already has arbitrarily small soundness.
-/
def toWeightedMax3LINPCPTheorem
    (H : SourceUniqueGamePCPCertificate.{u, w} Source IsYes) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce
      (uniqueCompletenessLossOfGap η hη)
      (uniqueOuterSoundnessForGap η hη)
      (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη)
      φ).foldedMax3Lin (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let ζ := uniqueCompletenessLossOfGap η hη
    let γ := uniqueOuterSoundnessForGap η hη
    let U := H.reduce ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ
    have hgap := unique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
      (rhoOfUniqueGap_pos η hη) (rhoOfUniqueGap_le_half η hη)
      (ζ := ζ) (δ := η) (le_of_lt hη)
    have hinner :
        1 / 2 + (1 / 2 - ((rhoOfUniqueGap η hη : NNReal) : ℝ)) * (1 - ζ) ≤
          (foldedMax3Lin U.G.toProjectionGame (rhoOfUniqueGap η hη)
            (rhoOfUniqueGap_le_one η hη)).bitValue :=
      hgap.1 (H.completeness ζ γ (uniqueCompletenessLossOfGap_pos η hη)
        (uniqueOuterSoundnessForGap_pos η hη) φ hyes)
    exact (uniqueCompletenessTarget_le_innerLower η hη).trans hinner
  soundnessValue := by
    intro η hη φ hno
    let ζ := uniqueCompletenessLossOfGap η hη
    let γ := uniqueOuterSoundnessForGap η hη
    let U := H.reduce ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ
    have hgap := unique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
      (rhoOfUniqueGap_pos η hη) (rhoOfUniqueGap_le_half η hη)
      (ζ := ζ) (δ := η) (le_of_lt hη)
    exact hgap.2 (H.soundness ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ hno)

end SourceUniqueGamePCPCertificate

namespace SourceEdgeUniqueGamePCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
`SourceUniqueGamePCPCertificate.toWeightedMax3LINPCPTheorem` for edge-sampled unique games and the
edge version of the folded verifier, with the same parameters
`ζ = η / 2`, `ρ = min (η / 4) (1 / 2)` and `γ = ρ η²`.
-/
def toWeightedMax3LINPCPTheorem
    (H : SourceEdgeUniqueGamePCPCertificate.{u, w} Source IsYes) :
    SourceWeightedMax3LINPCPTheorem.{u, w} Source IsYes where
  reduce := fun η hη φ =>
    (H.reduce
      (uniqueCompletenessLossOfGap η hη)
      (uniqueOuterSoundnessForGap η hη)
      (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη)
      φ).edgeFoldedMax3Lin (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
  completenessValue := by
    intro η hη φ hyes
    let ζ := uniqueCompletenessLossOfGap η hη
    let γ := uniqueOuterSoundnessForGap η hη
    let U := H.reduce ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ
    have hgap := edgeUnique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
      (rhoOfUniqueGap_pos η hη) (rhoOfUniqueGap_le_half η hη)
      (ζ := ζ) (δ := η) (le_of_lt hη)
    have hinner :
        1 / 2 + (1 / 2 - ((rhoOfUniqueGap η hη : NNReal) : ℝ)) * (1 - ζ) ≤
          (edgeFoldedMax3Lin U.G.toEdgeProjectionGame (rhoOfUniqueGap η hη)
            (rhoOfUniqueGap_le_one η hη)).bitValue :=
      hgap.1 (H.completeness ζ γ (uniqueCompletenessLossOfGap_pos η hη)
        (uniqueOuterSoundnessForGap_pos η hη) φ hyes)
    exact (uniqueCompletenessTarget_le_innerLower η hη).trans hinner
  soundnessValue := by
    intro η hη φ hno
    let ζ := uniqueCompletenessLossOfGap η hη
    let γ := uniqueOuterSoundnessForGap η hη
    let U := H.reduce ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ
    have hgap := edgeUnique_foldedMax3Lin_inner_bitGap_correct
      (G := U.G) (rhoOfUniqueGap η hη) (rhoOfUniqueGap_le_one η hη)
      (rhoOfUniqueGap_pos η hη) (rhoOfUniqueGap_le_half η hη)
      (ζ := ζ) (δ := η) (le_of_lt hη)
    exact hgap.2 (H.soundness ζ γ (uniqueCompletenessLossOfGap_pos η hη)
      (uniqueOuterSoundnessForGap_pos η hη) φ hno)

end SourceEdgeUniqueGamePCPCertificate

end

end

end PCP.Hastad
