import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairCloseF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairExplainF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairMassF2

/-!
# Parameterized binary plane explanation

This file isolates the paper-facing planar endpoint.  It turns a plane-line
incidence miss bound and a nonzero-point closeness miss bound into
an explained-plane mass bound.  The concrete `1 - 14ε` endpoint is then just the specialization
`α = ε`, `β = 6ε`; a later paper-constant tightening only needs a better input for `β`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section ParameterizedPlaneExplain

variable {X : Type*} [AddCommGroup X] [Module F2 X]

local instance instFactNatPrimeTwo_planeParameterized : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeParameterized : NeZero 2 :=
  ⟨by decide⟩

/-- Plane-line incidence miss for binary planes against a line-level assignment. -/
def grassmannLineIncidenceMiss
    [Fintype (GrassmannSubspace F2 X 2)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)] : ℝ :=
  Probability.avg (fun P : GrassmannSubspace F2 X 2 =>
    Probability.avg (fun L : GrassmannFaceUnder F2 X (r := 1) P =>
      if grassmannGoodFace F2 X (r := 1) (k := 2) f g P L then (0 : ℝ) else 1))

/-- Miss probability over the nonzero points of the BLR domain. -/
def nonzeroPointCloseMiss
    [Fintype {x : X // x ≠ 0}]
    (G : X → F2) (F : X →ₗ[F2] F2) : ℝ :=
  Probability.avg (fun x : {x : X // x ≠ 0} =>
    if G x.1 = F x.1 then (0 : ℝ) else 1)

/--
Parameterized planar explanation theorem.

If the plane-line incidence miss is at most `α`, and the plurality line function is `β`-close
to a global linear functional on nonzero points, then a `1 - 2α - 2β` fraction of planes are
explained by that global functional.
-/
theorem planeExplainMass_of_incidenceMiss_and_nonzeroClose
    [FiniteDimensional F2 X] [Fintype X] [DecidableEq X]
    [Fintype (GrassmannSubspace F2 X 1)] [Nonempty (GrassmannSubspace F2 X 1)]
    [Fintype (GrassmannSubspace F2 X 2)] [Nonempty (GrassmannSubspace F2 X 2)]
    [∀ S : GrassmannSubspace F2 X 1,
      Fintype (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      DecidableEq (GrassmannFaceUnder F2 X (r := 1) P)]
    [DecidableEq (X →ₗ[F2] F2)]
    (f : ∀ P : GrassmannSubspace F2 X 2, GrassmannFunctional F2 X P)
    (g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L)
    (F : X →ₗ[F2] F2)
    [∀ P S, Decidable (grassmannGoodFace F2 X (r := 1) (k := 2) f g P S)]
    [DecidablePred
      (grassmannPatchExplainedByList f ({F} : Finset (X →ₗ[F2] F2)))]
    {α β : ℝ}
    (hinc : grassmannLineIncidenceMiss f g ≤ α)
    (hnz : nonzeroPointCloseMiss (pluralityLineFunction X g) F ≤ β) :
    1 - 2 * α - 2 * β ≤
      grassmannPatchExplainedMass f ({F} : Finset (X →ₗ[F2] F2)) := by
  classical
  let G : X → F2 := pluralityLineFunction X g
  let Line₁ : PlaneLinePair X → Prop :=
    fun p => grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁
  let Line₂ : PlaneLinePair X → Prop :=
    fun p => grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂
  let Close₁ : PlaneLinePair X → Prop :=
    fun p => G p.point₁ = F p.point₁
  let Close₂ : PlaneLinePair X → Prop :=
    fun p => G p.point₂ = F p.point₂
  let Explained : PlaneLinePair X → Prop :=
    fun p => grassmannPatchExplainedByList f ({F} : Finset (X →ₗ[F2] F2)) p.plane
  have hLine₁ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Line₁ p then (0 : ℝ) else 1) ≤ α := by
    rw [planeLinePair_line₁_uniform X
      (fun P S =>
        if grassmannGoodFace F2 X (r := 1) (k := 2) f g P S then (0 : ℝ) else 1)]
    simpa [Line₁, grassmannLineIncidenceMiss] using hinc
  have hLine₂ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Line₂ p then (0 : ℝ) else 1) ≤ α := by
    rw [planeLinePair_line₂_uniform X
      (fun P S =>
        if grassmannGoodFace F2 X (r := 1) (k := 2) f g P S then (0 : ℝ) else 1)]
    simpa [Line₂, grassmannLineIncidenceMiss] using hinc
  have hClose₁ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Close₁ p then (0 : ℝ) else 1) ≤ β := by
    change
      Probability.avg (fun p : PlaneLinePair X =>
        if G (grassmannLinePoint X p.line₁.1) =
            F (grassmannLinePoint X p.line₁.1) then
          (0 : ℝ)
        else 1) ≤ β
    rw [planeLinePair_line₁_subspace_uniform
      (V := X)
      (fun L : GrassmannSubspace F2 X 1 =>
        if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then
          (0 : ℝ)
        else 1)]
    rw [avg_grassmannLinePoint_eq_avg_nonzero X
      (fun x => if G x = F x then (0 : ℝ) else 1)]
    simpa [nonzeroPointCloseMiss, G] using hnz
  have hClose₂ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Close₂ p then (0 : ℝ) else 1) ≤ β := by
    change
      Probability.avg (fun p : PlaneLinePair X =>
        if G (grassmannLinePoint X p.line₂.1) =
            F (grassmannLinePoint X p.line₂.1) then
          (0 : ℝ)
        else 1) ≤ β
    rw [planeLinePair_line₂_subspace_uniform
      (V := X)
      (fun L : GrassmannSubspace F2 X 1 =>
        if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then
          (0 : ℝ)
        else 1)]
    rw [avg_grassmannLinePoint_eq_avg_nonzero X
      (fun x => if G x = F x then (0 : ℝ) else 1)]
    simpa [nonzeroPointCloseMiss, G] using hnz
  have hpoint :
      ∀ p, Line₁ p → Line₂ p → Close₁ p → Close₂ p → Explained p := by
    intro p h₁ h₂ hc₁ hc₂
    have hp : f p.plane = GrassmannFunctional.globalRestrict F p.plane :=
      p.plane_eq_globalRestrict_of_two_good_close f g F h₁ h₂ hc₁ hc₂
    exact ⟨F, by simp, hp⟩
  have hpair :
      1 - (2 * α + 2 * β) ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if Explained p then (1 : ℝ) else 0) :=
    planeExplainedMass_ge_one_sub_two_line_two_close
      Explained Line₁ Line₂ Close₁ Close₂ hpoint hLine₁ hLine₂ hClose₁ hClose₂
  have hbridge :
      Probability.avg (fun p : PlaneLinePair X =>
        if Explained p then (1 : ℝ) else 0) =
        grassmannPatchExplainedMass f ({F} : Finset (X →ₗ[F2] F2)) := by
    simpa [Explained] using
      (planeLinePair_patchExplainedMass_eq_grassmannPatchExplainedMass
        X f ({F} : Finset (X →ₗ[F2] F2)))
  rw [hbridge] at hpair
  nlinarith

end ParameterizedPlaneExplain

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
