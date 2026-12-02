import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.AdjacentPairGeometry
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairPointsF2

/-!
# Explaining binary planes from two sampled lines

This file proves the plane-side point lemma needed by the planar BLR decoder.  If a plane
functional agrees with the plurality line function on two distinct sampled lines, and the rounded
global linear functional agrees with the plurality function on the two corresponding nonzero
points, then the global functional explains the whole plane.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section LineFunctional

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairExplain : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairExplain : NeZero 2 :=
  ⟨by decide⟩

/-- Two functionals on a binary line are equal if they agree on the line's chosen nonzero point. -/
theorem grassmannLineFunctional_eq_of_eq_linePoint
    (L : GrassmannSubspace F2 V 1)
    (φ ψ : GrassmannFunctional F2 V L)
    (hpoint :
      φ (grassmannLinePointSubtype V L) =
        ψ (grassmannLinePointSubtype V L)) :
    φ = ψ := by
  classical
  have : FiniteDimensional F2 (L : Submodule F2 V) :=
    FiniteDimensional.of_finrank_pos (by
      rw [L.finrank_eq]
      norm_num)
  ext z
  rcases (finrank_eq_one_iff_of_nonzero'
      (grassmannLinePointSubtype V L)
      (grassmannLinePointSubtype_ne_zero V L)).mp L.finrank_eq z with
    ⟨c, hc⟩
  calc
    φ z = φ (c • grassmannLinePointSubtype V L) := by rw [hc]
    _ = c • φ (grassmannLinePointSubtype V L) := by rw [map_smul]
    _ = c • ψ (grassmannLinePointSubtype V L) := by rw [hpoint]
    _ = ψ (c • grassmannLinePointSubtype V L) := by rw [map_smul]
    _ = ψ z := by rw [hc]

namespace PlaneLinePair

variable {V}

/--
For the first sampled line, good incidence plus closeness at its nonzero point identifies the
plane restriction with the global functional restricted to that line.
-/
theorem line₁_restrict_eq_globalRestrict_of_good_close
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (F : V →ₗ[F2] F2) (p : PlaneLinePair V)
    (hgood₁ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₁)
    (hclose₁ : pluralityLineFunction V g p.point₁ = F p.point₁) :
    GrassmannFunctional.restrict p.line₁.2 (f p.plane) =
      GrassmannFunctional.globalRestrict F p.line₁.1 := by
  apply grassmannLineFunctional_eq_of_eq_linePoint V
  have hgood₁' :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane
        (grassmannLineFaceOfNonzeroMem V p.plane p.point₁
          p.point₁_ne_zero p.point₁_mem_plane) := by
    rw [← p.line₁_eq_lineFaceOf_point₁]
    exact hgood₁
  have hpatch_eval :
      pluralityLineFunction V g p.point₁ =
        f p.plane ⟨p.point₁, p.point₁_mem_plane⟩ :=
    pluralityLineFunction_eq_patch_eval_of_good_face V g f p.plane
      p.point₁_ne_zero p.point₁_mem_plane hgood₁'
  change f p.plane ⟨p.point₁, p.point₁_mem_plane⟩ = F p.point₁
  rw [← hpatch_eval, hclose₁]

/--
For the second sampled line, good incidence plus closeness at its nonzero point identifies the
plane restriction with the global functional restricted to that line.
-/
theorem line₂_restrict_eq_globalRestrict_of_good_close
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (F : V →ₗ[F2] F2) (p : PlaneLinePair V)
    (hgood₂ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₂)
    (hclose₂ : pluralityLineFunction V g p.point₂ = F p.point₂) :
    GrassmannFunctional.restrict p.line₂.2 (f p.plane) =
      GrassmannFunctional.globalRestrict F p.line₂.1 := by
  apply grassmannLineFunctional_eq_of_eq_linePoint V
  have hgood₂' :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane
        (grassmannLineFaceOfNonzeroMem V p.plane p.point₂
          p.point₂_ne_zero p.point₂_mem_plane) := by
    rw [← p.line₂_eq_lineFaceOf_point₂]
    exact hgood₂
  have hpatch_eval :
      pluralityLineFunction V g p.point₂ =
        f p.plane ⟨p.point₂, p.point₂_mem_plane⟩ :=
    pluralityLineFunction_eq_patch_eval_of_good_face V g f p.plane
      p.point₂_ne_zero p.point₂_mem_plane hgood₂'
  change f p.plane ⟨p.point₂, p.point₂_mem_plane⟩ = F p.point₂
  rw [← hpatch_eval, hclose₂]

/--
Two good sampled line incidences and two close sampled points explain the entire binary plane by
the global linear functional.
-/
theorem plane_eq_globalRestrict_of_two_good_close
    [FiniteDimensional F2 V]
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (F : V →ₗ[F2] F2) (p : PlaneLinePair V)
    (hgood₁ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₁)
    (hgood₂ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₂)
    (hclose₁ : pluralityLineFunction V g p.point₁ = F p.point₁)
    (hclose₂ : pluralityLineFunction V g p.point₂ = F p.point₂) :
    f p.plane = GrassmannFunctional.globalRestrict F p.plane := by
  exact GrassmannFunctional.eq_globalRestrict_of_eq_on_sup
    p.line₁.2 p.line₂.2
    (grassmannFaceUnder_sup_eq_patch_of_ne p.plane p.line₁ p.line₂ p.distinct)
    (f p.plane) F
    (p.line₁_restrict_eq_globalRestrict_of_good_close f g F hgood₁ hclose₁)
    (p.line₂_restrict_eq_globalRestrict_of_good_close f g F hgood₂ hclose₂)

end PlaneLinePair

end LineFunctional

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
