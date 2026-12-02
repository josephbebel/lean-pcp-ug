import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.BLRPointF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairF2

/-!
# Binary points on plane-line pairs

This file attaches concrete nonzero vectors to the two lines in a binary `PlaneLinePair`.
Over `F₂`, a one-dimensional subspace has exactly one nonzero vector; the choice made here is
noncomputable but canonical enough for the planar BLR endpoint.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section LinePoints

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairPoints : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairPoints : NeZero 2 :=
  ⟨by decide⟩

/-- A nonzero subtype vector on a binary Grassmann line. -/
noncomputable def grassmannLinePointSubtype
    (L : GrassmannSubspace F2 V 1) : (L : Submodule F2 V) := by
  classical
  have : Nontrivial (L : Submodule F2 V) := by
    exact Module.nontrivial_of_finrank_pos (R := F2) (M := (L : Submodule F2 V)) (by
      rw [L.finrank_eq]
      norm_num)
  exact Classical.choose (exists_ne (0 : (L : Submodule F2 V)))

/-- The chosen nonzero vector on a binary Grassmann line. -/
noncomputable def grassmannLinePoint
    (L : GrassmannSubspace F2 V 1) : V :=
  grassmannLinePointSubtype V L

theorem grassmannLinePointSubtype_ne_zero
    (L : GrassmannSubspace F2 V 1) :
    grassmannLinePointSubtype V L ≠ 0 := by
  classical
  unfold grassmannLinePointSubtype
  have : Nontrivial (L : Submodule F2 V) := by
    exact Module.nontrivial_of_finrank_pos (R := F2) (M := (L : Submodule F2 V)) (by
      rw [L.finrank_eq]
      norm_num)
  exact Classical.choose_spec (exists_ne (0 : (L : Submodule F2 V)))

theorem grassmannLinePoint_ne_zero
    (L : GrassmannSubspace F2 V 1) :
    grassmannLinePoint V L ≠ 0 := by
  intro h
  exact grassmannLinePointSubtype_ne_zero V L (by
    ext
    exact h)

theorem grassmannLinePoint_mem
    (L : GrassmannSubspace F2 V 1) :
    grassmannLinePoint V L ∈ (L : Submodule F2 V) :=
  (grassmannLinePointSubtype V L).2

/-- A one-dimensional binary Grassmann subspace containing a nonzero vector is its span line. -/
theorem grassmannSubspace_one_eq_lineOfNonzero_of_mem
    (L : GrassmannSubspace F2 V 1) {x : V} (hx : x ≠ 0)
    (hxL : x ∈ (L : Submodule F2 V)) :
    L = grassmannLineOfNonzero V x hx := by
  classical
  have : FiniteDimensional F2 (L : Submodule F2 V) :=
    FiniteDimensional.of_finrank_pos (by
      rw [L.finrank_eq]
      norm_num)
  apply GrassmannSubspace.ext
  have hspan_le : Submodule.span F2 ({x} : Set V) ≤ (L : Submodule F2 V) := by
    exact Submodule.span_le.mpr (by
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hxL)
  have hspan_eq :
      Submodule.span F2 ({x} : Set V) = (L : Submodule F2 V) := by
    exact Submodule.eq_of_le_of_finrank_eq hspan_le (by
      rw [L.finrank_eq, finrank_span_singleton hx])
  change (L : Submodule F2 V) =
    (Projectivization.mk F2 x hx).submodule
  rw [Projectivization.submodule_mk]
  exact hspan_eq.symm

theorem eq_of_add_eq_zero_F2 {x y : V} (hxy : x + y = 0) :
    x = y := by
  calc
    x = x + 0 := by simp
    _ = x + (y + y) := by rw [f2_add_self_eq_zero V y]
    _ = (x + y) + y := by abel
    _ = y := by simp [hxy]

namespace PlaneLinePair

variable {V}

/-- The nonzero vector attached to the first line of a binary plane-line pair. -/
noncomputable def point₁ (p : PlaneLinePair V) : V :=
  grassmannLinePoint V p.line₁.1

/-- The nonzero vector attached to the second line of a binary plane-line pair. -/
noncomputable def point₂ (p : PlaneLinePair V) : V :=
  grassmannLinePoint V p.line₂.1

theorem point₁_ne_zero (p : PlaneLinePair V) :
    p.point₁ ≠ 0 :=
  grassmannLinePoint_ne_zero V p.line₁.1

theorem point₂_ne_zero (p : PlaneLinePair V) :
    p.point₂ ≠ 0 :=
  grassmannLinePoint_ne_zero V p.line₂.1

theorem point₁_mem_line (p : PlaneLinePair V) :
    p.point₁ ∈ (p.line₁.1 : Submodule F2 V) :=
  grassmannLinePoint_mem V p.line₁.1

theorem point₂_mem_line (p : PlaneLinePair V) :
    p.point₂ ∈ (p.line₂.1 : Submodule F2 V) :=
  grassmannLinePoint_mem V p.line₂.1

theorem point₁_mem_plane (p : PlaneLinePair V) :
    p.point₁ ∈ (p.plane : Submodule F2 V) :=
  p.line₁.2 p.point₁_mem_line

theorem point₂_mem_plane (p : PlaneLinePair V) :
    p.point₂ ∈ (p.plane : Submodule F2 V) :=
  p.line₂.2 p.point₂_mem_line

theorem point₁_add_point₂_mem_plane (p : PlaneLinePair V) :
    p.point₁ + p.point₂ ∈ (p.plane : Submodule F2 V) :=
  (p.plane : Submodule F2 V).add_mem p.point₁_mem_plane p.point₂_mem_plane

/-- Distinct lines in a binary plane-line pair have nonzero sum of their chosen points. -/
theorem point₁_add_point₂_ne_zero (p : PlaneLinePair V) :
    p.point₁ + p.point₂ ≠ 0 := by
  intro hsum
  have hpoints : p.point₁ = p.point₂ := eq_of_add_eq_zero_F2 V hsum
  have hline₁ :
      p.line₁.1 = grassmannLineOfNonzero V p.point₁ p.point₁_ne_zero :=
    grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₁.1
      p.point₁_ne_zero p.point₁_mem_line
  have hline₂ :
      p.line₂.1 = grassmannLineOfNonzero V p.point₁ p.point₁_ne_zero := by
    exact grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₂.1
      p.point₁_ne_zero (by
        simpa [hpoints] using p.point₂_mem_line)
  have hfaces : p.line₁ = p.line₂ := by
    apply Subtype.ext
    rw [hline₁, hline₂]
  exact p.distinct hfaces

/-- The first sampled line is the span of its chosen point. -/
theorem line₁_eq_lineFaceOf_point₁ (p : PlaneLinePair V) :
    p.line₁ =
      grassmannLineFaceOfNonzeroMem V p.plane p.point₁
        p.point₁_ne_zero p.point₁_mem_plane := by
  apply Subtype.ext
  exact grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₁.1
    p.point₁_ne_zero p.point₁_mem_line

/-- The second sampled line is the span of its chosen point. -/
theorem line₂_eq_lineFaceOf_point₂ (p : PlaneLinePair V) :
    p.line₂ =
      grassmannLineFaceOfNonzeroMem V p.plane p.point₂
        p.point₂_ne_zero p.point₂_mem_plane := by
  apply Subtype.ext
  exact grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₂.1
    p.point₂_ne_zero p.point₂_mem_line

/-- The span line of `point₁ + point₂`, as a face of the underlying plane. -/
noncomputable def sumLineFace (p : PlaneLinePair V) :
    GrassmannFaceUnder F2 V (r := 1) p.plane :=
  grassmannLineFaceOfNonzeroMem V p.plane (p.point₁ + p.point₂)
    p.point₁_add_point₂_ne_zero p.point₁_add_point₂_mem_plane

/--
Good incidence on the two sampled lines and on their sum line gives the concrete BLR equation
for the two sampled nonzero points of a binary `PlaneLinePair`.
-/
theorem blr_of_good_faces
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ L : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V L)
    (p : PlaneLinePair V)
    (hgood₁ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₁)
    (hgood₂ :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.line₂)
    (hgood_sum :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.sumLineFace) :
    pluralityLineFunction V g p.point₁ + pluralityLineFunction V g p.point₂ =
      pluralityLineFunction V g (p.point₁ + p.point₂) := by
  have hgood₁' :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane
        (grassmannLineFaceOfNonzeroMem V p.plane p.point₁
          p.point₁_ne_zero p.point₁_mem_plane) := by
    rw [← p.line₁_eq_lineFaceOf_point₁]
    exact hgood₁
  have hgood₂' :
      grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane
        (grassmannLineFaceOfNonzeroMem V p.plane p.point₂
          p.point₂_ne_zero p.point₂_mem_plane) := by
    rw [← p.line₂_eq_lineFaceOf_point₂]
    exact hgood₂
  exact blr_point_of_three_good_line_faces_concrete V f g p.plane
    p.point₁_ne_zero p.point₂_ne_zero p.point₁_add_point₂_ne_zero
    p.point₁_mem_plane p.point₂_mem_plane p.point₁_add_point₂_mem_plane
    hgood₁' hgood₂' hgood_sum

end PlaneLinePair

end LinePoints

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
