import UniqueGames.AffinePatch.Basic

/-!
# UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuter

Affine outer instances for the polynomial quotient-patch route.

The quotient-patch family is closed under affine relabelings of the outer label space, but not
under arbitrary permutations.  This file exposes that structural assumption directly.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
A left-regular outer instance whose label constraints are affine automorphisms of `F_q^m`.

The map `edgeAffine u k` sends a label at the common left cloud `u` to the corresponding label at
the right vertex `edgeVertex u k`.
-/
structure AffineLongCodeOuter (q m D : ℕ) [NeZero q] where
  U : Type*
  V : Type*
  uFintype : Fintype U
  vFintype : Fintype V
  edgeVertex : U → Fin D → V
  edgeAffine : U → Fin D → AffineEquivData q m

attribute [instance] AffineLongCodeOuter.uFintype AffineLongCodeOuter.vFintype

namespace AffineLongCodeOuter

variable {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)

/-- Left labels for an affine outer instance. -/
abbrev LeftLabeling :=
  G.U → AffineLabelSpace q m

/-- Right labels for an affine outer instance. -/
abbrev RightLabeling :=
  G.V → AffineLabelSpace q m

/-- Satisfaction indicator for one affine outer edge `(u,k)`. -/
def edgeSatisfied
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (u : G.U) (k : Fin D) : ℝ :=
  if (G.edgeAffine u k).toMap.eval (labU u) = labV (G.edgeVertex u k) then 1 else 0

/-- Uniform satisfied-edge fraction of an affine outer instance. -/
def value
    (labU : G.LeftLabeling) (labV : G.RightLabeling) : ℝ :=
  Probability.avg fun uk : G.U × Fin D => G.edgeSatisfied labU labV uk.1 uk.2

@[simp]
theorem edgeSatisfied_eq_one_of
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    {u : G.U} {k : Fin D}
    (h : (G.edgeAffine u k).toMap.eval (labU u) = labV (G.edgeVertex u k)) :
    G.edgeSatisfied labU labV u k = 1 := by
  simp [edgeSatisfied, h]

@[simp]
theorem edgeSatisfied_eq_zero_of_not
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    {u : G.U} {k : Fin D}
    (h : (G.edgeAffine u k).toMap.eval (labU u) ≠ labV (G.edgeVertex u k)) :
    G.edgeSatisfied labU labV u k = 0 := by
  simp [edgeSatisfied, h]

end AffineLongCodeOuter

/-- Satisfaction indicator for one affine outer edge `(u,k)`. -/
abbrev affineOuterEdgeSatisfied
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (u : G.U) (k : Fin D) : ℝ :=
  G.edgeSatisfied labU labV u k

/-- Uniform satisfied-edge fraction of an affine outer instance. -/
abbrev affineOuterValue
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) : ℝ :=
  G.value labU labV

end

end UniqueGames.ConstantRegime
