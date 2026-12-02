import Grassmann.Affine.Gluing.ExactPoint

/-!
# Exact low-degree gluing from local degree bounds

The exact (zero-error) low-degree case of the Raz–Safra / Moshkovitz–Raz agreement argument.
`Grassmann.Affine.Gluing.ExactPoint` shows that the glued point function has degree `≤ d` once every
`(d+1)`-cube lies in some flat on which the local alternating cube sum vanishes. This file defines
the local degree condition `LocalFunction.CarrierDegreeLE` (vanishing of every `(d+1)`-st finite
difference whose cube lies in the flat) and the covering condition `CubeCover`, and derives
`degreeLE_gluedPointValue_of_local_degreeLE`: exact adjacent agreement, local degree `≤ d` and
the cube cover give a glued function of degree `≤ d`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {h d : ℕ}

/-- The flat `S` contains every vertex `x + ∑_{i : bits i} dirs i` of the cube spanned by `dirs`
at `x`. -/
def CoversCube (S : CarrierAffFlat K V h) {r : ℕ}
    (x : V) (dirs : Fin r → V) : Prop :=
  ∀ bits : Fin r → Bool, FiniteDifference.cubePoint x dirs bits ∈ S.carrier

/-- Every `(d+1)`-cube in `V` is contained in some `h`-flat. -/
def CubeCover (h d : ℕ) : Prop :=
  ∀ (x : V) (dirs : Fin (d + 1) → V),
    ∃ S : CarrierAffFlat K V h, CoversCube S x dirs

namespace LocalFunction

/--
Local finite-difference degree `≤ d`: the alternating sum of the local function over every
`(d+1)`-cube whose vertices lie in its flat is zero.
-/
def CarrierDegreeLE {S : CarrierAffFlat K V h} (d : ℕ) (A : LocalFunction S) :
    Prop :=
  ∀ (x : V) (dirs : Fin (d + 1) → V)
    (hverts : CoversCube S x dirs),
      carrierAlternatingCubeSum S A x dirs hverts = 0

end LocalFunction

variable [FiniteDimensional K V]

/--
Exact low-degree gluing. If flats with adjacent directions agree at common points
(`PointAdjacentAgreement`), each local function has local degree `≤ d`
(`LocalFunction.CarrierDegreeLE`), and every `(d+1)`-cube lies in some `h`-flat, then the glued
function `gluedPointValue P` has finite-difference degree `≤ d`.
-/
theorem degreeLE_gluedPointValue_of_local_degreeLE
    [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P)
    (hlocal :
      ∀ S : CarrierAffFlat K V h, LocalFunction.CarrierDegreeLE d (P S))
    (hcover : CubeCover (K := K) (V := V) h d) :
    FiniteDifference.DegreeLE d (gluedPointValue P) := by
  apply degreeLE_gluedPointValue_of_local_cube_sums P hagree
  intro x dirs
  rcases hcover x dirs with ⟨S, hverts⟩
  exact ⟨S, hverts, hlocal S x dirs hverts⟩

end CarrierAffFlat

end

end Grassmann.Affine
