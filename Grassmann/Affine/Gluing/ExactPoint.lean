import Grassmann.Affine.Gluing.ExactAffine
import Grassmann.Affine.FiniteDifference.Degree

/-!
# Exact pointwise gluing for arbitrary local functions

The pointwise part of the exact gluing argument of `Grassmann.Affine.Gluing.ExactAffine`, for
arbitrary (not necessarily affine) functions on the `h`-flats. If any two flats through a common
point with adjacent directions agree at that point (`PointAdjacentAgreement`), then all flats
through a point agree there, which defines a glued point function `gluedPointValue`.

The main theorem, `degreeLE_gluedPointValue_of_local_cube_sums`, is the exact low-degree gluing
statement: if moreover every `(d + 1)`-cube lies in some flat on which the alternating sum of the
local function over that cube is zero, the glued function has finite-difference degree at most
`d` (`FiniteDifference.DegreeLE`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {h : ℕ}

/-- A `K`-valued function on the points of the affine flat `S`. -/
abbrev LocalFunction (S : CarrierAffFlat K V h) : Type _ :=
  S.PointSet → K

namespace LocalFunction

/-- Evaluation of a local function at an ambient point `x ∈ S`. -/
def evalAt {S : CarrierAffFlat K V h} (A : LocalFunction S)
    (x : V) (hx : x ∈ S.carrier) : K :=
  A ⟨x, hx⟩

theorem evalAt_proof_irrel {S : CarrierAffFlat K V h} (A : LocalFunction S)
    {x : V} (hx hx' : x ∈ S.carrier) :
    evalAt A x hx = evalAt A x hx' := by
  unfold evalAt
  congr

end LocalFunction

/-- Exact adjacent point agreement for a family `P` of local functions: whenever two `h`-flats
contain a common point `x` and their directions are adjacent in the Grassmann graph, their
functions agree at `x`. -/
def PointAdjacentAgreement
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S) : Prop :=
  ∀ (S T : CarrierAffFlat K V h) (x : V)
    (hxS : x ∈ S.carrier) (hxT : x ∈ T.carrier),
      LinFlat.Adjacent S.dir T.dir →
        LocalFunction.evalAt (P S) x hxS = LocalFunction.evalAt (P T) x hxT

/--
Along a walk in the Grassmann graph from `A` to `B`, exact adjacent point agreement gives equal
values at `x` on the flats `x + A` and `x + B`.
-/
theorem pointEval_throughFlat_eq_of_walk
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P) (x : V)
    {A B : LinFlat K V h}
    (walk : FiniteGraph.Walk (fun W Z : LinFlat K V h => LinFlat.Adjacent W Z) A B) :
    LocalFunction.evalAt (P (throughFlat x A)) x (mem_throughFlat_self x A) =
      LocalFunction.evalAt (P (throughFlat x B)) x (mem_throughFlat_self x B) := by
  induction walk with
  | nil A =>
      rfl
  | cons hAB rest ih =>
      exact (hagree (throughFlat x _) (throughFlat x _) x
        (mem_throughFlat_self x _) (mem_throughFlat_self x _) hAB).trans ih

variable [FiniteDimensional K V]

/--
Under exact adjacent point agreement, all `h`-flats through a point assign it the same value.
-/
theorem pointEval_eq_of_common_point
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P)
    {S T : CarrierAffFlat K V h} {x : V}
    (hxS : x ∈ S.carrier) (hxT : x ∈ T.carrier) :
    LocalFunction.evalAt (P S) x hxS = LocalFunction.evalAt (P T) x hxT := by
  classical
  have hSval :
      LocalFunction.evalAt (P S) x hxS =
        LocalFunction.evalAt (P (throughFlat x S.dir)) x (mem_throughFlat_self x S.dir) := by
    cases S with
    | mk W c =>
        dsimp [carrier, throughFlat, dir, coset] at hxS ⊢
        subst c
        rfl
  have hTval :
      LocalFunction.evalAt (P T) x hxT =
        LocalFunction.evalAt (P (throughFlat x T.dir)) x (mem_throughFlat_self x T.dir) := by
    cases T with
    | mk W c =>
        dsimp [carrier, throughFlat, dir, coset] at hxT ⊢
        subst c
        rfl
  calc
    LocalFunction.evalAt (P S) x hxS =
        LocalFunction.evalAt (P (throughFlat x S.dir)) x (mem_throughFlat_self x S.dir) :=
      hSval
    _ = LocalFunction.evalAt (P (throughFlat x _)) x (mem_throughFlat_self x _) :=
      pointEval_throughFlat_eq_of_walk P hagree x
        (LinFlat.walk_connected_adjacent _ _)
    _ = LocalFunction.evalAt (P T) x hxT :=
      hTval.symm

/-- The glued point function: the value at `x` of the local function on `arbitraryThrough x`.
Under `PointAdjacentAgreement` it does not depend on the choice (`gluedPointValue_eq_evalAt`). -/
def gluedPointValue [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S) (x : V) : K :=
  LocalFunction.evalAt (P (arbitraryThrough (K := K) (V := V) (h := h) x).1) x
    (arbitraryThrough (K := K) (V := V) (h := h) x).2

theorem gluedPointValue_eq_evalAt [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P)
    {S : CarrierAffFlat K V h} {x : V} (hx : x ∈ S.carrier) :
    gluedPointValue P x = LocalFunction.evalAt (P S) x hx := by
  exact pointEval_eq_of_common_point P hagree
    (arbitraryThrough (K := K) (V := V) (h := h) x).2 hx

namespace LocalFunction

/--
The alternating sum `∑ (-1)^(number of false bits) A(cube vertex)` of a local function over a
cube whose vertices all lie in its flat.
-/
def carrierAlternatingCubeSum {r : ℕ} (S : CarrierAffFlat K V h)
    (A : LocalFunction S) (x : V) (dirs : Fin r → V)
    (hverts : ∀ bits : Fin r → Bool,
      FiniteDifference.cubePoint x dirs bits ∈ S.carrier) : K :=
  ∑ bits : Fin r → Bool,
    (-1 : K) ^ FiniteDifference.falseCount bits *
      A ⟨FiniteDifference.cubePoint x dirs bits, hverts bits⟩

end LocalFunction

/--
The alternating cube sum of the glued function equals the local alternating sum on any flat
containing all vertices of the cube.
-/
theorem alternatingCubeSum_gluedPointValue_eq_carrier
    [Nonempty (LinFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P)
    {r : ℕ} {S : CarrierAffFlat K V h} {x : V} {dirs : Fin r → V}
    (hverts : ∀ bits : Fin r → Bool,
      FiniteDifference.cubePoint x dirs bits ∈ S.carrier) :
    FiniteDifference.alternatingCubeSum (gluedPointValue P) x dirs =
      LocalFunction.carrierAlternatingCubeSum S (P S) x dirs hverts := by
  unfold FiniteDifference.alternatingCubeSum LocalFunction.carrierAlternatingCubeSum
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [gluedPointValue_eq_evalAt P hagree (hverts bits)]
  rfl

/--
Exact low-degree gluing in finite-difference form. Under exact adjacent point agreement, if every
`(d + 1)`-cube lies in some flat on which the local alternating cube sum is zero, the glued
function has finite-difference degree at most `d`.
-/
theorem degreeLE_gluedPointValue_of_local_cube_sums
    [Nonempty (LinFlat K V h)]
    {d : ℕ}
    (P : ∀ S : CarrierAffFlat K V h, LocalFunction S)
    (hagree : PointAdjacentAgreement P)
    (hcover :
      ∀ (x : V) (dirs : Fin (d + 1) → V),
        ∃ S : CarrierAffFlat K V h,
          ∃ hverts : ∀ bits : Fin (d + 1) → Bool,
            FiniteDifference.cubePoint x dirs bits ∈ S.carrier,
            LocalFunction.carrierAlternatingCubeSum S (P S) x dirs hverts = 0) :
    FiniteDifference.DegreeLE d (gluedPointValue P) := by
  intro x dirs
  rcases hcover x dirs with ⟨S, hverts, hzero⟩
  rw [alternatingCubeSum_gluedPointValue_eq_carrier P hagree hverts]
  exact hzero

end CarrierAffFlat

end

end Grassmann.Affine
