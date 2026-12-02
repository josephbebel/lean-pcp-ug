import PCP.HPS.SatReduction
import PCP.DHK.ReedMuller.GridInterpolation

/-!
# Low-degree extension of an assignment

This file encodes a finite assignment (for example a satisfying assignment of the
`QSystem` produced by `PCP.Circuit.toQSystem`) as a bounded-total-degree multivariate
polynomial that recovers the assignment's values at the points of an explicit
injective embedding of positions into a low-dimensional grid.  This is the standard
low-degree extension of a proof (Reed–Muller arithmetization) used across the PCP
literature.

It combines two results:

* `PCP.Circuit.toQSystem`/`PCP.Circuit.toQSystem_fullySat_iff_satisfiable`: the
  Håstad–Phillips–Safra circuit-to-quadratic-equations reduction, giving a
  `QSystem p (2 * C.m) C.numEqs` that is fully satisfiable iff the circuit `C` is
  satisfiable.
* `PCP.DHK.ReedMuller.LDE.gridInterpolation`/`eval_gridInterpolation`/
  `totalDegree_gridInterpolation_le`: finite-grid Lagrange interpolation: given values
  on every point of an `m`-dimensional grid `H^m`, it produces a polynomial of total degree
  `≤ m * (H.card - 1)` matching those values exactly.

`gridInterpolation` needs a value on every grid point, while an assignment is a
vector indexed by `Fin N`.  The file provides:

* `exists_gridEmbedding`/`gridEmbeddingOfCardLe`: given `N ≤ H.card ^ m`, an
  injective embedding `Fin N ↪ (Fin m → H)` of positions into grid points.
* `lowDegreeExtensionOfAssignment`: given such an embedding `E` and an assignment
  `a : Fin N → K`, the polynomial obtained by extending `a` along `E` (value `0`
  off the image) and interpolating.
* `eval_lowDegreeExtensionOfAssignment`/`totalDegree_lowDegreeExtensionOfAssignment_le`:
  the polynomial recovers `a` exactly at the designated points, and its total degree is
  at most `m * (H.card - 1)`.

Finally, `exists_lowDegreePolynomial_of_circuit_satisfiable` combines this with
`toQSystem_fullySat_iff_satisfiable`: if a circuit is satisfiable, there is a bounded-degree
polynomial encoding a satisfying `QSystem` assignment at the designated grid points.

No particular paper's restriction map (to a plane, an affine manifold, ...) is part of
this file.
-/

namespace PCP

open scoped BigOperators
open MvPolynomial

noncomputable section

section GenericLDE

variable {K : Type*} [Field K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
/-- Existence of a grid embedding.  If `Fin N` fits inside the `m`-dimensional grid
`H ^ m` (as a cardinality bound), there is an injective embedding of positions
`Fin N` into grid points `Fin m → H`. -/
theorem exists_gridEmbedding (H : Finset K) (m N : ℕ) (hN : N ≤ H.card ^ m) :
    Nonempty (Fin N ↪ (Fin m → H)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_pi_const, Fintype.card_coe] using hN

/-- A chosen witness of `exists_gridEmbedding`: an injective embedding of
positions `Fin N` into grid points `Fin m → H`, given `N ≤ H.card ^ m`. -/
def gridEmbeddingOfCardLe (H : Finset K) (m N : ℕ) (hN : N ≤ H.card ^ m) :
    Fin N ↪ (Fin m → H) :=
  (exists_gridEmbedding H m N hN).some

/-- **Low-degree extension of an assignment.**  Given a grid `H`, a dimension `m`, an
injective embedding `E` of `N` positions into grid points, and an assignment
`a : Fin N → K`, produce the bounded-total-degree multivariate polynomial that agrees
with `a` at every designated position `E i` (Reed-Muller-style arithmetization of a
proof/assignment).  Grid points outside the image of `E` are filled in with the junk
value `0` before interpolating; the interpolation itself is exact on the whole grid, so
in particular exact at every `E i`. -/
def lowDegreeExtensionOfAssignment (H : Finset K) (m N : ℕ) (E : Fin N ↪ (Fin m → H))
    (a : Fin N → K) : MvPolynomial (Fin m) K :=
  DHK.ReedMuller.LDE.gridInterpolation H (Function.extend (⇑E) a (fun _ => 0))

/-- The low-degree extension recovers the assignment `a` exactly at every designated
grid point `E i`. -/
theorem eval_lowDegreeExtensionOfAssignment (H : Finset K) (m N : ℕ)
    (E : Fin N ↪ (Fin m → H)) (a : Fin N → K) (i : Fin N) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i))
      (lowDegreeExtensionOfAssignment H m N E a) = a i := by
  unfold lowDegreeExtensionOfAssignment
  rw [DHK.ReedMuller.LDE.eval_gridInterpolation]
  exact E.injective.extend_apply a (fun _ => 0) i

/-- The low-degree extension has total degree at most `m * (H.card - 1)`, exactly the
bound `gridInterpolation` provides. -/
theorem totalDegree_lowDegreeExtensionOfAssignment_le (H : Finset K) (m N : ℕ)
    (E : Fin N ↪ (Fin m → H)) (a : Fin N → K) :
    (lowDegreeExtensionOfAssignment H m N E a).totalDegree ≤ m * (H.card - 1) :=
  DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H _

end GenericLDE

/-! ## Composition with the circuit-to-`QSystem` reduction -/

section CircuitArithmetization

variable {p n : ℕ} [Fact p.Prime]

/-- Arithmetization of a satisfiable circuit.  If a circuit `C` is satisfiable and
`2 * C.m ≤ H.card ^ m`, there are an injective embedding `E` of the variables of
`C.toQSystem` into the grid `H ^ m`, a fully satisfying assignment `a` of `C.toQSystem`, and a
polynomial `Q` of total degree `≤ m * (H.card - 1)` with `Q (E i) = a i` for every variable
`i`. -/
theorem exists_lowDegreePolynomial_of_circuit_satisfiable (C : Circuit n)
    (hsat : C.Satisfiable) (H : Finset (ZMod p)) (m : ℕ) (hgrid : 2 * C.m ≤ H.card ^ m) :
    ∃ (E : Fin (2 * C.m) ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (a : Fin (2 * C.m) → ZMod p),
      (C.toQSystem (p := p)).fullySat a ∧
      Q.totalDegree ≤ m * (H.card - 1) ∧
      ∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q = a i := by
  obtain ⟨a, ha⟩ := (C.toQSystem_fullySat_iff_satisfiable (p := p)).mpr hsat
  refine ⟨gridEmbeddingOfCardLe H m (2 * C.m) hgrid,
    lowDegreeExtensionOfAssignment H m (2 * C.m) (gridEmbeddingOfCardLe H m (2 * C.m) hgrid) a,
    a, ha, ?_, ?_⟩
  · exact totalDegree_lowDegreeExtensionOfAssignment_le H m (2 * C.m) _ a
  · intro i
    exact eval_lowDegreeExtensionOfAssignment H m (2 * C.m) _ a i

end CircuitArithmetization

end

end PCP
