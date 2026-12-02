import UniqueGames.DKKMS.AgreementTest.Assignment

/-!
# Agreement of a Grassmann table with a global linear function

This file defines `globalAgreement F g`, the fraction of `ℓ`-spaces on which an assignment `F`
agrees with a global linear function `g`. In the formalization of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS) it is used by the agreement lemma for small intersections (derived from Khot–Minzer–Safra,
*On Independent Sets, 2-to-2 Games and Grassmann Graphs*, Theorem D.1), by the counterexamples of
Sections 3.1–3.2, and by the list-decoding bounds.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

open Boolean Grassmann
open Classical in
/-- The fraction of `ell`-spaces on which `F` agrees with a global linear
function `g`. -/
def globalAgreement [Finite V] {ell : ℕ} (F : Assignment ell V)
    (g : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun L : GrVertex ell V =>
    if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0

end UniqueGames.DKKMS
