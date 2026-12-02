import PCP.DinurReingold.FiberPower.Basic
import PCP.DinurReingold.MGG.Lift

/-!
# The `ZMod 5`-lift of the Margulis–Gabber–Galil graph as a `PermPresentation`

This file presents the `ZMod 5`-lift of the Margulis–Gabber–Galil (MGG) graph, built in
`PCP.DinurReingold.MGG.Lift`, through the abstract permutation-presentation interface
`FiberSeparatedPower.PermPresentation`, which is the hypothesis of
`PCP.DinurReingold.FiberSeparatedPower.exists_fiber_separated_power`.

The eight neighbour maps `nbr i : LVtx m → LVtx m` (formula (3.1)) are shown to be
bijections of `LVtx m`: `nbr i` and `nbr (lbl i)` are two-sided inverses of
each other, by the symmetry lemma `nbr_lbl_nbr` applied both to `i` and to `lbl i`
(using `lbl_lbl : lbl (lbl i) = i`). Combining these bijections with the
facts about `lbl` (an involution pairing the eight labels into four
inverse pairs, none self-paired) instantiates `PermPresentation (LVtx m) (Fin 8)`.

## Main declarations

* `nbrPerm i : Equiv.Perm (LVtx m)` — the `i`-th neighbour map as a permutation.
* `nbrPerm_lbl` — `nbrPerm (lbl i) = (nbrPerm i)⁻¹`, the permutation-level form of
  `nbr_lbl_nbr`.
* `mggPermPresentation` — the resulting `PermPresentation (LVtx m) (Fin 8)`.
-/

namespace PCP.DinurReingold
section
namespace MGGLift

noncomputable section

variable {m : ℕ}

/-- The `i`-th neighbour map of the MGG/`ZMod 5`-lift (3.1), as a permutation of
`LVtx m`. Its inverse is the neighbour map along the paired (inverse) label `lbl i`,
by `nbr_lbl_nbr`. -/
def nbrPerm (i : Fin 8) : Equiv.Perm (LVtx m) where
  toFun := nbr i
  invFun := nbr (lbl i)
  left_inv v := nbr_lbl_nbr i v
  right_inv v := by
    have h := nbr_lbl_nbr (lbl i) v
    rwa [lbl_lbl] at h

@[simp] theorem nbrPerm_apply (i : Fin 8) (v : LVtx m) : nbrPerm i v = nbr i v := rfl

/-- **`U_inv` for the MGG generators.** Applying the paired (inverse) label gives the
inverse permutation: `nbrPerm (lbl i) = (nbrPerm i)⁻¹`. This is the permutation-level
repackaging of the symmetry lemma `nbr_lbl_nbr`. -/
theorem nbrPerm_lbl (i : Fin 8) :
    nbrPerm (lbl i) = (nbrPerm i : Equiv.Perm (LVtx m))⁻¹ := by
  apply Equiv.ext
  intro v
  show nbr (lbl i) v = (nbrPerm i)⁻¹ v
  rfl

/-- **The MGG/`ZMod 5`-lift as a `PermPresentation`.** The eight labels `Fin 8`, the
label-involution `lbl` (pairing `0↔2, 1↔3, 4↔6, 5↔7`, none self-paired), and the
neighbour permutations `nbrPerm`, which satisfy `nbrPerm (lbl i) = (nbrPerm i)⁻¹`, form the
hypothesis of `FiberSeparatedPower.exists_fiber_separated_power`. -/
def mggPermPresentation (m : ℕ) :
    FiberSeparatedPower.PermPresentation (LVtx m) (Fin 8) where
  inv := lbl
  inv_involutive := lbl_involutive
  inv_ne_self := by decide
  U := nbrPerm
  U_inv := nbrPerm_lbl

end

end MGGLift
end
end PCP.DinurReingold
