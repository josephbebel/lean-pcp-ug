import Grassmann.Affine.Cocycle.Basic

/-!
# Exact integration of additive derivative cocycles

The exact algebraic integration step of the finite-difference Reed–Muller induction. An exact
additive cocycle, `Q (h + k) x = Q h (x + k) + Q k x` for all `h k x`, is the derivative family of
its potential `P x = Q x 0`: `P (x + h) - P x = Q h x`. Consequently, if each `Q h` has
finite-difference degree at most `d`, then `P` has finite-difference degree at most `d + 1`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- `Q` satisfies the additive cocycle law `Q (h + k) x = Q h (x + k) + Q k x` for all `h k x`. -/
def DerivativeCocycleExact [Add V] [Add K] (Q : V → V → K) : Prop :=
  ∀ h k x : V, Q (h + k) x = Q h (x + k) + Q k x

/-- The potential `P x = Q x 0` of a candidate derivative family. -/
def cocyclePotential [Zero V] (Q : V → V → K) (x : V) : K :=
  Q x 0

/-- An exact cocycle is the derivative family of its potential: `P (x + h) - P x = Q h x`. -/
theorem additiveDerivative_cocyclePotential
    [AddCommGroup V] [AddCommGroup K]
    {Q : V → V → K} (hQ : DerivativeCocycleExact Q)
    (h x : V) :
    additiveDerivative (cocyclePotential Q) h x = Q h x := by
  have hcocycle := hQ h x 0
  unfold additiveDerivative cocyclePotential
  calc
    Q (x + h) 0 - Q x 0 = Q (h + x) 0 - Q x 0 := by rw [add_comm x h]
    _ = (Q h (0 + x) + Q x 0) - Q x 0 := by rw [hcocycle]
    _ = Q h x := by
      simp

/--
If every additive derivative of a function has degree at most `d`, then the
function has degree at most `d+1`.
-/
theorem degreeLE_succ_of_forall_additiveDerivative_degreeLE
    [AddCommMonoid V] [Ring K]
    {f : V → K}
    (hderiv : ∀ h : V, DegreeLE d (additiveDerivative f h)) :
    DegreeLE (d + 1) f := by
  intro x dirs
  have hlast :
      alternatingCubeSum f x
          (Fin.snoc (α := fun _ => V) (Fin.init dirs) (dirs (Fin.last (d + 1)))) =
        0 := by
    rw [alternatingCubeSum_snoc_eq_additiveDerivative]
    exact hderiv (dirs (Fin.last (d + 1))) x (Fin.init dirs)
  simpa [Fin.snoc_init_self dirs] using hlast

/--
If `Q` is an exact cocycle and every `Q h` has finite-difference degree `≤ d`, then the potential
`x ↦ Q x 0` has degree `≤ d + 1`.
-/
theorem degreeLE_cocyclePotential_of_derivativeCocycleExact
    [AddCommGroup V] [Ring K]
    {Q : V → V → K} (hQ : DerivativeCocycleExact Q)
    (hdeg : ∀ h : V, DegreeLE d (Q h)) :
    DegreeLE (d + 1) (cocyclePotential Q) := by
  apply degreeLE_succ_of_forall_additiveDerivative_degreeLE
  intro h
  exact degreeLE_of_eq
    (f := additiveDerivative (cocyclePotential Q) h)
    (g := Q h)
    (fun x => additiveDerivative_cocyclePotential hQ h x)
    (hdeg h)

end FiniteDifference

end

end Grassmann.Affine
