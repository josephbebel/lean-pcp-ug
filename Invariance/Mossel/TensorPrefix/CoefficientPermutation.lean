import Invariance.Mossel.Smoothing.Bonami
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Coefficient models under coordinate permutations

If a function `f` on a finite product space is precomposed with a permutation `π` of the
coordinates, its multilinear expansion (in complete orthonormal bases matched along `π`) is the
expansion of `f` with coordinates permuted by `π.symm`. In particular the influence of
coordinate `0` of the permuted function is the influence of coordinate `π.symm 0` of `f`, which
lets a statement about the first coordinate be applied to any coordinate.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
If the bases of `Eperm` at coordinate `i` are those of `Eorig` at `π.symm i`, the coefficient
model of `f ∘ π` (expanded in `Eperm`) is the coefficient model of `f` (expanded in `Eorig`)
with coordinates permuted by `π.symm`.
-/
theorem prefixCoefficientModel_permutedEndpoint_eq_permuteCoords_symm
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    prefixCoefficientModel Eperm (n + 1)
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          f (tensorPrefixPermEquiv (X := Ω) (n := n + 1) π x))
      =
    (prefixCoefficientModel Eorig (n + 1) f).permuteCoords π.symm := by
  let Q := prefixCoefficientModel Eorig (n + 1) f
  let e := tensorPrefixPermEquiv (X := Ω) (n := n + 1) π
  have hbasis' :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (sequenceEnsemble Eperm i).basis a x =
          (sequenceEnsemble Eorig (π.symm i)).basis a x := by
    intro i a x
    exact hbasis i a x
  have heval :
      ((Q.permuteCoords π.symm).tensorPrefixEval Pperm (sequenceEnsemble Eperm))
        =
      fun y : NonemptyTensorPowerType Ω (n + 1) => f (e y) := by
    funext y
    let x : NonemptyTensorPowerType Ω (n + 1) := e y
    have hy :
        tensorPrefixPermEquiv (X := Ω) (n := n + 1) π.symm x = y := by
      apply (nonemptyTensorPowerFinEquiv Ω (n + 1)).injective
      funext i
      simp [x, e, tensorPrefixPermEquiv]
    have htransport :=
      Q.tensorPrefixEval_permuteCoords
        Pperm Porig (sequenceEnsemble Eperm) (sequenceEnsemble Eorig)
        π.symm hbasis' x
    calc
      (Q.permuteCoords π.symm).tensorPrefixEval Pperm (sequenceEnsemble Eperm) y
          =
        (Q.permuteCoords π.symm).tensorPrefixEval Pperm (sequenceEnsemble Eperm)
          (tensorPrefixPermEquiv (X := Ω) (n := n + 1) π.symm x) := by
          rw [hy]
      _ = Q.tensorPrefixEval Porig (sequenceEnsemble Eorig) x := htransport
      _ = f x := by
          exact congrFun
            (tensorPrefixEval_prefixCoefficientModel Eorig (n + 1) f) x
      _ = f (e y) := rfl
  rw [← heval]
  exact prefixCoefficientModel_tensorPrefixEval_eq
    Pperm Eperm (n + 1) (Q.permuteCoords π.symm)

/--
Under the hypotheses of `prefixCoefficientModel_permutedEndpoint_eq_permuteCoords_symm`, the
influence of coordinate `0` on `f ∘ π` equals the influence of coordinate `π.symm 0` on `f`.
-/
theorem influence_prefixCoefficientModel_permutedEndpoint_zero
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    (prefixCoefficientModel Eperm (n + 1)
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          f (tensorPrefixPermEquiv (X := Ω) (n := n + 1) π x))).influence 0
      =
    (prefixCoefficientModel Eorig (n + 1) f).influence (π.symm 0) := by
  rw [prefixCoefficientModel_permutedEndpoint_eq_permuteCoords_symm
    Pperm Porig Eperm Eorig π hbasis f]
  exact
    (prefixCoefficientModel Eorig (n + 1) f).influence_permuteCoords
      π.symm 0

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
