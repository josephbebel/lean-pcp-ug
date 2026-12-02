import Invariance.Mossel.TensorPrefix.Diagonal
import Invariance.MOO.FiniteAtom

/-!
# Bonami/Wolff finite-prefix hypercontractivity

This file instantiates the fixed-alphabet tensor-prefix diagonal-action results with the
one-coordinate Bonami averaging operator `f ↦ η f + (1 - η) E f`. Combined with the `q = 3`
finite-atom hypercontractivity estimate for bounded random variables of Mossel, O'Donnell and
Oleszkiewicz (MOO, *Noise stability of functions with low influences: invariance and
optimality*; formalized in `Invariance.MOO`, with parameter `propBddEta3`), this gives the
finite-prefix form of Proposition 3.15 of Mossel, *Gaussian bounds for noise correlation of
functions*, without an abstract hypercontractive-sequence hypothesis.
-/

namespace Invariance.Mossel


open Invariance.MOO
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- One-coordinate Bonami averaging/noise operator `T_eta f = eta f + (1 - eta) E f`. -/
def bonamiNoiseOperator (P : FiniteProbabilityMass Ω) (η : ℝ) :
    (Ω → ℝ) → Ω → ℝ :=
  fun f ω => η * f ω + (1 - η) * P.avg f

/--
Finite-atom `q = 3` contraction for the one-coordinate Bonami averaging operator: if every
nonzero atom of `P` has mass at least `α > 0`, then `T_η` with `η = propBddEta3 α` is an
`L² → L³` contraction. This is the bounded-random-variable hypercontractivity estimate of MOO.
-/
theorem bonamiNoiseOperator_lpContraction_propBddEta3
    (P : FiniteProbabilityMass Ω) {α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    FiniteLpContraction P 2 3 (bonamiNoiseOperator P (propBddEta3 α)) := by
  intro f
  let μ : ℝ := P.avg f
  let X : Ω → ℝ := fun ω => f ω - μ
  have hmean : P.avg X = 0 := by
    dsimp [X, μ]
    rw [Probability.FiniteProbabilityMass.avg_sub_const]
    ring
  have hscalar :=
    scalarAffineHypercontractive23_of_nonzeroAtomMassAtLeast P X hα0 hatom hmean
  have hbase := hscalar μ 1
  have hleft :
      (fun ω : Ω => μ + propBddEta3 α * 1 * X ω) =
        bonamiNoiseOperator P (propBddEta3 α) f := by
    funext ω
    dsimp [bonamiNoiseOperator, X, μ]
    ring
  have hright : (fun ω : Ω => μ + 1 * X ω) = f := by
    funext ω
    dsimp [X, μ]
    ring
  rw [← hleft]
  rw [← hright]
  simpa using hbase

end FiniteProbabilityMass

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω} (E : FiniteOrthonormalEnsemble P m)

/-- The Bonami averaging operator is diagonal on any one-coordinate orthonormal ensemble. -/
theorem bonamiNoiseOperator_linearEval
    (η : ℝ) (c : Fin (m + 1) → ℝ) :
    FiniteProbabilityMass.bonamiNoiseOperator P η (E.linearEval c) =
      E.linearEval (fun a : Fin (m + 1) => oneCoordNoiseCoeff η a * c a) := by
  funext ω
  unfold FiniteProbabilityMass.bonamiNoiseOperator
  rw [E.avg_linearEval c]
  unfold linearEval oneCoordNoiseCoeff
  have hbasis0 := congrFun E.basis_zero ω
  calc
    η * (∑ a : Fin (m + 1), c a * E.basis a ω) + (1 - η) * c 0
        =
      (∑ a : Fin (m + 1), ((if a = 0 then 1 else η) * c a) * E.basis a ω) := by
        classical
        calc
          η * (∑ a : Fin (m + 1), c a * E.basis a ω) + (1 - η) * c 0
              =
            (∑ a : Fin (m + 1), η * (c a * E.basis a ω)) +
              (∑ a : Fin (m + 1),
                if a = 0 then (1 - η) * (c a * E.basis a ω) else 0) := by
              rw [Finset.mul_sum]
              have hsingle :
                  (∑ a : Fin (m + 1),
                    if a = 0 then (1 - η) * (c a * E.basis a ω) else 0)
                    = (1 - η) * c 0 := by
                rw [Finset.sum_eq_single 0]
                · simp [hbasis0]
                · intro a _ha ha
                  simp [ha]
                · intro hnot
                  exact False.elim (hnot (Finset.mem_univ 0))
              rw [hsingle]
          _ =
            ∑ a : Fin (m + 1),
              (η * (c a * E.basis a ω) +
                if a = 0 then (1 - η) * (c a * E.basis a ω) else 0) := by
              rw [Finset.sum_add_distrib]
          _ =
            ∑ a : Fin (m + 1), ((if a = 0 then 1 else η) * c a) *
              E.basis a ω := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              by_cases ha : a = 0
              · simp [ha]
                ring
              · simp [ha]
                ring
    _ = ∑ a : Fin (m + 1), (if a = 0 then 1 else η) * c a * E.basis a ω := by
        rfl

/-- Coordinatewise Bonami averaging gives the diagonal-action hypothesis. -/
theorem oneCoordDiagonalAction_bonamiNoiseOperator
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (η : ℝ) :
    OneCoordDiagonalAction P E
      (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (P i) η) η := by
  intro i c
  exact (E i).bonamiNoiseOperator_linearEval η c

/--
Fixed-alphabet finite-prefix form of Proposition 3.15 of Mossel's paper for `q = 3`, under a
uniform lower bound on the nonzero atom masses.
-/
theorem tensorPrefixHypercontractive_propBddEta3_of_nonzeroAtomMassAtLeast
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (P i) α) :
    TensorPrefixHypercontractive P E 2 3 (propBddEta3 α) :=
  tensorPrefixHypercontractive_of_oneCoordDiagonalAction
    P E
    (fun i : ℕ => FiniteProbabilityMass.bonamiNoiseOperator (P i) (propBddEta3 α))
    (by norm_num) (by norm_num)
    (fun i =>
      FiniteProbabilityMass.bonamiNoiseOperator_lpContraction_propBddEta3
        (P i) hα0 (hatom i))
    (oneCoordDiagonalAction_bonamiNoiseOperator P E (propBddEta3 α))

end FiniteOrthonormalEnsemble

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
Degree-`d` consequence of the fixed-alphabet finite-prefix form of Proposition 3.15 of Mossel's
paper: `‖Q‖₃ ≤ η^{-d} ‖Q‖₂` with the non-sharp finite-atom parameter `η = propBddEta3 α`.
-/
theorem lpNormReal_three_tensorPrefixEval_le_propBddEta3_inv_pow_mul_l2
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (P i) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    lpNormReal (FiniteProbabilityMass.tensorPrefixMass P n) 3 (Q.tensorPrefixEval P E)
      ≤
    (propBddEta3 α)⁻¹ ^ d *
      lpNormReal (FiniteProbabilityMass.tensorPrefixMass P n) 2 (Q.tensorPrefixEval P E) := by
  have hHC :=
    FiniteOrthonormalEnsemble.tensorPrefixHypercontractive_propBddEta3_of_nonzeroAtomMassAtLeast
      P E hα0 hatom
  have hη0 : 0 < propBddEta3 α := propBddEta3_pos hα0
  have hη1 : propBddEta3 α ≤ 1 :=
    propBddEta3_le_one_of_nonzeroAtomMassAtLeast (P 0) hα0 (hatom 0)
  exact
    Q.lpNormReal_q_tensorPrefixEval_le_eta_inv_pow_mul_l2_of_tensorPrefixHypercontractive
      P E hHC hη0 hη1 hsupp

end MultilinearCoefficientModel

end

end Invariance.Mossel
