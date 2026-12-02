import Invariance.Mossel.TensorPrefix.ProductExpansion

/-!
# Coefficients of functions that ignore a coordinate

If a function on a finite product space does not depend on coordinate `i`, then in complete
orthonormal bases every coefficient of a multi-index that is nonconstant at `i` vanishes, and so
the degree-`≤ L` influence of coordinate `i` is `0`.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ}

/--
If `f` does not depend on coordinate `i` (it agrees on points that agree off `i`), then every
coefficient `tensorPrefixCoeff Eseq n f a` with `a i ≠ 0` is zero.
-/
theorem tensorPrefixCoeff_eq_zero_of_finCoordinateIndependent
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ t : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq t) m) :
    ∀ (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
      (a : NonemptyTensorPowerType (Fin (m + 1)) n) (i : Fin (n + 1)),
      (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a i ≠ 0) →
      (∀ x y : NonemptyTensorPowerType Ω n,
        (∀ k : Fin (n + 1), k ≠ i →
          nonemptyTensorPowerFinEquiv Ω n x k =
            nonemptyTensorPowerFinEquiv Ω n y k) →
        f x = f y) →
      tensorPrefixCoeff Eseq n f a = 0 := by
  classical
  intro n
  induction n generalizing Pseq with
  | zero =>
      intro f a i hactive hindep
      fin_cases i
      let a0 : Fin (m + 1) :=
        nonemptyTensorPowerFinEquiv (Fin (m + 1)) 0 a 0
      have ha0 : a0 ≠ 0 := hactive
      let xref : Ω := Classical.arbitrary Ω
      have hfconst : ∀ x : Ω, f x = f xref := by
        intro x
        apply hindep x xref
        intro k hk
        fin_cases k
        exact False.elim (hk rfl)
      unfold tensorPrefixCoeff
      calc
        (FiniteProbabilityMass.tensorPrefixMass Pseq 0).avg
            (fun x : NonemptyTensorPowerType Ω 0 =>
              f x *
                FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
                  (sequenceEnsemble Eseq) 0 a x)
            =
          (Pseq 0).avg
            (fun x : Ω => f xref * (Eseq 0).ensemble.basis a0 x) := by
            refine congrArg ((Pseq 0).avg) ?_
            funext x
            change f x * (Eseq 0).ensemble.basis a0 x =
              f xref * (Eseq 0).ensemble.basis a0 x
            rw [hfconst x]
        _ = f xref *
              (Pseq 0).avg ((Eseq 0).ensemble.basis a0) := by
            rw [FiniteProbabilityMass.avg_const_mul_left]
        _ = 0 := by
            rw [(Eseq 0).ensemble.avg_basis a0]
            simp [ha0]
  | succ n ih =>
      intro f a i hactive hindep
      cases i using Fin.cases with
      | zero =>
          let Ptail : ℕ → FiniteProbabilityMass Ω := fun t : ℕ => Pseq (t + 1)
          let Etail : ∀ t : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail t) m :=
            fun t : ℕ => Eseq (t + 1)
          let xref : Ω := Classical.arbitrary Ω
          let c : ℝ :=
            tensorPrefixCoeff Etail n
              (fun xtail : NonemptyTensorPowerType Ω n => f (xref, xtail)) a.2
          have ha0 : a.1 ≠ 0 := by
            simpa using hactive
          have htail_const :
              ∀ x0 : Ω,
                tensorPrefixCoeff Etail n
                    (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) a.2
                  =
                c := by
            intro x0
            unfold c
            congr 1
            funext xtail
            apply hindep (x0, xtail) (xref, xtail)
            intro k hk
            cases k using Fin.cases with
            | zero => exact False.elim (hk rfl)
            | succ k => rfl
          rw [tensorPrefixCoeff_succ_eq_headCoeff Eseq n f a]
          calc
            (Pseq 0).avg
                (fun x0 : Ω =>
                  tensorPrefixCoeff Etail n
                      (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail))
                      a.2 *
                    (Eseq 0).ensemble.basis a.1 x0)
                =
              (Pseq 0).avg
                (fun x0 : Ω => c * (Eseq 0).ensemble.basis a.1 x0) := by
                refine congrArg ((Pseq 0).avg) ?_
                funext x0
                rw [htail_const x0]
            _ = c * (Pseq 0).avg ((Eseq 0).ensemble.basis a.1) := by
                rw [FiniteProbabilityMass.avg_const_mul_left]
            _ = 0 := by
                rw [(Eseq 0).ensemble.avg_basis a.1]
                simp [ha0]
      | succ i =>
          let Ptail : ℕ → FiniteProbabilityMass Ω := fun t : ℕ => Pseq (t + 1)
          let Etail : ∀ t : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail t) m :=
            fun t : ℕ => Eseq (t + 1)
          have hactive_tail :
              nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a.2 i ≠ 0 := by
            simpa using hactive
          have htail_zero :
              ∀ x0 : Ω,
                tensorPrefixCoeff Etail n
                    (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail)) a.2
                  =
                0 := by
            intro x0
            exact ih Etail
              (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail))
              a.2 i hactive_tail
              (by
                intro xtail ytail hsame
                apply hindep (x0, xtail) (x0, ytail)
                intro k hk
                cases k using Fin.cases with
                | zero => rfl
                | succ k =>
                    exact hsame k (by
                      intro hk'
                      apply hk
                      rw [hk']))
          rw [tensorPrefixCoeff_succ_eq_headCoeff Eseq n f a]
          calc
            (Pseq 0).avg
                (fun x0 : Ω =>
                  tensorPrefixCoeff Etail n
                      (fun xtail : NonemptyTensorPowerType Ω n => f (x0, xtail))
                      a.2 *
                    (Eseq 0).ensemble.basis a.1 x0)
                =
              (Pseq 0).avg (fun _x0 : Ω => 0) := by
                refine congrArg ((Pseq 0).avg) ?_
                funext x0
                rw [htail_zero x0]
                ring
            _ = 0 := by
                rw [FiniteProbabilityMass.avg_const]

/--
If `f` does not depend on coordinate `i`, its degree-`≤ L` influence at `i` is `0` for every `L`.
-/
theorem prefixCoefficientModel_lowDegreeInfluence_eq_zero_of_finCoordinateIndependent
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ t : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq t) m)
    (n L : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ)
    (i : Fin (n + 1))
    (hindep :
      ∀ x y : NonemptyTensorPowerType Ω n,
        (∀ k : Fin (n + 1), k ≠ i →
          nonemptyTensorPowerFinEquiv Ω n x k =
            nonemptyTensorPowerFinEquiv Ω n y k) →
        f x = f y) :
    (prefixCoefficientModel Eseq n f).lowDegreeInfluence L i = 0 := by
  classical
  unfold MultilinearCoefficientModel.lowDegreeInfluence
  refine Finset.sum_eq_zero ?_
  intro σ _hσ
  by_cases hterm :
      (prefixCoefficientModel Eseq n f).degree σ ≤ L ∧ σ i ≠ 0
  · have hcoeff :
        (prefixCoefficientModel Eseq n f).coeff σ = 0 := by
      let a :=
        (nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm σ
      have hactive :
          nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a i ≠ 0 := by
        simpa [a] using hterm.2
      have hzero :=
        tensorPrefixCoeff_eq_zero_of_finCoordinateIndependent Eseq
          n f a i hactive hindep
      simpa [prefixCoefficientModel, a] using hzero
    have hsq :
        (prefixCoefficientModel Eseq n f).coeffSq σ = 0 := by
      unfold MultilinearCoefficientModel.coeffSq
      rw [hcoeff]
      ring
    simp [hterm, hsq]
  · simp [hterm]

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
