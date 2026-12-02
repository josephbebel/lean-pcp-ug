import Invariance.Mossel.Ensemble.ChangeOfBasisTensor

/-!
# Prefix coefficient transport under orthogonal coordinate changes

This file extends the one-coordinate basis-change algebra of
`Invariance.Mossel.Ensemble.ChangeOfBasis` to the finite prefixes with coordinate-dependent
bases used in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions".

The main result is `prefixCoefficientModel_changeBasisSeq`: expanding a function after changing
every one-coordinate orthonormal basis gives the tensor-product orthogonal change of its old
coefficient model. This is what transports the low-degree influence hypothesis of the paper
through the singular-vector (SVD) bases without restating it in those bases.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- Coordinatewise basis change for a complete finite orthonormal sequence. -/
def changeBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m) :
    ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m :=
  fun i => (Eseq i).changeBasis (U i)

/-- Restrict a sequence of one-coordinate change matrices to a finite prefix. -/
def prefixChangeMatrix (U : ℕ → ConstantPreservingOrthogonalMatrix m) (n : ℕ) :
    Fin (n + 1) → ConstantPreservingOrthogonalMatrix m :=
  fun i => U i

/--
Tensor-prefix coefficient of the coordinatewise basis-change matrix, indexed
by right-associated tensor arrays.
-/
def tensorPrefixChangeCoeff
    (U : ℕ → ConstantPreservingOrthogonalMatrix m) (n : ℕ)
    (a b : NonemptyTensorPowerType (Fin (m + 1)) n) : ℝ :=
  MultilinearCoefficientModel.tensorChangeCoeff (prefixChangeMatrix U n)
    (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
    (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n b)

theorem tensorPrefixChangeCoeff_zero
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (a b : NonemptyTensorPowerType (Fin (m + 1)) 0) :
    tensorPrefixChangeCoeff U 0 a b = (U 0).coeff a b := by
  unfold tensorPrefixChangeCoeff MultilinearCoefficientModel.tensorChangeCoeff
    prefixChangeMatrix
  rw [Fin.prod_univ_one]
  change (U 0).coeff
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) 0 a) 0)
      ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) 0 b) 0) =
    (U 0).coeff a b
  have ha :
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
        (Fin (m + 1)) 0 a) 0 = a := by
    change
      (FiniteProbabilityMass.piFinOneEquiv
        (fun _ : Fin 1 => Fin (m + 1))
        ((FiniteProbabilityMass.piFinOneEquiv
          (fun _ : Fin 1 => Fin (m + 1))).symm a)) = a
    exact Equiv.apply_symm_apply _ a
  have hb :
      (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
        (Fin (m + 1)) 0 b) 0 = b := by
    change
      (FiniteProbabilityMass.piFinOneEquiv
        (fun _ : Fin 1 => Fin (m + 1))
        ((FiniteProbabilityMass.piFinOneEquiv
          (fun _ : Fin 1 => Fin (m + 1))).symm b)) = b
    exact Equiv.apply_symm_apply _ b
  rw [ha, hb]

theorem tensorPrefixChangeCoeff_succ
    (U : ℕ → ConstantPreservingOrthogonalMatrix m) (n : ℕ)
    (a b : NonemptyTensorPowerType (Fin (m + 1)) (n + 1)) :
    tensorPrefixChangeCoeff U (n + 1) a b =
      (U 0).coeff a.1 b.1 *
        tensorPrefixChangeCoeff (fun i : ℕ => U (i + 1)) n a.2 b.2 := by
  unfold tensorPrefixChangeCoeff MultilinearCoefficientModel.tensorChangeCoeff
    prefixChangeMatrix
  change
    (∏ i : Fin ((n + 1) + 1),
      (U i).coeff
        ((@Fin.cons (n + 1) (fun _ => Fin (m + 1)) a.1
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (Fin (m + 1)) n) a.2)) i)
        ((@Fin.cons (n + 1) (fun _ => Fin (m + 1)) b.1
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (Fin (m + 1)) n) b.2)) i)) =
      (U 0).coeff a.1 b.1 *
        ∏ i : Fin (n + 1),
          (U (i + 1)).coeff
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a.2) i)
            ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n b.2) i)
  rw [Fin.prod_univ_succ]
  simp

/--
Every changed tensor-prefix basis vector is the old tensor-prefix linear
combination with the corresponding tensor-product change row.
-/
theorem tensorPrefixBasis_changeBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n : ℕ)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n)
    (x : NonemptyTensorPowerType Ω n) :
    FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
        (sequenceEnsemble (changeBasisSeq Eseq U)) n a x =
      FiniteOrthonormalEnsemble.tensorPrefixLinearEval Pseq
        (sequenceEnsemble Eseq) n (fun b => tensorPrefixChangeCoeff U n a b) x := by
  induction n generalizing Pseq Eseq U with
  | zero =>
      unfold FiniteOrthonormalEnsemble.tensorPrefixBasis
        FiniteOrthonormalEnsemble.tensorPrefixLinearEval
        sequenceEnsemble changeBasisSeq CompleteFiniteOrthonormalEnsemble.changeBasis
        FiniteOrthonormalEnsemble.changeBasis FiniteOrthonormalEnsemble.linearEval
      change
        (∑ b : Fin (m + 1), (U 0).coeff a b * (Eseq 0).ensemble.basis b x) =
          ∑ b : Fin (m + 1), tensorPrefixChangeCoeff U 0 a b *
            (Eseq 0).ensemble.basis b x
      refine Finset.sum_congr rfl ?_
      intro b _hb
      rw [tensorPrefixChangeCoeff_zero U a b]
  | succ n ih =>
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => Pseq (i + 1)
      let Etail : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => Eseq (i + 1)
      let Utail : ℕ → ConstantPreservingOrthogonalMatrix m :=
        fun i : ℕ => U (i + 1)
      have hhead :
          ((Eseq 0).changeBasis (U 0)).ensemble.basis a.1 x.1 =
            ∑ b0 : Fin (m + 1),
              (U 0).coeff a.1 b0 * (Eseq 0).ensemble.basis b0 x.1 := by
        rfl
      have htail := ih (Pseq := Ptail) Etail Utail a.2 x.2
      calc
        FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
            (sequenceEnsemble (changeBasisSeq Eseq U)) (n + 1) a x
            =
          (∑ b0 : Fin (m + 1),
              (U 0).coeff a.1 b0 * (Eseq 0).ensemble.basis b0 x.1) *
            FiniteOrthonormalEnsemble.tensorPrefixLinearEval Ptail
              (sequenceEnsemble Etail) n
              (fun bt => tensorPrefixChangeCoeff Utail n a.2 bt) x.2 := by
            change
              ((Eseq 0).changeBasis (U 0)).ensemble.basis a.1 x.1 *
                FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                  (sequenceEnsemble (changeBasisSeq Etail Utail)) n a.2 x.2 =
              (∑ b0 : Fin (m + 1),
                  (U 0).coeff a.1 b0 * (Eseq 0).ensemble.basis b0 x.1) *
                FiniteOrthonormalEnsemble.tensorPrefixLinearEval Ptail
                  (sequenceEnsemble Etail) n
                  (fun bt => tensorPrefixChangeCoeff Utail n a.2 bt) x.2
            rw [hhead, htail]
        _ =
          ∑ b0 : Fin (m + 1), ∑ bt : NonemptyTensorPowerType (Fin (m + 1)) n,
            ((U 0).coeff a.1 b0 * tensorPrefixChangeCoeff Utail n a.2 bt) *
              ((Eseq 0).ensemble.basis b0 x.1 *
                FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                  (sequenceEnsemble Etail) n bt x.2) := by
            unfold FiniteOrthonormalEnsemble.tensorPrefixLinearEval
            calc
              (∑ b0 : Fin (m + 1),
                  (U 0).coeff a.1 b0 * (Eseq 0).ensemble.basis b0 x.1) *
                (∑ bt : NonemptyTensorPowerType (Fin (m + 1)) n,
                  tensorPrefixChangeCoeff Utail n a.2 bt *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                      (sequenceEnsemble Etail) n bt x.2)
                  =
                ∑ b0 : Fin (m + 1),
                  ((U 0).coeff a.1 b0 * (Eseq 0).ensemble.basis b0 x.1) *
                    (∑ bt : NonemptyTensorPowerType (Fin (m + 1)) n,
                      tensorPrefixChangeCoeff Utail n a.2 bt *
                        FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                          (sequenceEnsemble Etail) n bt x.2) := by
                  rw [Finset.sum_mul]
              _ = _ := by
                  refine Finset.sum_congr rfl ?_
                  intro b0 _hb0
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro bt _hbt
                  ring
        _ =
          FiniteOrthonormalEnsemble.tensorPrefixLinearEval Pseq
            (sequenceEnsemble Eseq) (n + 1)
            (fun b => tensorPrefixChangeCoeff U (n + 1) a b) x := by
            unfold FiniteOrthonormalEnsemble.tensorPrefixLinearEval
            change
              (∑ b0 : Fin (m + 1),
                ∑ bt : NonemptyTensorPowerType (Fin (m + 1)) n,
                  ((U 0).coeff a.1 b0 * tensorPrefixChangeCoeff Utail n a.2 bt) *
                    ((Eseq 0).ensemble.basis b0 x.1 *
                      FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                        (sequenceEnsemble Etail) n bt x.2)) =
              ∑ b : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
                tensorPrefixChangeCoeff U (n + 1) a b *
                  ((Eseq 0).ensemble.basis b.1 x.1 *
                    FiniteOrthonormalEnsemble.tensorPrefixBasis Ptail
                      (sequenceEnsemble Etail) n b.2 x.2)
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl ?_
            intro b0 _hb0
            refine Finset.sum_congr rfl ?_
            intro bt _hbt
            rw [tensorPrefixChangeCoeff_succ U n a (b0, bt)]

/--
Taking coefficients in the changed prefix basis of an old-prefix expansion
multiplies the old tensor coefficients by the tensor-product change row.
-/
theorem tensorPrefixCoeff_changeBasisSeq_tensorPrefixEval
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    tensorPrefixCoeff (changeBasisSeq Eseq U) n
        (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) a =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff b * tensorPrefixChangeCoeff U n a b := by
  unfold tensorPrefixCoeff MultilinearCoefficientModel.tensorPrefixEval
  have hbasis :
      FiniteOrthonormalEnsemble.tensorPrefixBasis Pseq
          (sequenceEnsemble (changeBasisSeq Eseq U)) n a =
        FiniteOrthonormalEnsemble.tensorPrefixLinearEval Pseq
          (sequenceEnsemble Eseq) n
          (fun b => tensorPrefixChangeCoeff U n a b) := by
    funext x
    exact tensorPrefixBasis_changeBasisSeq Eseq U n a x
  rw [hbasis]
  exact FiniteOrthonormalEnsemble.avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval
    Pseq (sequenceEnsemble Eseq) n Q.tensorCoeff
      (fun b => tensorPrefixChangeCoeff U n a b)

theorem orthogonalChange_tensorCoeff_eq_sum_tensorPrefixChangeCoeff
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    (Q.orthogonalChange (prefixChangeMatrix U n)).tensorCoeff a =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        tensorPrefixChangeCoeff U n a b * Q.tensorCoeff b := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  unfold MultilinearCoefficientModel.tensorCoeff
    MultilinearCoefficientModel.orthogonalChange tensorPrefixChangeCoeff
  change
    (∑ τ : MultiIndex (n + 1) m,
        MultilinearCoefficientModel.tensorChangeCoeff (prefixChangeMatrix U n)
          (e a) τ * Q.coeff τ) =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        MultilinearCoefficientModel.tensorChangeCoeff (prefixChangeMatrix U n)
          (e a) (e b) * Q.coeff (e b)
  exact (e.sum_comp
    (fun τ : MultiIndex (n + 1) m =>
      MultilinearCoefficientModel.tensorChangeCoeff (prefixChangeMatrix U n)
        (e a) τ * Q.coeff τ)).symm

/-- The coefficient model, in the changed prefix bases, of the evaluation of `Q` in the old
bases is `Q.orthogonalChange (prefixChangeMatrix U n)`. -/
theorem prefixCoefficientModel_changeBasisSeq_tensorPrefixEval
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n : ℕ) (Q : MultilinearCoefficientModel (n + 1) m) :
    prefixCoefficientModel (changeBasisSeq Eseq U) n
        (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) =
      Q.orthogonalChange (prefixChangeMatrix U n) := by
  apply MultilinearCoefficientModel.ext_coeff
  intro σ
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  let a : NonemptyTensorPowerType (Fin (m + 1)) n := e.symm σ
  have hcoeff :=
    tensorPrefixCoeff_changeBasisSeq_tensorPrefixEval Eseq U n Q a
  have horth :=
    orthogonalChange_tensorCoeff_eq_sum_tensorPrefixChangeCoeff U n Q a
  change
    tensorPrefixCoeff (changeBasisSeq Eseq U) n
        (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) a =
      (Q.orthogonalChange (prefixChangeMatrix U n)).coeff σ
  calc
    tensorPrefixCoeff (changeBasisSeq Eseq U) n
        (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) a
        =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.tensorCoeff b * tensorPrefixChangeCoeff U n a b := hcoeff
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        tensorPrefixChangeCoeff U n a b * Q.tensorCoeff b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ = (Q.orthogonalChange (prefixChangeMatrix U n)).tensorCoeff a := horth.symm
    _ = (Q.orthogonalChange (prefixChangeMatrix U n)).coeff σ := by
        simp [a, e, MultilinearCoefficientModel.tensorCoeff]

/--
Changing each one-coordinate basis and then expanding a function is exactly
the tensor-product orthogonal change of the old coefficient model.
-/
theorem prefixCoefficientModel_changeBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n : ℕ) (f : NonemptyTensorPowerType Ω n → ℝ) :
    prefixCoefficientModel (changeBasisSeq Eseq U) n f =
      (prefixCoefficientModel Eseq n f).orthogonalChange (prefixChangeMatrix U n) := by
  let Q := prefixCoefficientModel Eseq n f
  have hfun : Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq) = f := by
    simpa [Q] using tensorPrefixEval_prefixCoefficientModel Eseq n f
  calc
    prefixCoefficientModel (changeBasisSeq Eseq U) n f
        =
      prefixCoefficientModel (changeBasisSeq Eseq U) n
        (Q.tensorPrefixEval Pseq (sequenceEnsemble Eseq)) := by
        rw [hfun]
    _ = Q.orthogonalChange (prefixChangeMatrix U n) :=
        prefixCoefficientModel_changeBasisSeq_tensorPrefixEval Eseq U n Q

/-- Vector-valued prefix coefficient transport under coordinatewise basis changes. -/
theorem vectorPrefixCoefficientModel_changeBasisSeq
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (U : ℕ → ConstantPreservingOrthogonalMatrix m)
    (n k : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    vectorPrefixCoefficientModel (changeBasisSeq Eseq U) n F =
      (vectorPrefixCoefficientModel Eseq n F).orthogonalChange
        (prefixChangeMatrix U n) := by
  apply VectorMultilinearCoefficientModel.ext_coord
  intro j
  exact prefixCoefficientModel_changeBasisSeq Eseq U n (fun x => F x j)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
