import Invariance.Mossel.Multilinear.Permutation
import Invariance.Mossel.TensorPrefix.Reindex
import Invariance.Mossel.SmoothedTruncation.TailBudget

/-!
# Coordinate permutations of finite product spaces

The arbitrary-coordinate form of Mossel's Theorem 4.1 ("Gaussian bounds for noise correlation of
functions") is obtained by moving the coordinate being replaced to coordinate `0`. This file
provides the product-space side of that step. A point of `X^{n+1}`, stored as a right-nested
product `NonemptyTensorPowerType X n`, is permuted through its representation as a function
`Fin (n + 1) → X`; the product law of `P 0, …, P n` reindexed by `π` is the product of the
permuted sequence `tensorPrefixPermuteProb π P`; and product basis functions and multilinear
evaluations are invariant under permuting the index, the point and the ensembles together.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

universe u

/-- The equivalence `x ↦ x ∘ π` of `Fin (n + 1) → X`. -/
def finFunctionPermEquiv {X : Type u} {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) :
    (Fin (n + 1) → X) ≃ (Fin (n + 1) → X) where
  toFun x := fun i => x (π i)
  invFun y := fun i => y (π.symm i)
  left_inv x := by
    funext i
    simp
  right_inv y := by
    funext i
    simp

@[simp] theorem finFunctionPermEquiv_apply {X : Type u} {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) :
    finFunctionPermEquiv π x i = x (π i) := rfl

@[simp] theorem finFunctionPermEquiv_symm_apply {X : Type u} {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) :
    (finFunctionPermEquiv π).symm x i = x (π.symm i) := rfl

/--
The permutation `π` of coordinates on `X^{n+1}` (as `NonemptyTensorPowerType X n`): coordinate
`i` of the image is coordinate `π i` of the argument.
-/
def tensorPrefixPermEquiv {X : Type u} {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) :
    NonemptyTensorPowerType X n ≃ NonemptyTensorPowerType X n :=
  (nonemptyTensorPowerFinEquiv X n).trans
    ((finFunctionPermEquiv π).trans
      (nonemptyTensorPowerFinEquiv X n).symm)

@[simp] theorem nonemptyTensorPowerFinEquiv_tensorPrefixPermEquiv {X : Type u}
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (x : NonemptyTensorPowerType X n) :
    nonemptyTensorPowerFinEquiv X n (tensorPrefixPermEquiv π x) =
      finFunctionPermEquiv π (nonemptyTensorPowerFinEquiv X n x) := by
  simp [tensorPrefixPermEquiv]

@[simp] theorem nonemptyTensorPowerFinEquiv_tensorPrefixPermEquiv_apply
    {X : Type u} {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (x : NonemptyTensorPowerType X n) (i : Fin (n + 1)) :
    nonemptyTensorPowerFinEquiv X n (tensorPrefixPermEquiv π x) i =
      nonemptyTensorPowerFinEquiv X n x (π i) := by
  simp [tensorPrefixPermEquiv]

/-- The sequence of laws permuted by `π` on the first `n + 1` places: `t ↦ P (π.symm t)` for
`t < n + 1`, and `P t` otherwise. -/
def tensorPrefixPermuteProb {X : Type u} [Fintype X] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1)))
    (P : ℕ → FiniteProbabilityMass X) : ℕ → FiniteProbabilityMass X :=
  fun t : ℕ =>
    if h : t < n + 1 then P (π.symm ⟨t, h⟩) else P t

@[simp] theorem tensorPrefixPermuteProb_apply_fin {X : Type u} [Fintype X]
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (P : ℕ → FiniteProbabilityMass X) (i : Fin (n + 1)) :
    tensorPrefixPermuteProb π P i = P (π.symm i) := by
  unfold tensorPrefixPermuteProb
  rw [dite_eq_left i.isLt]

/-- The weight of the product law at `x` is `∏ᵢ (P i).weight xᵢ` over `i : Fin (n + 1)`. -/
theorem tensorPrefixMass_weight_eq_finprod {X : Type u} [Fintype X]
    (P : ℕ → FiniteProbabilityMass X)
    (x : NonemptyTensorPowerType X n) :
    (tensorPrefixMass P n).weight x =
      ∏ i : Fin (n + 1),
        (P i).weight ((nonemptyTensorPowerFinEquiv X n x) i) := by
  revert P x
  induction n with
  | zero =>
      intro P x
      rw [Fin.prod_univ_one]
      rfl
  | succ n ih =>
      intro P x
      let Ptail : ℕ → FiniteProbabilityMass X := fun t : ℕ => P (t + 1)
      rcases x with ⟨x0, xtail⟩
      rw [Fin.prod_univ_succ]
      change
        (P 0).weight x0 * (tensorPrefixMass Ptail n).weight xtail =
          (P 0).weight x0 *
            ∏ i : Fin (n + 1),
              (Ptail i).weight
                ((nonemptyTensorPowerFinEquiv X n xtail) i)
      rw [ih Ptail xtail]

/--
Reindexing the product law of `P 0, …, P n` by the coordinate permutation `π` gives the product
law of `tensorPrefixPermuteProb π P` (equality of weights).
-/
theorem reindex_tensorPrefixMass_perm_weight {X : Type u} [Fintype X]
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (P : ℕ → FiniteProbabilityMass X)
    (x : NonemptyTensorPowerType X n) :
    (reindexEquiv (tensorPrefixPermEquiv (X := X) (n := n) π).symm
        (tensorPrefixMass P n)).weight x =
      (tensorPrefixMass (tensorPrefixPermuteProb π P) n).weight x := by
  unfold reindexEquiv
  change
    (tensorPrefixMass P n).weight
        (tensorPrefixPermEquiv (X := X) (n := n) π x) =
      (tensorPrefixMass (tensorPrefixPermuteProb π P) n).weight x
  rw [tensorPrefixMass_weight_eq_finprod P
    (tensorPrefixPermEquiv (X := X) (n := n) π x)]
  rw [tensorPrefixMass_weight_eq_finprod (tensorPrefixPermuteProb π P) x]
  calc
    (∏ i : Fin (n + 1),
        (P i).weight
          ((nonemptyTensorPowerFinEquiv X n
            (tensorPrefixPermEquiv (X := X) (n := n) π x)) i))
        =
      ∏ i : Fin (n + 1),
        (P i).weight ((nonemptyTensorPowerFinEquiv X n x) (π i)) := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        simp
    _ =
      ∏ j : Fin (n + 1),
        (P (π.symm j)).weight ((nonemptyTensorPowerFinEquiv X n x) j) := by
        simpa using
          (Equiv.prod_comp π
            (fun j : Fin (n + 1) =>
              (P (π.symm j)).weight
                ((nonemptyTensorPowerFinEquiv X n x) j)))
    _ =
      ∏ j : Fin (n + 1),
        (tensorPrefixPermuteProb π P j).weight
          ((nonemptyTensorPowerFinEquiv X n x) j) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        simp

/-- Average form of `reindex_tensorPrefixMass_perm_weight`. -/
theorem reindex_tensorPrefixMass_perm_avg {X : Type u} [Fintype X]
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (P : ℕ → FiniteProbabilityMass X)
    (f : NonemptyTensorPowerType X n → ℝ) :
    (reindexEquiv (tensorPrefixPermEquiv (X := X) (n := n) π).symm
        (tensorPrefixMass P n)).avg f =
      (tensorPrefixMass (tensorPrefixPermuteProb π P) n).avg f := by
  unfold FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro x _hx
  rw [reindex_tensorPrefixMass_perm_weight π P x]

end FiniteProbabilityMass

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- The product basis function as a product `∏ᵢ (E i).basis aᵢ xᵢ` over `i : Fin (n + 1)`. -/
theorem tensorPrefixBasis_eq_finprod
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n)
    (x : NonemptyTensorPowerType Ω n) :
    tensorPrefixBasis P E n a x =
      ∏ i : Fin (n + 1),
        (E i).basis
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a) i)
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) i) := by
  revert P E a x
  induction n with
  | zero =>
      intro P E a x
      rw [Fin.prod_univ_one]
      rfl
  | succ n ih =>
      intro P E a x
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun t : ℕ => P (t + 1)
      let Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m :=
        fun t : ℕ => E (t + 1)
      rcases a with ⟨a0, atail⟩
      rcases x with ⟨x0, xtail⟩
      rw [Fin.prod_univ_succ]
      change
        (E 0).basis a0 x0 * tensorPrefixBasis Ptail Etail n atail xtail =
          (E 0).basis a0 x0 *
            ∏ i : Fin (n + 1),
              (Etail i).basis
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) n atail) i)
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n xtail) i)
      rw [ih Ptail Etail atail xtail]

/--
If the basis of `Eperm` at coordinate `i` is that of `Eorig` at `π i`, the `Eperm` product basis
function of index `a` at the permuted point `π x` equals the `Eorig` basis function of the
index permuted by `π.symm` at `x`.
-/
theorem tensorPrefixBasis_permute
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, FiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, FiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin (n + 1)))
    (hbasis : ∀ i : Fin (n + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (Eperm i).basis a x = (Eorig (π i)).basis a x)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n)
    (x : NonemptyTensorPowerType Ω n) :
    tensorPrefixBasis Pperm Eperm n a
        (FiniteProbabilityMass.tensorPrefixPermEquiv π x)
      =
    tensorPrefixBasis Porig Eorig n
        (FiniteProbabilityMass.tensorPrefixPermEquiv π.symm a) x := by
  rw [tensorPrefixBasis_eq_finprod Pperm Eperm a
    (FiniteProbabilityMass.tensorPrefixPermEquiv π x)]
  rw [tensorPrefixBasis_eq_finprod Porig Eorig
    (FiniteProbabilityMass.tensorPrefixPermEquiv π.symm a) x]
  calc
    (∏ i : Fin (n + 1),
        (Eperm i).basis
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a) i)
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
              (FiniteProbabilityMass.tensorPrefixPermEquiv π x)) i))
        =
      ∏ i : Fin (n + 1),
        (Eorig (π i)).basis
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a) i)
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) (π i)) := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        rw [hbasis i]
        simp
    _ =
      ∏ j : Fin (n + 1),
        (Eorig j).basis
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a) (π.symm j))
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j) := by
        simpa using
          (Equiv.prod_comp π
            (fun j : Fin (n + 1) =>
              (Eorig j).basis
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) n a) (π.symm j))
                ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)))
    _ =
      ∏ j : Fin (n + 1),
        (Eorig j).basis
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n
              (FiniteProbabilityMass.tensorPrefixPermEquiv π.symm a)) j)
          ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        simp

end FiniteOrthonormalEnsemble

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
Under the hypothesis of `tensorPrefixBasis_permute`, evaluating the coordinate-permuted model
`Q.permuteCoords π` in `Eperm` at the permuted point equals evaluating `Q` in `Eorig` at `x`.
-/
theorem tensorPrefixEval_permuteCoords
    (Q : MultilinearCoefficientModel (n + 1) m)
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, FiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, FiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin (n + 1)))
    (hbasis : ∀ i : Fin (n + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (Eperm i).basis a x = (Eorig (π i)).basis a x)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.permuteCoords π).tensorPrefixEval Pperm Eperm
        (FiniteProbabilityMass.tensorPrefixPermEquiv π x)
      =
    Q.tensorPrefixEval Porig Eorig x := by
  let eIdx :=
    FiniteProbabilityMass.tensorPrefixPermEquiv
      (X := Fin (m + 1)) (n := n) π.symm
  unfold tensorPrefixEval FiniteOrthonormalEnsemble.tensorPrefixLinearEval
    tensorCoeff
  calc
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        (Q.permuteCoords π).coeff
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n a) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Pperm Eperm n a
            (FiniteProbabilityMass.tensorPrefixPermEquiv π x))
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.coeff
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n (eIdx a)) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Porig Eorig n
            (eIdx a) x := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        have hcoeff :
            (Q.permuteCoords π).coeff
                (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                  (Fin (m + 1)) n a)
              =
            Q.coeff
                (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                  (Fin (m + 1)) n (eIdx a)) := by
          unfold eIdx
          rw [permuteCoords_coeff]
          congr 1
          funext i
          simp
        have hbasis' :
            FiniteOrthonormalEnsemble.tensorPrefixBasis Pperm Eperm n a
                (FiniteProbabilityMass.tensorPrefixPermEquiv π x)
              =
            FiniteOrthonormalEnsemble.tensorPrefixBasis Porig Eorig n
                (eIdx a) x := by
          unfold eIdx
          exact FiniteOrthonormalEnsemble.tensorPrefixBasis_permute
            Pperm Porig Eperm Eorig π hbasis a x
        rw [hcoeff, hbasis']
    _ =
      ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
        Q.coeff
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) n b) *
          FiniteOrthonormalEnsemble.tensorPrefixBasis Porig Eorig n b x := by
        exact eIdx.sum_comp
          (fun b : NonemptyTensorPowerType (Fin (m + 1)) n =>
            Q.coeff
                (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                  (Fin (m + 1)) n b) *
              FiniteOrthonormalEnsemble.tensorPrefixBasis Porig Eorig n b x)

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω] {m n k : ℕ}

/-- Vector-valued form of `MultilinearCoefficientModel.tensorPrefixEval_permuteCoords`. -/
theorem tensorPrefixEval_permuteCoords
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, FiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, FiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin (n + 1)))
    (hbasis : ∀ i : Fin (n + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (Eperm i).basis a x = (Eorig (π i)).basis a x)
    (x : NonemptyTensorPowerType Ω n) :
    (Q.permuteCoords π).tensorPrefixEval Pperm Eperm
        (FiniteProbabilityMass.tensorPrefixPermEquiv π x)
      =
    Q.tensorPrefixEval Porig Eorig x := by
  funext j
  exact (Q.coord j).tensorPrefixEval_permuteCoords
    Pperm Porig Eperm Eorig π hbasis x

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
