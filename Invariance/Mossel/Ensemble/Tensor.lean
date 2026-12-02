import Invariance.Mossel.Ensemble.Orthonormal
import Invariance.Mossel.Hypercontractivity.TensorPrefix

/-!
# Tensor-product orthonormal ensembles

This file extends `Invariance.Mossel.Ensemble.Orthonormal` from one coordinate to nonempty
finite tensor powers.  The product basis is orthonormal under the product
probability mass, and finite Parseval holds for arbitrary coefficient arrays
on the tensor index type.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

/-- Decidable equality on the nonempty tensor power `X × (X × ⋯)`, defined by recursion on `n`. -/
instance instDecidableEqNonemptyTensorPowerType {X : Type*} [DecidableEq X] :
    (n : ℕ) → DecidableEq (NonemptyTensorPowerType X n)
  | 0 => by
      change DecidableEq X
      infer_instance
  | n + 1 => by
      letI : DecidableEq (NonemptyTensorPowerType X n) :=
        instDecidableEqNonemptyTensorPowerType n
      change DecidableEq (X × NonemptyTensorPowerType X n)
      exact inferInstanceAs (DecidableEq (X × NonemptyTensorPowerType X n))

end FiniteProbabilityMass

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}
variable {P : FiniteProbabilityMass Ω} (E : FiniteOrthonormalEnsemble P m)

/-- Tensor-product basis over a nonempty right-associated finite power. -/
def tensorBasis :
    (n : ℕ) →
      NonemptyTensorPowerType (Fin (m + 1)) n →
        NonemptyTensorPowerType Ω n → ℝ
  | 0, a, x => E.basis a x
  | n + 1, a, x => E.basis a.1 x.1 * tensorBasis n a.2 x.2

/--
Tensor-product orthonormality: product basis vectors are orthonormal under the
nonempty product mass.
-/
theorem avg_tensorBasis_mul_tensorBasis :
    ∀ (n : ℕ) (a b : NonemptyTensorPowerType (Fin (m + 1)) n),
      (FiniteProbabilityMass.tensorPowerMass P n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            E.tensorBasis n a x * E.tensorBasis n b x)
        = if a = b then 1 else 0
  | 0, a, b => by
      change P.avg (fun x : Ω => E.basis a x * E.basis b x) = if a = b then 1 else 0
      exact E.orthonormal a b
  | n + 1, a, b => by
      let tailMass :=
        FiniteProbabilityMass.tensorPowerMass P n
      have htail :=
        avg_tensorBasis_mul_tensorBasis n a.2 b.2
      have hhead := E.orthonormal a.1 b.1
      calc
        (FiniteProbabilityMass.tensorPowerMass P (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              E.tensorBasis (n + 1) a x * E.tensorBasis (n + 1) b x)
            =
          P.avg (fun x0 : Ω =>
            tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
              (E.basis a.1 x0 * E.tensorBasis n a.2 xtail) *
                (E.basis b.1 x0 * E.tensorBasis n b.2 xtail))) := by
          change
            ((P.prod tailMass).avg
                (fun x : Ω × NonemptyTensorPowerType Ω n =>
                  E.tensorBasis (n + 1) a x * E.tensorBasis (n + 1) b x))
              =
            P.avg (fun x0 : Ω =>
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                (E.basis a.1 x0 * E.tensorBasis n a.2 xtail) *
                  (E.basis b.1 x0 * E.tensorBasis n b.2 xtail)))
          exact FiniteProbabilityMass.prod_avg P tailMass
            (fun x0 : Ω => fun xtail : NonemptyTensorPowerType Ω n =>
              (E.basis a.1 x0 * E.tensorBasis n a.2 xtail) *
                (E.basis b.1 x0 * E.tensorBasis n b.2 xtail))
        _ =
          P.avg (fun x0 : Ω =>
            (E.basis a.1 x0 * E.basis b.1 x0) *
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                E.tensorBasis n a.2 xtail * E.tensorBasis n b.2 xtail)) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext x0
          calc
            tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                E.basis a.1 x0 * E.tensorBasis n a.2 xtail *
                  (E.basis b.1 x0 * E.tensorBasis n b.2 xtail))
                =
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                (E.basis a.1 x0 * E.basis b.1 x0) *
                  (E.tensorBasis n a.2 xtail * E.tensorBasis n b.2 xtail)) := by
              refine congrArg (FiniteProbabilityMass.avg tailMass) ?_
              funext xtail
              ring
            _ =
              E.basis a.1 x0 * E.basis b.1 x0 *
                tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                  E.tensorBasis n a.2 xtail * E.tensorBasis n b.2 xtail) := by
              rw [FiniteProbabilityMass.avg_const_mul_left]
        _ =
          P.avg (fun x0 : Ω =>
            (E.basis a.1 x0 * E.basis b.1 x0) *
              (if a.2 = b.2 then 1 else 0)) := by
          rw [htail]
        _ =
          (if a.2 = b.2 then 1 else 0) *
            P.avg (fun x0 : Ω => E.basis a.1 x0 * E.basis b.1 x0) := by
          rw [← FiniteProbabilityMass.avg_const_mul_left]
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext x0
          ring
        _ = if a = b then 1 else 0 := by
          rw [hhead]
          by_cases htail_eq : a.2 = b.2
          · by_cases hhead_eq : a.1 = b.1
            · have hab : a = b := Prod.ext hhead_eq htail_eq
              simp [hab]
            · have hab : a ≠ b := by
                intro h
                exact hhead_eq (congrArg Prod.fst h)
              simp [htail_eq, hhead_eq, hab]
          · by_cases hhead_eq : a.1 = b.1
            · have hab : a ≠ b := by
                intro h
                exact htail_eq (congrArg Prod.snd h)
              simp [htail_eq, hhead_eq, hab]
            · have hab : a ≠ b := by
                intro h
                exact hhead_eq (congrArg Prod.fst h)
              simp [htail_eq, hhead_eq, hab]

/-- Linear expansion in the tensor-product basis. -/
def tensorLinearEval
    (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ)
    (x : NonemptyTensorPowerType Ω n) : ℝ :=
  ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * E.tensorBasis n a x

theorem tensorLinearEval_mul_tensorLinearEval
    (n : ℕ)
    (c d : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    E.tensorLinearEval n c x * E.tensorLinearEval n d x =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * d b) * (E.tensorBasis n a x * E.tensorBasis n b x) := by
  unfold tensorLinearEval
  calc
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        c a * E.tensorBasis n a x) *
        (∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          d b * E.tensorBasis n b x)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        (c a * E.tensorBasis n a x) *
          (∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
            d b * E.tensorBasis n b x) := by
        rw [Finset.sum_mul]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * E.tensorBasis n a x) * (d b * E.tensorBasis n b x) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * d b) * (E.tensorBasis n a x * E.tensorBasis n b x) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring

/-- Parseval inner-product identity for tensor-product linear expansions. -/
theorem avg_tensorLinearEval_mul_tensorLinearEval
    (n : ℕ)
    (c d : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    (FiniteProbabilityMass.tensorPowerMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          E.tensorLinearEval n c x * E.tensorLinearEval n d x)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * d a := by
  classical
  let mass := FiniteProbabilityMass.tensorPowerMass P n
  calc
    mass.avg
        (fun x : NonemptyTensorPowerType Ω n =>
          E.tensorLinearEval n c x * E.tensorLinearEval n d x)
        =
      mass.avg
        (fun x : NonemptyTensorPowerType Ω n =>
          ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
            ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
              (c a * d b) * (E.tensorBasis n a x * E.tensorBasis n b x)) := by
        refine congrArg (FiniteProbabilityMass.avg mass) ?_
        funext x
        exact E.tensorLinearEval_mul_tensorLinearEval n c d x
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          mass.avg (fun x : NonemptyTensorPowerType Ω n =>
            (c a * d b) * (E.tensorBasis n a x * E.tensorBasis n b x)) := by
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * d b) * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left,
          E.avg_tensorBasis_mul_tensorBasis n a b]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * d a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _hb hba
          simp [Ne.symm hba]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))

/-- Parseval identity for tensor-product coefficient expansions. -/
theorem secondMoment_tensorLinearEval
    (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    (FiniteProbabilityMass.tensorPowerMass P n).secondMoment
        (E.tensorLinearEval n c)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a ^ (2 : ℕ) := by
  calc
    (FiniteProbabilityMass.tensorPowerMass P n).secondMoment
        (E.tensorLinearEval n c)
        =
      (FiniteProbabilityMass.tensorPowerMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          E.tensorLinearEval n c x * E.tensorLinearEval n c x) := by
        unfold FiniteProbabilityMass.secondMoment
        refine congrArg (FiniteProbabilityMass.avg
          (FiniteProbabilityMass.tensorPowerMass P n)) ?_
        funext x
        ring
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * c a :=
        E.avg_tensorLinearEval_mul_tensorLinearEval n c c
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
