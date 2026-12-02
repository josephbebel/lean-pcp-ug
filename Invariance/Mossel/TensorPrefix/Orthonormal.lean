import Invariance.Mossel.Ensemble.Tensor

/-!
# Orthonormal bases of products of different spaces

`Invariance.Mossel.Ensemble.Tensor` treats tensor powers of one orthonormal ensemble. This file
treats a product of different finite orthonormal ensembles `E 0, …, E n` on one alphabet `Ω`,
with coordinate `i` distributed as `P i`. The products of basis functions form an orthonormal
family on the product space (`avg_tensorPrefixBasis_mul_tensorPrefixBasis`), and the Parseval
identities hold for linear combinations of them. These are used for Propositions 3.14 and 3.15
of Mossel, "Gaussian bounds for noise correlation of functions".
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/--
The product basis on `Ω^{n+1}`: the basis function of index `a = (a₀, …, aₙ)` is
`x ↦ ∏ᵢ (E i).basis aᵢ xᵢ`.
-/
def tensorPrefixBasis
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    (n : ℕ) →
      NonemptyTensorPowerType (Fin (m + 1)) n →
        NonemptyTensorPowerType Ω n → ℝ
  | 0, a, x => (E 0).basis a x
  | n + 1, a, x =>
      (E 0).basis a.1 x.1 *
        tensorPrefixBasis (fun i : ℕ => P (i + 1)) (fun i : ℕ => E (i + 1))
          n a.2 x.2

/--
Orthonormality of the product basis: `E[basis a · basis b] = 1` if `a = b` and `0` otherwise,
under the product law of `P 0, …, P n`.
-/
theorem avg_tensorPrefixBasis_mul_tensorPrefixBasis
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m) :
    ∀ (n : ℕ) (a b : NonemptyTensorPowerType (Fin (m + 1)) n),
      (FiniteProbabilityMass.tensorPrefixMass P n).avg
          (fun x : NonemptyTensorPowerType Ω n =>
            tensorPrefixBasis P E n a x * tensorPrefixBasis P E n b x)
        = if a = b then 1 else 0
  | 0, a, b => by
      change (P 0).avg (fun x : Ω => (E 0).basis a x * (E 0).basis b x) =
        if a = b then 1 else 0
      exact (E 0).orthonormal a b
  | n + 1, a, b => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => P (i + 1)
      let Etail : ∀ i : ℕ, FiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => E (i + 1)
      let tailMass :=
        FiniteProbabilityMass.tensorPrefixMass Ptail n
      have htail :=
        avg_tensorPrefixBasis_mul_tensorPrefixBasis Ptail Etail n a.2 b.2
      have hhead := (E 0).orthonormal a.1 b.1
      calc
        (FiniteProbabilityMass.tensorPrefixMass P (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              tensorPrefixBasis P E (n + 1) a x *
                tensorPrefixBasis P E (n + 1) b x)
            =
          (P 0).avg (fun x0 : Ω =>
            tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
              ((E 0).basis a.1 x0 * tensorPrefixBasis Ptail Etail n a.2 xtail) *
                ((E 0).basis b.1 x0 *
                  tensorPrefixBasis Ptail Etail n b.2 xtail))) := by
          change
            (((P 0).prod tailMass).avg
                (fun x : Ω × NonemptyTensorPowerType Ω n =>
                  tensorPrefixBasis P E (n + 1) a x *
                    tensorPrefixBasis P E (n + 1) b x))
              =
            (P 0).avg (fun x0 : Ω =>
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                ((E 0).basis a.1 x0 *
                    tensorPrefixBasis Ptail Etail n a.2 xtail) *
                  ((E 0).basis b.1 x0 *
                    tensorPrefixBasis Ptail Etail n b.2 xtail)))
          exact FiniteProbabilityMass.prod_avg (P 0) tailMass
            (fun x0 : Ω => fun xtail : NonemptyTensorPowerType Ω n =>
              ((E 0).basis a.1 x0 *
                  tensorPrefixBasis Ptail Etail n a.2 xtail) *
                ((E 0).basis b.1 x0 *
                  tensorPrefixBasis Ptail Etail n b.2 xtail))
        _ =
          (P 0).avg (fun x0 : Ω =>
            ((E 0).basis a.1 x0 * (E 0).basis b.1 x0) *
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                tensorPrefixBasis Ptail Etail n a.2 xtail *
                  tensorPrefixBasis Ptail Etail n b.2 xtail)) := by
          refine congrArg (FiniteProbabilityMass.avg (P 0)) ?_
          funext x0
          calc
            tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                (E 0).basis a.1 x0 *
                    tensorPrefixBasis Ptail Etail n a.2 xtail *
                  ((E 0).basis b.1 x0 *
                    tensorPrefixBasis Ptail Etail n b.2 xtail))
                =
              tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                ((E 0).basis a.1 x0 * (E 0).basis b.1 x0) *
                  (tensorPrefixBasis Ptail Etail n a.2 xtail *
                    tensorPrefixBasis Ptail Etail n b.2 xtail)) := by
              refine congrArg (FiniteProbabilityMass.avg tailMass) ?_
              funext xtail
              ring
            _ =
              (E 0).basis a.1 x0 * (E 0).basis b.1 x0 *
                tailMass.avg (fun xtail : NonemptyTensorPowerType Ω n =>
                  tensorPrefixBasis Ptail Etail n a.2 xtail *
                    tensorPrefixBasis Ptail Etail n b.2 xtail) := by
              rw [FiniteProbabilityMass.avg_const_mul_left]
        _ =
          (P 0).avg (fun x0 : Ω =>
            ((E 0).basis a.1 x0 * (E 0).basis b.1 x0) *
              (if a.2 = b.2 then 1 else 0)) := by
          rw [htail]
        _ =
          (if a.2 = b.2 then 1 else 0) *
            (P 0).avg (fun x0 : Ω => (E 0).basis a.1 x0 * (E 0).basis b.1 x0) := by
          rw [← FiniteProbabilityMass.avg_const_mul_left]
          refine congrArg (FiniteProbabilityMass.avg (P 0)) ?_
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

/-- The linear combination `∑ₐ c a · tensorPrefixBasis P E n a` of product basis functions. -/
def tensorPrefixLinearEval
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ)
    (x : NonemptyTensorPowerType Ω n) : ℝ :=
  ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
    c a * tensorPrefixBasis P E n a x

theorem tensorPrefixLinearEval_mul_tensorPrefixLinearEval
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ)
    (c d : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ)
    (x : NonemptyTensorPowerType Ω n) :
    tensorPrefixLinearEval P E n c x * tensorPrefixLinearEval P E n d x =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * d b) *
            (tensorPrefixBasis P E n a x * tensorPrefixBasis P E n b x) := by
  unfold tensorPrefixLinearEval
  calc
    (∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        c a * tensorPrefixBasis P E n a x) *
        (∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          d b * tensorPrefixBasis P E n b x)
        =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        (c a * tensorPrefixBasis P E n a x) *
          (∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
            d b * tensorPrefixBasis P E n b x) := by
        rw [Finset.sum_mul]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * tensorPrefixBasis P E n a x) *
            (d b * tensorPrefixBasis P E n b x) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          (c a * d b) *
            (tensorPrefixBasis P E n a x * tensorPrefixBasis P E n b x) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring

/--
Parseval's inner-product identity for the product basis: the inner product of two linear
combinations is `∑ₐ c a · d a`.
-/
theorem avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ)
    (c d : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixLinearEval P E n c x * tensorPrefixLinearEval P E n d x)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * d a := by
  classical
  let mass := FiniteProbabilityMass.tensorPrefixMass P n
  calc
    mass.avg
        (fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixLinearEval P E n c x * tensorPrefixLinearEval P E n d x)
        =
      mass.avg
        (fun x : NonemptyTensorPowerType Ω n =>
          ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
            ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
              (c a * d b) *
                (tensorPrefixBasis P E n a x * tensorPrefixBasis P E n b x)) := by
        refine congrArg (FiniteProbabilityMass.avg mass) ?_
        funext x
        exact tensorPrefixLinearEval_mul_tensorPrefixLinearEval P E n c d x
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n,
        ∑ b : NonemptyTensorPowerType (Fin (m + 1)) n,
          mass.avg (fun x : NonemptyTensorPowerType Ω n =>
            (c a * d b) *
              (tensorPrefixBasis P E n a x * tensorPrefixBasis P E n b x)) := by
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
          avg_tensorPrefixBasis_mul_tensorPrefixBasis P E n a b]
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

/-- Parseval's identity for the product basis: `E[(∑ₐ c a · basis a)²] = ∑ₐ (c a)²`. -/
theorem secondMoment_tensorPrefixLinearEval
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (tensorPrefixLinearEval P E n c)
      =
    ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a ^ (2 : ℕ) := by
  calc
    (FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
        (tensorPrefixLinearEval P E n c)
        =
      (FiniteProbabilityMass.tensorPrefixMass P n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          tensorPrefixLinearEval P E n c x * tensorPrefixLinearEval P E n c x) := by
        unfold FiniteProbabilityMass.secondMoment
        refine congrArg (FiniteProbabilityMass.avg
          (FiniteProbabilityMass.tensorPrefixMass P n)) ?_
        funext x
        ring
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a * c a :=
        avg_tensorPrefixLinearEval_mul_tensorPrefixLinearEval P E n c c
    _ =
      ∑ a : NonemptyTensorPowerType (Fin (m + 1)) n, c a ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        ring

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
