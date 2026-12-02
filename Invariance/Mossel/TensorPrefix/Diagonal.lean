import Invariance.Mossel.TensorPrefix.Reindex

/-!
# Diagonal operators on orthonormal product expansions

If every one-coordinate operator `T i` acts diagonally on the orthonormal basis, fixing the
constant basis function and multiplying the others by `η` (`OneCoordDiagonalAction`), then the
product operator multiplies the coefficient of a multi-index of degree `d` by `η^d`: it acts as
the coefficient noise `Q.noise η` on multilinear expansions. Combined with Mossel's
Proposition 3.14 this gives hypercontractivity of the product sequence
(`tensorPrefixHypercontractive_of_oneCoordDiagonalAction`), the finite-alphabet case of
Proposition 3.15 of Mossel, "Gaussian bounds for noise correlation of functions".
-/

namespace Invariance.Mossel


open scoped BigOperators
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- The number of nonzero coordinates of a basis index `a ∈ (Fin (m + 1))^{n+1}`. -/
def tensorIndexDegree :
    (n : ℕ) → NonemptyTensorPowerType (Fin (m + 1)) n → ℕ
  | 0, a =>
      @ite ℕ (a = (0 : Fin (m + 1)))
        (Classical.propDecidable (a = (0 : Fin (m + 1)))) 0 1
  | n + 1, a =>
      (if a.1 = 0 then 0 else 1) + tensorIndexDegree n a.2

/-- The one-coordinate multiplier: `1` on the constant basis index `0`, and `η` otherwise. -/
def oneCoordNoiseCoeff (η : ℝ) (a : Fin (m + 1)) : ℝ :=
  if a = 0 then 1 else η

theorem pow_tensorIndexDegree_succ
    (η : ℝ) (n : ℕ) (a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1)) :
    η ^ tensorIndexDegree (m := m) (n + 1) a =
      oneCoordNoiseCoeff (m := m) η a.1 *
        η ^ tensorIndexDegree (m := m) n a.2 := by
  by_cases hhead : a.1 = 0
  · simp [tensorIndexDegree, oneCoordNoiseCoeff, hhead]
  · simp [tensorIndexDegree, oneCoordNoiseCoeff, hhead, pow_add]

/--
The operators `T i` act diagonally on the orthonormal ensembles `E i`: each sends a linear
combination `∑ₐ c a · (E i).basis a` to the same combination with every coefficient `c a`,
`a ≠ 0`, multiplied by `η`.
-/
def OneCoordDiagonalAction
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (T : ℕ → (Ω → ℝ) → Ω → ℝ) (η : ℝ) : Prop :=
  ∀ (i : ℕ) (c : Fin (m + 1) → ℝ),
    T i ((E i).linearEval c) =
      (E i).linearEval (fun a : Fin (m + 1) => oneCoordNoiseCoeff η a * c a)

/-- Coefficient noise on a basis-index array: the entry at `a` is multiplied by `η^(degree a)`. -/
def tensorArrayNoiseCoeff
    (η : ℝ) (n : ℕ)
    (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ) :
    NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
  fun a => η ^ tensorIndexDegree n a * c a

/--
Under `OneCoordDiagonalAction`, the product operator sends the linear evaluation of a coefficient
array `c` to the linear evaluation of `tensorArrayNoiseCoeff η n c`.
-/
theorem tensorPrefixOp_tensorPrefixLinearEval_eq_tensorArrayNoise
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (T : ℕ → (Ω → ℝ) → Ω → ℝ) {η : ℝ}
    (hdiag : OneCoordDiagonalAction P E T η) :
    ∀ (n : ℕ) (c : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ),
      FiniteProbabilityMass.tensorPrefixOp T n
          (tensorPrefixLinearEval P E n c)
        =
      tensorPrefixLinearEval P E n (tensorArrayNoiseCoeff η n c)
  | 0, c => by
      let c0 : Fin (m + 1) → ℝ := c
      have h_eval : tensorPrefixLinearEval P E 0 c = (E 0).linearEval c0 := by
        funext x
        rfl
      have h_noise :
          tensorPrefixLinearEval P E 0 (tensorArrayNoiseCoeff η 0 c) =
            (E 0).linearEval (fun a : Fin (m + 1) => oneCoordNoiseCoeff η a * c0 a) := by
        funext x
        simp [c0, tensorArrayNoiseCoeff, tensorPrefixLinearEval, tensorPrefixBasis,
          tensorIndexDegree, oneCoordNoiseCoeff, FiniteOrthonormalEnsemble.linearEval, mul_assoc]
        apply Finset.sum_congr rfl
        intro a _ha
        by_cases ha : a = (0 : Fin (m + 1))
        · simp [ha]
          intro hne
          exact (hne rfl).elim
        · simp [ha]
          intro heq
          exact (ha heq).elim
      rw [h_eval, h_noise]
      exact hdiag 0 c0
  | n + 1, c => by
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => P (i + 1)
      let Etail : ∀ i : ℕ, FiniteOrthonormalEnsemble (Ptail i) m :=
        fun i : ℕ => E (i + 1)
      let Ttail : ℕ → (Ω → ℝ) → Ω → ℝ := fun i : ℕ => T (i + 1)
      have hdiag_tail : OneCoordDiagonalAction Ptail Etail Ttail η := by
        intro i d
        exact hdiag (i + 1) d
      have htail :=
        tensorPrefixOp_tensorPrefixLinearEval_eq_tensorArrayNoise
          Ptail Etail Ttail hdiag_tail n
      funext x
      change
        FiniteProbabilityMass.finiteProductTensorOp (T 0)
            (FiniteProbabilityMass.tensorPrefixOp Ttail n)
            (tensorPrefixLinearEval P E (n + 1) c) x
          =
        tensorPrefixLinearEval P E (n + 1) (tensorArrayNoiseCoeff η (n + 1) c) x
      rcases x with ⟨x0, xtail⟩
      let tailCoeff : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
        fun atail =>
          ∑ a0 : Fin (m + 1),
            c (a0, atail) * (E 0).basis a0 x0
      have hfiber :
          (fun ytail : NonemptyTensorPowerType Ω n =>
              tensorPrefixLinearEval P E (n + 1) c (x0, ytail))
            =
          tensorPrefixLinearEval Ptail Etail n tailCoeff := by
        funext ytail
        unfold tensorPrefixLinearEval tailCoeff
        calc
          (∑ a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1),
              c a * tensorPrefixBasis P E (n + 1) a (x0, ytail))
              =
            ∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
              c a * ((E 0).basis a.1 x0 *
                tensorPrefixBasis Ptail Etail n a.2 ytail) := by
              rfl
          _ =
            ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
              ∑ a0 : Fin (m + 1),
                c (a0, atail) * ((E 0).basis a0 x0 *
                  tensorPrefixBasis Ptail Etail n atail ytail) := by
              rw [← Finset.univ_product_univ, Finset.sum_product]
              rw [Finset.sum_comm]
          _ =
            ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
              (∑ a0 : Fin (m + 1),
                c (a0, atail) * (E 0).basis a0 x0) *
                tensorPrefixBasis Ptail Etail n atail ytail := by
              refine Finset.sum_congr rfl ?_
              intro atail _hatail
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro a0 _ha0
              ring
          _ =
            ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
              tailCoeff atail * tensorPrefixBasis Ptail Etail n atail ytail := by
              rfl
      have htail_x :
          FiniteProbabilityMass.tensorPrefixOp Ttail n
              (fun ytail : NonemptyTensorPowerType Ω n =>
                tensorPrefixLinearEval P E (n + 1) c (x0, ytail))
          =
          tensorPrefixLinearEval Ptail Etail n
            (tensorArrayNoiseCoeff η n tailCoeff) := by
        rw [hfiber]
        exact htail tailCoeff
      let headCoeff : Fin (m + 1) → ℝ :=
        fun a0 =>
          tensorPrefixLinearEval Ptail Etail n
            (tensorArrayNoiseCoeff η n (fun atail =>
              c (a0, atail))) xtail
      have hhead_input :
          (fun xhead : Ω =>
            FiniteProbabilityMass.tensorPrefixOp Ttail n
              (fun ytail : NonemptyTensorPowerType Ω n =>
                tensorPrefixLinearEval P E (n + 1) c (xhead, ytail))
              xtail)
            =
          (E 0).linearEval headCoeff := by
        funext xhead
        let localTailCoeff : NonemptyTensorPowerType (Fin (m + 1)) n → ℝ :=
          fun atail =>
            ∑ a0 : Fin (m + 1),
              c (a0, atail) * (E 0).basis a0 xhead
        have hlocal_fiber :
            (fun ytail : NonemptyTensorPowerType Ω n =>
                tensorPrefixLinearEval P E (n + 1) c (xhead, ytail))
              =
            tensorPrefixLinearEval Ptail Etail n localTailCoeff := by
          funext ytail
          unfold tensorPrefixLinearEval localTailCoeff
          calc
            (∑ a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1),
                c a * tensorPrefixBasis P E (n + 1) a (xhead, ytail))
                =
              ∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
                c a * ((E 0).basis a.1 xhead *
                  tensorPrefixBasis Ptail Etail n a.2 ytail) := by
                rfl
            _ =
              ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                ∑ a0 : Fin (m + 1),
                  c (a0, atail) * ((E 0).basis a0 xhead *
                    tensorPrefixBasis Ptail Etail n atail ytail) := by
                rw [← Finset.univ_product_univ, Finset.sum_product]
                rw [Finset.sum_comm]
            _ =
              ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                (∑ a0 : Fin (m + 1),
                  c (a0, atail) * (E 0).basis a0 xhead) *
                  tensorPrefixBasis Ptail Etail n atail ytail := by
                refine Finset.sum_congr rfl ?_
                intro atail _hatail
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro a0 _ha0
                ring
            _ =
              ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                localTailCoeff atail *
                  tensorPrefixBasis Ptail Etail n atail ytail := by
                rfl
        have hlocal_tail :
            FiniteProbabilityMass.tensorPrefixOp Ttail n
                (fun ytail : NonemptyTensorPowerType Ω n =>
                  tensorPrefixLinearEval P E (n + 1) c (xhead, ytail))
            =
            tensorPrefixLinearEval Ptail Etail n
              (tensorArrayNoiseCoeff η n localTailCoeff) := by
          rw [hlocal_fiber]
          exact htail localTailCoeff
        rw [hlocal_tail]
        unfold tensorPrefixLinearEval headCoeff tensorArrayNoiseCoeff localTailCoeff
        calc
          (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
              (η ^ tensorIndexDegree n atail *
                ∑ a0 : Fin (m + 1), c (a0, atail) * (E 0).basis a0 xhead) *
                tensorPrefixBasis Ptail Etail n atail xtail)
              =
            ∑ a0 : Fin (m + 1),
              (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                η ^ tensorIndexDegree n atail * c (a0, atail) *
                  tensorPrefixBasis Ptail Etail n atail xtail) *
                (E 0).basis a0 xhead := by
            calc
              (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                  (η ^ tensorIndexDegree n atail *
                    ∑ a0 : Fin (m + 1), c (a0, atail) * (E 0).basis a0 xhead) *
                    tensorPrefixBasis Ptail Etail n atail xtail)
                  =
                ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                  ∑ a0 : Fin (m + 1),
                    (η ^ tensorIndexDegree n atail *
                      (c (a0, atail) * (E 0).basis a0 xhead)) *
                      tensorPrefixBasis Ptail Etail n atail xtail := by
                refine Finset.sum_congr rfl ?_
                intro atail _hatail
                rw [Finset.mul_sum]
                rw [Finset.sum_mul]
              _ =
                ∑ a0 : Fin (m + 1),
                  ∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                    (η ^ tensorIndexDegree n atail *
                      (c (a0, atail) * (E 0).basis a0 xhead)) *
                      tensorPrefixBasis Ptail Etail n atail xtail := by
                rw [Finset.sum_comm]
              _ =
                ∑ a0 : Fin (m + 1),
                  (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                    η ^ tensorIndexDegree n atail * c (a0, atail) *
                      tensorPrefixBasis Ptail Etail n atail xtail) *
                    (E 0).basis a0 xhead := by
                refine Finset.sum_congr rfl ?_
                intro a0 _ha0
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl ?_
                intro atail _hatail
                ring
          _ =
            ∑ a0 : Fin (m + 1),
              headCoeff a0 * (E 0).basis a0 xhead := by
            rfl
      have hhead_diag := congrFun (hdiag 0 headCoeff) x0
      calc
        FiniteProbabilityMass.finiteProductTensorOp (T 0)
            (FiniteProbabilityMass.tensorPrefixOp Ttail n)
            (tensorPrefixLinearEval P E (n + 1) c) (x0, xtail)
            =
          T 0
            (fun xhead : Ω =>
              FiniteProbabilityMass.tensorPrefixOp Ttail n
                (fun ytail : NonemptyTensorPowerType Ω n =>
                  tensorPrefixLinearEval P E (n + 1) c (xhead, ytail))
                xtail) x0 := by
          rfl
        _ =
          T 0 ((E 0).linearEval headCoeff) x0 := by
          rw [hhead_input]
        _ =
          (E 0).linearEval
            (fun a0 : Fin (m + 1) => oneCoordNoiseCoeff η a0 * headCoeff a0)
            x0 := hhead_diag
        _ =
          tensorPrefixLinearEval P E (n + 1)
            (tensorArrayNoiseCoeff η (n + 1) c) (x0, xtail) := by
          unfold tensorPrefixLinearEval headCoeff tensorArrayNoiseCoeff
          calc
            (E 0).linearEval
                (fun a0 : Fin (m + 1) => oneCoordNoiseCoeff η a0 *
                  (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                    η ^ tensorIndexDegree n atail * c (a0, atail) *
                      tensorPrefixBasis Ptail Etail n atail xtail)) x0
                =
              ∑ a0 : Fin (m + 1),
                (oneCoordNoiseCoeff η a0 *
                  (∑ atail : NonemptyTensorPowerType (Fin (m + 1)) n,
                    η ^ tensorIndexDegree n atail * c (a0, atail) *
                      tensorPrefixBasis Ptail Etail n atail xtail)) *
                  (E 0).basis a0 x0 := by
              rfl
            _ =
              ∑ a : Fin (m + 1) × NonemptyTensorPowerType (Fin (m + 1)) n,
                (η ^ tensorIndexDegree (n + 1) a * c a) *
                  ((E 0).basis a.1 x0 *
                    tensorPrefixBasis Ptail Etail n a.2 xtail) := by
              rw [← Finset.univ_product_univ, Finset.sum_product]
              refine Finset.sum_congr rfl ?_
              intro a0 _ha0
              rw [Finset.mul_sum]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro atail _hatail
              rw [pow_tensorIndexDegree_succ (m := m) η n
                ((a0, atail) : NonemptyTensorPowerType (Fin (m + 1)) (n + 1))]
              ring
            _ =
              ∑ a : NonemptyTensorPowerType (Fin (m + 1)) (n + 1),
                (η ^ tensorIndexDegree (n + 1) a * c a) *
                  tensorPrefixBasis P E (n + 1) a (x0, xtail) := by
              rfl

end FiniteOrthonormalEnsemble

namespace MultilinearCoefficientModel

open Invariance.Mossel.FiniteOrthonormalEnsemble Probability

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- The degree of a multi-index is the number of its nonzero coordinates. -/
theorem degree_eq_sum_indicator
    (Q : MultilinearCoefficientModel n m) (σ : MultiIndex n m) :
    Q.degree σ = ∑ i : Fin n, if σ i = 0 then 0 else 1 := by
  unfold degree support
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  by_cases h : σ i = 0
  · simp [h]
  · simp [h]

/--
The recursive degree `tensorIndexDegree` of a basis index agrees with `MultiIndex` degree after
reindexing by `nonemptyTensorPowerFinEquiv`.
-/
theorem degree_nonemptyTensorPowerFinEquiv
    (Q : MultilinearCoefficientModel (n + 1) m)
    (a : NonemptyTensorPowerType (Fin (m + 1)) n) :
    Q.degree (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
      = tensorIndexDegree (m := m) n a := by
  induction n with
  | zero =>
      rw [degree_eq_sum_indicator, Fin.sum_univ_one]
      have hval :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) 0 a) 0
            = a := by
        rfl
      unfold tensorIndexDegree
      by_cases hzero :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) 0 a) 0 = 0
      · have ha : a = (0 : Fin (m + 1)) := hval.symm.trans hzero
        rw [ite_eq_left hzero, ite_eq_left ha]
      · have ha : a ≠ (0 : Fin (m + 1)) := by
          intro ha
          exact hzero (hval.trans ha)
        rw [ite_eq_right hzero, ite_eq_right ha]
  | succ n ih =>
      rw [degree_eq_sum_indicator]
      rw [Fin.sum_univ_succ]
      have htail :=
        ih
          ({ coeff := fun _σ : MultiIndex (n + 1) m => 0 } :
            MultilinearCoefficientModel (n + 1) m)
          a.2
      rw [degree_eq_sum_indicator] at htail
      have hzero :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (Fin (m + 1)) (n + 1) a) 0 = a.1 := by
        rfl
      have hsucc :
          ∀ i : Fin (n + 1),
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) (n + 1) a) i.succ =
              (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                (Fin (m + 1)) n a.2) i := by
        intro i
        rfl
      rw [hzero]
      have hsum :
          (∑ x : Fin (n + 1),
              if (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) (n + 1) a) x.succ = 0 then 0 else 1)
            =
          ∑ x : Fin (n + 1),
              if (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) n a.2) x = 0 then 0 else 1 := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [hsucc i]
      rw [hsum, htail]
      rfl

/--
Coefficient noise on `MultiIndex` models agrees with tensor-array coefficient
noise after the tensor-prefix reindexing.
-/
theorem tensorCoeff_noise_eq_tensorArrayNoiseCoeff
    (Q : MultilinearCoefficientModel (n + 1) m) (η : ℝ) :
    (Q.noise η).tensorCoeff =
      FiniteOrthonormalEnsemble.tensorArrayNoiseCoeff η n Q.tensorCoeff := by
  funext a
  unfold tensorCoeff FiniteOrthonormalEnsemble.tensorArrayNoiseCoeff noise
  change
    η ^ Q.degree
        (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) *
        Q.coeff
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
      =
    η ^ FiniteOrthonormalEnsemble.tensorIndexDegree (m := m) n a *
        Q.coeff
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a)
  rw [Q.degree_nonemptyTensorPowerFinEquiv a]

/--
The tensor-prefix product operator induced by one-coordinate diagonal actions
is exactly coefficient noise on multilinear tensor-prefix evaluations.
-/
theorem tensorPrefixOp_tensorPrefixEval_eq_noise
    (Q : MultilinearCoefficientModel (n + 1) m)
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (T : ℕ → (Ω → ℝ) → Ω → ℝ) {η : ℝ}
    (hdiag : FiniteOrthonormalEnsemble.OneCoordDiagonalAction P E T η) :
    FiniteProbabilityMass.tensorPrefixOp T n (Q.tensorPrefixEval P E)
      = (Q.noise η).tensorPrefixEval P E := by
  unfold tensorPrefixEval
  rw [FiniteOrthonormalEnsemble.tensorPrefixOp_tensorPrefixLinearEval_eq_tensorArrayNoise
    P E T hdiag n Q.tensorCoeff]
  rw [← Q.tensorCoeff_noise_eq_tensorArrayNoiseCoeff η]

end MultilinearCoefficientModel

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/--
Hypercontractivity of a product sequence from one-coordinate operators: if each `T i` is an
`L^p(P i) → L^q(P i)` contraction with `1 ≤ p ≤ q` and acts diagonally with multiplier `η`, then
the sequence is `(p, q, η)`-hypercontractive (`TensorPrefixHypercontractive`). This is the
finite-alphabet case of Mossel's Proposition 3.15, with Proposition 3.14 giving the contraction
of the product operator.
-/
theorem tensorPrefixHypercontractive_of_oneCoordDiagonalAction
    (P : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    (T : ℕ → (Ω → ℝ) → Ω → ℝ)
    {p q η : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hT : ∀ i : ℕ, FiniteProbabilityMass.FiniteLpContraction (P i) p q (T i))
    (hdiag : OneCoordDiagonalAction P E T η) :
    TensorPrefixHypercontractive P E p q η :=
  tensorPrefixHypercontractive_of_tensorPrefixOp_action P E T hp1 hpq hT
    (fun n Q => Q.tensorPrefixOp_tensorPrefixEval_eq_noise (n := n) P E T hdiag)

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
