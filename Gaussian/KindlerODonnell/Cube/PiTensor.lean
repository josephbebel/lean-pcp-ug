import Invariance.Mossel.Hypercontractivity.Tensorization

/-!
# Tensorization over `Fin n → X` (input to Kindler–O'Donnell Lemma 3.14)

Generic finite-product tensorization in the `Fin n → X` presentation used by
`Gaussian.KindlerODonnell.Cube.Hypercontractive` for Lemma 3.14 of G. Kindler and R. O'Donnell,
*Gaussian noise sensitivity and Fourier tails*:

* `piMass P n`: the product probability mass on `Fin n → X` (weight `∏ i, P.weight (w i)`);
* `kernelOp k`: the one-coordinate operator `f ↦ (x ↦ ∑ y, k x y * f y)`, and
  `piKernelOp k n`: its `n`-fold tensor power `F ↦ (w ↦ ∑ v, (∏ i, k (w i) (v i)) * F v)`;
* `piKernelOp_lpContraction`: if `kernelOp k` is an `L^p → L^q` contraction for `P`
  (`1 ≤ p ≤ q`), so is `piKernelOp k n` for `piMass P n` (induction on `n` via `Fin.cons`,
  using `Invariance.Mossel.FiniteProbabilityMass.finiteProductTensorOp_lpContraction`);
* product-function identities `piKernelOp_prod`, `piMass_avg_prod`.
-/

open scoped BigOperators
open Invariance.MOO Probability Probability

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube
namespace PiTensor

variable {X : Type*} [Fintype X]

/-- Product probability mass on `Fin n → X`. -/
def piMass (P : FiniteProbabilityMass X) (n : ℕ) : FiniteProbabilityMass (Fin n → X) where
  weight w := ∏ i, P.weight (w i)
  nonneg w := Finset.prod_nonneg fun i _ => P.nonneg _
  total := by
    classical
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => P.weight x)]
    simp [P.total]

/-- One-coordinate kernel operator. -/
def kernelOp (k : X → X → ℝ) (f : X → ℝ) : X → ℝ := fun x => ∑ y, k x y * f y

/-- Tensor power of a kernel operator on `Fin n → X`. -/
def piKernelOp (k : X → X → ℝ) (n : ℕ) (F : (Fin n → X) → ℝ) : (Fin n → X) → ℝ :=
  fun w => ∑ v : Fin n → X, (∏ i, k (w i) (v i)) * F v

/-- Splitting a sum over `Fin (n+1) → X` along `Fin.cons`. -/
lemma sum_fin_succ_pi {n : ℕ} (Φ : (Fin (n + 1) → X) → ℝ) :
    ∑ w : Fin (n + 1) → X, Φ w = ∑ x : X, ∑ w : Fin n → X, Φ (Fin.cons x w) := by
  rw [← (Fin.consEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma piMass_avg_succ (P : FiniteProbabilityMass X) {n : ℕ} (Φ : (Fin (n + 1) → X) → ℝ) :
    (piMass P (n + 1)).avg Φ =
      (P.prod (piMass P n)).avg (fun p => Φ (Fin.cons p.1 p.2)) := by
  unfold FiniteProbabilityMass.avg
  rw [sum_fin_succ_pi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  simp [piMass, FiniteProbabilityMass.prod, Fin.prod_univ_succ]

lemma lpNormReal_piMass_succ (P : FiniteProbabilityMass X) {n : ℕ} (q : ℝ)
    (Φ : (Fin (n + 1) → X) → ℝ) :
    lpNormReal (piMass P (n + 1)) q Φ =
      lpNormReal (P.prod (piMass P n)) q (fun p => Φ (Fin.cons p.1 p.2)) := by
  unfold lpNormReal lpMomentReal
  rw [piMass_avg_succ]

lemma piKernelOp_succ (k : X → X → ℝ) {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) (x : X)
    (w : Fin n → X) :
    piKernelOp k (n + 1) F (Fin.cons x w) =
      Invariance.Mossel.FiniteProbabilityMass.finiteProductTensorOp (kernelOp k) (piKernelOp k n)
        (fun p => F (Fin.cons p.1 p.2)) (x, w) := by
  unfold piKernelOp kernelOp Invariance.Mossel.FiniteProbabilityMass.finiteProductTensorOp
  rw [sum_fin_succ_pi]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Tensorization.** If `kernelOp k` is an `L^p → L^q` contraction for `P` with `1 ≤ p ≤ q`,
then for every `n` its tensor power `piKernelOp k n` is an `L^p → L^q` contraction for
`piMass P n`. -/
theorem piKernelOp_lpContraction (P : FiniteProbabilityMass X) (k : X → X → ℝ)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hT : Invariance.Mossel.FiniteProbabilityMass.FiniteLpContraction P p q (kernelOp k)) :
    ∀ n : ℕ, Invariance.Mossel.FiniteProbabilityMass.FiniteLpContraction (piMass P n) p q
      (piKernelOp k n)
  | 0 => by
      intro F
      have hp : 0 < p := by linarith
      have hq : 0 < q := by linarith
      have hF : F = fun _ => F (fun i => Fin.elim0 i) := by
        funext w; congr 1; funext i; exact Fin.elim0 i
      have hTF : piKernelOp k 0 F = fun _ => F (fun i => Fin.elim0 i) := by
        funext w
        unfold piKernelOp
        rw [Fintype.sum_unique]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        exact congrArg F (Subsingleton.elim _ _)
      rw [hTF, lpNormReal_const _ hq]
      conv_rhs => rw [hF]
      rw [lpNormReal_const _ hp]
  | n + 1 => by
      intro F
      have hcons : (fun p : X × (Fin n → X) => piKernelOp k (n + 1) F (Fin.cons p.1 p.2)) =
          Invariance.Mossel.FiniteProbabilityMass.finiteProductTensorOp (kernelOp k) (piKernelOp k n)
            (fun p => F (Fin.cons p.1 p.2)) := by
        funext p
        exact piKernelOp_succ k F p.1 p.2
      rw [lpNormReal_piMass_succ, lpNormReal_piMass_succ, hcons]
      exact Invariance.Mossel.FiniteProbabilityMass.finiteProductTensorOp_lpContraction P (piMass P n)
        hp1 hpq hT (piKernelOp_lpContraction P k hp1 hpq hT n) _

/-- `piKernelOp` on a product function. -/
lemma piKernelOp_prod (k : X → X → ℝ) {n : ℕ} (φ : Fin n → X → ℝ) (w : Fin n → X) :
    piKernelOp k n (fun v => ∏ i, φ i (v i)) w = ∏ i, kernelOp k (φ i) (w i) := by
  classical
  unfold piKernelOp kernelOp
  rw [Fintype.prod_sum (fun i y => k (w i) y * φ i y)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Expectation of a product function under `piMass`. -/
lemma piMass_avg_prod (P : FiniteProbabilityMass X) {n : ℕ} (φ : Fin n → X → ℝ) :
    (piMass P n).avg (fun w => ∏ i, φ i (w i)) = ∏ i, P.avg (φ i) := by
  classical
  unfold FiniteProbabilityMass.avg
  rw [Fintype.prod_sum (fun i y => P.weight y * φ i y)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- Linearity of `piKernelOp` over finite sums. -/
lemma piKernelOp_sum (k : X → X → ℝ) {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (G : ι → (Fin n → X) → ℝ) (w : Fin n → X) :
    piKernelOp k n (fun v => ∑ j ∈ s, c j * G j v) w = ∑ j ∈ s, c j * piKernelOp k n (G j) w := by
  unfold piKernelOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end PiTensor
end Cube
end Gaussian.KindlerODonnell
