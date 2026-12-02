import Grassmann.Pseudorandom.RowSpace.Pairwise
import Grassmann.HGraph.FourRowSpan

/-!
# Fourth moments of averaged lifts

This file formalizes the finite expansion at the start of Section 2.6 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). The main input
of that section is a bound on every four-map correlation term (Theorem 2.15). The lemmas here turn
such a bound into a bound on the fourth moment of the averaged lift `averageLift f`: expanding the
fourth power, grouping the four-tuples of full-row-rank maps by the dimension `d` of the span of
their rowspaces, cancelling the `2^(d l)` subspace-count factor against a correlation bound
`C / 2^(d l)`, and summing over `d ≤ 4i`. The last result,
`avg_averageLift_pow_four_le_paper_constant_of_forall_abs`, gives the upper bound
`2^(25 r³) η ε` of equation (2).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v w

section
open Grassmann.FullRowRankMap

/--
Exact fourth-power expansion for `averageLift`.  This is the formal counterpart
of expanding
`(β_{i,i}^{-1} ∑_M f(Mx))^4` before grouping by row-space data.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_eq_inv_card_pow_four_mul_sum
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4) =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap κ ι,
          Probability.avg (fun x : HVertex ι V =>
            ∏ s : Fin 4,
              f (tupleLinearMapAction
                ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
  classical
  let c : ℝ := (Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹
  let term : FullRowRankMap κ ι → HVertex ι V → ℝ := fun A x =>
    f (tupleLinearMapAction ((A : FullRowRankMap κ ι) :
      (κ → F2) →ₗ[F2] (ι → F2)) x)
  calc
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4)
        = Probability.avg (fun x : HVertex ι V => c ^ 4 * (∑ A, term A x) ^ 4) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [averageLift, c, term]
          ring
    _ = c ^ 4 * Probability.avg (fun x : HVertex ι V => (∑ A, term A x) ^ 4) := by
          rw [Probability.avg_mul_left]
    _ = c ^ 4 *
          Probability.avg (fun x : HVertex ι V =>
            ∑ A : Fin 4 → FullRowRankMap κ ι, ∏ s : Fin 4, term (A s) x) := by
          congr 1
          apply Probability.avg_eq_of_const
          intro x
          rw [Fintype.sum_pow]
    _ = c ^ 4 *
          ∑ A : Fin 4 → FullRowRankMap κ ι,
            Probability.avg (fun x : HVertex ι V => ∏ s : Fin 4, term (A s) x) := by
          rw [Probability.avg_sum_comm]
    _ = ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
          ∑ A : Fin 4 → FullRowRankMap κ ι,
            Probability.avg (fun x : HVertex ι V =>
              ∏ s : Fin 4,
                f (tupleLinearMapAction
                  ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
          rfl

/--
If every four-map correlation term is at most `K`, then the fourth moment of
the averaged lift is at most the fourth power of the rectangular/square
full-row-rank count ratio times `K`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) {K : ℝ}
    (hK : ∀ A : Fin 4 → FullRowRankMap κ ι,
      Probability.avg (fun x : HVertex ι V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x)) ≤ K) :
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4) ≤
      ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
        (Fintype.card (FullRowRankMap κ κ) : ℝ)) ^ 4 * K := by
  classical
  have : Nonempty (FullRowRankMap κ κ) := ⟨FullRowRankMap.id κ⟩
  let c : ℝ := (Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹
  have hcard_square : (Fintype.card (FullRowRankMap κ κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (FullRowRankMap κ κ) ≠ 0)
  have hsum :
      (∑ A : Fin 4 → FullRowRankMap κ ι,
        Probability.avg (fun x : HVertex ι V =>
          ∏ s : Fin 4,
            f (tupleLinearMapAction
              ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x))) ≤
        ∑ _A : Fin 4 → FullRowRankMap κ ι, K := by
    apply Finset.sum_le_sum
    intro A _
    exact hK A
  rw [avg_averageLift_pow_four_eq_inv_card_pow_four_mul_sum f]
  calc
    ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
        (∑ A : Fin 4 → FullRowRankMap κ ι,
          Probability.avg (fun x : HVertex ι V =>
            ∏ s : Fin 4,
              f (tupleLinearMapAction
                ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x)))
        ≤ ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
            ∑ _A : Fin 4 → FullRowRankMap κ ι, K := by
          exact mul_le_mul_of_nonneg_left hsum (pow_nonneg (by positivity) 4)
    _ = ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) ^ 4 * K := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rw [Fintype.card_fun]
          norm_num
          field_simp [hcard_square]

/--
Varying-bound form of the fourth-moment reduction.  This is the bookkeeping
needed before grouping the four-map tuples by the dimension of their generated
row-space span.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_card_pow_four_mul_sum_of_forall
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) (K : (Fin 4 → FullRowRankMap κ ι) → ℝ)
    (hK : ∀ A : Fin 4 → FullRowRankMap κ ι,
      Probability.avg (fun x : HVertex ι V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x)) ≤ K A) :
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4) ≤
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap κ ι, K A := by
  classical
  have hsum :
      (∑ A : Fin 4 → FullRowRankMap κ ι,
        Probability.avg (fun x : HVertex ι V =>
          ∏ s : Fin 4,
            f (tupleLinearMapAction
              ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x))) ≤
        ∑ A : Fin 4 → FullRowRankMap κ ι, K A := by
    apply Finset.sum_le_sum
    intro A _
    exact hK A
  rw [avg_averageLift_pow_four_eq_inv_card_pow_four_mul_sum f]
  exact mul_le_mul_of_nonneg_left hsum (pow_nonneg (by positivity) 4)

/--
Absolute-value form of
`avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall`, matching the
shape of TR18-006 Theorem 2.15.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall_abs
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) {K : ℝ}
    (hK : ∀ A : Fin 4 → FullRowRankMap κ ι,
      |Probability.avg (fun x : HVertex ι V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x))| ≤ K) :
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4) ≤
      ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
        (Fintype.card (FullRowRankMap κ κ) : ℝ)) ^ 4 * K := by
  apply avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall
  intro A
  exact (le_abs_self _).trans (hK A)

/--
Varying absolute-value form of the fourth-moment reduction, matching the
absolute correlation estimates in TR18-006.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_card_pow_four_mul_sum_of_forall_abs
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) (K : (Fin 4 → FullRowRankMap κ ι) → ℝ)
    (hK : ∀ A : Fin 4 → FullRowRankMap κ ι,
      |Probability.avg (fun x : HVertex ι V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap κ ι) : (κ → F2) →ₗ[F2] (ι → F2)) x))| ≤ K A) :
    Probability.avg (fun x : HVertex ι V =>
        (averageLift (κ := κ) (ι := ι) (V := V) f x) ^ 4) ≤
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap κ ι, K A := by
  apply avg_averageLift_pow_four_le_inv_card_pow_four_mul_sum_of_forall
  intro A
  exact (le_abs_self _).trans (hK A)

/-- Fin-indexed `β` notation form of the fourth-power expansion. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_eq_inv_beta_pow_four_mul_sum
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) =
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
          Probability.avg (fun x : HVertex (Fin l) V =>
            ∏ s : Fin 4,
              f (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin i) (Fin l)) :
                  (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) := by
  simpa [beta] using
    (avg_averageLift_pow_four_eq_inv_card_pow_four_mul_sum
      (κ := Fin i) (ι := Fin l) (V := V) f)

/-- Fin-indexed `β` notation form of the four-correlation-to-fourth-moment reduction. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_beta_ratio_pow_four_mul_of_forall
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {K : ℝ}
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) ≤ K) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i l : ℝ) / (beta i i : ℝ)) ^ 4 * K := by
  simpa [beta] using
    (avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall
      (κ := Fin i) (ι := Fin l) (V := V) f hK)

/-- Fin-indexed `β` notation form of the varying-bound fourth-moment reduction. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_of_forall
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ)
    (K : (Fin 4 → FullRowRankMap (Fin i) (Fin l)) → ℝ)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) ≤ K A) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K A := by
  simpa [beta] using
    (avg_averageLift_pow_four_le_inv_card_pow_four_mul_sum_of_forall
      (κ := Fin i) (ι := Fin l) (V := V) f K hK)

/-- Fin-indexed absolute-value form matching TR18-006 Theorem 2.15. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_beta_ratio_pow_four_mul_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {K : ℝ}
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤ K) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i l : ℝ) / (beta i i : ℝ)) ^ 4 * K := by
  simpa [beta] using
    (avg_averageLift_pow_four_le_card_ratio_pow_four_mul_of_forall_abs
      (κ := Fin i) (ι := Fin l) (V := V) f hK)

/-- Fin-indexed varying absolute-value form matching TR18-006 Theorem 2.15. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ)
    (K : (Fin 4 → FullRowRankMap (Fin i) (Fin l)) → ℝ)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤ K A) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K A := by
  simpa [beta] using
    (avg_averageLift_pow_four_le_inv_card_pow_four_mul_sum_of_forall_abs
      (κ := Fin i) (ι := Fin l) (V := V) f K hK)

/--
Dimension-grouped fourth-moment reduction.  If every four-correlation is bounded
by a nonnegative quantity depending only on the dimension of the generated
four-row-space span, then the fourth moment is bounded by the sum of the
dimension-fiber cardinality estimates from TR18-006 Section 2.6.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_spanDim_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) (K : ℕ → ℝ) (hK_nonneg : ∀ d, 0 ≤ K d)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤ K (fourRowSpaceDim A)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (l + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
  classical
  have hbase :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_of_forall_abs
      (i := i) (l := l) (V := V) f (fun A => K (fourRowSpaceDim A)) hK
  have hsum :
      (∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K (fourRowSpaceDim A)) ≤
        ∑ d : Fin (l + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
    rw [sum_fourMaps_dimWeight_eq_sum_fourMapsWithSpanDim]
    apply Finset.sum_le_sum
    intro d _
    exact sum_fourMapsWithSpanDim_le_two_pow_mul i d.1 l (fun _A => K d.1)
      (fun _A => le_rfl) (hK_nonneg d.1)
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
        ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
            ∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K (fourRowSpaceDim A) :=
          hbase
    _ ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (l + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
          exact mul_le_mul_of_nonneg_left hsum (pow_nonneg (by positivity) 4)

/--
Dimension-grouped fourth-moment reduction for correlation bounds of the paper's form: if every
four-correlation with span dimension `d` is at most `C / 2^(d*l)` in absolute value, with
`0 ≤ C`, the `2^(d*l)` subspace-count factor cancels and the fourth moment is at most
`β_{i,i}^{-4} ∑_{d ≤ l} 2^(4 i d) C`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_four_mul_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        C / (2 : ℝ) ^ (fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (l + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
  classical
  have hgroup :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_spanDim_of_forall_abs
      (i := i) (l := l) (V := V) f
      (fun d => C / (2 : ℝ) ^ (d * l))
      (fun d => div_nonneg hC (by positivity)) hK
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
        ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
            ∑ d : Fin (l + 1),
              (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) *
                (C / (2 : ℝ) ^ (d.1 * l)) :=
          hgroup
    _ = ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (l + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          have hpow : ((2 : ℝ) ^ (d.1 * l)) ≠ 0 := pow_ne_zero _ (by norm_num)
          calc
            (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) *
                (C / (2 : ℝ) ^ (d.1 * l))
                = ((2 : ℝ) ^ (d.1 * l) * (2 : ℝ) ^ (4 * i * d.1)) *
                    (C / (2 : ℝ) ^ (d.1 * l)) := by
                  rw [pow_add]
            _ = (2 ^ (4 * i * d.1) : ℝ) * C := by
                  field_simp [hpow]

/--
Dimension-grouped fourth-moment reduction using the intrinsic range
`0 ≤ d ≤ 4*i` for the generated four-row-space span.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_spanDim_fourBound_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) (K : ℕ → ℝ) (hK_nonneg : ∀ d, 0 ≤ K d)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤ K (fourRowSpaceDim A)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (4 * i + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
  classical
  have hbase :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_of_forall_abs
      (i := i) (l := l) (V := V) f (fun A => K (fourRowSpaceDim A)) hK
  have hsum :
      (∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K (fourRowSpaceDim A)) ≤
        ∑ d : Fin (4 * i + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
    rw [sum_fourMaps_dimWeight_eq_sum_fourMapsWithSpanDim_fourBound]
    apply Finset.sum_le_sum
    intro d _
    exact sum_fourMapsWithSpanDim_le_two_pow_mul i d.1 l (fun _A => K d.1)
      (fun _A => le_rfl) (hK_nonneg d.1)
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
        ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
            ∑ A : Fin 4 → FullRowRankMap (Fin i) (Fin l), K (fourRowSpaceDim A) :=
          hbase
    _ ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (4 * i + 1), (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) * K d.1 := by
          exact mul_le_mul_of_nonneg_left hsum (pow_nonneg (by positivity) 4)

/--
The reduction of `avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_four_mul_of_forall_abs`
with the sum restricted to the range `d ≤ 4*i` of possible span dimensions: the fourth moment is at
most `β_{i,i}^{-4} ∑_{d ≤ 4i} 2^(4 i d) C`. The bound does not depend on the ambient dimension `l`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_fourBound_four_mul_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        C / (2 : ℝ) ^ (fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
  classical
  have hgroup :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_spanDim_fourBound_of_forall_abs
      (i := i) (l := l) (V := V) f
      (fun d => C / (2 : ℝ) ^ (d * l))
      (fun d => div_nonneg hC (by positivity)) hK
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
        ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
            ∑ d : Fin (4 * i + 1),
              (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) *
                (C / (2 : ℝ) ^ (d.1 * l)) :=
          hgroup
    _ = ((beta i i : ℝ)⁻¹) ^ 4 *
        ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          have hpow : ((2 : ℝ) ^ (d.1 * l)) ≠ 0 := pow_ne_zero _ (by norm_num)
          calc
            (2 ^ (d.1 * l + 4 * i * d.1) : ℝ) *
                (C / (2 : ℝ) ^ (d.1 * l))
                = ((2 : ℝ) ^ (d.1 * l) * (2 : ℝ) ^ (4 * i * d.1)) *
                    (C / (2 : ℝ) ^ (d.1 * l)) := by
                  rw [pow_add]
            _ = (2 ^ (4 * i * d.1) : ℝ) * C := by
                  field_simp [hpow]

/-- The residual `d ≤ 4*i` dimension sum is bounded by its largest summand. -/
theorem _root_.Grassmann.FullRowRankMap.sum_fourBound_four_mul_le (i : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C) ≤
      (4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C) := by
  classical
  calc
    (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C)
        ≤ ∑ _d : Fin (4 * i + 1), ((2 : ℝ) ^ (16 * i * i) * C) := by
          apply Finset.sum_le_sum
          intro d _
          have hd : d.1 ≤ 4 * i := Nat.le_of_lt_succ d.isLt
          have hexp : 4 * i * d.1 ≤ 16 * i * i := by
            nlinarith
          have hpow : (2 ^ (4 * i * d.1) : ℝ) ≤ (2 : ℝ) ^ (16 * i * i) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
          exact mul_le_mul_of_nonneg_right hpow hC
    _ = (4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          simp

/-- A finite geometric sum with ratio at least two is at most twice its last term. -/
theorem _root_.Grassmann.FullRowRankMap.sum_range_pow_le_two_mul_last {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), q ^ d) ≤ 2 * q ^ n := by
  have hq_nonneg : 0 ≤ q := by linarith
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show n.succ + 1 = (n + 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      have hpow_nonneg : 0 ≤ q ^ n := pow_nonneg hq_nonneg n
      calc
        (∑ d ∈ Finset.range (n + 1), q ^ d) + q ^ (n + 1)
            ≤ 2 * q ^ n + q ^ (n + 1) := by
              exact add_le_add ih le_rfl
        _ = (2 + q) * q ^ n := by
              rw [pow_succ']
              ring
        _ ≤ (2 * q) * q ^ n := by
              exact mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg
        _ = 2 * q ^ (n + 1) := by
              rw [pow_succ']
              ring

/--
Geometric-series bound on the `d ≤ 4*i` sum: `∑_{d ≤ 4i} 2^(4 i d) ≤ 2^(16 i² + 1)`. This sharper
bound (compared with `sum_fourBound_four_mul_le`) gives the constant `2^(25 r³)` of the paper,
including the case `r = 1`.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_fourBound_four_mul_le_two_pow_succ_square (i : ℕ) :
    (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ)) ≤
      (2 : ℝ) ^ (16 * i * i + 1) := by
  by_cases hi : i = 0
  · subst i
    norm_num
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
    have hratio : (2 : ℝ) ≤ (2 : ℝ) ^ (4 * i) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (4 * i) := by
              exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    calc
      (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ))
          = ∑ d ∈ Finset.range (4 * i + 1), ((2 : ℝ) ^ (4 * i)) ^ d := by
            rw [Fin.sum_univ_eq_sum_range
              (fun d => (2 : ℝ) ^ (4 * i * d))]
            apply Finset.sum_congr rfl
            intro d _
            rw [pow_mul]
      _ ≤ 2 * ((2 : ℝ) ^ (4 * i)) ^ (4 * i) :=
            sum_range_pow_le_two_mul_last hratio (4 * i)
      _ = (2 : ℝ) ^ (16 * i * i + 1) := by
            rw [← pow_mul]
            calc
              2 * (2 : ℝ) ^ ((4 * i) * (4 * i))
                  = (2 : ℝ) ^ 1 * (2 : ℝ) ^ ((4 * i) * (4 * i)) := by
                    norm_num
              _ = (2 : ℝ) ^ (1 + (4 * i) * (4 * i)) := by
                    rw [← pow_add]
              _ = (2 : ℝ) ^ (16 * i * i + 1) := by
                    have hnat : 1 + (4 * i) * (4 * i) = 16 * i * i + 1 := by
                      ring
                    rw [hnat]

/-- Weighted form of `sum_fourBound_four_mul_le_two_pow_succ_square`. -/
theorem _root_.Grassmann.FullRowRankMap.sum_fourBound_four_mul_le_two_pow_succ_square_mul (i : ℕ) {C : ℝ}
    (hC : 0 ≤ C) :
    (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C) ≤
      (2 : ℝ) ^ (16 * i * i + 1) * C := by
  calc
    (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C)
        = (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ)) * C := by
          rw [Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (16 * i * i + 1) * C := by
          exact mul_le_mul_of_nonneg_right (sum_fourBound_four_mul_le_two_pow_succ_square i)
            hC

/--
Crude constant form of the Section 2.6 grouped reduction: under correlation bounds
`C / 2^(d*l)`, the fourth moment is at most `β_{i,i}^{-4} (4i + 1) 2^(16 i²) C`, bounding the
`d ≤ 4*i` sum by its number of terms times its largest term.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_inv_beta_pow_four_mul_card_fourBound_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        C / (2 : ℝ) ^ (fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      ((beta i i : ℝ)⁻¹) ^ 4 *
        ((4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C)) := by
  have hgroup :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_fourBound_four_mul_of_forall_abs
      (i := i) (l := l) (V := V) f hC hK
  exact hgroup.trans
    (mul_le_mul_of_nonneg_left (sum_fourBound_four_mul_le i hC) (pow_nonneg (by positivity) 4))

/-- The square full-rank normalizing denominator contributes a factor at most one. -/
theorem _root_.Grassmann.FullRowRankMap.inv_beta_self_pow_four_le_one (i : ℕ) :
    ((beta i i : ℝ)⁻¹) ^ 4 ≤ 1 := by
  have hbeta : (1 : ℝ) ≤ beta i i := by
    exact_mod_cast Nat.succ_le_of_lt (beta_self_pos i)
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hbeta)

/--
The crude constant form `(4i + 1) 2^(16 i²) C` of the Section 2.6 grouped reduction, with the
normalizing factor `β_{i,i}^{-4} ≤ 1` dropped.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_card_fourBound_of_forall_abs
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        C / (2 : ℝ) ^ (fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      (4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C) := by
  have hbound :=
    avg_averageLift_pow_four_le_inv_beta_pow_four_mul_card_fourBound_of_forall_abs
      (i := i) (l := l) (V := V) f hC hK
  have htail_nonneg : 0 ≤ (4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hC)
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
        ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
            ((4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C)) :=
          hbound
    _ ≤ 1 * ((4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C)) := by
          exact mul_le_mul_of_nonneg_right (inv_beta_self_pow_four_le_one i) htail_nonneg
    _ = (4 * i + 1 : ℝ) * ((2 : ℝ) ^ (16 * i * i) * C) := by
          ring

/--
Paper-constant form of the Section 2.6 reduction. If `i ≤ r`, `0 ≤ η`, `0 ≤ ε`, and every
four-map correlation with span dimension `d` is at most `2^(7 r³) η ε / 2^(d*l)` in absolute value
(the bound of Theorem 2.15), then the fourth moment of the averaged lift is at most
`2^(25 r³) η ε`, the upper bound of equation (2).
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_pow_four_le_paper_constant_of_forall_abs
    {i l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) (hir : i ≤ r) {η ε : ℝ}
    (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hK : ∀ A : Fin 4 → FullRowRankMap (Fin i) (Fin l),
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          f (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin i) (Fin l)) :
              (Fin i → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * r ^ 3) * η * ε) / (2 : ℝ) ^ (fourRowSpaceDim A * l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
      (2 : ℝ) ^ (25 * r ^ 3) * η * ε := by
  let C : ℝ := (2 : ℝ) ^ (7 * r ^ 3) * η * ε
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by positivity) hη) hε
  by_cases hr : r = 0
  · have hi : i = 0 := by omega
    subst r
    subst i
    have hbound :=
      avg_averageLift_pow_four_le_card_fourBound_of_forall_abs
        (i := 0) (l := l) (V := V) f hC hK
    simpa [C] using hbound
  · have hgroup :=
      avg_averageLift_pow_four_le_inv_beta_pow_four_mul_sum_fourBound_four_mul_of_forall_abs
        (i := i) (l := l) (V := V) f hC hK
    have hsum_nonneg :
        0 ≤ ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
      apply Finset.sum_nonneg
      intro d _
      exact mul_nonneg (by positivity) hC
    have hdrop :
        Probability.avg (fun x : HVertex (Fin l) V =>
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
          ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by
      calc
        Probability.avg (fun x : HVertex (Fin l) V =>
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
            ≤ ((beta i i : ℝ)⁻¹) ^ 4 *
                ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C :=
              hgroup
        _ ≤ 1 * (∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C) := by
              exact mul_le_mul_of_nonneg_right (inv_beta_self_pow_four_le_one i) hsum_nonneg
        _ = ∑ d : Fin (4 * i + 1), (2 ^ (4 * i * d.1) : ℝ) * C := by ring
    have hsum_bound :
        Probability.avg (fun x : HVertex (Fin l) V =>
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4) ≤
          (2 : ℝ) ^ (16 * i * i + 1) * C :=
      hdrop.trans (sum_fourBound_four_mul_le_two_pow_succ_square_mul i hC)
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hexp : 16 * i * i + 1 + 7 * r ^ 3 ≤ 25 * r ^ 3 := by
      have hi_sq_le : i * i ≤ r * r := Nat.mul_le_mul hir hir
      have hr_sq_le_cube : r * r ≤ r ^ 3 := by
        have hr_one : 1 ≤ r := Nat.succ_le_of_lt hrpos
        calc
          r * r = r * r * 1 := by ring
          _ ≤ r * r * r := Nat.mul_le_mul_left (r * r) hr_one
          _ = r ^ 3 := by ring
      have hi_sq_le_cube : i * i ≤ r ^ 3 := hi_sq_le.trans hr_sq_le_cube
      have h16 : 16 * i * i ≤ 16 * r ^ 3 := by
        nlinarith
      have hcube_pos : 1 ≤ r ^ 3 := Nat.succ_le_of_lt (pow_pos hrpos 3)
      have h1 : 1 ≤ 2 * r ^ 3 := by
        nlinarith
      omega
    have hmass_nonneg : 0 ≤ η * ε := mul_nonneg hη hε
    calc
      Probability.avg (fun x : HVertex (Fin l) V =>
          (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) ^ 4)
          ≤ (2 : ℝ) ^ (16 * i * i + 1) * C := hsum_bound
      _ = (2 : ℝ) ^ (16 * i * i + 1 + 7 * r ^ 3) * (η * ε) := by
            dsimp [C]
            calc
              (2 : ℝ) ^ (16 * i * i + 1) *
                  ((2 : ℝ) ^ (7 * r ^ 3) * η * ε)
                  = ((2 : ℝ) ^ (16 * i * i + 1) *
                      (2 : ℝ) ^ (7 * r ^ 3)) * (η * ε) := by ring
              _ = (2 : ℝ) ^ (16 * i * i + 1 + 7 * r ^ 3) * (η * ε) := by
                    rw [pow_add]
                    ring
      _ ≤ (2 : ℝ) ^ (25 * r ^ 3) * (η * ε) := by
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp) hmass_nonneg
      _ = (2 : ℝ) ^ (25 * r ^ 3) * η * ε := by ring

end

end Grassmann.Pseudorandom
