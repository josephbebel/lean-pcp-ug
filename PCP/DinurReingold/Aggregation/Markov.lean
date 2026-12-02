import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The Markov chains `G_{x,i}` and their second eigenvalue (Dinur–Reingold, Appendix A)

This file formalizes **Definition A.3** and **Proposition A.4** of Dinur and Reingold,
*Assignment Testers: Towards a Combinatorial Proof of the PCP Theorem*: the spectral input to
the soundness of the consistency test for rotation-consistent tables (Theorem 4.10,
`PCP.DinurReingold.consistency_soundness_rotationConsistent`).

## The chain

For `i : Fin ℓ` and `x : V` (the paper's `X` is our `V`), `Vxi V ℓ i x` is the paper's
`V_{x,i} = {x̄ ∈ X̄ | x̄_i = x}`. The chain `G_{x,i}` moves from `x̄` to `x̄'` by keeping the
`i`-th coordinate at `x` and, for each `j ≠ i` independently, keeping `x̄'_j = x̄_j` with
probability `α` and resampling `x̄'_j` uniformly in `V` otherwise. Its transition probability is
therefore the product over `j ≠ i` of the one-coordinate kernel

`stepKernel α a b = α * [b = a] + (1 - α)/|V|`.

We work with the associated *averaging operator* `Gstep` (the action of the transition matrix
`A_{x,i}` on functions, `(A f)(x̄) = 𝔼[f(x̄') | x̄]`) rather than with a `Matrix`; all
statements are `Finset` sums, and the result is the `L²` bound used in Appendix A's
Cauchy–Schwarz argument (Proposition A.12).

## Main results

* `A0op` is the paper's one-coordinate matrix `A⁰ = (1-α) K_{|X|} + α I_{|X|}`, and
  `A0op_eq_smul_of_sum_eq_zero` is the paper's statement that on the mean-zero subspace
  (`∑ v, g v = 0`, i.e. `P ⊥ 𝟙`) one has `A⁰ P = α • P` exactly.
* `prodOp` is the `m`-fold tensor power of `A⁰`, and
  - `prodOp_l2sq_le`: it is an `L²` contraction (`0 ≤ α ≤ 1`);
  - `prodOp_l2sq_le_of_sum_eq_zero`: on mean-zero functions,
    `‖A^{⊗m} F‖² ≤ α² ‖F‖²`.
  Both are proved by induction on `m` through the one-coordinate splitting
  `prodOp_cons` (`A ⊗ A^{⊗m} = (α · dev) ⊕ mean`), which is the formal content of the paper's
  footnote "each eigenvector of `A_{x,i}` corresponds to an `(ℓ-1)`-tuple of eigenvectors of
  `A⁰`"; no spectral theorem is used.
* `Gstep_l2sq_le_of_sum_eq_zero` / `Gstep_l2_le_of_sum_eq_zero`: **Proposition A.4**, in operator
  form. For mean-zero `f` on `V_{x,i}`, `‖A_{x,i} f‖₂ ≤ α ‖f‖₂`; i.e. the second eigenvalue of
  `A_{x,i}` is at most `α`.
* `Gstep_eq_smul_of_single_coord`: the matching lower bound (`α` is attained, so the second
  eigenvalue is exactly `α`, as the paper asserts): a function depending on a single coordinate
  `k ≠ i` through a mean-zero `g : V → ℝ` satisfies `A_{x,i} f = α • f`.
* `Gstep_const`: the top eigenvalue, `A_{x,i} 𝟙 = 𝟙` (`A_{x,i}` is stochastic).
* `card_Vxi`: Definition A.3's side remark `|V_{x,i}| = |X|^{ℓ-1}`.

The rest of Appendix A (the auxiliary test `T'` and the bad event `B` of Definitions A.5/A.6,
Propositions A.7, A.10, A.11, the mixing lemma for a skewed initial distribution of
Proposition A.12, and Lemmas A.8/A.9) is in the other `PCP.DinurReingold.Aggregation` modules.
The identification of this chain's product kernel with the coin-and-resample sampler of the test
is `sum_coinAt_filler_eq_Gkernel` and `sum_coinAt_filler_eq_Gstep`.
-/

namespace PCP.DinurReingold
section

noncomputable section

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## `L²` notation -/

/-- Squared `L²` norm (unnormalized: a plain sum of squares) of a function on a finite type. -/
def l2sq {β : Type} [Fintype β] (F : β → ℝ) : ℝ := ∑ b, (F b) ^ 2

theorem l2sq_nonneg {β : Type} [Fintype β] (F : β → ℝ) : 0 ≤ l2sq F :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## The one-coordinate kernel and the matrix `A⁰` (Definition A.3, Proposition A.4) -/

/-- The one-coordinate transition weight of Definition A.3: from `a`, the chain stays at `a` with
probability `α` and jumps to a uniformly random element otherwise.  As a matrix this is the
paper's `A⁰ = (1-α) K_{|X|} + α I_{|X|}`. -/
def stepKernel (α : ℝ) (a b : V) : ℝ :=
  α * (if b = a then 1 else 0) + (1 - α) / (Fintype.card V : ℝ)

/-- The averaging operator of `stepKernel`, i.e. the paper's `A⁰` acting on functions:
`(A⁰ g)(v) = (1-α) · (𝔼 g) + α · g v`. -/
def A0op (α : ℝ) (g : V → ℝ) : V → ℝ :=
  fun v => (1 - α) * (∑ w, g w) / (Fintype.card V : ℝ) + α * g v

theorem A0op_apply_eq_sum (α : ℝ) (g : V → ℝ) (v : V) :
    A0op α g v = ∑ w, stepKernel α v w * g w := by
  have : ∀ w : V, stepKernel α v w * g w
      = (if w = v then α * g w else 0) + (1 - α) / (Fintype.card V : ℝ) * g w := by
    intro w
    unfold stepKernel
    by_cases h : w = v <;> simp [h]
    ring
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib, Finset.sum_ite_eq'
    Finset.univ v (fun w => α * g w), ← Finset.mul_sum]
  simp only [Finset.mem_univ, ite_true]
  unfold A0op
  ring

omit [DecidableEq V] in
theorem A0op_add (α : ℝ) (g h : V → ℝ) :
    A0op α (fun v => g v + h v) = fun v => A0op α g v + A0op α h v := by
  funext v
  unfold A0op
  rw [Finset.sum_add_distrib]
  ring

omit [DecidableEq V] in
theorem A0op_smul (α c : ℝ) (g : V → ℝ) :
    A0op α (fun v => c * g v) = fun v => c * A0op α g v := by
  funext v
  unfold A0op
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq V] in
/-- **Proposition A.4, one-coordinate case (exact).**  If `P` is perpendicular to the all-ones
vector (`∑ v, P v = 0`) then `A⁰ P = α · P` exactly, since `K_{|X|} P = 0`.  This is the paper's
own computation `((1-α)K + αI)P = αP`. -/
theorem A0op_eq_smul_of_sum_eq_zero (α : ℝ) {g : V → ℝ} (hg : ∑ v, g v = 0) :
    A0op α g = α • g := by
  funext v
  simp [A0op, hg]

omit [DecidableEq V] in
/-- `A⁰` is stochastic: it fixes constants. -/
theorem A0op_const [Nonempty V] (α : ℝ) (c : ℝ) : A0op α (fun _ : V => c) = fun _ => c := by
  funext v
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold A0op
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-! ## The tensor power `A⁰ ⊗ ⋯ ⊗ A⁰` -/

/-- The `m`-fold product kernel: the chain acts on the `m` coordinates independently. -/
def prodKernel (α : ℝ) {m : ℕ} (u u' : Fin m → V) : ℝ := ∏ k, stepKernel α (u k) (u' k)

/-- The averaging operator of `prodKernel`, i.e. the `m`-th tensor power of `A⁰`. -/
def prodOp (α : ℝ) {m : ℕ} (F : (Fin m → V) → ℝ) : (Fin m → V) → ℝ :=
  fun u => ∑ u', prodKernel α u u' * F u'

omit [DecidableEq V] in
/-- Splitting a sum over `(m+1)`-tuples into the first coordinate and the rest. -/
theorem sum_fin_succ_cons {m : ℕ} (H : (Fin (m + 1) → V) → ℝ) :
    ∑ u : Fin (m + 1) → V, H u = ∑ v : V, ∑ w : Fin m → V, H (Fin.cons v w) := by
  have h1 : ∑ v : V, ∑ w : Fin m → V, H (Fin.cons v w)
      = ∑ p : V × (Fin m → V), H (Fin.cons p.1 p.2) :=
    (Fintype.sum_prod_type (f := fun p : V × (Fin m → V) => H (Fin.cons p.1 p.2))).symm
  rw [h1]
  exact (Equiv.sum_comp (Fin.consEquiv fun _ => V) H).symm

theorem prodKernel_cons (α : ℝ) {m : ℕ} (v v' : V) (w w' : Fin m → V) :
    prodKernel α (Fin.cons v w) (Fin.cons v' w') = stepKernel α v v' * prodKernel α w w' := by
  unfold prodKernel
  rw [Fin.prod_univ_succ]
  simp

/-- The one-step expansion of the tensor power: acting on the first coordinate by `A⁰` and on the
remaining ones by the smaller tensor power. -/
theorem prodOp_cons_eq (α : ℝ) {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) (v : V) (w : Fin m → V) :
    prodOp α F (Fin.cons v w)
      = ∑ w', prodKernel α w w' * A0op α (fun v' => F (Fin.cons v' w')) v := by
  unfold prodOp
  rw [sum_fin_succ_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [A0op_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [prodKernel_cons]
  ring

/-! ### The mean/deviation splitting in the first coordinate -/

/-- The average of `F` over the first coordinate. -/
def firstMean {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) : (Fin m → V) → ℝ :=
  fun w => (∑ v, F (Fin.cons v w)) / (Fintype.card V : ℝ)

/-- The deviation of `F` from its first-coordinate average. -/
def firstDev {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) (v : V) : (Fin m → V) → ℝ :=
  fun w => F (Fin.cons v w) - firstMean F w

omit [DecidableEq V] in
theorem firstDev_add_firstMean {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) (v : V) (w : Fin m → V) :
    firstDev F v w + firstMean F w = F (Fin.cons v w) := by
  unfold firstDev
  ring

omit [DecidableEq V] in
theorem sum_firstDev_eq_zero {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) (w : Fin m → V) :
    ∑ v, firstDev F v w = 0 := by
  rcases isEmpty_or_nonempty V with h | h
  · simp
  · have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    unfold firstDev firstMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

omit [DecidableEq V] in
theorem sum_firstMean_eq_zero {m : ℕ} {F : (Fin (m + 1) → V) → ℝ} (hF : ∑ u, F u = 0) :
    ∑ w, firstMean F w = 0 := by
  unfold firstMean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, ← sum_fin_succ_cons, hF, zero_mul]

/-- The exact one-coordinate action: `A ⊗ A^{⊗m}` sends `F` to `α ·` (its first-coordinate
deviation, pushed through `A^{⊗m}`) plus (its first-coordinate mean, pushed through `A^{⊗m}`).
This is the formal version of the paper's "acts on each coordinate independently". -/
theorem prodOp_cons (α : ℝ) {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) (v : V) (w : Fin m → V) :
    prodOp α F (Fin.cons v w)
      = α * prodOp α (firstDev F v) w + prodOp α (firstMean F) w := by
  rw [prodOp_cons_eq]
  have hA : ∀ w' : Fin m → V, A0op α (fun v' => F (Fin.cons v' w')) v
      = α * firstDev F v w' + firstMean F w' := by
    intro w'
    unfold A0op firstDev firstMean
    rw [mul_div_assoc]
    ring
  simp only [hA]
  unfold prodOp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w' _ => by ring

theorem sum_prodOp_firstDev_eq_zero (α : ℝ) {m : ℕ} (F : (Fin (m + 1) → V) → ℝ)
    (w : Fin m → V) : ∑ v, prodOp α (firstDev F v) w = 0 := by
  unfold prodOp
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w' _ => ?_
  rw [← Finset.mul_sum, sum_firstDev_eq_zero, mul_zero]

/-! ### Pythagoras for the mean/deviation splitting -/

omit [DecidableEq V] in
/-- If `a v y` has zero mean in `v` for each `y`, the splitting `a + b` is orthogonal. -/
theorem sum_sum_add_sq {β : Type} [Fintype β] (a : V → β → ℝ) (b : β → ℝ)
    (h : ∀ y, ∑ v, a v y = 0) :
    ∑ v, ∑ y, (a v y + b y) ^ 2
      = (∑ v, ∑ y, (a v y) ^ 2) + (Fintype.card V : ℝ) * ∑ y, (b y) ^ 2 := by
  have key : ∀ v : V, ∑ y, (a v y + b y) ^ 2
      = ((∑ y, (a v y) ^ 2) + ∑ y, 2 * a v y * b y) + ∑ y, (b y) ^ 2 := by
    intro v
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid : ∑ v, ∑ y, 2 * a v y * b y = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    have : ∑ v, 2 * a v y * b y = 2 * b y * ∑ v, a v y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [this, h y, mul_zero]
  rw [hmid, add_zero]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq V] in
/-- Pythagoras for `F = dev + mean` in the first coordinate. -/
theorem l2sq_split {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) :
    l2sq F = (∑ v, l2sq (firstDev F v)) + (Fintype.card V : ℝ) * l2sq (firstMean F) := by
  unfold l2sq
  rw [sum_fin_succ_cons]
  rw [show (∑ v : V, ∑ w : Fin m → V, (F (Fin.cons v w)) ^ 2)
      = ∑ v : V, ∑ w : Fin m → V, (firstDev F v w + firstMean F w) ^ 2 from
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      rw [firstDev_add_firstMean]]
  exact sum_sum_add_sq _ _ (sum_firstDev_eq_zero F)

/-- The same Pythagoras identity, applied to the *image* of `F` under the tensor power. -/
theorem l2sq_prodOp_split (α : ℝ) {m : ℕ} (F : (Fin (m + 1) → V) → ℝ) :
    l2sq (prodOp α F)
      = α ^ 2 * (∑ v, l2sq (prodOp α (firstDev F v)))
        + (Fintype.card V : ℝ) * l2sq (prodOp α (firstMean F)) := by
  unfold l2sq
  rw [sum_fin_succ_cons]
  rw [show (∑ v : V, ∑ w : Fin m → V, (prodOp α F (Fin.cons v w)) ^ 2)
      = ∑ v : V, ∑ w : Fin m → V,
          (α * prodOp α (firstDev F v) w + prodOp α (firstMean F) w) ^ 2 from
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [prodOp_cons]]
  rw [sum_sum_add_sq (fun v w => α * prodOp α (firstDev F v) w) _ (fun w => by
    rw [← Finset.mul_sum, sum_prodOp_firstDev_eq_zero, mul_zero])]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring

/-! ### The two induction lemmas -/

theorem prodOp_zero (α : ℝ) (F : (Fin 0 → V) → ℝ) : prodOp α F = F := by
  funext u
  unfold prodOp prodKernel
  rw [Fintype.sum_unique]
  simp [Subsingleton.elim (default : Fin 0 → V) u]

/-- The tensor power is an `L²` contraction for `0 ≤ α ≤ 1`. -/
theorem prodOp_l2sq_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (m : ℕ) (F : (Fin m → V) → ℝ), l2sq (prodOp α F) ≤ l2sq F := by
  intro m
  induction m with
  | zero => intro F; rw [prodOp_zero]
  | succ m ih =>
    intro F
    rw [l2sq_prodOp_split, l2sq_split]
    have hsq : α ^ 2 ≤ 1 := by nlinarith
    have h1 : ∑ v, l2sq (prodOp α (firstDev F v)) ≤ ∑ v, l2sq (firstDev F v) :=
      Finset.sum_le_sum fun v _ => ih _
    have h2 : l2sq (prodOp α (firstMean F)) ≤ l2sq (firstMean F) := ih _
    have hnn : (0 : ℝ) ≤ ∑ v, l2sq (prodOp α (firstDev F v)) :=
      Finset.sum_nonneg fun v _ => l2sq_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith [l2sq_nonneg (firstMean F), Finset.sum_nonneg
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => l2sq_nonneg (firstDev F v))]

/-- **Proposition A.4** for the tensor power: on mean-zero functions the `m`-fold tensor power of
`A⁰` contracts the squared `L²` norm by the factor `α²`. (The eigenvalues of `A^{⊗m}` are the
products `α^{|S|}`; the mean-zero condition removes the `S = ∅` eigenvalue `1`, and all
remaining eigenvalues are at most `α` in absolute value.) -/
theorem prodOp_l2sq_le_of_sum_eq_zero (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (m : ℕ) (F : (Fin m → V) → ℝ), ∑ u, F u = 0 → l2sq (prodOp α F) ≤ α ^ 2 * l2sq F := by
  intro m
  induction m with
  | zero =>
    intro F hF
    rw [prodOp_zero]
    have : l2sq F = 0 := by
      unfold l2sq
      rw [Fintype.sum_unique]
      rw [Fintype.sum_unique] at hF
      rw [hF]
      ring
    rw [this, mul_zero]
  | succ m ih =>
    intro F hF
    rw [l2sq_prodOp_split, l2sq_split]
    have h1 : ∑ v, l2sq (prodOp α (firstDev F v)) ≤ ∑ v, l2sq (firstDev F v) :=
      Finset.sum_le_sum fun v _ => prodOp_l2sq_le α hα0 hα1 m _
    have h2 : l2sq (prodOp α (firstMean F)) ≤ α ^ 2 * l2sq (firstMean F) :=
      ih _ (sum_firstMean_eq_zero hF)
    have hsq : (0 : ℝ) ≤ α ^ 2 := sq_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith [l2sq_nonneg (firstMean F)]

/-! ### Sharpness: `α` is attained, and `1` is the top eigenvalue

The bound above says the second eigenvalue is *at most* `α`; the two lemmas here supply the
matching lower bound (an eigenvector of eigenvalue `α`, namely any function of a single
coordinate through a mean-zero `g`) and the top eigenvector (the constants). Together with
`prodOp_l2sq_le_of_sum_eq_zero` they justify the paper's "the second eigenvalue *is* `α`". -/

omit [DecidableEq V] in
/-- Sums of products over a product type factor coordinatewise. -/
theorem sum_prod_eq_prod_sum {m : ℕ} (g : Fin m → V → ℝ) :
    ∑ u : Fin m → V, ∏ k, g k (u k) = ∏ k, ∑ v, g k v := by
  have h := Finset.sum_prod_piFinset (ι := Fin m) (Finset.univ : Finset V) g
  rwa [Fintype.piFinset_univ] at h

/-- Each row of the one-coordinate kernel is a probability distribution. -/
theorem stepKernel_sum [Nonempty V] (α : ℝ) (a : V) : ∑ b, stepKernel α a b = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ b : V, stepKernel α a b
      = (if b = a then α else 0) + (1 - α) / (Fintype.card V : ℝ) := by
    intro b
    unfold stepKernel
    by_cases h : b = a <;> simp [h]
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ a (fun _ => α), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  simp only [Finset.mem_univ, ite_true]
  field_simp
  ring

/-- The tensor power is stochastic: it fixes constants (top eigenvalue `1`). -/
theorem prodOp_const [Nonempty V] (α c : ℝ) {m : ℕ} :
    prodOp α (fun _ : Fin m → V => c) = fun _ => c := by
  funext u
  unfold prodOp prodKernel
  rw [← Finset.sum_mul, sum_prod_eq_prod_sum fun k v => stepKernel α (u k) v]
  simp [stepKernel_sum]

/-- A function of a *single* coordinate, through a mean-zero `g`, is an exact eigenvector of the
tensor power with eigenvalue `α`.  (This is the paper's footnote: the eigenvalue of `A^{⊗m}` is
the product of the per-coordinate eigenvalues, here `α · 1 ⋯ 1`.) -/
theorem prodOp_single_coord (α : ℝ) {m : ℕ} (k : Fin m) {g : V → ℝ} (hg : ∑ v, g v = 0)
    (u : Fin m → V) : prodOp α (fun u' => g (u' k)) u = α * g (u k) := by
  have hne : Nonempty V := ⟨u k⟩
  have hstep : ∀ u' : Fin m → V, (∏ j, stepKernel α (u j) (u' j)) * g (u' k)
      = ∏ j, (stepKernel α (u j) (u' j) * (if j = k then g (u' j) else 1)) := by
    intro u'
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  have hsum : ∀ j : Fin m, (∑ v, stepKernel α (u j) v * (if j = k then g v else 1))
      = (if j = k then α * g (u k) else 1) := by
    intro j
    rcases eq_or_ne j k with h | h
    · have e1 : (∑ v, stepKernel α (u j) v * (if j = k then g v else 1))
          = ∑ v, stepKernel α (u j) v * g v :=
        Finset.sum_congr rfl fun v _ => by rw [ite_eq_left h]
      rw [e1, ite_eq_left h, ← A0op_apply_eq_sum, A0op_eq_smul_of_sum_eq_zero α hg]
      simp [h]
    · have e1 : (∑ v, stepKernel α (u j) v * (if j = k then g v else 1))
          = ∑ v, stepKernel α (u j) v :=
        Finset.sum_congr rfl fun v _ => by rw [ite_eq_right h, mul_one]
      rw [e1, ite_eq_right h]
      exact stepKernel_sum α (u j)
  unfold prodOp prodKernel
  simp only [hstep]
  rw [sum_prod_eq_prod_sum fun j v => stepKernel α (u j) v * (if j = k then g v else 1)]
  simp only [hsum]
  simp

/-! ## The chain `G_{x,i}` (Definition A.3) -/

variable (V) in
/-- The paper's `V_{x,i} = {x̄ ∈ X̄ | x̄_i = x}`, the state space of `G_{x,i}`. -/
def Vxi (ℓ : ℕ) (i : Fin ℓ) (x : V) : Type := {xbar : Fin ℓ → V // xbar i = x}

instance {ℓ : ℕ} {i : Fin ℓ} {x : V} : DecidableEq (Vxi V ℓ i x) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance {ℓ : ℕ} {i : Fin ℓ} {x : V} : Fintype (Vxi V ℓ i x) :=
  Subtype.fintype _

/-- The transition probability of `G_{x,i}`: the `i`-th coordinate is frozen at `x`, and each
other coordinate moves independently according to `stepKernel`. -/
def Gkernel {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (xb xb' : Vxi V ℓ i x) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, stepKernel α (xb.1 j) (xb'.1 j)

/-- The averaging operator of `G_{x,i}`, i.e. the action of the paper's transition matrix
`A_{x,i}` on functions. -/
def Gstep {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (f : Vxi V ℓ i x → ℝ) : Vxi V ℓ i x → ℝ :=
  fun xb => ∑ xb', Gkernel α xb xb' * f xb'

/-- `Gkernel` written as a product over *all* coordinates, with the frozen one contributing `1`. -/
theorem Gkernel_eq_prod_univ {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (xb xb' : Vxi V ℓ i x) :
    Gkernel α xb xb' = ∏ j, (if j = i then 1 else stepKernel α (xb.1 j) (xb'.1 j)) := by
  rw [Gkernel, ← Finset.mul_prod_erase Finset.univ
    (fun j => if j = i then (1 : ℝ) else stepKernel α (xb.1 j) (xb'.1 j)) (Finset.mem_univ i)]
  rw [ite_eq_left rfl, one_mul]
  exact (Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm)

/-! ### Transport to the tensor picture -/

variable (V) in
/-- Deleting the frozen coordinate identifies `V_{x,i}` with `V^{ℓ-1}`. -/
def VxiEquiv {m : ℕ} (i : Fin (m + 1)) (x : V) : Vxi V (m + 1) i x ≃ (Fin m → V) where
  toFun xb := Fin.removeNth i xb.1
  invFun u := ⟨Fin.insertNth i x u, Fin.insertNth_apply_same _ _ _⟩
  left_inv xb := by
    apply Subtype.ext
    calc Fin.insertNth i x (Fin.removeNth i xb.1)
        = Fin.insertNth i (xb.1 i) (Fin.removeNth i xb.1) := by rw [xb.2]
      _ = xb.1 := Fin.insertNth_self_removeNth i xb.1
  right_inv u := by simp [Fin.removeNth_insertNth]

omit [Fintype V] [DecidableEq V] in
theorem VxiEquiv_apply {m : ℕ} (i : Fin (m + 1)) (x : V) (xb : Vxi V (m + 1) i x) (k : Fin m) :
    VxiEquiv V i x xb k = xb.1 (i.succAbove k) := rfl

/-- Definition A.3's side remark: `|V_{x,i}| = |X|^{ℓ-1}`. -/
theorem card_Vxi {m : ℕ} (i : Fin (m + 1)) (x : V) :
    Fintype.card (Vxi V (m + 1) i x) = Fintype.card V ^ m := by
  rw [Fintype.card_congr (VxiEquiv V i x)]
  simp

theorem Gkernel_eq_prodKernel {m : ℕ} {i : Fin (m + 1)} {x : V} (α : ℝ)
    (xb xb' : Vxi V (m + 1) i x) :
    Gkernel α xb xb' = prodKernel α (VxiEquiv V i x xb) (VxiEquiv V i x xb') := by
  rw [Gkernel_eq_prod_univ, Fin.prod_univ_succAbove
    (fun j => if j = i then (1 : ℝ) else stepKernel α (xb.1 j) (xb'.1 j)) i]
  rw [ite_eq_left rfl, one_mul]
  unfold prodKernel
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ite_eq_right (Fin.succAbove_ne i k)]
  rfl

theorem Gstep_eq_prodOp {m : ℕ} {i : Fin (m + 1)} {x : V} (α : ℝ)
    (f : Vxi V (m + 1) i x → ℝ) (xb : Vxi V (m + 1) i x) :
    Gstep α f xb = prodOp α (fun u => f ((VxiEquiv V i x).symm u)) (VxiEquiv V i x xb) := by
  unfold Gstep prodOp
  rw [← Equiv.sum_comp (VxiEquiv V i x) (fun u => prodKernel α (VxiEquiv V i x xb) u *
    f ((VxiEquiv V i x).symm u))]
  refine Finset.sum_congr rfl fun xb' _ => ?_
  rw [Gkernel_eq_prodKernel, Equiv.symm_apply_apply]

/-! ## Proposition A.4 -/

/-- **Proposition A.4** (Dinur–Reingold, Appendix A), in operator form: the second eigenvalue of
`A_{x,i}` is at most `α`.  Concretely, for every `f : V_{x,i} → ℝ` orthogonal to the all-ones
vector, `‖A_{x,i} f‖₂² ≤ α² ‖f‖₂²`. -/
theorem Gstep_l2sq_le_of_sum_eq_zero {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (f : Vxi V ℓ i x → ℝ) (hf : ∑ xb, f xb = 0) :
    l2sq (Gstep α f) ≤ α ^ 2 * l2sq f := by
  have hpos : 0 < ℓ := i.pos
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hFsum : ∑ u, f ((VxiEquiv V i x).symm u) = 0 := by
    rw [Equiv.sum_comp (VxiEquiv V i x).symm f]
    exact hf
  have hkey := prodOp_l2sq_le_of_sum_eq_zero α hα0 hα1 m
    (fun u => f ((VxiEquiv V i x).symm u)) hFsum
  have hlhs : l2sq (Gstep α f) = l2sq (prodOp α fun u => f ((VxiEquiv V i x).symm u)) := by
    unfold l2sq
    rw [← Equiv.sum_comp (VxiEquiv V i x)
      (fun u => (prodOp α (fun u => f ((VxiEquiv V i x).symm u)) u) ^ 2)]
    exact Finset.sum_congr rfl fun xb _ => by rw [Gstep_eq_prodOp]
  have hrhs : l2sq f = l2sq fun u => f ((VxiEquiv V i x).symm u) := by
    unfold l2sq
    rw [← Equiv.sum_comp (VxiEquiv V i x) (fun u => (f ((VxiEquiv V i x).symm u)) ^ 2)]
    simp
  rw [hlhs, hrhs]
  exact hkey

/-- **Proposition A.4**, in the `L²`-norm form used in the Cauchy–Schwarz step of
Proposition A.12: `‖A_{x,i} f‖₂ ≤ α ‖f‖₂` for mean-zero `f`. -/
theorem Gstep_l2_le_of_sum_eq_zero {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (f : Vxi V ℓ i x → ℝ) (hf : ∑ xb, f xb = 0) :
    Real.sqrt (l2sq (Gstep α f)) ≤ α * Real.sqrt (l2sq f) := by
  have h := Gstep_l2sq_le_of_sum_eq_zero α hα0 hα1 f hf
  calc Real.sqrt (l2sq (Gstep α f)) ≤ Real.sqrt (α ^ 2 * l2sq f) := Real.sqrt_le_sqrt h
    _ = α * Real.sqrt (l2sq f) := by
        rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0]

/-- `A_{x,i}` is stochastic: constants are fixed (the top eigenvalue is `1`). -/
theorem Gstep_const [Nonempty V] {ℓ : ℕ} {i : Fin ℓ} {x : V} (α c : ℝ) :
    Gstep α (fun _ : Vxi V ℓ i x => c) = fun _ => c := by
  have hpos : 0 < ℓ := i.pos
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  funext xb
  rw [Gstep_eq_prodOp]
  exact congrFun (prodOp_const (V := V) α c) (VxiEquiv V i x xb)

/-- **Proposition A.4, sharpness.**  The bound `α` of `Gstep_l2sq_le_of_sum_eq_zero` is attained:
for any coordinate `k ≠ i` and any mean-zero `g : V → ℝ`, the function `x̄ ↦ g (x̄ k)` is an exact
eigenvector of `A_{x,i}` with eigenvalue `α`.  Hence the second eigenvalue of `A_{x,i}` is exactly
`α`, as the paper states. -/
theorem Gstep_eq_smul_of_single_coord {ℓ : ℕ} {i : Fin ℓ} {x : V} (α : ℝ) {k : Fin ℓ}
    (hk : k ≠ i) {g : V → ℝ} (hg : ∑ v, g v = 0) :
    Gstep α (fun xb : Vxi V ℓ i x => g (xb.1 k)) = fun xb => α * g (xb.1 k) := by
  have hpos : 0 < ℓ := i.pos
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hk
  funext xb
  rw [Gstep_eq_prodOp]
  have hfun : (fun u : Fin m → V => g (((VxiEquiv V i x).symm u).1 k))
      = fun u : Fin m → V => g (u k') := by
    funext u
    rw [← hk']
    show g (Fin.insertNth (α := fun _ => V) i x u (i.succAbove k')) = g (u k')
    rw [Fin.insertNth_apply_succAbove]
  rw [hfun, prodOp_single_coord α k' hg, ← hk']
  rfl

end

end
end PCP.DinurReingold
