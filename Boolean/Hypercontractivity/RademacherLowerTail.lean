import Probability.Average.Lemmas
import Boolean.Fourier.Restriction
import Boolean.Hypercontractivity.LinearFourthMoment
import Boolean.Hypercontractivity.Bonami

/-!
# Anticoncentration of Rademacher sums

A Rademacher sum `L(x) = ∑ᵢ aᵢ xᵢ` on `{±1}ⁿ` exceeds half its standard deviation with
probability bounded below by an absolute constant, whatever the coefficients are.  This is the
"one-block estimate" of the Ledoux–Talagrand lower-tail argument:

  `P(L > ‖a‖₂/2) ≥ 3/32`.

The proof applies Paley–Zygmund to `Z = L²`, using the *exact* fourth moment

  `E[L⁴] = 3(∑ᵢaᵢ²)² − 2∑ᵢaᵢ⁴ ≤ 3(E[L²])²`

(`Boolean.Cube.avg_linearRademacher_fourth_le`).  This needs no `L¹` Khintchine constant, and it
holds for arbitrary weights `aᵢ`, not only for the unweighted sum `∑ᵢ xᵢ`.

## Contents

* `Boolean.paley_zygmund` — Paley–Zygmund on any finite uniform probability space.
* `Boolean.Cube.rademacher_lower_tail_one_block` — the estimate above.
* `Boolean.Cube.rademacher_lower_tail_blocks` — the many-block version: with probability at
  least `(3/32)^k`, every one of `k` disjoint blocks is above half its standard deviation.

The Ledoux–Talagrand lower tail `P(L > t) ≥ exp(−Kt²/σ²)` follows from the many-block
version by splitting the coordinates into `k ≍ t²/σ²` blocks of nearly equal variance (which is
where a hypothesis like `|aᵢ| ≤ σ²/(Ct)` enters). The balancing step, and the resulting
lower tail at threshold `2`, are in `Probability.exists_rademacher_lower_tail`.
-/

noncomputable section

open BigOperators

namespace Boolean
open Probability

/-- **Paley–Zygmund** on a finite uniform probability space: a non-negative random variable
exceeds `θ` times its mean with probability at least `(1−θ)²(𝔼Z)²/𝔼Z²`. -/
theorem paley_zygmund {α : Type*} [Fintype α] [Nonempty α] (Z : α → ℝ) (hZ : ∀ x, 0 ≤ Z x)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (avg Z) ^ 2
      ≤ avg (fun x => Z x ^ 2) * avg (fun x => if θ * avg Z < Z x then (1 : ℝ) else 0) := by
  classical
  set ind : α → ℝ := fun x => if θ * avg Z < Z x then (1 : ℝ) else 0 with hind
  have hEZ0 : 0 ≤ avg Z := avg_nonneg hZ
  -- `Z ≤ θ·𝔼Z + Z·1_{Z > θ𝔼Z}` pointwise
  have hpt : ∀ x, Z x ≤ θ * avg Z + Z x * ind x := by
    intro x
    simp only [hind]
    split_ifs with hx
    · nlinarith [mul_nonneg hθ0 hEZ0]
    · simp only [mul_zero, add_zero]
      linarith [not_lt.mp hx]
  have hsplit : avg Z ≤ θ * avg Z + avg (fun x => Z x * ind x) := by
    have h := avg_le_avg (f := Z) (g := fun x => θ * avg Z + Z x * ind x) hpt
    rwa [avg_const_add] at h
  -- Cauchy–Schwarz on the tail contribution
  have hcs : avg (fun x => Z x * ind x)
      ≤ Real.sqrt (avg (fun x => Z x ^ 2)) * Real.sqrt (avg (fun x => ind x ^ 2)) :=
    Cube.avg_mul_le_sqrt_mul_sqrt Z ind
  have hind_sq : (fun x => ind x ^ 2) = ind := by
    funext x
    simp only [hind]
    split_ifs <;> norm_num
  rw [hind_sq] at hcs
  -- `(1-θ)·𝔼Z ≤ √(𝔼Z²)·√p`
  have hkey : (1 - θ) * avg Z
      ≤ Real.sqrt (avg (fun x => Z x ^ 2)) * Real.sqrt (avg ind) := by linarith
  have hsq0 : 0 ≤ avg (fun x => Z x ^ 2) := avg_nonneg fun x => sq_nonneg _
  have hp0 : 0 ≤ avg ind := by
    refine avg_nonneg fun x => ?_
    simp only [hind]
    split_ifs <;> norm_num
  have hlhs0 : 0 ≤ (1 - θ) * avg Z := mul_nonneg (by linarith) hEZ0
  -- square both sides
  have hsq := mul_self_le_mul_self hlhs0 hkey
  rw [show Real.sqrt (avg fun x => Z x ^ 2) * Real.sqrt (avg ind)
      * (Real.sqrt (avg fun x => Z x ^ 2) * Real.sqrt (avg ind))
      = (Real.sqrt (avg fun x => Z x ^ 2) * Real.sqrt (avg fun x => Z x ^ 2))
        * (Real.sqrt (avg ind) * Real.sqrt (avg ind)) by ring] at hsq
  rw [Real.mul_self_sqrt hsq0, Real.mul_self_sqrt hp0] at hsq
  nlinarith [hsq]

end Boolean

namespace Boolean.Cube

variable {n : ℕ}

/-! ## `Boolean.Cube.avg` and `Probability.avg`

The two are the same number written differently (`(1/N)·∑` versus `∑/N`), so the generic lemmas
above transfer to the cube. -/

lemma avg_eq_ustAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Ω ι → ℝ) :
    avg f = Probability.avg f := by
  show (1 : ℝ) / (Fintype.card (Ω ι) : ℝ) * ∑ x, f x
      = (∑ x, f x) / (Fintype.card (Ω ι) : ℝ)
  ring

lemma avg_add' {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : Ω ι → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simpa using avg_linear 1 f g

lemma avg_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Ω ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := by
  have h := avg_le_avg (f := fun _ : Ω ι => (0 : ℝ)) (g := f) hf
  simpa [avg] using h

/-- Paley–Zygmund, transported to `Boolean.Cube.avg`. -/
theorem paley_zygmund_cube {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Ω ι → ℝ)
    (hZ : ∀ x, 0 ≤ Z x) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (avg Z) ^ 2
      ≤ avg (fun x => Z x ^ 2) * avg (fun x => if θ * avg Z < Z x then (1 : ℝ) else 0) := by
  simpa only [avg_eq_ustAvg] using Boolean.paley_zygmund Z hZ hθ0 hθ1

/-- Flipping every coordinate of the cube. -/
def negCube (ι : Type*) : Ω ι ≃ Ω ι where
  toFun x := fun i => !(x i)
  invFun x := fun i => !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma linearRademacher_negCube {I : Type*} [Fintype I] (a : I → ℝ) (x : Ω I) :
    linearRademacher a (negCube I x) = -linearRademacher a x := by
  rw [linearRademacher, linearRademacher, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show a i * sgn (!(x i)) = -(a i * sgn (x i))
  cases x i <;> simp

/-- A Rademacher sum is symmetric, so its two tails have equal mass. -/
lemma avg_indicator_lt_neg {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℝ) (c : ℝ) :
    avg (fun x : Ω I => if linearRademacher a x < -c then (1 : ℝ) else 0)
      = avg (fun x : Ω I => if c < linearRademacher a x then (1 : ℝ) else 0) := by
  classical
  show (1 : ℝ) / _ * _ = (1 : ℝ) / _ * _
  congr 1
  rw [← Equiv.sum_comp (negCube I)
    (fun x : Ω I => if linearRademacher a x < -c then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [linearRademacher_negCube]
  exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- Splitting the two-sided tail into the two one-sided tails. -/
lemma avg_indicator_abs {I : Type*} [Fintype I] [DecidableEq I] {a : I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    avg (fun x : Ω I => if c < |linearRademacher a x| then (1 : ℝ) else 0)
      = avg (fun x : Ω I => if c < linearRademacher a x then (1 : ℝ) else 0)
        + avg (fun x : Ω I => if linearRademacher a x < -c then (1 : ℝ) else 0) := by
  classical
  rw [← avg_add']
  refine congrArg avg (funext fun x => ?_)
  rcases lt_trichotomy (linearRademacher a x) 0 with h | h | h
  · rw [abs_of_neg h]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; linarith) | norm_num
  · rw [h]
    simp only [abs_zero]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; linarith) | norm_num
  · rw [abs_of_pos h]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; linarith) | norm_num

/-- **The one-block Rademacher lower tail.**

`P(∑ᵢ aᵢxᵢ > ‖a‖₂/2) ≥ 3/32`, for *arbitrary* real coefficients `a`.

Paley–Zygmund applied to `Z = L²` with `θ = 1/4`, using `E[Z] = ∑ᵢaᵢ²` and the exact fourth
moment `E[Z²] = E[L⁴] ≤ 3(∑ᵢaᵢ²)²`, then halved by symmetry. -/
theorem rademacher_lower_tail_one_block (a : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hsq : σ ^ 2 = ∑ i, a i ^ 2) :
    (3 : ℝ) / 32
      ≤ avg (fun x : Ω (Fin n) => if σ / 2 < linearRademacher a x then (1 : ℝ) else 0) := by
  classical
  set Z : Ω (Fin n) → ℝ := fun x => linearRademacher a x ^ 2 with hZdef
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => sq_nonneg _
  have hEZ : avg Z = σ ^ 2 := by rw [hZdef, avg_linearRademacher_sq, hsq]
  have hEZ2 : avg (fun x => Z x ^ 2) ≤ 3 * (σ ^ 2) ^ 2 := by
    have h := avg_linearRademacher_fourth_le a
    rw [hsq]
    refine le_trans (le_of_eq ?_) h
    exact congrArg avg (funext fun x => by rw [hZdef]; ring)
  have hpz := paley_zygmund_cube Z hZ0 (θ := 1 / 4) (by norm_num) (by norm_num)
  rw [hEZ] at hpz
  -- `P(Z > σ²/4) ≥ 3/16`
  have hp0 : 0 ≤ avg (fun x => if (1 : ℝ) / 4 * σ ^ 2 < Z x then (1 : ℝ) else 0) := by
    refine avg_nonneg' fun x => ?_
    split_ifs <;> norm_num
  have hσ4 : 0 < σ ^ 2 := by positivity
  have hprod : (avg fun x => Z x ^ 2)
        * (avg fun x => if (1 : ℝ) / 4 * σ ^ 2 < Z x then (1 : ℝ) else 0)
      ≤ 3 * (σ ^ 2) ^ 2
        * (avg fun x => if (1 : ℝ) / 4 * σ ^ 2 < Z x then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_right hEZ2 hp0
  have hσ8 : 0 < (σ ^ 2) ^ 2 := by positivity
  have hstep : (3 : ℝ) / 16
      ≤ avg (fun x => if (1 : ℝ) / 4 * σ ^ 2 < Z x then (1 : ℝ) else 0) := by
    nlinarith [hpz, hprod, hσ8]
  -- `Z > σ²/4 ↔ |L| > σ/2`
  have hiff : (fun x : Ω (Fin n) => if (1 : ℝ) / 4 * σ ^ 2 < Z x then (1 : ℝ) else 0)
      = fun x : Ω (Fin n) => if σ / 2 < |linearRademacher a x| then (1 : ℝ) else 0 := by
    funext x
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      nlinarith [abs_nonneg (linearRademacher a x), sq_abs (linearRademacher a x), hσ]
    · intro h
      nlinarith [abs_nonneg (linearRademacher a x), sq_abs (linearRademacher a x), hσ]
  rw [hiff, avg_indicator_abs (by linarith), avg_indicator_lt_neg] at hstep
  linarith


/-! ## Many blocks

Split the coordinates into `k` blocks, force every block to be moderately positive at once, and
pay `(3/32)^k` for the conjunction. The blocks need not be balanced: the conclusion is stated in
terms of whatever standard deviations `w j` the blocks have. Balancing the blocks is a separate
combinatorial step, done in `Probability.exists_rademacher_lower_tail`. -/

variable {k : ℕ}

/-- The coefficients restricted to one block of a partition. -/
def blockCoeff (a : Fin n → ℝ) (part : Fin n → Fin k) (j : Fin k) : Fin n → ℝ :=
  fun i => if part i = j then a i else 0

/-- The block of coordinates assigned to `j`. -/
def block (part : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => part i = j)

/-- A Rademacher sum splits as the sum of its blocks. -/
lemma linearRademacher_sum_blocks (a : Fin n → ℝ) (part : Fin n → Fin k) (x : Ω (Fin n)) :
    linearRademacher a x = ∑ j : Fin k, linearRademacher (blockCoeff a part j) x := by
  classical
  simp only [linearRademacher, blockCoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp

/-- Each block's contribution depends only on that block's coordinates. -/
lemma dependsOn_block (a : Fin n → ℝ) (part : Fin n → Fin k) (j : Fin k) :
    DependsOn (block part j) (linearRademacher (blockCoeff a part j)) := by
  classical
  intro x y hxy
  simp only [linearRademacher, blockCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : part i = j
  · rw [hxy i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
  · simp [hi]

lemma block_disjoint (part : Fin n → Fin k) {j j' : Fin k} (h : j ≠ j') :
    Disjoint (block part j) (block part j') := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact h (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hi').2)

/-- **The block lower tail**, for arbitrary weights.

If the coordinates are split into `k` blocks whose contributions have standard deviations
`w j > 0`, then with probability at least `(3/32)^k` *every* block is simultaneously above half its
own standard deviation, and hence the whole sum exceeds `∑ⱼ w j / 2`.

The two ingredients are `rademacher_lower_tail_one_block` per block, and
`Boolean.Cube.avg_prod_of_dependsOn` to multiply. -/
theorem rademacher_lower_tail_blocks [NeZero k] (a : Fin n → ℝ) (part : Fin n → Fin k)
    (w : Fin k → ℝ) (hw : ∀ j, 0 < w j)
    (hwsq : ∀ j, w j ^ 2 = ∑ i, blockCoeff a part j i ^ 2) :
    ((3 : ℝ) / 32) ^ k
      ≤ avg (fun x : Ω (Fin n) =>
          if (∑ j, w j / 2) < linearRademacher a x then (1 : ℝ) else 0) := by
  classical
  set ind : Fin k → Ω (Fin n) → ℝ := fun j x =>
    if w j / 2 < linearRademacher (blockCoeff a part j) x then (1 : ℝ) else 0 with hindef
  -- each block is above half its standard deviation with probability at least `3/32`
  have hone : ∀ j : Fin k, (3 : ℝ) / 32 ≤ avg (ind j) := fun j =>
    rademacher_lower_tail_one_block (blockCoeff a part j) (hw j) (hwsq j)
  have hind0 : ∀ j : Fin k, 0 ≤ avg (ind j) := fun j => by linarith [hone j]
  -- independence multiplies them
  have hdep : ∀ j : Fin k, DependsOn (block part j) (ind j) := by
    intro j x y hxy
    simp only [hindef]
    rw [dependsOn_block a part j x y hxy]
  have hprodavg : avg (fun x => ∏ j : Fin k, ind j x) = ∏ j : Fin k, avg (ind j) :=
    avg_prod_of_dependsOn (block part) ind hdep
      (fun j j' hjj' => block_disjoint part hjj') Finset.univ
  have hprodge : ((3 : ℝ) / 32) ^ k ≤ ∏ j : Fin k, avg (ind j) := by
    calc ((3 : ℝ) / 32) ^ k = ∏ _j : Fin k, (3 : ℝ) / 32 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin k, avg (ind j) :=
          Finset.prod_le_prod₀ (fun j _ => by norm_num) (fun j _ => hone j)
  -- on the event that every block is large, so is the whole sum
  have hpt : ∀ x : Ω (Fin n), (∏ j : Fin k, ind j x)
      ≤ (if (∑ j, w j / 2) < linearRademacher a x then (1 : ℝ) else 0) := by
    intro x
    by_cases hall : ∀ j : Fin k, w j / 2 < linearRademacher (blockCoeff a part j) x
    · have hsum : (∑ j : Fin k, w j / 2) < linearRademacher a x := by
        rw [linearRademacher_sum_blocks a part x]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hall j
      have h1 : (∏ j : Fin k, ind j x) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hindef, hall j]
      rw [h1]
      simp [hsum]
    · obtain ⟨j, hj⟩ : ∃ j : Fin k, ¬ (w j / 2 < linearRademacher (blockCoeff a part j) x) := by
        by_contra hc
        exact hall fun j => not_not.mp fun h => hc ⟨j, h⟩
      have h0 : (∏ j' : Fin k, ind j' x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hindef, hj])
      rw [h0]
      split_ifs <;> norm_num
  calc ((3 : ℝ) / 32) ^ k ≤ ∏ j : Fin k, avg (ind j) := hprodge
    _ = avg (fun x => ∏ j : Fin k, ind j x) := hprodavg.symm
    _ ≤ avg (fun x : Ω (Fin n) =>
          if (∑ j, w j / 2) < linearRademacher a x then (1 : ℝ) else 0) := avg_le_avg hpt

end Boolean.Cube

end
