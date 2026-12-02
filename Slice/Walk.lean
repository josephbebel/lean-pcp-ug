import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card

import Slice.Basic
import Probability.Average.Basic

/-!
# The Johnson walk and Dirichlet energy

This file defines the one-step Johnson walk on the slice `Slice n m` (the `m`-subsets of
`Fin n`) and the associated Dirichlet energy.

## The Johnson walk

From a state `S`, pick `a ∈ S` and `b ∉ S` uniformly and move to `S' = (S \ {a}) ∪ {b}`. This
is a reversible random walk whose stationary distribution is uniform.

## Main definitions

* `transitions S`: the pairs `(a, b)` giving one-step moves from `S`.
* `step S a b`: the state reached from `S` by exchanging `a` for `b`.
* `edgeSum f`: the sum of `(f S - f S')²` over all ordered edges.
* `energy f`: the Dirichlet energy `E(f) = edgeSum f / (2 |Slice n m| m (n - m))`.
* `conductance f`: the ratio `energy f / mean f`.
* `transitionAvg f S`: the average of `f` over the neighbours of `S` (the operator `P`).
* `indicator U`: the `{0,1}`-valued indicator function of a family `U`.

## Main results

* `card_transitions`: each state has `m (n - m)` transitions.
* `edgeSum_nonneg`: the edge sum is nonnegative.
* `energy_nonneg`: the energy is nonnegative for `0 < m < n`.
* `conductance_indicator_nonneg`: the conductance of an indicator is nonnegative.
* `energy_indicator_le_min_mean`: `energy (indicator U) ≤ min μ (1 - μ)` for
  `μ = mean (indicator U)`.
-/

noncomputable section

namespace Slice
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- **Transition set for the Johnson walk.**

The set of ordered pairs `(a, b)` with `a ∈ S` and `b ∉ S`. Each such pair is a one-step
transition from the state `S`.

This uses the Brouwer–Haemers notation: `n` is the ground set size and `m` the subset size. -/
def transitions (S : Slice n m) : Finset ((Fin n) × (Fin n)) :=
  S.1.product ((Finset.univ \ S.1))

@[simp] lemma mem_transitions {S : Slice n m} {a b : Fin n} :
    (a, b) ∈ transitions S ↔ a ∈ (S : Finset _) ∧ b ∉ (S : Finset _) := by
  classical
  unfold transitions
  simp [Finset.mem_product, Finset.mem_sdiff]

@[simp] lemma card_transitions (S : Slice n m) :
    (transitions S).card = m * (n - m) := by
  classical
  have h_sub : S.1 ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have h_card_S : S.1.card = m := Slice.card_coe S
  have h_card_diff :
      ((Finset.univ \ S.1).card) = n - m := by
    simpa [Finset.card_univ, h_card_S] using Finset.card_sdiff_of_subset h_sub
  simp [transitions, Finset.card_product, h_card_diff, h_card_S]

/-- **Single transition step.**

The Johnson walk step from `S` that replaces `a ∈ S` by `b ∉ S`. -/
def step (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S) :
    Slice n m := by
  classical
  refine Slice.swap S a ?_ b ?_
  · exact (mem_transitions.mp h).1
  · exact (mem_transitions.mp h).2

/-- **Reverse transition.**
If `(a, b)` is a transition from `S`, then `(b, a)` is a transition from `step S a b h`. -/
lemma reverse_transition (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S) :
    (b, a) ∈ transitions (step S a b h) := by
  classical
  simp only [mem_transitions]
  unfold step
  have ha : a ∈ S.val := (mem_transitions.mp h).1
  have hb : b ∉ S.val := (mem_transitions.mp h).2
  constructor
  · -- b ∈ (step S a b h).val
    exact Slice.swap_mem_of_nmem S ha hb
  · -- a ∉ (step S a b h).val
    exact Slice.swap_nmem_of_mem S ha hb

/-- **Step is involutive.**
Stepping back along `(b, a)` from `step S a b h` returns to `S`. -/
lemma step_step_eq (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S) :
    step (step S a b h) b a (reverse_transition S a b h) = S := by
  classical
  unfold step
  have ha : a ∈ S.val := (mem_transitions.mp h).1
  have hb : b ∉ S.val := (mem_transitions.mp h).2
  exact Slice.swap_swap S ha hb

/-- **Edge sum for the Dirichlet form.**

The sum of `(f S - f S')²` over all ordered edges `S → S'` of the Johnson graph. -/
def edgeSum (f : Slice n m → ℝ) : ℝ :=
  (Finset.univ : Finset (Slice n m)).sum fun S =>
    ((transitions S).attach.sum fun ab =>
      by
        have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
          simp
        exact (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2)

/-- **Uniform mean on the slice.** `mean f` is the average of `f` over `Slice n m`. -/
def mean (f : Slice n m → ℝ) : ℝ :=
  avg f

/-- **Dirichlet energy.**

The energy `E(f) = edgeSum f / (2 |Slice n m| m (n - m))`, defined to be `0` when the
denominator vanishes (for example when `m = 0` or `m = n`). -/
def energy (f : Slice n m → ℝ) : ℝ := by
  classical
  let denom : ℝ := (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)
  exact if denom = 0 then 0 else edgeSum f / denom

/-- **Energy formula when denominator is nonzero.**

Rewrites `energy f` to the explicit quotient when the denominator is nonzero. -/
lemma energy_eq_of_denom_ne_zero (f : Slice n m → ℝ)
    (h : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0) :
    energy f =
      edgeSum f /
      ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)) := by
  unfold energy
  simp only [h, ↓reduceIte]

/-- **Positivity of slice cardinality.**

`0 < |Slice n m|` when `m ≤ n`, witnessed by `{0, 1, …, m - 1}`. -/
lemma card_slice_pos (hrn : m ≤ n) :
    0 < Fintype.card (Slice n m) := by
  apply Fintype.card_pos_iff.mpr
  -- The subset `{0, 1, …, m - 1}` of `Fin n`
  let S : Finset (Fin n) := Finset.image (fun k : Fin m => Fin.castLE hrn k) Finset.univ
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_fin]
    · intro x y hxy
      have h_val : (x : ℕ) = (y : ℕ) := by
        have : (Fin.castLE hrn x : ℕ) = (Fin.castLE hrn y : ℕ) :=
          Fin.val_eq_of_eq hxy
        simpa [Fin.val_castLE] using this
      exact Fin.ext h_val
  exact ⟨⟨S, hcard⟩⟩

/-- **Positivity of energy denominator.**

`0 < |Slice n m| · m · (n - m)` when `0 < m < n`. -/
lemma energy_denom_pos (hr : 0 < m) (hrn : m < n) :
    (0 : ℝ) < (Fintype.card (Slice n m) : ℝ) * (m : ℝ) * (n - m : ℝ) := by
  have h1 : (0 : ℝ) < Fintype.card (Slice n m) := by
    have : (0 : ℕ) < Fintype.card (Slice n m) := card_slice_pos (Nat.le_of_lt hrn)
    exact_mod_cast this
  have h2 : (0 : ℝ) < m := by exact_mod_cast hr
  have h3 : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hrn)
  exact mul_pos (mul_pos h1 h2) h3

/-- **Conductance.** The ratio `energy(f) / mean(f)`. -/
def conductance (f : Slice n m → ℝ) : ℝ :=
  energy f / mean f

/-- **Transition average (Markov operator `P`).**

The average of `f` over all neighbours of the state `S`, that is, `(P f)(S)`; it is `0` when `S`
has no transitions. -/
def transitionAvg (f : Slice n m → ℝ) (S : Slice n m) : ℝ :=
  if h : (transitions S).card = 0 then 0 else
    ((transitions S).attach.sum fun ab =>
      by
        have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
          simp
        exact f (step S ab.1.1 ab.1.2 hmem)) / (transitions S).card

/-- **Inner product with the Markov operator.**

The bilinear form `⟨f, P g⟩`, the average of `f S * transitionAvg g S`. -/
def innerProduct (f g : Slice n m → ℝ) : ℝ :=
  avg (fun S => f S * transitionAvg g S)

/-- **Transition average formula.**

When `0 < m < n`, the transition count is positive, so `transitionAvg` equals
the sum over transitions divided by their count. -/
lemma transitionAvg_eq_card (f : Slice n m → ℝ) (S : Slice n m)
    (hr : 0 < m) (hrn : m < n) :
    transitionAvg f S =
      ((transitions S).attach.sum fun ab =>
        by
          have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
            simp only [Prod.mk.eta, SetLike.coe_mem]
          exact f (step S ab.1.1 ab.1.2 hmem)) / (transitions S).card := by
  unfold transitionAvg
  have hcard : (transitions S).card = m * (n - m) := card_transitions S
  have hne : (transitions S).card ≠ 0 := by
    rw [hcard]
    apply Nat.mul_ne_zero <;> omega
  simp only [hne]
  split
  · contradiction
  · rfl

/-- Expanding the definition of `innerProduct` in terms of the sum formula. -/
lemma innerProduct_def (f g : Slice n m → ℝ) :
    innerProduct f g =
      (∑ S : Slice n m, f S * transitionAvg g S) / (Fintype.card (Slice n m) : ℝ) := by
  unfold innerProduct avg
  rfl

/-- `transitionAvg` of a constant function equals that constant. -/
lemma transitionAvg_const (c : ℝ) (S : Slice n m)
    (hr : 0 < m) (hrn : m < n) :
    transitionAvg (fun _ : Slice n m => c) S = c := by
  rw [transitionAvg_eq_card _ S hr hrn]
  have hcard : (transitions S).card = m * (n - m) := card_transitions S
  have hsum : ((transitions S).attach.sum fun ab =>
        by
          have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
            simp
          exact c) = (transitions S).card * c := by
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [hsum]
  have hne : ((transitions S).card : ℝ) ≠ 0 := by
    rw [hcard]; simp; omega
  field_simp [hne]

/-- Inner product with a constant function. -/
lemma innerProduct_const_right (f : Slice n m → ℝ) (c : ℝ)
    (hr : 0 < m) (hrn : m < n) :
    innerProduct f (fun _ => c) = c * mean f := by
  simp only [innerProduct, mean, avg]
  have h1 : (fun S => f S * transitionAvg (fun _ => c) S) = (fun S => f S * c) := by
    funext S
    rw [transitionAvg_const c S hr hrn]
  rw [h1]
  have h2 : ∑ S : Slice n m, f S * c = c * ∑ S : Slice n m, f S := by
    conv_lhs => rw [← Finset.sum_mul]
    ring
  rw [h2, mul_div_assoc]

/-- Linearity of `transitionAvg` in the function argument. -/
lemma transitionAvg_add (f g : Slice n m → ℝ) (S : Slice n m)
    (hr : 0 < m) (hrn : m < n) :
    transitionAvg (fun T => f T + g T) S =
      transitionAvg f S + transitionAvg g S := by
  rw [transitionAvg_eq_card _ S hr hrn, transitionAvg_eq_card f S hr hrn, transitionAvg_eq_card g S hr hrn]
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]

/-- Scalar multiplication of `transitionAvg`. -/
lemma transitionAvg_smul (c : ℝ) (f : Slice n m → ℝ) (S : Slice n m)
    (hr : 0 < m) (hrn : m < n) :
    transitionAvg (fun T => c * f T) S = c * transitionAvg f S := by
  rw [transitionAvg_eq_card _ S hr hrn, transitionAvg_eq_card f S hr hrn]
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **Markov transition operator as a linear map.**

The operator `P` acting on functions `f : Slice n m → ℝ` by averaging over neighbours. -/
def P (hr : 0 < m) (hrn : m < n) :
    (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ) where
  toFun := fun f S => transitionAvg f S
  map_add' := fun f g => by
    funext S
    exact transitionAvg_add f g S hr hrn
  map_smul' := fun c f => by
    funext S
    exact transitionAvg_smul c f S hr hrn

/-- Applied form of the transition operator: `P f S = transitionAvg f S`. -/
@[simp] lemma P_apply (hr : 0 < m) (hrn : m < n) (f : Slice n m → ℝ) (S : Slice n m) :
    P hr hrn f S = transitionAvg f S := rfl

/-- Linearity of `innerProduct` in the first argument (addition). -/
lemma innerProduct_add_left (f g h : Slice n m → ℝ) :
    innerProduct (fun S => f S + g S) h =
      innerProduct f h + innerProduct g h := by
  unfold innerProduct avg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  congr 1
  funext S
  ring

/-- Linearity of `innerProduct` in the second argument (addition). -/
lemma innerProduct_add_right (f g h : Slice n m → ℝ)
    (hr : 0 < m) (hrn : m < n) :
    innerProduct f (fun S => g S + h S) =
      innerProduct f g + innerProduct f h := by
  unfold innerProduct avg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  congr 1
  funext S
  rw [transitionAvg_add g h S hr hrn]
  ring

/-- Scalar multiplication of `innerProduct` in the first argument. -/
lemma innerProduct_smul_left (c : ℝ) (f g : Slice n m → ℝ) :
    innerProduct (fun S => c * f S) g = c * innerProduct f g := by
  unfold innerProduct avg
  have : ∑ S : Slice n m, (fun S => c * f S) S * transitionAvg g S
       = c * ∑ S : Slice n m, f S * transitionAvg g S := by
    rw [Finset.mul_sum]
    congr 1
    funext S
    ring
  rw [this, mul_div_assoc]

/-- Scalar multiplication of `innerProduct` in the second argument. -/
lemma innerProduct_smul_right (c : ℝ) (f g : Slice n m → ℝ)
    (hr : 0 < m) (hrn : m < n) :
    innerProduct f (fun S => c * g S) = c * innerProduct f g := by
  unfold innerProduct avg
  have : ∑ S : Slice n m, f S * transitionAvg (fun S => c * g S) S
       = c * ∑ S : Slice n m, f S * transitionAvg g S := by
    rw [Finset.mul_sum]
    congr 1
    funext S
    rw [transitionAvg_smul c g S hr hrn]
    ring
  rw [this, mul_div_assoc]

/-- **Real-valued indicator function.**

The function `1_U : Slice n m → ℝ` equal to `1` on `U` and `0` outside. -/
def indicator (U : Finset (Slice n m)) : Slice n m → ℝ :=
  fun S => if S ∈ U then (1 : ℝ) else 0

omit [DecidableEq (Fin n)] in
lemma indicator_apply (U : Finset (Slice n m)) (S : Slice n m) :
    indicator U S =
      if S ∈ U then (1 : ℝ) else 0 := by
  classical
  by_cases h : S ∈ U
  · simp [indicator, h]
  · simp [indicator, h]

omit [DecidableEq (Fin n)] in
/-- **Sum of indicator.** `∑ S, 1_U S = |U|`. -/
lemma sum_indicator (U : Finset (Slice n m)) :
    ∑ S : Slice n m, indicator U S = (U.card : ℝ) := by
  classical
  have hsubset :
      U ⊆ (Finset.univ : Finset (Slice n m)) := by
    intro S hS; simp
  have hzero :
      ∀ S ∈ (Finset.univ : Finset (Slice n m)),
        S ∉ U → indicator U S = 0 := by
    intro S _ hS
    simp [indicator, hS]
  have hsum' :=
    (Finset.sum_subset hsubset hzero).symm
  have hsum :
      (∑ S : Slice n m, indicator U S)
        = (∑ S ∈ U, indicator U S) := by
    simpa using hsum'
  have hconst :
      (∑ S ∈ U, indicator U S)
        = (U.card : ℝ) := by
    simp [indicator, Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans hconst

omit [DecidableEq (Fin n)] in
/-- **Mean of indicator.** `mean 1_U = |U| / |Slice n m|`, the measure of `U`. -/
lemma mean_indicator (U : Finset (Slice n m)) :
    mean (indicator U)
      = (U.card : ℝ) / (Fintype.card (Slice n m) : ℝ) := by
  classical
  unfold mean
  unfold avg
  simp [sum_indicator U]

omit [DecidableEq (Fin n)] in
/-- **Squared difference of indicator values.** `(1_U a - 1_U b)²` is `1` if exactly
one of `a, b` is in `U`, and `0` otherwise. -/
lemma indicator_sub_sq (U : Finset (Slice n m))
    (a b : Slice n m) :
    (indicator U a - indicator U b) ^ 2
      = if indicator U a ≠ indicator U b
        then 1 else 0 := by
  classical
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U <;> simp [indicator, ha, hb]
  · by_cases hb : b ∈ U <;> simp [indicator, ha, hb]

/-- **Nonnegativity of edge sum.** A sum of squares is nonnegative. -/
lemma edgeSum_nonneg (f : Slice n m → ℝ) : 0 ≤ edgeSum (n:=n) (m:=m) f := by
  classical
  unfold edgeSum
  have h_inner_nonneg :
      ∀ S : Slice n m,
        0 ≤
          ((transitions S).attach.sum
            (fun ab =>
              let hmem : (ab.1.1, ab.1.2) ∈ transitions S := ab.2
              (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2)) := by
    intro S
    apply Finset.sum_nonneg
    intro ab _hab
    have : 0 ≤ ( (f S - f (step S ab.1.1 ab.1.2 ab.2)) ^ 2 ) := by
      have := sq_nonneg (f S - f (step S ab.1.1 ab.1.2 ab.2))
      simpa using this
    simpa using this
  exact Finset.sum_nonneg (fun S _hS => h_inner_nonneg S)

/-- **Nonnegativity of energy.** `0 ≤ energy f` when `0 < m < n`. -/
lemma energy_nonneg (hr : 0 < m) (hrn : m < n) (f : Slice n m → ℝ) :
  0 ≤ energy f := by
  classical
  have hnum : 0 ≤ edgeSum f := edgeSum_nonneg f
  have hden' : (0 : ℝ) < (Fintype.card (Slice n m) : ℝ) * (m : ℝ) * (n - m : ℝ) :=
    energy_denom_pos hr hrn
  have hden_pos :
      0 < (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) := by
    have two_pos : (0 : ℝ) < 2 := by norm_num
    have : (2 : ℝ) * ( (Fintype.card (Slice n m) : ℝ) * (m : ℝ) * (n - m : ℝ) )
           = (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) := by
      ring
    have hpos := mul_pos two_pos hden'
    rw [← this]
    exact hpos
  have hden_ne : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0 :=
    ne_of_gt hden_pos
  rw [energy_eq_of_denom_ne_zero f hden_ne]
  exact div_nonneg hnum (le_of_lt hden_pos)

/-- **Nonnegativity of indicator conductance.** For any family `U`,
`0 ≤ conductance (indicator U)`. -/
lemma conductance_indicator_nonneg
  (hr : 0 < m) (hrn_le : m ≤ n) (hrn_lt : m < n)
  (U : Finset (Slice n m)) :
  0 ≤ conductance (indicator U) := by
  classical
  unfold conductance
  have hE : 0 ≤ energy (indicator U) :=
    energy_nonneg hr hrn_lt (indicator U)
  -- `mean (indicator U) = |U| / |Slice n m| ≥ 0`, and `|Slice n m| > 0` since `m ≤ n`
  have hμ : 0 ≤ mean (indicator U) := by
    have hmean := mean_indicator U
    have hcard_Ω_pos : 0 < Fintype.card (Slice n m) :=
      card_slice_pos hrn_le
    have hden_pos : 0 < (Fintype.card (Slice n m) : ℝ) := by
      exact_mod_cast hcard_Ω_pos
    have hnum_nonneg : 0 ≤ (U.card : ℝ) := by exact_mod_cast (Nat.zero_le _)
    rw [hmean]
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  exact div_nonneg hE hμ

/-- **Edge sum bound for indicators.**
For `0 < m < n`, the edge sum of an indicator is at most twice the minimum of `|U|` and `|Uᶜ|`
times the degree `m (n - m)`.

The edge sum counts crossing edges (those with exactly one endpoint in `U`). Reversing an edge
gives a bijection between the crossings leaving `U` and those entering it, so the edge sum is
twice either count; and the crossings leaving `U` number at most `|U| · m (n - m)`, those
entering it at most `|Uᶜ| · m (n - m)`. -/
lemma edgeSum_indicator_le (hr : 0 < m) (hrn : m < n) (U : Finset (Slice n m)) :
    edgeSum (indicator U) ≤
      2 * min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ) := by
  classical
  unfold edgeSum

  -- Each squared indicator difference is at most `1`
  have h_sq : ∀ S : Slice n m, ∀ ab : { x // x ∈ transitions S },
      (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2 ≤ 1 := by
    intro S ab
    simp only [indicator]
    split_ifs <;> norm_num

  -- The sum over each S is bounded by the number of transitions
  have h_inner : ∀ S : Slice n m,
      ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) ≤
        ((transitions S).card : ℝ) := by
    intro S
    calc ((transitions S).attach.sum fun ab =>
            (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
        ≤ ((transitions S).attach.sum fun _ => (1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro ab _
          exact h_sq S ab
      _ = ((transitions S).attach.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((transitions S).card : ℝ) := by rw [Finset.card_attach]

  have h_degree : ∀ S : Slice n m, (transitions S).card = m * (n - m) := card_transitions

  have h_total : ∑ S : Slice n m, (((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) : ℝ) ≤
      ∑ S : Slice n m, ((transitions S).card : ℝ) := by
    apply Finset.sum_le_sum
    intro S _
    exact_mod_cast h_inner S



  -- First, bound from U's side
  have h_from_U : ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) ≤
      (U.card : ℝ) * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
    calc ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
            (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
        ≤ ∑ S ∈ U, ((transitions S).card : ℝ) := by
          apply Finset.sum_le_sum
          intro S _hS
          exact h_inner S
      _ = ∑ S ∈ U, ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
          congr 1
          ext S
          rw [h_degree S]
          simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hrn)]
      _ = (U.card : ℝ) * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]

  -- Bound from U^c's side
  let Uc := (Finset.univ : Finset (Slice n m)) \ U
  have h_Uc_card : Uc.card = Fintype.card (Slice n m) - U.card := by
    simp only [Uc]
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ]

  have h_from_Uc : ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) ≤
      (Uc.card : ℝ) * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
    calc ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
            (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
        ≤ ∑ S ∈ Uc, ((transitions S).card : ℝ) := by
          apply Finset.sum_le_sum
          intro S _hS
          exact h_inner S
      _ = ∑ S ∈ Uc, ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
          congr 1
          ext S
          rw [h_degree S]
          simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hrn)]
      _ = (Uc.card : ℝ) * ((m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]

  -- Split the total sum
  have h_split : ∑ S : Slice n m, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) =
      (∑ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)) +
      (∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext S
      simp only [Finset.mem_union, Finset.mem_univ, Uc, Finset.mem_sdiff]
      tauto
    · simp [Uc, Finset.disjoint_sdiff]

  -- Reversing a crossing `(S, a, b)` to `(step S a b, b, a)` identifies the
  -- two one-sided crossing counts. Their sum is twice either count,
  -- so the separate degree bounds yield the minimum of `|U|` and `|Uc|`.

  rw [h_split]



  have h_indicator_cross : ∀ S S' : Slice n m,
      (indicator U S - indicator U S') ^ 2 = if (S ∈ U ∧ S' ∉ U) ∨ (S ∉ U ∧ S' ∈ U) then 1 else 0 := by
    intro S S'
    simp only [indicator]
    by_cases hS : S ∈ U <;> by_cases hS' : S' ∈ U <;> simp [hS, hS']



  have h_deg_pos : (0 : ℝ) < (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
    apply mul_pos
    · exact_mod_cast hr
    · rw [sub_pos]; exact_mod_cast hrn
  have h_deg_nonneg : (0 : ℝ) ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) := le_of_lt h_deg_pos

  have h_U_card_nonneg : (0 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Nat.zero_le _
  have h_Uc_card_nonneg : (0 : ℝ) ≤ ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_le _

  have h_U_sum_nonneg : 0 ≤ ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro _ _
    exact sq_nonneg _

  have h_Uc_sum_nonneg : 0 ≤ ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro _ _
    exact sq_nonneg _


  -- Each inner sum is the number of crossing transitions:
  -- for `S ∈ U` it is `#{ab : step S ab ∉ U}`,
  -- for `S ∈ Uc` it is `#{ab : step S ab ∈ U}`.
  have h_U_inner : ∀ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) =
      ((transitions S).attach.filter (fun ab => step S ab.1.1 ab.1.2 ab.2 ∉ U)).card := by
    intro S hS
    -- For S ∈ U, indicator U S = 1, so (1 - indicator U S')² = 1 iff S' ∉ U
    conv_lhs =>
      arg 2
      ext ab
      rw [show (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2 =
          if step S ab.1.1 ab.1.2 ab.2 ∉ U then 1 else 0 by
        simp only [indicator, hS, ↓reduceIte]
        split_ifs with h <;> simp]
    rw [Finset.sum_boole]

  have h_Uc_inner : ∀ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) =
      ((transitions S).attach.filter (fun ab => step S ab.1.1 ab.1.2 ab.2 ∈ U)).card := by
    intro S hS
    have hS_not_U : S ∉ U := by simp only [Uc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hS; exact hS
    -- For S ∉ U, indicator U S = 0, so (0 - indicator U S')² = 1 iff S' ∈ U
    conv_lhs =>
      arg 2
      ext ab
      rw [show (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2 =
          if step S ab.1.1 ab.1.2 ab.2 ∈ U then 1 else 0 by
        simp only [indicator, hS_not_U, ↓reduceIte]
        split_ifs with h <;> simp]
    rw [Finset.sum_boole]

  -- The two crossing counts agree via the bijection `(S, a, b) ↦ (step S a b, b, a)`,
  -- which maps crossings out of `U` to crossings out of `Uc` and back.
  have h_sym : ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) =
      ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
    -- Define the two sigma types for crossings
    let cross_U := U.sigma (fun S => (transitions S).attach.filter (fun ab =>
      step S ab.1.1 ab.1.2 ab.2 ∉ U))
    let cross_Uc := Uc.sigma (fun S => (transitions S).attach.filter (fun ab =>
      step S ab.1.1 ab.1.2 ab.2 ∈ U))

    -- Rewrite LHS using h_U_inner: sum = sum of filter cardinalities = sigma cardinality
    have h_lhs : ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) = cross_U.card := by
      simp only [cross_U]
      trans (∑ S ∈ U, ((transitions S).attach.filter (fun ab =>
          step S ab.1.1 ab.1.2 ab.2 ∉ U)).card : ℝ)
      · apply Finset.sum_congr rfl
        intro S hS
        exact h_U_inner S hS
      · simp only [← Nat.cast_sum, Nat.cast_inj]
        exact (Finset.card_sigma U _).symm

    -- Rewrite RHS using h_Uc_inner
    have h_rhs : ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
        (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) = cross_Uc.card := by
      simp only [cross_Uc]
      trans (∑ S ∈ Uc, ((transitions S).attach.filter (fun ab =>
          step S ab.1.1 ab.1.2 ab.2 ∈ U)).card : ℝ)
      · apply Finset.sum_congr rfl
        intro S hS
        exact h_Uc_inner S hS
      · simp only [← Nat.cast_sum, Nat.cast_inj]
        exact (Finset.card_sigma Uc _).symm

    rw [h_lhs, h_rhs]
    congr 1
    apply Finset.card_eq_of_equiv
    refine ⟨fun xu => ?_, fun yc => ?_, fun xu => ?_, fun yc => ?_⟩
    · -- f : cross_U → cross_Uc
      let hab' := reverse_transition xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2
      have hxu :
          xu.1 ∈ U.sigma (fun S => (transitions S).attach.filter (fun ab =>
            step S ab.1.1 ab.1.2 ab.2 ∉ U)) := by
        exact xu.2
      have hxuU : xu.1.1 ∈ U := (Finset.mem_sigma.mp hxu).1
      have hxu_filter :
          xu.1.2 ∈ (transitions xu.1.1).attach.filter (fun ab =>
            step xu.1.1 ab.1.1 ab.1.2 ab.2 ∉ U) := (Finset.mem_sigma.mp hxu).2
      have hxu_notin : step xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2 ∉ U :=
        (Finset.mem_filter.mp hxu_filter).2
      refine ⟨⟨step xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2, ⟨(xu.1.2.1.2, xu.1.2.1.1), hab'⟩⟩, ?_⟩
      refine Finset.mem_sigma.mpr ?_
      constructor
      · simpa [Uc] using hxu_notin
      · refine Finset.mem_filter.mpr ?_
        constructor
        · simp
        · rw [step_step_eq]
          exact hxuU
    · -- g : cross_Uc → cross_U
      let hab' := reverse_transition yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2
      have hyc :
          yc.1 ∈ Uc.sigma (fun S => (transitions S).attach.filter (fun ab =>
            step S ab.1.1 ab.1.2 ab.2 ∈ U)) := by
        exact yc.2
      have hycUc : yc.1.1 ∈ Uc := (Finset.mem_sigma.mp hyc).1
      have hyc_filter :
          yc.1.2 ∈ (transitions yc.1.1).attach.filter (fun ab =>
            step yc.1.1 ab.1.1 ab.1.2 ab.2 ∈ U) := (Finset.mem_sigma.mp hyc).2
      have hyc_in : step yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2 ∈ U :=
        (Finset.mem_filter.mp hyc_filter).2
      have hyc_notin : yc.1.1 ∉ U := by simpa [Uc] using hycUc
      refine ⟨⟨step yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2, ⟨(yc.1.2.1.2, yc.1.2.1.1), hab'⟩⟩, ?_⟩
      refine Finset.mem_sigma.mpr ?_
      constructor
      · exact hyc_in
      · refine Finset.mem_filter.mpr ?_
        constructor
        · simp
        · rw [step_step_eq]
          exact hyc_notin
    · -- g (f xu) = xu
      -- `step_step_eq`: stepping back returns to the original state
      have h_fst_eq : (step (step xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2)
          xu.1.2.1.2 xu.1.2.1.1 (reverse_transition xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2)) = xu.1.1 :=
        step_step_eq xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2
      refine Subtype.ext ?_
      refine Sigma.ext h_fst_eq ?_
      have h_type : {ab // ab ∈ transitions (step (step xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2)
          xu.1.2.1.2 xu.1.2.1.1 (reverse_transition xu.1.1 xu.1.2.1.1 xu.1.2.1.2 xu.1.2.2))} =
          {ab // ab ∈ transitions xu.1.1} := by rw [h_fst_eq]
      apply heq_of_cast_eq h_type
      ext <;> simp only [Prod.mk.eta]
      all_goals grind
    · -- f (g yc) = yc
      have h_fst_eq : (step (step yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2)
          yc.1.2.1.2 yc.1.2.1.1 (reverse_transition yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2)) = yc.1.1 :=
        step_step_eq yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2
      refine Subtype.ext ?_
      refine Sigma.ext h_fst_eq ?_
      have h_type : {ab // ab ∈ transitions (step (step yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2)
          yc.1.2.1.2 yc.1.2.1.1 (reverse_transition yc.1.1 yc.1.2.1.1 yc.1.2.1.2 yc.1.2.2))} =
          {ab // ab ∈ transitions yc.1.1} := by rw [h_fst_eq]
      apply heq_of_cast_eq h_type
      ext; simp only [Prod.mk.eta]
      all_goals grind

  -- Using symmetry: total = 2 × U-sum
  have h_total_eq : (∑ S ∈ U, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)) +
      (∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)) =
      2 * ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) := by
    rw [h_sym, two_mul]

  rw [h_total_eq]

  -- Now: 2 × U-sum ≤ 2 × |U| × deg
  have h_bound_U : 2 * ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) ≤
      2 * (U.card : ℝ) * (m * (n - m) : ℝ) := by
    calc 2 * ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
            (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
        ≤ 2 * ((U.card : ℝ) * (m * (n - m) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h_from_U (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * (U.card : ℝ) * (m * (n - m) : ℝ) := by ring

  -- Similarly: 2 × Uc-sum ≤ 2 × |Uc| × deg,
  -- which bounds 2 × U-sum by the symmetry `h_sym`
  have h_bound_Uc : 2 * ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2) ≤
      2 * ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ) := by
    rw [h_sym]
    calc 2 * ∑ S ∈ Uc, ((transitions S).attach.sum fun ab =>
            (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
        ≤ 2 * ((Uc.card : ℝ) * (m * (n - m) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h_from_Uc (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ) := by
          rw [h_Uc_card]; ring

  calc 2 * ∑ S ∈ U, ((transitions S).attach.sum fun ab =>
          (indicator U S - indicator U (step S ab.1.1 ab.1.2 ab.2)) ^ 2)
      ≤ min (2 * (U.card : ℝ) * (m * (n - m) : ℝ))
            (2 * ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ)) :=
        le_min h_bound_U h_bound_Uc
    _ = 2 * min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ) := by
        -- Factor min: min (2*a*d) (2*b*d) = 2 * min a b * d
        rcases le_or_gt (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) with hle | hlt
        · -- U.card ≤ Uc.card, so min is U.card
          have h1 : 2 * (U.card : ℝ) * (↑m * (↑n - ↑m)) ≤
                    2 * ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (↑m * (↑n - ↑m)) := by
            apply mul_le_mul_of_nonneg_right _ h_deg_nonneg
            apply mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
          rw [min_eq_left h1, min_eq_left hle]
        · -- U.card > Uc.card, so min is Uc.card
          have h1 : 2 * ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (↑m * (↑n - ↑m)) ≤
                    2 * (U.card : ℝ) * (↑m * (↑n - ↑m)) := by
            apply mul_le_mul_of_nonneg_right _ h_deg_nonneg
            apply mul_le_mul_of_nonneg_left (le_of_lt hlt) (by norm_num : (0 : ℝ) ≤ 2)
          rw [min_eq_right h1, min_eq_right (le_of_lt hlt)]

omit [DecidableEq (Fin n)] in
/-- **Mean of indicator is nonnegative.** -/
lemma mean_indicator_nonneg (U : Finset (Slice n m)) :
    0 ≤ mean (indicator U) := by
  classical
  rw [mean_indicator]
  apply div_nonneg
  · exact_mod_cast Nat.zero_le _
  · exact_mod_cast Nat.zero_le _

omit [DecidableEq (Fin n)] in
/-- **Mean of indicator is at most 1.** -/
lemma mean_indicator_le_one (U : Finset (Slice n m)) :
    mean (indicator U) ≤ 1 := by
  classical
  rw [mean_indicator]
  have h_sub : U.card ≤ Fintype.card (Slice n m) := by
    have : U ⊆ (Finset.univ : Finset (Slice n m)) := Finset.subset_univ U
    calc U.card ≤ Finset.univ.card := Finset.card_le_card this
      _ = Fintype.card (Slice n m) := Finset.card_univ
  by_cases h_zero : Fintype.card (Slice n m) = 0
  · simp [h_zero]
  · have h_pos : 0 < Fintype.card (Slice n m) := Nat.pos_of_ne_zero h_zero
    rw [div_le_one (by exact_mod_cast h_pos : (0 : ℝ) < _)]
    exact_mod_cast h_sub

/-- **Energy bound for indicator functions.**
For `0 < m < n` and `μ = mean (indicator U)` the measure of `U`,
`energy (indicator U) ≤ min μ (1 - μ)`.

This follows from `edgeSum_indicator_le`: crossing edges are limited by the smaller of `U` and its
complement.
-/
lemma energy_indicator_le_min_mean (hr : 0 < m) (hrn : m < n) (U : Finset (Slice n m)) :
    energy (indicator U) ≤ min (mean (indicator U)) (1 - mean (indicator U)) := by
  classical
  -- When energy denominator is 0, energy = 0 ≤ anything nonneg
  by_cases h_denom : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) = 0
  · unfold energy
    simp only [h_denom, ↓reduceIte]
    apply le_min
    · exact mean_indicator_nonneg U
    · have hμ_le_1 := mean_indicator_le_one U
      linarith
  · -- Main case: denominator > 0
    have h_denom_pos : 0 < (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) := by
      have h1 : (0 : ℝ) < 2 := by norm_num
      have h2 : (0 : ℝ) < Fintype.card (Slice n m) := by
        exact_mod_cast card_slice_pos (Nat.le_of_lt hrn)
      have h3 : (0 : ℝ) < (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
        apply mul_pos
        · exact_mod_cast hr
        · rw [sub_pos]; exact_mod_cast hrn
      exact mul_pos (mul_pos h1 h2) h3

    rw [energy_eq_of_denom_ne_zero _ h_denom]





    -- energy = edgeSum / (2 |Ω| m (n - m))
    --        ≤ (2 min(|U|, |Uᶜ|) m (n - m)) / (2 |Ω| m (n - m))
    --        = min(|U|, |Uᶜ|) / |Ω|
    --        = min(μ, 1 - μ)

    have h_mean := mean_indicator U
    have h_card_Ω : (Fintype.card (Slice n m) : ℝ) > 0 := by
      exact_mod_cast card_slice_pos (Nat.le_of_lt hrn)

    -- min(μ, 1 - μ) = min(|U|/|Ω|, |Uᶜ|/|Ω|) = min(|U|, |Uᶜ|) / |Ω|
    have h_min_eq : min (mean (indicator U)) (1 - mean (indicator U)) =
        min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) /
          (Fintype.card (Slice n m) : ℝ) := by
      rw [h_mean]
      have h_sub : U.card ≤ Fintype.card (Slice n m) := by
        have : U ⊆ (Finset.univ : Finset (Slice n m)) := Finset.subset_univ U
        calc U.card ≤ Finset.univ.card := Finset.card_le_card this
          _ = Fintype.card (Slice n m) := Finset.card_univ
      have h_one_minus : 1 - (U.card : ℝ) / (Fintype.card (Slice n m) : ℝ) =
          ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) / (Fintype.card (Slice n m) : ℝ) := by
        field_simp
        rw [Nat.cast_sub h_sub]

      rw [h_one_minus, ← min_div_div_right (le_of_lt h_card_Ω)]

    rw [h_min_eq]

    suffices h_edge : edgeSum (indicator U) ≤
        2 * min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ) by
      calc edgeSum (indicator U) /
              ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ))
          ≤ (2 * min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) * (m * (n - m) : ℝ)) /
              ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)) := by
            apply div_le_div_of_nonneg_right h_edge (le_of_lt h_denom_pos)
        _ = min (U.card : ℝ) ((Fintype.card (Slice n m) - U.card : ℕ) : ℝ) /
              (Fintype.card (Slice n m) : ℝ) := by
            have h_deg_pos : (0 : ℝ) < (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
              apply mul_pos
              · exact_mod_cast hr
              · rw [sub_pos]; exact_mod_cast hrn
            have h_deg_ne : (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≠ 0 := ne_of_gt h_deg_pos
            have h_2_ne : (2 : ℝ) ≠ 0 := by norm_num
            have h_Ω_ne : (Fintype.card (Slice n m) : ℝ) ≠ 0 := ne_of_gt h_card_Ω
            field_simp
            grind

    exact edgeSum_indicator_le hr hrn U

end Slice
