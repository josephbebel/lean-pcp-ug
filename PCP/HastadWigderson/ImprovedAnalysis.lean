import PCP.HastadWigderson.GraphTest

/-!
# Håstad–Wigderson Section 3.3: improved linearity-test bounds and near-optimality

This file formalizes the improved-analysis part of Section 3.3 of Håstad–Wigderson, "Simple
analysis of graph tests for linearity and PCP":

* **Theorem 3.7** (Ruzsa–Szemerédi): bipartite graphs that decompose into many large induced
  matchings.  Here `RuszaSzemeredi k` is the record of such a decomposition; the construction
  from a 3-AP-free set and Behrend's bound is in `PCP.HastadWigderson.RuszaSzemeredi`.
* **Theorem 3.8** (improved linearity bound): for the edge set of a decomposition,
  `hwTheorem38_abstract` gives the Theorem 3.2 bound and `hwTheorem38_matching_form` the
  Lemma 3.6 bound.
* **Theorem 3.9** (near-optimality): a `±1`-valued function exists whose graph-test acceptance
  is at least `2^{-|E|}` (the constant function `1` is one), and the explicit function
  `f(x) = ∏ (x_i ∧ x_{i+d})` has acceptance at least `2^{-dk}`
  (`hwTheorem39_graphTest_lower_bound`).  The computation `d(f) = 2^{-d}` of its Fourier
  coefficients is not formalized.
-/

namespace PCP.HastadWigderson
section
namespace ImprovedAnalysis

open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Theorem 3.7: Ruzsa–Szemerédi decompositions -/

/--
**Ruzsa–Szemerédi decomposition (the object of Theorem 3.7).**

A bipartite edge set `E ⊆ Fin k × Fin k` together with a partition of `E` into `t`
*induced matchings* `M_1, …, M_t` of common size `r`.  Theorem 3.7 of the paper asserts that
such decompositions exist with `t = k/3` and `r = k^{1−o(1)}`;
`PCP.HastadWigderson.RuszaSzemeredi.exists_ruszaSzemeredi` constructs one on `6n` vertices
with `n` matchings of size at least `n · exp(-4√log n)`. -/
structure RuszaSzemeredi (k : ℕ) where
  /-- The bipartite edge set. -/
  E : Finset (Fin k × Fin k)
  /-- Number of induced matchings in the partition. -/
  t : ℕ
  /-- Common size of each matching. -/
  r : ℕ
  /-- The matchings (subsets of `E`). -/
  M : Fin t → Finset (Fin k × Fin k)
  /-- Each `M_i` is a subset of `E`. -/
  M_subset_E : ∀ i, M i ⊆ E
  /-- Each `M_i` has the required size. -/
  M_card : ∀ i, (M i).card = r
  /-- The matchings are pairwise disjoint and partition `E`. -/
  matchings_partition_E :
    E = (Finset.univ : Finset (Fin t)).biUnion M ∧
    ∀ i j, i ≠ j → Disjoint (M i) (M j)
  /-- Each `M_i` is an `InducedMatching` of `E` (size `r`). -/
  M_isInduced : ∀ i,
    PCP.HastadWigderson.GraphTest.InducedMatching E (M i)

/-! ### Theorem 3.8: improved linearity-test bound -/

/--
**Theorem 3.8, Theorem 3.2 component.**

For the edge set of a Ruzsa–Szemerédi decomposition (Theorem 3.7), the elementary bound
`graphTestAcceptance ≤ 2^{−|E|} + d(f)` of Theorem 3.2 holds.  The paper's Theorem 3.8 takes
the minimum of this and the Lemma 3.6 bound
```
graphTestAcceptance E f ≤ e^{−tr/8} + d(f)^{r/4},
```
whose counterpart here is `hwTheorem38_matching_form`. -/
theorem hwTheorem38_abstract {k : ℕ} (rs : RuszaSzemeredi k)
    (f : Boolean.Cube.Ω (Fin k) → ℝ) {d : ℝ}
    (hf_pm : ∀ x, f x * f x = 1)
    (hf_dist : ∀ S, |Boolean.Cube.fhat f S| ≤ d)
    (hE_no_self_loop : ∀ e ∈ rs.E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ rs.E, (e.2, e.1) ∉ rs.E) :
    -- The standard Theorem 3.2 bound:
    PCP.HastadWigderson.GraphTest.graphTestAcceptance rs.E f ≤
      (1 : ℝ) / 2 ^ rs.E.card + d := by
  -- Apply Theorem 3.2 directly.
  exact PCP.HastadWigderson.GraphTest.graphTestAcceptance_le rs.E hE_no_self_loop hE_antisymm
    f hf_dist hf_pm

/-- **Theorem 3.8, Lemma 3.6 component.**  For the edge set of a Ruzsa–Szemerédi
decomposition, if every subset of `E` with more than `threshold` edges contains an induced
matching of size `m`, the acceptance is at most `d^m + 2^|E| / 3^(|E| - threshold)`.  The paper
applies this argument with `m = r/4` to get the second term of the Theorem 3.8 `min(·,·)`
bound; here the matching hypothesis `h_size_implies_matching` is assumed, not derived from the
decomposition. -/
theorem hwTheorem38_matching_form {k : ℕ} (rs : RuszaSzemeredi k)
    (f : Boolean.Cube.Ω (Fin k) → ℝ) {d : ℝ}
    (hf_pm : ∀ x, f x * f x = 1)
    (hf_dist : ∀ S, |Boolean.Cube.fhat f S| ≤ d)
    (hE_no_self_loop : ∀ e ∈ rs.E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ rs.E, (e.2, e.1) ∉ rs.E)
    (m threshold : ℕ)
    (h_size_implies_matching :
      ∀ S ∈ rs.E.powerset, threshold < S.card →
        ∃ M : Finset (Fin k × Fin k),
          PCP.HastadWigderson.GraphTest.InducedMatching S M ∧ M.card = m) :
    PCP.HastadWigderson.GraphTest.graphTestAcceptance rs.E f ≤
      d ^ m + (2 : ℝ) ^ rs.E.card / (3 : ℝ) ^ (rs.E.card - threshold) :=
  PCP.HastadWigderson.GraphTest.graphTestAcceptance_le_via_matching_threshold
    rs.E hE_no_self_loop hE_antisymm f hf_dist hf_pm m threshold
    h_size_implies_matching

/-! ### Theorem 3.9: near-optimality

The paper's Theorem 3.9 has two parts:

1. A random `±1`-valued function passes the graph test with probability about `2^{-|E|}`.
2. For `d ≤ n/2`, the explicit construction
   ```
   f(x) = ∏_{i=1}^{d} (x_i ∧ x_{i+d})
   ```
   has `d(f) = 2^{-d}` and graph-test acceptance ≥ `2^{-dk}` on
   `K_{k,k}` (witnessing near-optimality of the Theorem 3.8 bound).

Part (1) is formalized only as the existence of a `±1`-valued function with acceptance at least
`2^{-|E|}`, which the constant function `1` satisfies; the smallness of the Fourier coefficients
of a random function is not part of the statement.  For part (2) we prove that `f` is
`±1`-valued and the acceptance lower bound; the Fourier computation `d(f) = 2^{-d}` (from the
2×2 character expansion `x_i ∧ x_{i+d} = (1 + x_i + x_{i+d} − x_i x_{i+d})/2` and the product
across the `d` blocks) is not formalized. -/

/-- **Theorem 3.9, part (1).**  For every graph `(Fin k, E)` and every
`n`, there exists a `±1`-valued function `f : Boolean.Cube.Ω (Fin n) → ℝ`
whose graph-test acceptance is at least `(1/2)^|E|`.

The proof takes the constant function `f ≡ 1`. Every test factor is
then `1`, so acceptance is `1 ≥ (1/2)^|E|`; no random-function
counting argument is needed for this existential statement. -/
theorem hwTheorem39_random_function_exists
    {k n : ℕ} [Nonempty (Fin n)]
    (E : Finset (Fin k × Fin k)) :
    ∃ f : Boolean.Cube.Ω (Fin n) → ℝ,
      (∀ x, f x * f x = 1) ∧
      PCP.HastadWigderson.GraphTest.graphTestAcceptance E f ≥ (1 / 2 : ℝ) ^ E.card := by
  -- Take f ≡ 1 (the constant +1 function). Then graphTestAcceptance E f = 1.
  -- For any (i, j) ∈ E, the test condition `f(x_i · x_j) = f(x_i) · f(x_j)`
  -- becomes `1 = 1 · 1 = 1`, always true. So acceptance = 1 ≥ (1/2)^|E|.
  refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
  · intro x; ring
  · unfold PCP.HastadWigderson.GraphTest.graphTestAcceptance
    have h_pow_le_one : ((1 / 2 : ℝ) ^ E.card) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    -- All product terms evaluate to (1 + 1 · 1 · 1)/2 = 1, so integrand is constant 1.
    have h_integrand :
        (fun x : Fin k → Boolean.Cube.Ω (Fin n) =>
          ∏ e ∈ E,
            (1 + (fun _ : Boolean.Cube.Ω (Fin n) => (1 : ℝ))
                  (BoolCube.mul (x e.1) (x e.2)) *
                (fun _ : Boolean.Cube.Ω (Fin n) => (1 : ℝ)) (x e.1) *
                (fun _ : Boolean.Cube.Ω (Fin n) => (1 : ℝ)) (x e.2)) / 2) =
          fun _ : Fin k → Boolean.Cube.Ω (Fin n) => (1 : ℝ) := by
      funext x
      simp [Finset.prod_const_one]
    rw [h_integrand]
    -- kCubeAvg (constant 1) = 1.
    have h_kCubeAvg_eq_one :
        PCP.HastadWigderson.GraphTest.kCubeAvg
            (fun _ : Fin k → Boolean.Cube.Ω (Fin n) => (1 : ℝ)) = 1 := by
      unfold PCP.HastadWigderson.GraphTest.kCubeAvg
      have hcard : (Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) : ℝ) ≠ 0 := by
        have h : 0 < Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) := Fintype.card_pos
        exact_mod_cast h.ne'
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [h_kCubeAvg_eq_one]
    linarith

/-! #### Theorem 3.9, part (2): the explicit construction

The Boolean function
```
f(x) := ∏_{i = 0}^{d-1} sgn(x_i ∧ x_{i+d})
```
on `Boolean.Cube.Ω (Fin n)` (with `2d ≤ n`) is `±1`-valued.  Its `±1`-Fourier
expansion uses the single-pair identity
```
sgn (b₁ ∧ b₂) = (1 + sgn b₁ + sgn b₂ − sgn b₁ · sgn b₂) / 2
```
which, taken across the `d` independent blocks, gives
```
f(x) = 2^{-d} · ∑_{α ⊆ [2d]}  (−1)^{# pairs (i,i+d) both in α}  · χ_α(x)
```
so `|f̂(α)| = 2^{-d}` for `α ⊆ [2d]` and `f̂(α) = 0` otherwise.

The acceptance on a graph with `k` vertices is bounded below using the event that every input
`x^{(j)}` has its first `d` coordinates set to `false`: on this event every queried point
starts with `d` `false` coordinates, so each pair `(x_i ∧ x_{i+d})` is `false` (sgn `+1`),
making `f ≡ +1` on all queries, and the test accepts.  The event has probability
`(1/2)^{dk} = 2^{−dk}`, which gives the bound.

We formalize the `±1` property and this lower bound on the graph-test acceptance, which does
not depend on the Fourier-coefficient computation. -/

/-- The single-pair Fourier identity for Boolean AND: viewed in the
`±1` encoding `sgn true = −1, sgn false = +1`, we have
`sgn(b₁ ∧ b₂) = (1 + sgn b₁ + sgn b₂ − sgn b₁ · sgn b₂) / 2`. -/
lemma sgn_and_eq (b₁ b₂ : Bool) :
    Boolean.Cube.sgn (b₁ && b₂) =
      (1 + Boolean.Cube.sgn b₁ + Boolean.Cube.sgn b₂ - Boolean.Cube.sgn b₁ * Boolean.Cube.sgn b₂) / 2 := by
  cases b₁ <;> cases b₂ <;> norm_num [Boolean.Cube.sgn]

/-- `sgn b * sgn b = 1` for every Boolean `b`. -/
lemma sgn_sq (b : Bool) : Boolean.Cube.sgn b * Boolean.Cube.sgn b = 1 := by
  cases b <;> norm_num [Boolean.Cube.sgn]

/-- **The explicit function of HW Theorem 3.9, part 2.**

For `2 * d ≤ n`, the function `Boolean.Cube.Ω (Fin n) → ℝ`
```
f(x) = ∏_{i < d} sgn (x_i ∧ x_{i+d})
```
on the `±1`-encoded Boolean cube.  Each factor depends on its own pair of coordinates
`(i, i+d)`. -/
noncomputable def hwTheorem39_explicitFunction
    {n : ℕ} (d : ℕ) (h2d : 2 * d ≤ n) (x : Boolean.Cube.Ω (Fin n)) : ℝ :=
  ∏ i : Fin d,
    Boolean.Cube.sgn ((x ⟨i.val, by have := i.isLt; omega⟩) &&
              (x ⟨i.val + d, by have := i.isLt; omega⟩))

/-- The explicit function of Theorem 3.9 is `±1`-valued:
`f(x) * f(x) = 1` for every `x`. -/
lemma hwTheorem39_explicitFunction_pm
    {n : ℕ} (d : ℕ) (h2d : 2 * d ≤ n) (x : Boolean.Cube.Ω (Fin n)) :
    hwTheorem39_explicitFunction d h2d x *
      hwTheorem39_explicitFunction d h2d x = 1 := by
  unfold hwTheorem39_explicitFunction
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => sgn_sq _)

/-- On a point whose first `d` coordinates are `false`, the explicit function evaluates to
`+1`. -/
lemma hwTheorem39_explicitFunction_eq_one_of_first_d_false
    {n : ℕ} (d : ℕ) (h2d : 2 * d ≤ n) (x : Boolean.Cube.Ω (Fin n))
    (hx : ∀ i : Fin n, i.val < d → x i = false) :
    hwTheorem39_explicitFunction d h2d x = 1 := by
  unfold hwTheorem39_explicitFunction
  apply Finset.prod_eq_one
  intro i _
  have hi : x ⟨i.val, by have := i.isLt; omega⟩ = false := by
    apply hx
    exact i.isLt
  rw [hi]
  simp [Boolean.Cube.sgn]

/-- If two cube points `x, y : Boolean.Cube.Ω (Fin n)` both have their first `d`
coordinates set to `false`, then so does their `BoolCube.mul`
(component-wise XOR). -/
lemma boolCubeMul_first_d_false
    {n d : ℕ} (x y : Boolean.Cube.Ω (Fin n))
    (hx : ∀ i : Fin n, i.val < d → x i = false)
    (hy : ∀ i : Fin n, i.val < d → y i = false) :
    ∀ i : Fin n, i.val < d → BoolCube.mul x y i = false := by
  intro i hi
  simp [BoolCube.mul, hx i hi, hy i hi]

/-- The explicit-function integrand of the graph test factors to `1`
whenever every cube point in the assignment has its first `d`
coordinates set to `false`. -/
lemma hwTheorem39_graphTestIntegrand_eq_one
    {n d k : ℕ} (h2d : 2 * d ≤ n)
    (E : Finset (Fin k × Fin k))
    (x : Fin k → Boolean.Cube.Ω (Fin n))
    (hx : ∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false) :
    (∏ e ∈ E,
        (1 +
          hwTheorem39_explicitFunction d h2d (BoolCube.mul (x e.1) (x e.2)) *
            hwTheorem39_explicitFunction d h2d (x e.1) *
              hwTheorem39_explicitFunction d h2d (x e.2)) / 2) = 1 := by
  apply Finset.prod_eq_one
  intro e _
  have h1 : hwTheorem39_explicitFunction d h2d (x e.1) = 1 :=
    hwTheorem39_explicitFunction_eq_one_of_first_d_false d h2d _ (hx e.1)
  have h2 : hwTheorem39_explicitFunction d h2d (x e.2) = 1 :=
    hwTheorem39_explicitFunction_eq_one_of_first_d_false d h2d _ (hx e.2)
  have h3 : hwTheorem39_explicitFunction d h2d (BoolCube.mul (x e.1) (x e.2)) = 1 :=
    hwTheorem39_explicitFunction_eq_one_of_first_d_false d h2d _
      (boolCubeMul_first_d_false (d := d) (x e.1) (x e.2) (hx e.1) (hx e.2))
  rw [h1, h2, h3]; ring

/-- The graph-test integrand for any `±1`-valued function `f` is
non-negative: each factor `(1 + f(x_a · x_b) · f(x_a) · f(x_b)) / 2` is
in `[0, 1]` since `±1·±1·±1 ∈ {-1, +1}`. -/
lemma graphTestIntegrand_nonneg
    {n k : ℕ} (E : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω (Fin n) → ℝ) (hf_pm : ∀ x, f x * f x = 1)
    (x : Fin k → Boolean.Cube.Ω (Fin n)) :
    0 ≤ ∏ e ∈ E,
      (1 + f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) / 2 := by
  apply Finset.prod_nonneg
  intro e _
  -- Show 0 ≤ 1 + f(xy)·f(x)·f(y).  Since each f-value squared is 1,
  -- the triple product `p := f(xy)·f(x)·f(y)` satisfies `p^2 = 1`,
  -- hence `(p + 1)^2 ≥ 0` gives `p ≥ -1`.
  set a := f (BoolCube.mul (x e.1) (x e.2))
  set b := f (x e.1)
  set c := f (x e.2)
  have ha : a * a = 1 := hf_pm _
  have hb : b * b = 1 := hf_pm _
  have hc : c * c = 1 := hf_pm _
  have habc_sq : (a * b * c) * (a * b * c) = 1 := by
    have : (a * b * c) * (a * b * c) = (a * a) * (b * b) * (c * c) := by ring
    rw [this, ha, hb, hc]; ring
  nlinarith [sq_nonneg (a * b * c + 1), habc_sq]

/-! ### A witness assignment

To witness the graph-test lower bound `2^{-dk}` for the explicit
function, we use the assignment where every cube point `x^{(j)}` has
its first `d` coordinates set to `false`.  On this event the integrand
is identically `1`. -/

/-- The constant witness assignment: every `x^{(j)}` is the all-`false`
cube point.  This has first `d` coordinates `false` (in fact all `n`),
making the integrand evaluate to `1`. -/
noncomputable def hwTheorem39_constantWitness {n k : ℕ} :
    Fin k → Boolean.Cube.Ω (Fin n) :=
  fun _ _ => false

/-- The constant witness satisfies the first-`d`-coordinates-`false`
property required by `hwTheorem39_graphTestIntegrand_eq_one`. -/
lemma hwTheorem39_constantWitness_property {n k : ℕ} (d : ℕ) :
    ∀ j : Fin k, ∀ i : Fin n, i.val < d → hwTheorem39_constantWitness j i = false :=
  fun _ _ _ => rfl

/-- **HW Theorem 3.9, part (2) — graph-test passing assignment exists.**

For `2 * d ≤ n` and any graph `E ⊆ Fin k × Fin k`, the explicit
function `f(x) = ∏ sgn(x_i ∧ x_{i+d})` admits a *witness assignment*
on which the graph test integrand evaluates to `1` — namely, the
all-`false` assignment.  In probabilistic terms, this is an explicit
point in the witness event "all `x^{(j)}` have first `d` coordinates
equal to `false`", which has uniform probability `2^{-dk}` and on which
the test passes deterministically.

The probabilistic estimate `≥ 2^{-dk}` is `hwTheorem39_graphTest_lower_bound`. -/
theorem hwTheorem39_explicit_witness_exists
    {n d k : ℕ} (h2d : 2 * d ≤ n)
    (E : Finset (Fin k × Fin k)) :
    ∃ x : Fin k → Boolean.Cube.Ω (Fin n),
      (∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false) ∧
      (∏ e ∈ E,
          (1 +
            hwTheorem39_explicitFunction d h2d (BoolCube.mul (x e.1) (x e.2)) *
              hwTheorem39_explicitFunction d h2d (x e.1) *
                hwTheorem39_explicitFunction d h2d (x e.2)) / 2) = 1 := by
  refine ⟨hwTheorem39_constantWitness, hwTheorem39_constantWitness_property d, ?_⟩
  exact hwTheorem39_graphTestIntegrand_eq_one h2d E _
    (hwTheorem39_constantWitness_property d)

/-- **HW Theorem 3.9, part (2): explicit ±1 function with a passing
witness.**

The explicit function `f(x) = ∏ sgn(x_i ∧ x_{i+d})` is
`±1`-valued and admits a witness assignment on which the graph-test
integrand equals `1`.  Combined with the bound `Prob(witness event) =
2^{-dk}`, this yields the paper's lower bound `graphTestAcceptance ≥ 2^{-dk}`
(`hwTheorem39_graphTest_lower_bound`), showing near-optimality of Theorem 3.8. -/
theorem hwTheorem39_explicit_construction
    {n d k : ℕ} (h2d : 2 * d ≤ n)
    (E : Finset (Fin k × Fin k)) :
    ∃ f : Boolean.Cube.Ω (Fin n) → ℝ,
      (∀ x, f x * f x = 1) ∧
      ∃ x : Fin k → Boolean.Cube.Ω (Fin n),
        (∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false) ∧
        (∏ e ∈ E,
            (1 + f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) / 2)
          = 1 := by
  exact ⟨hwTheorem39_explicitFunction d h2d,
    hwTheorem39_explicitFunction_pm d h2d,
    hwTheorem39_explicit_witness_exists h2d E⟩

/-! #### Witness-set cardinality and probabilistic lower bound

We now compute the size of the witness event (every `x^{(j)}` has its
first `d` coordinates set to `false`) and derive the paper's bound
`graphTestAcceptance ≥ 2^{-dk}`. -/

/-- **Equiv:** functions `Fin n → Bool` whose first `d` coordinates are
`false` are in bijection with functions `{i : Fin n // ¬(i.val < d)} →
Bool`.  The bijection restricts the function to the non-fixed
coordinates. -/
noncomputable def restrictFirstDFalse_equiv (n d : ℕ) :
    {z : Fin n → Bool // ∀ i : Fin n, i.val < d → z i = false} ≃
      ({i : Fin n // ¬(i.val < d)} → Bool) :=
  { toFun := fun zp i => zp.val i.val,
    invFun := fun g => Subtype.mk
      (fun i : Fin n => if h : i.val < d then false else g ⟨i, h⟩)
      (fun i hi => by simp [hi]),
    left_inv := fun zp => by
      apply Subtype.ext; funext i
      by_cases hi : i.val < d
      · simp [hi, zp.property i hi]
      · simp [hi],
    right_inv := fun g => by funext i; simp [i.property] }

/-- The set of `i : Fin n` with `d ≤ i.val` has cardinality `n - d`
(when `d ≤ n`). -/
lemma card_fin_ge_d (n d : ℕ) (hd : d ≤ n) :
    Fintype.card {i : Fin n // ¬(i.val < d)} = n - d := by
  classical
  rw [Fintype.card_subtype]
  -- Count by inverting: (# of i with i.val < d) + (# with ¬(i.val < d)) = n.
  have hlt :
      (Finset.univ.filter (fun i : Fin n => i.val < d)).card = d := by
    have h := @Fin.card_filter_val_lt n d
    have : min n d = d := min_eq_right hd
    rw [this] at h
    convert h using 2
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hcomp :
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < d)).card +
        ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => ¬(i.val < d))).card =
          (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- Cardinality of the slice `{z : Fin n → Bool // ∀ i, i.val < d → z i = false}`,
which equals `2^(n - d)`. -/
lemma cube_first_d_false_card (n d : ℕ) (hd : d ≤ n) :
    Fintype.card {z : Fin n → Bool // ∀ i : Fin n, i.val < d → z i = false} =
      2 ^ (n - d) := by
  rw [Fintype.card_of_bijective (restrictFirstDFalse_equiv n d).bijective]
  rw [Fintype.card_fun, Fintype.card_bool, card_fin_ge_d n d hd]

/-- **Equiv:** the witness set as a subtype is in bijection with the
Pi-type `Fin k → (single-slice witness)`. -/
noncomputable def witnessSubtypeEquiv (n d k : ℕ) :
    {x : Fin k → Boolean.Cube.Ω (Fin n) //
        ∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false} ≃
      (Fin k → {z : Fin n → Bool // ∀ i : Fin n, i.val < d → z i = false}) :=
  { toFun := fun xp j => Subtype.mk (xp.val j) (fun i hi => xp.property j i hi),
    invFun := fun g => Subtype.mk (fun j => (g j).val)
      (fun j i hi => (g j).property i hi),
    left_inv := fun xp => by apply Subtype.ext; rfl,
    right_inv := fun g => by funext j; apply Subtype.ext; rfl }

/-- **The witness set:** assignments `x : Fin k → Boolean.Cube.Ω (Fin n)` in
which every cube point `x^{(j)}` has its first `d` coordinates set to
`false`. -/
noncomputable def hwTheorem39_witnessSet (n d k : ℕ) :
    Finset (Fin k → Boolean.Cube.Ω (Fin n)) :=
  Finset.univ.filter (fun x => ∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false)

/-- Cardinality of the witness set:  `2^{(n-d) k}`. -/
lemma hwTheorem39_witnessSet_card (n d k : ℕ) (hd : d ≤ n) :
    (hwTheorem39_witnessSet n d k).card = 2 ^ ((n - d) * k) := by
  classical
  -- Convert filter card to subtype card via Fintype.card_subtype.
  have hcard :
      (hwTheorem39_witnessSet n d k).card =
        Fintype.card {x : Fin k → Boolean.Cube.Ω (Fin n) //
          ∀ j : Fin k, ∀ i : Fin n, i.val < d → x j i = false} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hcard]
  rw [Fintype.card_of_bijective (witnessSubtypeEquiv n d k).bijective]
  rw [Fintype.card_fun, cube_first_d_false_card n d hd, Fintype.card_fin,
    ← pow_mul]

/-- **HW Theorem 3.9, part (2) — graph-test lower bound.**

For `2 * d ≤ n` and any graph `E ⊆ Fin k × Fin k`, the explicit
function `f(x) = ∏ sgn(x_i ∧ x_{i+d})` satisfies
```
graphTestAcceptance E f ≥ (1/2)^{d * k}.
```
The witness event has size `2^{(n-d)k}` out of `2^{nk}` total
assignments; on this event the integrand is identically `1`, while
elsewhere it is non-negative. -/
theorem hwTheorem39_graphTest_lower_bound
    {n d k : ℕ} (h2d : 2 * d ≤ n)
    (E : Finset (Fin k × Fin k)) :
    PCP.HastadWigderson.GraphTest.graphTestAcceptance E
        (hwTheorem39_explicitFunction d h2d) ≥
      (1 / 2 : ℝ) ^ (d * k) := by
  classical
  unfold PCP.HastadWigderson.GraphTest.graphTestAcceptance PCP.HastadWigderson.GraphTest.kCubeAvg
  set integrand : (Fin k → Boolean.Cube.Ω (Fin n)) → ℝ := fun x =>
    ∏ e ∈ E,
      (1 +
        hwTheorem39_explicitFunction d h2d (BoolCube.mul (x e.1) (x e.2)) *
          hwTheorem39_explicitFunction d h2d (x e.1) *
            hwTheorem39_explicitFunction d h2d (x e.2)) / 2 with h_integrand_def
  have h_nonneg : ∀ x, 0 ≤ integrand x := fun x =>
    graphTestIntegrand_nonneg E (hwTheorem39_explicitFunction d h2d)
      (hwTheorem39_explicitFunction_pm d h2d) x
  have h_witness_eq_one : ∀ x ∈ hwTheorem39_witnessSet n d k, integrand x = 1 := by
    intro x hx
    rw [h_integrand_def]
    exact hwTheorem39_graphTestIntegrand_eq_one h2d E x
      (Finset.mem_filter.mp hx).2
  -- ∑ x, integrand x ≥ ∑ x ∈ witness, 1 = |witness|.
  have h_sum_lb :
      ((hwTheorem39_witnessSet n d k).card : ℝ) ≤
        ∑ x, integrand x := by
    have h1 :
        (∑ x ∈ hwTheorem39_witnessSet n d k, integrand x) =
          ((hwTheorem39_witnessSet n d k).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => h_witness_eq_one x hx)]
      simp
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => h_nonneg x)
  -- Compute |X| = 2^(nk).
  have h_card_X : (Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) : ℕ) = 2 ^ (n * k) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
  have h_witness_card :
      (hwTheorem39_witnessSet n d k).card = 2 ^ ((n - d) * k) := by
    apply hwTheorem39_witnessSet_card
    omega
  -- Final arithmetic: avg = sum / |X|, with sum ≥ |witness| = 2^((n-d)k) and
  -- |X| = 2^(nk).  So avg ≥ 2^((n-d)k) / 2^(nk) = (1/2)^(dk).
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) : ℝ) := by
    have : 0 < Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) := Fintype.card_pos
    exact_mod_cast this
  rw [ge_iff_le, le_div_iff₀ hcard_pos]
  calc (1 / 2 : ℝ) ^ (d * k) * (Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) : ℝ)
      = (1 / 2 : ℝ) ^ (d * k) * (2 : ℝ) ^ (n * k) := by
        rw [show ((Fintype.card (Fin k → Boolean.Cube.Ω (Fin n)) : ℕ) : ℝ) =
              ((2 ^ (n * k) : ℕ) : ℝ) from congrArg _ h_card_X]
        push_cast; rfl
    _ = (2 : ℝ) ^ ((n - d) * k) := by
        rw [one_div, inv_pow]
        rw [show (((2 : ℝ) ^ (d * k))⁻¹) * (2 : ℝ) ^ (n * k) =
              (2 : ℝ) ^ (n * k) / (2 : ℝ) ^ (d * k) from by
          field_simp]
        rw [div_eq_iff (by positivity : (2 : ℝ) ^ (d * k) ≠ 0)]
        rw [← pow_add]
        have h_add : (n - d) * k + d * k = n * k := by
          have hnd : (n - d) + d = n := Nat.sub_add_cancel (by omega)
          have : (n - d) * k + d * k = ((n - d) + d) * k := by ring
          rw [this, hnd]
        rw [h_add]
    _ = ((2 ^ ((n - d) * k) : ℕ) : ℝ) := by push_cast; rfl
    _ = ((hwTheorem39_witnessSet n d k).card : ℝ) := by
        rw [h_witness_card]
    _ ≤ ∑ x, integrand x := h_sum_lb

end

end ImprovedAnalysis
end
end PCP.HastadWigderson
