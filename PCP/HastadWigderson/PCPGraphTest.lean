import PCP.HastadWigderson.GraphTest

/-!
# Håstad–Wigderson Section 4: PCP analysis foundations

This file formalizes Section 4 of Håstad–Wigderson, "Simple analysis of graph tests for linearity
and PCP", covering the long-code folding/conditioning lemmas (4.4, 4.5) and the core soundness Lemma
4.6 of the PCP graph test.

## Definitions

* `negFn`, `IsFolded` — long-code folding over true (Definition 4.2).
* `fAndH`, `IsConditioned` — conditioning on a Boolean witness (Definition 4.3).
* `hwTwoProverFourierSuccessSum` — abstract two-prover Fourier-decoding
  strategy success sum, `∑_β (Â π₂β)² · (B̂ β)² · 1/|β|`.

## Main theorems

### Lemma 4.4 — folded tables vanish on even-card Fourier coefficients
* `isFolded_fhat_eq_zero_of_card_even`, `isFolded_card_odd_of_fhat_ne_zero`,
  `isFolded_nonempty_of_fhat_ne_zero`.

### Lemma 4.5 — conditioning forces Fourier support inside `h⁻¹(true)`
* `isConditioned_fhat_eq_zero_of_h_false`,
  `isConditioned_subset_of_h_of_fhat_ne_zero`.

### Lemma 4.6 — soundness of the PCP graph test

The core arithmetic content, built up in stages:

* `fourier_identity_lemma_4_6` (eq. 10) — closed-form identity
  `𝔼_{f,g,μ}[A(f) · B(g · pullback π f · μ) · C(g)]
     = ∑_β  Â_{π₂β} · B̂_β · Ĉ_β · (1−2ρ)^|β|`.
* `cauchy_schwarz_lemma_4_6` — squared-form Cauchy-Schwarz bound by
  `∑_β (Â π₂β)² · (B̂ β)² · (1−2ρ)^(2|β|)` for ±1-valued `C`.
* `fourEps_mul_pow_le_inv` — arithmetic `4ε · (1−2ε)^(2k) ≤ 1/k` for
  `0 < ε ≤ 1/2`, `k ≥ 1`.
* `hwLemma46_strategy_sum_lower_bound` — sum form combining the two:
  `4ρ · ∑_β (Â π₂β)² · (B̂ β)² · (1−2ρ)^(2|β|)
    ≤ hwTwoProverFourierSuccessSum`.
* `hwLemma46_inequality`, `hwLemma46_avg_sq_le_strategy_sum`,
  `hwLemma46_delta_form` — combined statements.

The result, in fully-decoded form
(`hwLemma46_decoded_form`, requires folded `Ab`, `Bb`):

```
4 ρ · δ²  ≤  PCP.Hastad.Fourier.decodedEdgeSatisfaction π Ab Bb.
```

This is HW Lemma 4.6's conclusion — "there exists a Fourier-decoding
strategy convincing the two-prover verifier with probability at least
`4ε δ²`".  The comparison of the abstract success sum with
`PCP.Hastad.Fourier.decodedEdgeSatisfaction` (via
`PCP.Hastad.Fourier.decodedEdgeSatisfaction_ge_parityImage_oddSum`) is
`hwTwoProverFourierSuccessSum_le_decodedEdgeSatisfaction`.

### Theorem 4.7 — PCP soundness from Lemma 4.6

* `two_pow_neg_sum_le_of_term_bound` — abstract sum bound from product
  expansion: if `δ ∅ = 1` and `δ S ≤ M` for non-empty `S`, then
  `(1/2)^|E| · ∑_{S ⊆ E} δ S ≤ (1/2)^|E| + M`.

* `hwTheorem47_abstract` — under the per-S Lemma 4.6 conclusion
  `4ε · (δ S)² ≤ d_c` (with `d_c` the two-prover game soundness), any
  PCP graph test acceptance probability admitting the product-expansion
  form satisfies `acceptance ≤ (1/2)^|E| + √(d_c / (4ε))`.

* `hwTheorem47_completeBipartite` — specialization to `G = K_{k,k}`,
  recovering the paper's bound `2^{-k²} + √(d_c^u / (4ε))`.

### Lemma 4.8 — induced-matching strengthening of Lemma 4.6

* `hwLemma48_abstract` — if `m` factors `a_i` independent with
  `∏ a_i = δ` and each factor satisfies the Lemma 4.6 conclusion
  `4ε · (a_i)² ≤ d_c`, then `(4ε)^m · δ² ≤ d_c^m`.

### Lemma 4.9 — count of bipartite graphs without a size-2 matching

* `noMatchingSize2` — predicate: every two edges share a vertex.
* `noMatchingSize2_star_classification` — any such graph is a star
  around a `V₁`-vertex or a `V₂`-vertex.
* `hwLemma49` — count `≤ |V₁| · 2^|V₂| + |V₂| · 2^|V₁|`.
* `hwLemma49_finK` — for `V = Fin k`, the count is `≤ 2k · 2^k`
  (tighter than the paper's `(k!)² · 2^{k−1} · k`).

### Theorem 4.10 — improved PCP soundness via Lemmas 4.6, 4.8, 4.9

* `two_pow_neg_sum_le_partition_bound` — abstract two-bucket sum bound:
  partitioning non-empty `S` by a property `P` with separate per-bucket
  bounds `M_P`, `M_nP` and count `N_P` gives the closed form
  `(1/2)^|E| + (1/2)^|E| · N_P · M_P + M_nP`.

* `hwTheorem410_abstract` — under per-S Lemma 4.6 (4ε δ² ≤ d_c for
  `P`-S) and Lemma 4.8 m=2 ((4ε)² δ² ≤ d_c² for ¬P-S) bounds, the
  acceptance is at most
      `(1/2)^|E| + (1/2)^|E| · N_P · √(d_c / (4ε)) + d_c / (4ε)`.

* `hwTheorem410_completeBipartite` — specialization to K_{k,k}
  (P = noMatchingSize2, N_P = 2k · 2^k from `hwLemma49_finK`),
  recovering the paper's bound shape.

All lemmas are stated for arbitrary real-valued tables on an arbitrary
finite type `β`; long-code specialization sets `β = Boolean.Cube.Ω (Fin t)`
(Boolean functions on `t`-bit strings) and `Ab`/`Bb`/`Cb` to Boolean
tables, recovering the long-code setting of the paper.
-/

namespace PCP.HastadWigderson
section
namespace PCPGraphTest

open scoped BigOperators

noncomputable section

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Boolean negation of a long-code input, defined pointwise.  This is
the `-f` of the paper, in the Boolean encoding where `Boolean.Cube.sgn` sends
`false ↦ +1` and `true ↦ -1`. -/
def negFn (f : Boolean.Cube.Ω β) : Boolean.Cube.Ω β := BoolCube.neg f

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem negFn_apply (f : Boolean.Cube.Ω β) (x : β) :
    negFn f x = !(f x) := rfl

omit [Fintype β] [DecidableEq β] in
theorem negFn_eq_boolCube_neg (f : Boolean.Cube.Ω β) :
    negFn f = BoolCube.neg f := rfl

/-- A real-valued long-code table `A : Boolean.Cube.Ω β → ℝ` is **folded over true**
(Definition 4.2 of Håstad–Wigderson) if `A(-f) = -A(f)` for every `f`. -/
def IsFolded (A : Boolean.Cube.Ω β → ℝ) : Prop :=
  ∀ f : Boolean.Cube.Ω β, A (negFn f) = -A f

/-- Conjunction of a long-code input `f` with a Boolean witness `h`, defined
pointwise: `(f ∧ h)(x) = f(x) ∧ h(x)`. -/
def fAndH (h : β → Bool) (f : Boolean.Cube.Ω β) : Boolean.Cube.Ω β :=
  fun x => (f x) && (h x)

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem fAndH_apply (h : β → Bool) (f : Boolean.Cube.Ω β) (x : β) :
    fAndH h f x = ((f x) && (h x)) := rfl

/-- A real-valued long-code table `A : Boolean.Cube.Ω β → ℝ` is **conditioned upon `h`**
(Definition 4.3 of Håstad–Wigderson) if `A(f) = A(f ∧ h)` for every `f`. -/
def IsConditioned (A : Boolean.Cube.Ω β → ℝ) (h : β → Bool) : Prop :=
  ∀ f : Boolean.Cube.Ω β, A f = A (fAndH h f)

/-! ### Average invariance under `negFn` -/

/-- Substituting `f ↦ -f` does not change the uniform cube expectation,
since `negFn = BoolCube.neg` is an involution. -/
theorem cube_avg_comp_negFn (g : Boolean.Cube.Ω β → ℝ) :
    Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => g (negFn f)) =
      Boolean.Cube.avg (ι := β) g := by
  unfold Boolean.Cube.avg
  congr 1
  exact PCP.Hastad.Fourier.sum_comp_neg g

/-! ### Lemma 4.4: folded tables vanish on even-cardinality Fourier coefficients. -/

/-- **Lemma 4.4 (contrapositive)** — if `A` is folded over true, then its
Fourier coefficient at every even-cardinality `α` is zero. -/
theorem isFolded_fhat_eq_zero_of_card_even {A : Boolean.Cube.Ω β → ℝ}
    (hA : IsFolded A) {α : Finset β} (hα : Even α.card) :
    Boolean.Cube.fhat A α = 0 := by
  classical
  -- fhat A α = avg (A · χ α)
  show Boolean.Cube.ip A (Boolean.Cube.χ α) = 0
  unfold Boolean.Cube.ip
  -- Step 1: reindex f ↦ negFn f to bring A(negFn f) into the integrand.
  have h_reindex :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) =
        Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
          A (negFn f) * Boolean.Cube.χ α (negFn f)) := by
    have :=
      (cube_avg_comp_negFn (β := β)
        (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f)).symm
    convert this using 2
  -- Step 2: rewrite the new integrand using folding + even-card χ behaviour.
  have h_integrand :
      ∀ f : Boolean.Cube.Ω β,
        A (negFn f) * Boolean.Cube.χ α (negFn f) = -(A f * Boolean.Cube.χ α f) := by
    intro f
    rw [hA f]
    rw [negFn_eq_boolCube_neg, PCP.Hastad.Fourier.chi_neg_of_even α f hα]
    ring
  -- Step 3: pull the minus sign through the average.
  have h_avg_neg :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
        A (negFn f) * Boolean.Cube.χ α (negFn f)) =
        - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) := by
    have h_eq :
        (fun f : Boolean.Cube.Ω β => A (negFn f) * Boolean.Cube.χ α (negFn f)) =
          fun f : Boolean.Cube.Ω β => -(A f * Boolean.Cube.χ α f) := by
      funext f
      exact h_integrand f
    rw [h_eq]
    unfold Boolean.Cube.avg
    rw [Finset.sum_neg_distrib]
    ring
  -- Step 4: the original average equals its own negation, hence zero.
  have h_self_neg :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) =
        - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) := by
    calc
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f)
          = Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
              A (negFn f) * Boolean.Cube.χ α (negFn f)) := h_reindex
      _ = - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) := h_avg_neg
  linarith

/-- **Lemma 4.4** — if `A` is folded over true and its Fourier coefficient at
`α` is nonzero, then `α.card` is odd (in particular `α` is nonempty). -/
theorem isFolded_card_odd_of_fhat_ne_zero {A : Boolean.Cube.Ω β → ℝ}
    (hA : IsFolded A) {α : Finset β}
    (hne : Boolean.Cube.fhat A α ≠ 0) :
    Odd α.card := by
  by_contra hodd
  exact hne (isFolded_fhat_eq_zero_of_card_even hA
    (Nat.not_odd_iff_even.mp hodd))

/-- Corollary of Lemma 4.4: a folded table has zero Fourier coefficient at
the empty set; in particular, every nonzero coefficient is at a nonempty set. -/
theorem isFolded_nonempty_of_fhat_ne_zero {A : Boolean.Cube.Ω β → ℝ}
    (hA : IsFolded A) {α : Finset β}
    (hne : Boolean.Cube.fhat A α ≠ 0) :
    α.Nonempty := by
  have hodd : Odd α.card := isFolded_card_odd_of_fhat_ne_zero hA hne
  rcases Finset.eq_empty_or_nonempty α with hα | hα
  · exfalso
    rw [hα] at hodd
    simp at hodd
  · exact hα

/-! ### Lemma 4.5: conditioning forces Fourier support inside `h⁻¹(true)`. -/

omit [Fintype β] in
/-- If `h x₀ = false`, then `f ∧ h` is unchanged when we flip the `x₀` bit of `f`.
This is because both copies are forced to `false` at `x₀` by `h x₀ = false`. -/
theorem fAndH_update_of_h_false {h : β → Bool} {x₀ : β}
    (hh : h x₀ = false) (f : Boolean.Cube.Ω β) :
    fAndH h (Function.update f x₀ (!(f x₀))) = fAndH h f := by
  funext x
  by_cases hx : x = x₀
  · subst hx
    simp [fAndH, Function.update_self, hh]
  · simp [fAndH, Function.update_of_ne hx]

omit [Fintype β] in
/-- Flipping a single coordinate `x₀ ∈ α` of `f` flips the sign of `χ α f`. -/
theorem chi_update_neg_of_mem {x₀ : β} {α : Finset β} (hx₀ : x₀ ∈ α)
    (f : Boolean.Cube.Ω β) :
    Boolean.Cube.χ α (Function.update f x₀ (!(f x₀))) = - Boolean.Cube.χ α f := by
  classical
  unfold Boolean.Cube.χ
  -- Factor the product over α as (entry at x₀) · (product over α.erase x₀)
  have h_split_orig :
      (∏ x ∈ α, Boolean.Cube.sgn (f x)) =
        Boolean.Cube.sgn (f x₀) * ∏ x ∈ α.erase x₀, Boolean.Cube.sgn (f x) := by
    rw [← Finset.mul_prod_erase α (fun x => Boolean.Cube.sgn (f x)) hx₀]
  have h_split_flip :
      (∏ x ∈ α, Boolean.Cube.sgn (Function.update f x₀ (!(f x₀)) x)) =
        Boolean.Cube.sgn ((Function.update f x₀ (!(f x₀))) x₀) *
          ∏ x ∈ α.erase x₀, Boolean.Cube.sgn (Function.update f x₀ (!(f x₀)) x) := by
    rw [← Finset.mul_prod_erase α
        (fun x => Boolean.Cube.sgn (Function.update f x₀ (!(f x₀)) x)) hx₀]
  -- At x₀ the updated function is `!(f x₀)`; off x₀ it agrees with f.
  have h_at_x0 :
      (Function.update f x₀ (!(f x₀))) x₀ = !(f x₀) :=
    Function.update_self x₀ (!(f x₀)) f
  have h_off_x0 :
      ∀ x ∈ α.erase x₀,
        Boolean.Cube.sgn (Function.update f x₀ (!(f x₀)) x) = Boolean.Cube.sgn (f x) := by
    intro x hx
    have hxne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    rw [Function.update_of_ne hxne]
  rw [h_split_flip, h_at_x0, h_split_orig]
  rw [Finset.prod_congr rfl h_off_x0]
  rw [BoolCube.sgn_not]
  ring

/-- The sum over `Boolean.Cube.Ω β` is invariant under `flip` at any single coordinate. -/
theorem cube_avg_comp_flip (x₀ : β) (g : Boolean.Cube.Ω β → ℝ) :
    Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
      g (Function.update f x₀ (!(f x₀)))) =
      Boolean.Cube.avg (ι := β) g := by
  unfold Boolean.Cube.avg
  congr 1
  simpa [Boolean.Cube.flip] using Boolean.Cube.sum_reindex_flip (ι := β) x₀ g

/-- **Lemma 4.5 (contrapositive)** — if `A` is conditioned upon `h` and some
`x₀ ∈ α` has `h x₀ = false`, then `Boolean.Cube.fhat A α = 0`. -/
theorem isConditioned_fhat_eq_zero_of_h_false {A : Boolean.Cube.Ω β → ℝ} {h : β → Bool}
    (hA : IsConditioned A h) {α : Finset β} {x₀ : β}
    (hx₀ : x₀ ∈ α) (hh : h x₀ = false) :
    Boolean.Cube.fhat A α = 0 := by
  classical
  show Boolean.Cube.ip A (Boolean.Cube.χ α) = 0
  unfold Boolean.Cube.ip
  -- Step 1: replace A f by A (fAndH h f) using conditioning.
  have h_use_cond :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) =
        Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f) := by
    congr 1
    funext f
    rw [hA f]
  -- Step 2: reindex f ↦ flip f at x₀ and apply chi sign flip.
  have h_reindex :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f) =
        Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
          A (fAndH h (Function.update f x₀ (!(f x₀)))) *
            Boolean.Cube.χ α (Function.update f x₀ (!(f x₀)))) := by
    have := (cube_avg_comp_flip x₀
        (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f)).symm
    convert this using 2
  -- Step 3: use the two key identities to convert the reindexed integrand
  -- into `-(A (fAndH h f) * χ α f)`.
  have h_integrand :
      ∀ f : Boolean.Cube.Ω β,
        A (fAndH h (Function.update f x₀ (!(f x₀)))) *
            Boolean.Cube.χ α (Function.update f x₀ (!(f x₀))) =
          -(A (fAndH h f) * Boolean.Cube.χ α f) := by
    intro f
    rw [fAndH_update_of_h_false hh f]
    rw [chi_update_neg_of_mem hx₀ f]
    ring
  have h_avg_neg :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
        A (fAndH h (Function.update f x₀ (!(f x₀)))) *
          Boolean.Cube.χ α (Function.update f x₀ (!(f x₀)))) =
        - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f) := by
    have h_eq :
        (fun f : Boolean.Cube.Ω β =>
          A (fAndH h (Function.update f x₀ (!(f x₀)))) *
            Boolean.Cube.χ α (Function.update f x₀ (!(f x₀)))) =
          fun f : Boolean.Cube.Ω β => -(A (fAndH h f) * Boolean.Cube.χ α f) := by
      funext f; exact h_integrand f
    rw [h_eq]
    unfold Boolean.Cube.avg
    rw [Finset.sum_neg_distrib]
    ring
  -- Step 4: combine — the average equals its own negation, hence zero.
  have h_self_neg :
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) =
        - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) := by
    calc
      Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f)
          = Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f) :=
            h_use_cond
      _ = Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β =>
            A (fAndH h (Function.update f x₀ (!(f x₀)))) *
              Boolean.Cube.χ α (Function.update f x₀ (!(f x₀)))) := h_reindex
      _ = - Boolean.Cube.avg (ι := β)
              (fun f : Boolean.Cube.Ω β => A (fAndH h f) * Boolean.Cube.χ α f) := h_avg_neg
      _ = - Boolean.Cube.avg (ι := β) (fun f : Boolean.Cube.Ω β => A f * Boolean.Cube.χ α f) := by
            rw [h_use_cond]
  linarith

/-- **Lemma 4.5** — if `A` is conditioned upon `h` and `Boolean.Cube.fhat A α ≠ 0`,
then `h x = true` for every `x ∈ α`. -/
theorem isConditioned_subset_of_h_of_fhat_ne_zero
    {A : Boolean.Cube.Ω β → ℝ} {h : β → Bool}
    (hA : IsConditioned A h) {α : Finset β}
    (hne : Boolean.Cube.fhat A α ≠ 0) :
    ∀ x ∈ α, h x = true := by
  intro x hx
  by_contra hhx
  have hh : h x = false := by
    cases h_eq : h x with
    | true => exact absurd h_eq hhx
    | false => rfl
  exact hne (isConditioned_fhat_eq_zero_of_h_false hA hx hh)

/-! ### Core Fourier identity behind Lemma 4.6 (HW eq. 10) -/

section FourierIdentity

open PCP.Fourier (parityImage)

variable {U W : Type*}
variable [Fintype U] [DecidableEq U]
variable [Fintype W] [DecidableEq W]

/--
**Sub-step (Fourier expansion of `B`).**  For Boolean-cube tables
`A : BoolCube U → ℝ`, `B, C : BoolCube W → ℝ`, projection `π : W → U`,
and any `(f, g, μ)`,
```
A(f) · B(g · pullback π f · μ) · C(g)
  = ∑_β  fhat B β · χ_β g · χ_(π₂ β) f · χ_β μ · A(f) · C(g)
```
using `fourier_expand_mul_pullback_mul`.
-/
theorem expandB_triple
    (π : W → U) (A : BoolCube U → ℝ) (B C : BoolCube W → ℝ)
    (f : BoolCube U) (g μ : BoolCube W) :
    A f *
        B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
        C g =
      ∑ β : Finset W,
        Boolean.Cube.fhat B β * Boolean.Cube.χ β g * Boolean.Cube.χ (parityImage π β) f *
            Boolean.Cube.χ β μ * A f * C g := by
  classical
  rw [PCP.Hastad.Fourier.fourier_expand_mul_pullback_mul π B g f μ]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro β _hβ
  ring

/--
**Sub-step (closed-form noisy expectation).**  For fixed `(f, g)`, the
biased μ-average of the sum-over-β collapses one factor to `(1-2ρ)^|β|`:
```
∑_μ p(μ) · (∑_β fhat B β · χ_β g · χ_(π₂ β) f · χ_β μ · A f · C g)
  = ∑_β fhat B β · χ_β g · χ_(π₂ β) f · A f · C g · (1-2ρ)^|β|
```
-/
theorem muSum_eq_chiExpectation
    (π : W → U) (A : BoolCube U → ℝ) (B C : BoolCube W → ℝ)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (f : BoolCube U) (g : BoolCube W) :
    (∑ μ : BoolCube W,
        ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
          (∑ β : Finset W,
            Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
              Boolean.Cube.χ (parityImage π β) f *
              Boolean.Cube.χ β μ * A f * C g)) =
      ∑ β : Finset W,
        Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
          Boolean.Cube.χ (parityImage π β) f * A f * C g *
          ((1 - 2 * (ρ : ℝ)) ^ β.card) := by
  classical
  -- Step 1: distribute p(μ) into each summand of the inner ∑_β.
  have h1 :
      (∑ μ : BoolCube W,
          ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
            (∑ β : Finset W,
              Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
                Boolean.Cube.χ (parityImage π β) f *
                Boolean.Cube.χ β μ * A f * C g)) =
        ∑ μ : BoolCube W, ∑ β : Finset W,
          ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
            (Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
              Boolean.Cube.χ (parityImage π β) f *
              Boolean.Cube.χ β μ * A f * C g) := by
    refine Finset.sum_congr rfl ?_
    intro μ _hμ
    rw [Finset.mul_sum]
  -- Step 2: swap the two outer sums.
  rw [h1, Finset.sum_comm]
  -- Step 3: for each β, factor the β-independent term and apply
  -- noiseCube_chi_expectation.
  refine Finset.sum_congr rfl ?_
  intro β _hβ
  have h_factor :
      ∀ μ : BoolCube W,
        ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
          (Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
            Boolean.Cube.χ (parityImage π β) f *
            Boolean.Cube.χ β μ * A f * C g) =
        (Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
            Boolean.Cube.χ (parityImage π β) f * A f * C g) *
          (((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) * Boolean.Cube.χ β μ) := by
    intro μ
    ring
  rw [show
      (∑ μ : BoolCube W,
        ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
          (Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
            Boolean.Cube.χ (parityImage π β) f *
            Boolean.Cube.χ β μ * A f * C g)) =
      ∑ μ : BoolCube W,
        (Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
            Boolean.Cube.χ (parityImage π β) f * A f * C g) *
          (((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) * Boolean.Cube.χ β μ) by
    refine Finset.sum_congr rfl ?_
    intro μ _hμ
    exact h_factor μ]
  rw [← Finset.mul_sum]
  rw [PCP.Hastad.Fourier.noiseCube_chi_expectation β ρ hρ]

/--
**Sub-step (g-average closes one χ to `fhat C`).**  After the μ-average is
done, taking the uniform `g`-average converts `C(g) · χ_β(g)` to `fhat C β`:
```
avg_g (∑_β fhat B β · χ_β g · χ_(π₂ β) f · A f · C g · (1-2ρ)^|β|)
  = ∑_β fhat B β · fhat C β · χ_(π₂ β) f · A f · (1-2ρ)^|β|
```
-/
theorem gAvg_collapse
    (π : W → U) (A : BoolCube U → ℝ) (B C : BoolCube W → ℝ)
    (ρ : NNReal) (_hρ : ρ ≤ 1)
    (f : BoolCube U) :
    Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
      ∑ β : Finset W,
        Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
          Boolean.Cube.χ (parityImage π β) f * A f * C g *
          ((1 - 2 * (ρ : ℝ)) ^ β.card)) =
      ∑ β : Finset W,
        Boolean.Cube.fhat B β * Boolean.Cube.fhat C β *
          Boolean.Cube.χ (parityImage π β) f * A f *
          ((1 - 2 * (ρ : ℝ)) ^ β.card) := by
  classical
  -- Rearrange each summand so `C g * χ_β g` appears as a contiguous factor.
  have h_rearr :
      (fun g : BoolCube W =>
        ∑ β : Finset W,
          Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
            Boolean.Cube.χ (parityImage π β) f * A f * C g *
            ((1 - 2 * (ρ : ℝ)) ^ β.card)) =
        fun g : BoolCube W =>
          ∑ β : Finset W,
            (Boolean.Cube.fhat B β *
              Boolean.Cube.χ (parityImage π β) f * A f *
              ((1 - 2 * (ρ : ℝ)) ^ β.card)) *
            (C g * Boolean.Cube.χ β g) := by
    funext g
    refine Finset.sum_congr rfl ?_
    intro β _hβ
    ring
  rw [h_rearr]
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  -- For each β: average is a constant multiplied by `avg_g (C g · χ_β g)`.
  refine Finset.sum_congr rfl ?_
  intro β _hβ
  rw [PCP.Hastad.Fourier.cube_avg_const_mul]
  rw [PCP.Hastad.Fourier.cube_avg_mul_chi_eq_fhat]
  ring

/--
**Sub-step (f-average closes one χ to `fhat A`).**  Taking the uniform
`f`-average converts `A(f) · χ_(π₂ β)(f)` to `fhat A (π₂ β)`:
```
avg_f (∑_β fhat B β · fhat C β · χ_(π₂ β) f · A f · (1-2ρ)^|β|)
  = ∑_β fhat A (π₂ β) · fhat B β · fhat C β · (1-2ρ)^|β|
```
-/
theorem fAvg_collapse
    (π : W → U) (A : BoolCube U → ℝ) (B C : BoolCube W → ℝ)
    (ρ : NNReal) (_hρ : ρ ≤ 1) :
    Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
      ∑ β : Finset W,
        Boolean.Cube.fhat B β * Boolean.Cube.fhat C β *
          Boolean.Cube.χ (parityImage π β) f * A f *
          ((1 - 2 * (ρ : ℝ)) ^ β.card)) =
      ∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) * Boolean.Cube.fhat B β *
          Boolean.Cube.fhat C β *
          ((1 - 2 * (ρ : ℝ)) ^ β.card) := by
  classical
  have h_rearr :
      (fun f : BoolCube U =>
        ∑ β : Finset W,
          Boolean.Cube.fhat B β * Boolean.Cube.fhat C β *
            Boolean.Cube.χ (parityImage π β) f * A f *
            ((1 - 2 * (ρ : ℝ)) ^ β.card)) =
        fun f : BoolCube U =>
          ∑ β : Finset W,
            (Boolean.Cube.fhat B β * Boolean.Cube.fhat C β *
              ((1 - 2 * (ρ : ℝ)) ^ β.card)) *
            (A f * Boolean.Cube.χ (parityImage π β) f) := by
    funext f
    refine Finset.sum_congr rfl ?_
    intro β _hβ
    ring
  rw [h_rearr]
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  refine Finset.sum_congr rfl ?_
  intro β _hβ
  rw [PCP.Hastad.Fourier.cube_avg_const_mul]
  rw [PCP.Hastad.Fourier.cube_avg_mul_chi_eq_fhat]
  ring

/--
**Core Fourier identity behind Håstad–Wigderson Lemma 4.6 (eq. 10).**

For Boolean-cube tables `A : BoolCube U → ℝ`, `B, C : BoolCube W → ℝ`,
projection `π : W → U`, and biased noise `μ` on `BoolCube W` with parameter
`ρ ≤ 1`:
```
𝔼_{f, g, μ} [ A(f) · B(g · pullback π f · μ) · C(g) ]
  = ∑_β  Â_{π₂ β} · B̂_β · Ĉ_β · (1 − 2ρ)^|β|
```
where `π₂ β = parityImage π β` is the mod-2 projection of `β` along `π`.

This is the closed-form expression of HW equation (10), and is the heart
of the soundness analysis in Lemma 4.6.
-/
theorem fourier_identity_lemma_4_6
    (π : W → U) (A : BoolCube U → ℝ) (B C : BoolCube W → ℝ)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
      Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
        ∑ μ : BoolCube W,
          ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
            (A f *
              B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
              C g))) =
      ∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) * Boolean.Cube.fhat B β *
          Boolean.Cube.fhat C β *
          ((1 - 2 * (ρ : ℝ)) ^ β.card) := by
  classical
  -- Step 1: inside the integrand, expand B via Fourier and pull p(μ) inside.
  have h_step1 :
      (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
              (A f *
                B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                C g))) =
        fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ μ : BoolCube W,
              ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
                (∑ β : Finset W,
                  Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
                    Boolean.Cube.χ (parityImage π β) f *
                    Boolean.Cube.χ β μ * A f * C g)) := by
    funext f
    apply congrArg
    funext g
    refine Finset.sum_congr rfl ?_
    intro μ _hμ
    rw [expandB_triple π A B C f g μ]
  rw [h_step1]
  -- Step 2: collapse the μ-average using noiseCube_chi_expectation.
  have h_step2 :
      (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
              (∑ β : Finset W,
                Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
                  Boolean.Cube.χ (parityImage π β) f *
                  Boolean.Cube.χ β μ * A f * C g))) =
        fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ β : Finset W,
              Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
                Boolean.Cube.χ (parityImage π β) f * A f * C g *
                ((1 - 2 * (ρ : ℝ)) ^ β.card)) := by
    funext f
    apply congrArg
    funext g
    rw [muSum_eq_chiExpectation π A B C ρ hρ f g]
  rw [h_step2]
  -- Step 3: collapse the g-average.
  have h_step3 :
      (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ β : Finset W,
            Boolean.Cube.fhat B β * Boolean.Cube.χ β g *
              Boolean.Cube.χ (parityImage π β) f * A f * C g *
              ((1 - 2 * (ρ : ℝ)) ^ β.card))) =
        fun f : BoolCube U =>
          ∑ β : Finset W,
            Boolean.Cube.fhat B β * Boolean.Cube.fhat C β *
              Boolean.Cube.χ (parityImage π β) f * A f *
              ((1 - 2 * (ρ : ℝ)) ^ β.card) := by
    funext f
    rw [gAvg_collapse π A B C ρ hρ f]
  rw [h_step3]
  -- Step 4: collapse the f-average to the closed sum.
  exact fAvg_collapse π A B C ρ hρ

/--
**Cauchy–Schwarz consequence of HW Lemma 4.6 eq. (10).**

For a ±1-valued Boolean table `Cb` (so that Parseval gives
`∑_β (fhat (signEval Cb) β)² = 1`), the squared triple-expectation is
bounded by the Fourier weighted sum
```
(𝔼_{f, g, μ} [A(f) · B(g · pullback π f · μ) · signEval Cb (g)])²
  ≤ ∑_β (fhat A (π₂ β))² · (fhat B β)² · (1 − 2ρ)^{2|β|}
```

This is the bound used in equation (10) of Håstad–Wigderson, between the
δ-hypothesis on the LHS and the prover-strategy success probability on
the RHS.
-/
theorem cauchy_schwarz_lemma_4_6
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ).p μ : ℝ) *
              (A f *
                B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                BoolCube.signEval Cb g)))) ^ 2 ≤
      ∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) ^ 2 *
          Boolean.Cube.fhat B β ^ 2 *
          ((1 - 2 * (ρ : ℝ)) ^ (2 * β.card)) := by
  classical
  -- Step 1: rewrite the LHS using the closed-form identity.
  rw [fourier_identity_lemma_4_6 π A B (BoolCube.signEval Cb) ρ hρ]
  -- Step 2: Cauchy-Schwarz on the closed sum.
  set f : Finset W → ℝ := fun β =>
    Boolean.Cube.fhat A (parityImage π β) * Boolean.Cube.fhat B β *
      ((1 - 2 * (ρ : ℝ)) ^ β.card) with hf_def
  set g : Finset W → ℝ := fun β =>
    Boolean.Cube.fhat (BoolCube.signEval Cb) β with hg_def
  have h_factor :
      (∑ β : Finset W,
          Boolean.Cube.fhat A (parityImage π β) * Boolean.Cube.fhat B β *
            Boolean.Cube.fhat (BoolCube.signEval Cb) β *
            ((1 - 2 * (ρ : ℝ)) ^ β.card)) =
        ∑ β : Finset (W), f β * g β := by
    refine Finset.sum_congr rfl ?_
    intro β _hβ
    simp [f, g]; ring
  rw [h_factor]
  -- Cauchy–Schwarz: `(∑ f g)² ≤ (∑ f²)(∑ g²)`.
  have h_cs :
      (∑ β : Finset W, f β * g β) ^ 2 ≤
        (∑ β : Finset W, f β ^ 2) * ∑ β : Finset W, g β ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  -- ∑ g² = 1 by Parseval on the ±1-valued table.
  have h_parseval :
      (∑ β : Finset W, g β ^ 2) = 1 := by
    simpa [g] using PCP.Hastad.Fourier.signEval_parseval (α := W) Cb
  rw [h_parseval, mul_one] at h_cs
  have h_fsq_eq :
      (∑ β : Finset W, f β ^ 2) =
        ∑ β : Finset W,
          Boolean.Cube.fhat A (parityImage π β) ^ 2 *
            Boolean.Cube.fhat B β ^ 2 *
            ((1 - 2 * (ρ : ℝ)) ^ (2 * β.card)) := by
    refine Finset.sum_congr rfl ?_
    intro β _hβ
    simp only [f]
    have h_pow : (((1 - 2 * (ρ : ℝ)) ^ β.card) ^ 2 : ℝ) =
        (1 - 2 * (ρ : ℝ)) ^ (2 * β.card) := by
      rw [← pow_mul]
      ring_nf
    calc
      (Boolean.Cube.fhat A (parityImage π β) * Boolean.Cube.fhat B β *
          ((1 - 2 * (ρ : ℝ)) ^ β.card)) ^ 2
          = Boolean.Cube.fhat A (parityImage π β) ^ 2 *
              Boolean.Cube.fhat B β ^ 2 *
              ((1 - 2 * (ρ : ℝ)) ^ β.card) ^ 2 := by ring
      _ = Boolean.Cube.fhat A (parityImage π β) ^ 2 *
            Boolean.Cube.fhat B β ^ 2 *
            ((1 - 2 * (ρ : ℝ)) ^ (2 * β.card)) := by rw [h_pow]
  rw [← h_fsq_eq]
  exact h_cs

/-! ### Arithmetic inequality `(1-2ε)^(2k) ≤ 1/(4εk)` for Lemma 4.6 -/

/-- For `0 < ε ≤ 1/2` and `k ≥ 1`,
```
4ε · (1 − 2ε)^(2k) ≤ 1/k.
```
Proof: chain through `1 − 2ε ≤ exp(−2ε)` and `4εk ≤ exp(4εk)`, both
instances of `Real.add_one_le_exp`.  This is the inequality used in
the paper between equations (10) and (11). -/
theorem fourEps_mul_pow_le_inv {ε : ℝ} (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1/2)
    {k : ℕ} (hk : 1 ≤ k) :
    4 * ε * (1 - 2 * ε) ^ (2 * k) ≤ 1 / (k : ℝ) := by
  have h_nonneg : 0 ≤ 1 - 2 * ε := by linarith
  have h_4ε_pos : 0 < 4 * ε := by linarith
  have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  -- 1 - 2ε ≤ exp(-2ε), since 1 + (-2ε) ≤ exp(-2ε).
  have h_one_minus_le_exp : 1 - 2 * ε ≤ Real.exp (-(2 * ε)) := by
    have h := Real.add_one_le_exp (-(2 * ε))
    linarith
  -- (1 - 2ε)^(2k) ≤ exp(-4εk).
  have h_pow_le_exp : (1 - 2 * ε) ^ (2 * k) ≤ Real.exp (-(4 * ε * k)) := by
    calc (1 - 2 * ε) ^ (2 * k)
        ≤ Real.exp (-(2 * ε)) ^ (2 * k) :=
          pow_le_pow_left₀ h_nonneg h_one_minus_le_exp _
      _ = Real.exp (((2 * k : ℕ) : ℝ) * (-(2 * ε))) := by
          rw [Real.exp_nat_mul]
      _ = Real.exp (-(4 * ε * k)) := by
          congr 1
          push_cast
          ring
  -- 4εk ≤ exp(4εk), since 4εk ≤ 4εk + 1 ≤ exp(4εk).
  have h_lin_le_exp : 4 * ε * (k : ℝ) ≤ Real.exp (4 * ε * k) := by
    have h := Real.add_one_le_exp (4 * ε * (k : ℝ))
    linarith
  have h4εk_pos : 0 < 4 * ε * (k : ℝ) := mul_pos h_4ε_pos hk_real_pos
  -- 4ε · (1 - 2ε)^(2k) ≤ 4ε / exp(4εk) ≤ 4ε / (4εk) = 1/k.
  calc 4 * ε * (1 - 2 * ε) ^ (2 * k)
      ≤ 4 * ε * Real.exp (-(4 * ε * k)) :=
        mul_le_mul_of_nonneg_left h_pow_le_exp (le_of_lt h_4ε_pos)
    _ = 4 * ε / Real.exp (4 * ε * k) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ 4 * ε / (4 * ε * (k : ℝ)) := by
        apply div_le_div_of_nonneg_left
          (le_of_lt h_4ε_pos) h4εk_pos h_lin_le_exp
    _ = 1 / (k : ℝ) := by
        field_simp

/-- **Sum form of the HW Lemma 4.6 strategy bound.**

For a folded table `B : BoolCube W → ℝ` (so `B̂_∅ = 0` by Lemma 4.4),
projection `π : W → U`, real-valued table `A : BoolCube U → ℝ`, and
noise rate `0 < ε ≤ 1/2`, the Fourier weighted-sum bound from the
right side of HW Cauchy–Schwarz is **at most** `1/(4ε)` times the
two-prover strategy success sum:
```
4ε · ∑_β  (Â_(π₂ β))² · (B̂_β)² · (1 − 2ε)^(2|β|)
  ≤ ∑_β   (Â_(π₂ β))² · (B̂_β)² · (1 / |β|).
```
The folding hypothesis on `B` removes the `β = ∅` term from the
right-hand side (where `1/0 = 0` in Lean), while every nonzero
contribution has `|β| ≥ 1` (odd by Lemma 4.4).

Combined with `cauchy_schwarz_lemma_4_6`, this provides the
arithmetic link from the δ² Cauchy–Schwarz bound to the `4εδ²`
two-prover success-probability lower bound advertised by HW Lemma 4.6. -/
theorem hwLemma46_strategy_sum_lower_bound
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ)
    (hB_fold : IsFolded B)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1/2) :
    4 * ε * (∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) ^ 2 *
          Boolean.Cube.fhat B β ^ 2 *
          ((1 - 2 * ε) ^ (2 * β.card))) ≤
      ∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) ^ 2 *
          Boolean.Cube.fhat B β ^ 2 *
          (1 / (β.card : ℝ)) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro β _hβ
  by_cases hcard : β.card = 0
  · -- β = ∅ ⇒ B̂_β = 0 by folding.
    have hβ_empty : β = ∅ := Finset.card_eq_zero.mp hcard
    have h_even : Even β.card := by rw [hcard]; exact Even.zero
    have h_Bhat : Boolean.Cube.fhat B β = 0 :=
      isFolded_fhat_eq_zero_of_card_even (β := W) hB_fold h_even
    rw [h_Bhat]
    simp
  · -- β.card ≥ 1.
    have hcard_pos : 1 ≤ β.card := Nat.one_le_iff_ne_zero.mpr hcard
    have h_ptw := fourEps_mul_pow_le_inv hε_pos hε_le_half hcard_pos
    have h_sq_nn :
        0 ≤ Boolean.Cube.fhat A (parityImage π β) ^ 2 * Boolean.Cube.fhat B β ^ 2 := by
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    -- Multiply pointwise inequality by the nonneg fhat² product.
    have : Boolean.Cube.fhat A (parityImage π β) ^ 2 * Boolean.Cube.fhat B β ^ 2 *
              (4 * ε * (1 - 2 * ε) ^ (2 * β.card)) ≤
            Boolean.Cube.fhat A (parityImage π β) ^ 2 * Boolean.Cube.fhat B β ^ 2 *
              (1 / (β.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_left h_ptw h_sq_nn
    linarith

/-! ### Combined HW Lemma 4.6 inequality -/

/--
**Combined HW Lemma 4.6 inequality.**

Chaining the Cauchy–Schwarz bound (`cauchy_schwarz_lemma_4_6`) with the
arithmetic strategy-sum bound (`hwLemma46_strategy_sum_lower_bound`), we
obtain the closed-form inequality at the heart of HW Lemma 4.6:

```
4 ρ · (𝔼_{f,g,μ}[A(f) · B(g · π f · μ) · sgn (C g)])²
  ≤ ∑_β  (Â_(π₂ β))² · (B̂_β)² · (1 / |β|).
```

The hypotheses are:
- `IsFolded B` (so `B̂_∅ = 0` by Lemma 4.4, removing the `β = ∅` term),
- `0 < ρ ≤ 1/2` (positivity for the `4ρ` multiplier, and `1 − 2ρ ≥ 0`
  for the pointwise `e^{-x}` chain).

The right-hand side is exactly the success probability sum of the
Fourier-decoding two-prover strategy used by HW: `P_1` samples `β` with
probability `B̂_β²` and picks a uniform `y ∈ β`; `P_2` samples
`α = π₂ β` with probability `Â_α²` and picks a uniform `x ∈ α`; the
verifier accepts when `π(y) = x`, contributing `1/|β|` to the
hit-fraction (cf. `PCP.Hastad.Fourier.projectionHitFraction_parityImage_ge_inv_card`). -/
theorem hwLemma46_inequality
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ)
    (hB_fold : IsFolded B)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2) :
    4 * (ρ : ℝ) *
      (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
              (A f *
                B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                BoolCube.signEval Cb g)))) ^ 2 ≤
      ∑ β : Finset W,
        Boolean.Cube.fhat A (parityImage π β) ^ 2 *
          Boolean.Cube.fhat B β ^ 2 *
          (1 / (β.card : ℝ)) := by
  -- Cauchy-Schwarz: avg² ≤ ∑_β Â² · B̂² · (1-2ρ)^(2|β|).
  have h_cs := cauchy_schwarz_lemma_4_6 π A B Cb ρ hρ_le_one
  -- Arithmetic: 4ρ · ∑ Â² · B̂² · (1-2ρ)^(2|β|) ≤ ∑ Â² · B̂² · (1/|β|).
  have h_arith :=
    hwLemma46_strategy_sum_lower_bound (ε := (ρ : ℝ))
      π A B hB_fold hρ_pos hρ_le_half
  -- Multiply the CS bound by 4ρ ≥ 0.
  have h_4ρ_nn : 0 ≤ 4 * (ρ : ℝ) := by linarith
  have h_chain :
      4 * (ρ : ℝ) *
        (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ μ : BoolCube W,
              ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
                (A f *
                  B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                  BoolCube.signEval Cb g)))) ^ 2 ≤
      4 * (ρ : ℝ) *
        ∑ β : Finset W,
          Boolean.Cube.fhat A (parityImage π β) ^ 2 *
            Boolean.Cube.fhat B β ^ 2 *
            ((1 - 2 * (ρ : ℝ)) ^ (2 * β.card)) :=
    mul_le_mul_of_nonneg_left h_cs h_4ρ_nn
  linarith

/-! ### Clean δ-form of HW Lemma 4.6 -/

/--
The Fourier-decoding two-prover strategy success sum: assign weight
`(fhat A (π₂ β))² · (fhat B β)² · (1/|β|)` to each `β : Finset W`.

Under folded `B`, this is a lower bound on the success probability of
the Fourier-decoding strategies: `P_1` samples `β` with prob `(fhat B β)²`
and outputs a uniform `y ∈ β`; `P_2` samples `α = π₂ β` with prob
`(fhat A α)²` and outputs a uniform `x ∈ α`. The factor `1/|β|` is the
hit-fraction lower bound from
`PCP.Hastad.Fourier.projectionHitFraction_parityImage_ge_inv_card`.
-/
def hwTwoProverFourierSuccessSum
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ) : ℝ :=
  ∑ β : Finset W,
    Boolean.Cube.fhat A (parityImage π β) ^ 2 *
      Boolean.Cube.fhat B β ^ 2 *
      (1 / (β.card : ℝ))

/--
**HW Lemma 4.6, sum form.**  Rewrites `hwLemma46_inequality` in terms
of `hwTwoProverFourierSuccessSum`. Concretely, for any folded
`B : BoolCube W → ℝ`, any real `A : BoolCube U → ℝ`, any ±1 Boolean
table `Cb`, and any noise rate `0 < ρ ≤ 1/2`,
```
4 ρ · (𝔼_{f,g,μ}[A(f) · B(g · π f · μ) · sgn (C g)])²
  ≤ hwTwoProverFourierSuccessSum π A B.
```
-/
theorem hwLemma46_avg_sq_le_strategy_sum
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ)
    (hB_fold : IsFolded B)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2) :
    4 * (ρ : ℝ) *
      (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
              (A f *
                B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                BoolCube.signEval Cb g)))) ^ 2 ≤
      hwTwoProverFourierSuccessSum π A B := by
  unfold hwTwoProverFourierSuccessSum
  exact hwLemma46_inequality π A B hB_fold Cb ρ hρ_le_one hρ_pos hρ_le_half

/--
**HW Lemma 4.6 in `δ` form.**  If `0 ≤ δ` and `δ ≤ |𝔼_{f,g,μ}[…]|`,
then the Fourier-decoding strategy success sum is at least `4 ρ δ²`.

The hypothesis `δ ≤ |𝔼_{f,g,μ}[…]|` is the version of HW's δ-hypothesis
applicable after squaring; it captures both the original
`𝔼_{f,g,μ}[…] = δ` case (with `δ ≥ 0`) and the Jensen-style outer
averaging `δ² ≤ 𝔼_{U,W}[𝔼_{f,g,μ}[…]²]` (in which case we apply this
inside the outer average and use `mul_le_mul` to bound `δ²` instead). -/
theorem hwLemma46_delta_form
    (π : W → U) (A : BoolCube U → ℝ) (B : BoolCube W → ℝ)
    (hB_fold : IsFolded B)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2)
    {δ : ℝ} (_hδ_nn : 0 ≤ δ)
    (hδ_sq_le :
      δ ^ 2 ≤
        (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ μ : BoolCube W,
              ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
                (A f *
                  B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                  BoolCube.signEval Cb g)))) ^ 2) :
    4 * (ρ : ℝ) * δ ^ 2 ≤
      hwTwoProverFourierSuccessSum π A B := by
  have h_main :=
    hwLemma46_avg_sq_le_strategy_sum π A B hB_fold Cb ρ hρ_le_one hρ_pos hρ_le_half
  have h_4ρ_nn : 0 ≤ 4 * (ρ : ℝ) := by linarith
  have :
      4 * (ρ : ℝ) * δ ^ 2 ≤
        4 * (ρ : ℝ) *
          (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
            Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
              ∑ μ : BoolCube W,
                ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
                  (A f *
                    B (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                    BoolCube.signEval Cb g)))) ^ 2 :=
    mul_le_mul_of_nonneg_left hδ_sq_le h_4ρ_nn
  linarith

/-! ### Connection to `BoolCube.Folded` -/

/-- A Boolean-valued long-code function that is `BoolCube.Folded` becomes,
under `signEval`, a real-valued folded table in our sense. -/
theorem isFolded_signEval
    {β : Type*} {f : BoolCube β → Bool} (hf : BoolCube.Folded f) :
    IsFolded (BoolCube.signEval f) := by
  intro g
  exact BoolCube.folded_signEval_neg hf g

/-- **HW Lemma 4.6 specialized to Boolean tables.**

When `Bb : BoolCube W → Bool` is `BoolCube.Folded`, and `Ab : BoolCube U → Bool`,
`Cb : BoolCube W → Bool` are arbitrary Boolean long-code tables, our combined
δ-form inequality applies to their `signEval` images.  The right-hand-side
success sum is then expressible entirely in terms of the standard Boolean
Fourier coefficients `Boolean.Cube.fhat (signEval Ab)` and `Boolean.Cube.fhat (signEval Bb)`.
-/
theorem hwLemma46_boolean_form
    (π : W → U) (Ab : BoolCube U → Bool) (Bb : BoolCube W → Bool)
    (hBb_fold : BoolCube.Folded Bb)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2) :
    4 * (ρ : ℝ) *
      (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
        Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
          ∑ μ : BoolCube W,
            ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
              (BoolCube.signEval Ab f *
                BoolCube.signEval Bb
                  (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                BoolCube.signEval Cb g)))) ^ 2 ≤
      hwTwoProverFourierSuccessSum π
        (BoolCube.signEval Ab) (BoolCube.signEval Bb) :=
  hwLemma46_avg_sq_le_strategy_sum π
    (BoolCube.signEval Ab) (BoolCube.signEval Bb)
    (isFolded_signEval hBb_fold)
    Cb ρ hρ_le_one hρ_pos hρ_le_half

/--
**HW Lemma 4.6 as stated in the paper** (only `Bb` folded, `Ab` arbitrary).

The δ-form variant of `hwLemma46_boolean_form` under the paper's hypotheses: only `Bb` is
folded (the table `Ab` need not be; the paper handles a non-folded `A'` by having `P_2` "send
some default string"), and the `δ²`-hypothesis bounds the square of the noisy triple-product
expectation. The conclusion is
```
4ρ · δ²  ≤  hwTwoProverFourierSuccessSum π (signEval Ab) (signEval Bb).
```

`hwLemma46_decoded_form` states the same bound with the concrete decoded edge-satisfaction
probability on the right; it requires `Ab` folded as well, so that `decodedLabelDist Ab` is a
probability distribution. The abstract success sum used here is defined for any `Ab`. -/
theorem hwLemma46_paperForm
    (π : W → U) (Ab : BoolCube U → Bool) (Bb : BoolCube W → Bool)
    (hBb_fold : BoolCube.Folded Bb)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ_sq_le :
      δ ^ 2 ≤
        (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ μ : BoolCube W,
              ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
                (BoolCube.signEval Ab f *
                  BoolCube.signEval Bb
                    (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                  BoolCube.signEval Cb g)))) ^ 2) :
    4 * (ρ : ℝ) * δ ^ 2 ≤
      hwTwoProverFourierSuccessSum π
        (BoolCube.signEval Ab) (BoolCube.signEval Bb) :=
  hwLemma46_delta_form π (BoolCube.signEval Ab) (BoolCube.signEval Bb)
    (isFolded_signEval hBb_fold) Cb ρ hρ_le_one hρ_pos hρ_le_half hδ_nn hδ_sq_le

/-! ### Comparison with `decodedEdgeSatisfaction` -/

/--
**The abstract success sum bounds the decoded edge-satisfaction probability.**

For folded `Ab` and `Bb` Boolean tables, the Fourier-decoding two-prover
strategies (`decodedLabelDist`-distributed `α` and `β`) succeed (in the
sense that `α = π β`) with probability at least our abstract
`hwTwoProverFourierSuccessSum`.  In particular, combined with
`hwLemma46_delta_form`, we get
```
4 ρ · δ² ≤ decodedEdgeSatisfaction π Ab Bb
```
which is HW Lemma 4.6's conclusion in concrete Fourier-decoding form.
-/
theorem hwTwoProverFourierSuccessSum_le_decodedEdgeSatisfaction
    (π : W → U) (Ab : BoolCube U → Bool) (Bb : BoolCube W → Bool)
    (hAb_fold : BoolCube.Folded Ab) (hBb_fold : BoolCube.Folded Bb) :
    hwTwoProverFourierSuccessSum π
        (BoolCube.signEval Ab) (BoolCube.signEval Bb) ≤
      PCP.Hastad.Fourier.decodedEdgeSatisfaction π Ab hAb_fold Bb hBb_fold := by
  classical
  -- Step 1: rewrite hwTwoProverFourierSuccessSum in `[Odd β.card]`-indicator form.
  have h_rewrite :
      hwTwoProverFourierSuccessSum π
          (BoolCube.signEval Ab) (BoolCube.signEval Bb) =
        ∑ S : Finset W,
          if Odd S.card then
            Boolean.Cube.fhat (BoolCube.signEval Bb) S ^ 2 *
              Boolean.Cube.fhat (BoolCube.signEval Ab) (parityImage π S) ^ 2 /
              (S.card : ℝ)
          else 0 := by
    unfold hwTwoProverFourierSuccessSum
    refine Finset.sum_congr rfl ?_
    intro β _hβ
    by_cases hodd : Odd β.card
    · -- odd case: the two forms agree up to rearrangement.
      simp only [hodd, ↓reduceIte]
      ring
    · -- Even case: fhat B β = 0 by folded Bb, so LHS contribution is 0.
      have heven : Even β.card := Nat.not_odd_iff_even.mp hodd
      have h_Bhat :
          Boolean.Cube.fhat (BoolCube.signEval Bb) β = 0 :=
        PCP.Hastad.Fourier.folded_fhat_eq_zero_of_even (α := W) hBb_fold heven
      simp [hodd, h_Bhat]
  rw [h_rewrite]
  -- Step 2: apply the odd-sum lower bound on decodedEdgeSatisfaction.
  exact PCP.Hastad.Fourier.decodedEdgeSatisfaction_ge_parityImage_oddSum π
    Ab hAb_fold Bb hBb_fold

/--
**HW Lemma 4.6 in fully-decoded form.**  Combines `hwLemma46_delta_form` with
`hwTwoProverFourierSuccessSum_le_decodedEdgeSatisfaction` to give the conclusion of HW Lemma 4.6
in terms of the concrete two-prover decoded edge-satisfaction probability:
```
4 ρ · δ² ≤ decodedEdgeSatisfaction π Ab Bb
```
under the standard δ²-hypothesis on the noisy triple-product expectation.
-/
theorem hwLemma46_decoded_form
    (π : W → U) (Ab : BoolCube U → Bool) (Bb : BoolCube W → Bool)
    (hAb_fold : BoolCube.Folded Ab) (hBb_fold : BoolCube.Folded Bb)
    (Cb : BoolCube W → Bool)
    (ρ : NNReal) (hρ_le_one : ρ ≤ 1)
    (hρ_pos : 0 < (ρ : ℝ)) (hρ_le_half : (ρ : ℝ) ≤ 1/2)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ_sq_le :
      δ ^ 2 ≤
        (Boolean.Cube.avg (ι := U) (fun f : BoolCube U =>
          Boolean.Cube.avg (ι := W) (fun g : BoolCube W =>
            ∑ μ : BoolCube W,
              ((PCP.FDist.noiseCube W ρ hρ_le_one).p μ : ℝ) *
                (BoolCube.signEval Ab f *
                  BoolCube.signEval Bb
                    (BoolCube.mul (BoolCube.mul g (BoolCube.pullback π f)) μ) *
                  BoolCube.signEval Cb g)))) ^ 2) :
    4 * (ρ : ℝ) * δ ^ 2 ≤
      PCP.Hastad.Fourier.decodedEdgeSatisfaction π Ab hAb_fold Bb hBb_fold := by
  have h_main := hwLemma46_delta_form π (BoolCube.signEval Ab) (BoolCube.signEval Bb)
    (isFolded_signEval hBb_fold) Cb ρ hρ_le_one hρ_pos hρ_le_half hδ_nn hδ_sq_le
  have h_bridge :=
    hwTwoProverFourierSuccessSum_le_decodedEdgeSatisfaction π Ab Bb hAb_fold hBb_fold
  linarith

/-! ### HW Theorem 4.7: PCP soundness from Lemma 4.6 -/

/--
**Abstract graph-test sum bound.**

Pure-arithmetic core of HW Theorem 4.7's proof: if `δ ∅ = 1` and `δ S ≤ M`
for every non-empty `S ⊆ E`, then the `(1/2)^|E|`-weighted average over
subsets satisfies
```
(1/2)^|E| · ∑_{S ⊆ E} δ S  ≤  (1/2)^|E| + M.
```

The proof peels off the `S = ∅` term (contributing exactly `1`), bounds
the remaining `2^|E| − 1` terms each by `M`, and combines via
`(1/2)^|E| · (1 + (2^|E| − 1) · M) = (1/2)^|E| + (1 − (1/2)^|E|) · M ≤
(1/2)^|E| + M`. -/
theorem two_pow_neg_sum_le_of_term_bound
    {α : Type*} [DecidableEq α] (E : Finset α) (δ : Finset α → ℝ)
    (hδ_empty : δ ∅ = 1)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hδ_le : ∀ S ∈ E.powerset, S.Nonempty → δ S ≤ M) :
    (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, δ S ≤
      (1 / 2 : ℝ) ^ E.card + M := by
  classical
  have h_empty_mem : (∅ : Finset α) ∈ E.powerset := Finset.empty_mem_powerset E
  rw [← Finset.add_sum_erase E.powerset δ h_empty_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [hδ_empty]
  -- Bound each non-empty term.
  have hterm : ∀ S ∈ E.powerset \ {∅}, δ S ≤ M := by
    intro S hS
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hS
    exact hδ_le S hS.1 (Finset.nonempty_iff_ne_empty.mpr hS.2)
  have hsum_bound :
      ∑ S ∈ E.powerset \ {∅}, δ S ≤ ((E.powerset \ {∅}).card : ℝ) * M := by
    calc
      ∑ S ∈ E.powerset \ {∅}, δ S
          ≤ ∑ _S ∈ E.powerset \ {∅}, M := Finset.sum_le_sum hterm
      _ = ((E.powerset \ {∅}).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
  -- Cardinality count: `|E.powerset \ {∅}| = 2^|E| − 1`.
  have h_card_eq : ((E.powerset \ {∅}).card : ℝ) = (2 : ℝ) ^ E.card - 1 := by
    have h_subset : ({∅} : Finset (Finset α)) ⊆ E.powerset :=
      Finset.singleton_subset_iff.mpr h_empty_mem
    have hcard_nat : (E.powerset \ {∅}).card = 2 ^ E.card - 1 := by
      rw [Finset.card_sdiff_of_subset h_subset, Finset.card_singleton,
          Finset.card_powerset]
    have hpow_pos_nat : 0 < 2 ^ E.card := pow_pos (by norm_num : (0 : ℕ) < 2) _
    have h1le : 1 ≤ 2 ^ E.card := hpow_pos_nat
    rw [hcard_nat, Nat.cast_sub h1le]
    push_cast; ring
  have hpow_half_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ E.card := by positivity
  have h_factor_eq :
      (1 / 2 : ℝ) ^ E.card * ((2 : ℝ) ^ E.card - 1) = 1 - (1 / 2 : ℝ) ^ E.card := by
    have hhalfpow : (1 / 2 : ℝ) ^ E.card = 1 / (2 : ℝ) ^ E.card := by
      rw [div_pow, one_pow]
    rw [hhalfpow]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ E.card := pow_pos (by norm_num) _
    field_simp
  calc
    (1 / 2 : ℝ) ^ E.card * (1 + ∑ S ∈ E.powerset \ {∅}, δ S)
        ≤ (1 / 2 : ℝ) ^ E.card *
            (1 + ((E.powerset \ {∅}).card : ℝ) * M) := by
          apply mul_le_mul_of_nonneg_left _ hpow_half_nonneg
          linarith
    _ = (1 / 2 : ℝ) ^ E.card +
            ((1 / 2 : ℝ) ^ E.card * ((E.powerset \ {∅}).card : ℝ)) * M := by ring
    _ = (1 / 2 : ℝ) ^ E.card + (1 - (1 / 2 : ℝ) ^ E.card) * M := by
          rw [h_card_eq, h_factor_eq]
    _ ≤ (1 / 2 : ℝ) ^ E.card + M := by
          have hle : (1 - (1 / 2 : ℝ) ^ E.card) * M ≤ 1 * M := by
            apply mul_le_mul_of_nonneg_right _ hM_nn
            linarith
          linarith

/--
**HW Theorem 4.7 (abstract form).**

Given a PCP-graph-test acceptance probability `acceptance` expressed as
`(1/2)^|E| · ∑_{S ⊆ E} δ S` (where `δ S` is the expectation of the
`S`-product over the verifier's randomness), with `δ ∅ = 1` and every
non-empty `S` satisfying the HW Lemma 4.6 conclusion
```
4 ε · (δ S)²  ≤  d_c
```
(i.e., the two-prover game soundness `d_c` bounds the strategy success
`4 ε δ_S²` for every non-empty `S`), the acceptance probability is at most
```
(1/2)^|E| + √(d_c / (4 ε)).
```

Specializing `α := Fin k × Fin k` and `E := Finset.univ` (complete
bipartite `K_{k,k}` with `|E| = k²`) gives the paper's stated bound
`2^{−k²} + √(d_c^u / (4ε))`. -/
theorem hwTheorem47_abstract
    {α : Type*} [DecidableEq α]
    (E : Finset α)
    (acceptance : ℝ)
    (δ : Finset α → ℝ)
    (hacceptance_eq :
      acceptance = (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {d_c : ℝ} (hd_c_nn : 0 ≤ d_c)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hδ_bound :
      ∀ S ∈ E.powerset, S.Nonempty → 4 * ε * δ S ^ 2 ≤ d_c) :
    acceptance ≤
      (1 / 2 : ℝ) ^ E.card + Real.sqrt (d_c / (4 * ε)) := by
  rw [hacceptance_eq]
  have h_4ε_pos : 0 < 4 * ε := by linarith
  have h_quot_nn : 0 ≤ d_c / (4 * ε) := by positivity
  have h_M_nn : 0 ≤ Real.sqrt (d_c / (4 * ε)) := Real.sqrt_nonneg _
  apply two_pow_neg_sum_le_of_term_bound E δ hδ_empty h_M_nn
  intro S hS hSne
  have h1 := hδ_bound S hS hSne
  -- 4ε · δ² ≤ d_c  ⟹  δ² ≤ d_c / (4ε)  ⟹  |δ| ≤ √(d_c/(4ε))  ⟹  δ ≤ √(d_c/(4ε)).
  have h_sq_le : δ S ^ 2 ≤ d_c / (4 * ε) := by
    rw [le_div_iff₀ h_4ε_pos]
    linarith
  have h_abs_le : |δ S| ≤ Real.sqrt (d_c / (4 * ε)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h_sq_le
  have h_le_abs : δ S ≤ |δ S| := le_abs_self _
  linarith

/--
**HW Theorem 4.7 specialized to the complete bipartite graph `K_{k,k}`.**

Substituting `α := Fin k × Fin k` and `E := Finset.univ` recovers the
paper's stated bound `2^{−k²} + √(d_c^u / (4ε))`, with `|E| = k²`. -/
theorem hwTheorem47_completeBipartite
    {k : ℕ}
    (acceptance : ℝ)
    (δ : Finset (Fin k × Fin k) → ℝ)
    (hacceptance_eq :
      acceptance =
        (1 / 2 : ℝ) ^ (k * k) *
          ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {d_c : ℝ} (hd_c_nn : 0 ≤ d_c)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hδ_bound :
      ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, S.Nonempty →
        4 * ε * δ S ^ 2 ≤ d_c) :
    acceptance ≤
      (1 / 2 : ℝ) ^ (k * k) + Real.sqrt (d_c / (4 * ε)) := by
  have h_card :
      (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hacc :
      acceptance =
        (1 / 2 : ℝ) ^ (Finset.univ : Finset (Fin k × Fin k)).card *
          ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S := by
    rw [h_card]; exact hacceptance_eq
  have h := hwTheorem47_abstract
      (Finset.univ : Finset (Fin k × Fin k)) acceptance δ hacc hδ_empty
      hd_c_nn hε_pos hδ_bound
  rw [h_card] at h
  exact h

/-! ### HW Lemma 4.8 — induced-matching version of Lemma 4.6 -/

/--
**HW Lemma 4.8 (abstract form).**

If `m` factors `a_i` are independent with `∏ a_i = δ`, and each factor
satisfies the HW Lemma 4.6 conclusion `4ε · (a_i)² ≤ d_c`, then
```
(4ε)^m · δ²  ≤  d_c^m.
```
Equivalently `4ε · |δ|^(2/m) ≤ d_c` (taking the m-th root).

Proof: rearrange `(4ε)^m · (∏ a_i)² = ∏ (4ε · (a_i)²)` (using
`(∏ a_i)² = ∏ (a_i)²` and the constant-product identity), then bound each
factor by `d_c` via the Lemma 4.6 hypothesis.

In the paper, the `m` factors arise from fixing all variables outside an
induced matching of size `m` to values that do not decrease the
expectation, leaving `m` independent factors `A_i'(f_i) · B_i(g_ii) · C_i(g_i)`.
-/
theorem hwLemma48_abstract
    (m : ℕ)
    (a : Fin m → ℝ)
    {ε : ℝ} (hε_pos : 0 < ε)
    {d_c : ℝ} (_hd_c_nn : 0 ≤ d_c)
    (h_lemma46 : ∀ i, 4 * ε * (a i) ^ 2 ≤ d_c) :
    (4 * ε) ^ m * (∏ i, a i) ^ 2 ≤ d_c ^ m := by
  have h_4ε_nn : 0 ≤ 4 * ε := by linarith
  -- `(∏ a)² = ∏ a²`
  have h_sq_prod : (∏ i, a i) ^ 2 = ∏ i, (a i) ^ 2 := by
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intros; ring
  -- `(4ε)^m = ∏_i (4ε)`
  have h_const_pow : (4 * ε) ^ m = ∏ _i : Fin m, (4 * ε) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- `d_c^m = ∏_i d_c`
  have h_pow_d_c : d_c ^ m = ∏ _i : Fin m, d_c := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h_sq_prod, h_const_pow, ← Finset.prod_mul_distrib, h_pow_d_c]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg h_4ε_nn (sq_nonneg _)
  · intro i _
    exact h_lemma46 i

/-! ### HW Lemma 4.9 — counting bipartite graphs without a matching of size 2 -/

/-- A finite edge set has **no matching of size 2** if every two of its
edges share a vertex.  (Vertex-disjoint pairs of edges are exactly
matchings of size two, so the negation is precisely that no such pair
exists.) -/
def noMatchingSize2 {V₁ V₂ : Type*} (G : Finset (V₁ × V₂)) : Prop :=
  ∀ e₁ ∈ G, ∀ e₂ ∈ G, e₁.1 = e₂.1 ∨ e₁.2 = e₂.2

instance noMatchingSize2_decidable {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] (G : Finset (V₁ × V₂)) :
    Decidable (noMatchingSize2 G) := by
  unfold noMatchingSize2
  infer_instance

/-- Any no-matching-size-2 edge set is a **star**: all edges share a
common `V₁`-vertex, or all edges share a common `V₂`-vertex.

The `Nonempty V₁` hypothesis handles the edge case of an empty graph:
without it, the empty graph over empty `V₁` and `V₂` would falsify the
conclusion. -/
theorem noMatchingSize2_star_classification
    {V₁ V₂ : Type*} [Nonempty V₁]
    {G : Finset (V₁ × V₂)} (hG : noMatchingSize2 G) :
    (∃ i : V₁, ∀ e ∈ G, e.1 = i) ∨ (∃ j : V₂, ∀ e ∈ G, e.2 = j) := by
  classical
  by_cases h_empty : G = ∅
  · -- Empty graph trivially satisfies either form (vacuous).
    left
    refine ⟨Classical.arbitrary V₁, ?_⟩
    intro e he
    rw [h_empty] at he
    simp at he
  · rcases (Finset.nonempty_iff_ne_empty.mpr h_empty).exists_mem with ⟨e, he⟩
    by_cases h_all_same_1 : ∀ e' ∈ G, e'.1 = e.1
    · left; exact ⟨e.1, h_all_same_1⟩
    · push Not at h_all_same_1
      rcases h_all_same_1 with ⟨e', he', h_ne⟩
      have h_disj := hG e he e' he'
      rcases h_disj with h_v1 | h_v2
      · exact absurd h_v1.symm h_ne
      · right
        refine ⟨e.2, ?_⟩
        intro e'' he''
        have h1 := hG e he e'' he''
        have h2 := hG e' he' e'' he''
        rcases h1 with h_eq1 | h_eq2
        · rcases h2 with h_eq1' | h_eq2'
          · -- e.1 = e''.1 and e'.1 = e''.1 ⟹ e'.1 = e.1, contradicting h_ne
            exact absurd (h_eq1'.trans h_eq1.symm) h_ne
          · -- `e.2 = e'.2 = e''.2`.
            exact (h_v2.trans h_eq2').symm
        · exact h_eq2.symm

/-- The set of edge sets `G ⊆ V₁ × V₂` whose edges all share a common
`V₁`-vertex (i.e., `G ⊆ {i} × V₂` for some `i`). -/
def starsV1 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : Finset (Finset (V₁ × V₂)) :=
  (Finset.univ : Finset V₁).biUnion fun i =>
    (((({i} : Finset V₁) ×ˢ (Finset.univ : Finset V₂))).powerset)

/-- The set of edge sets `G ⊆ V₁ × V₂` whose edges all share a common
`V₂`-vertex. -/
def starsV2 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : Finset (Finset (V₁ × V₂)) :=
  (Finset.univ : Finset V₂).biUnion fun j =>
    ((((Finset.univ : Finset V₁) ×ˢ ({j} : Finset V₂))).powerset)

theorem mem_starsV1 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G : Finset (V₁ × V₂)) :
    G ∈ starsV1 V₁ V₂ ↔ ∃ i : V₁, ∀ e ∈ G, e.1 = i := by
  classical
  unfold starsV1
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro e he
    have := hi he
    rw [Finset.mem_product] at this
    rw [Finset.mem_singleton] at this
    exact this.1
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro e he
    rw [Finset.mem_product, Finset.mem_singleton]
    exact ⟨hi e he, Finset.mem_univ _⟩

theorem mem_starsV2 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G : Finset (V₁ × V₂)) :
    G ∈ starsV2 V₁ V₂ ↔ ∃ j : V₂, ∀ e ∈ G, e.2 = j := by
  classical
  unfold starsV2
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    intro e he
    have := hj he
    rw [Finset.mem_product] at this
    rw [Finset.mem_singleton] at this
    exact this.2
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    intro e he
    rw [Finset.mem_product, Finset.mem_singleton]
    exact ⟨Finset.mem_univ _, hj e he⟩

/-- `|starsV1| ≤ |V₁| · 2^|V₂|`. -/
theorem starsV1_card_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    (starsV1 V₁ V₂).card ≤ Fintype.card V₁ * 2 ^ Fintype.card V₂ := by
  classical
  unfold starsV1
  calc
    ((Finset.univ : Finset V₁).biUnion fun i =>
        (((({i} : Finset V₁) ×ˢ (Finset.univ : Finset V₂))).powerset)).card
        ≤ ∑ i ∈ (Finset.univ : Finset V₁),
            ((({i} : Finset V₁) ×ˢ (Finset.univ : Finset V₂)).powerset).card :=
          Finset.card_biUnion_le
    _ = ∑ _i ∈ (Finset.univ : Finset V₁), 2 ^ Fintype.card V₂ := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.card_powerset, Finset.card_product, Finset.card_singleton]
          simp [Finset.card_univ]
    _ = Fintype.card V₁ * 2 ^ Fintype.card V₂ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- `|starsV2| ≤ |V₂| · 2^|V₁|`. -/
theorem starsV2_card_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    (starsV2 V₁ V₂).card ≤ Fintype.card V₂ * 2 ^ Fintype.card V₁ := by
  classical
  unfold starsV2
  calc
    ((Finset.univ : Finset V₂).biUnion fun j =>
        ((((Finset.univ : Finset V₁) ×ˢ ({j} : Finset V₂))).powerset)).card
        ≤ ∑ j ∈ (Finset.univ : Finset V₂),
            (((Finset.univ : Finset V₁) ×ˢ ({j} : Finset V₂)).powerset).card :=
          Finset.card_biUnion_le
    _ = ∑ _j ∈ (Finset.univ : Finset V₂), 2 ^ Fintype.card V₁ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.card_powerset, Finset.card_product, Finset.card_singleton]
          simp [Finset.card_univ]
    _ = Fintype.card V₂ * 2 ^ Fintype.card V₁ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **HW Lemma 4.9.**

The number of edge sets `G ⊆ V₁ × V₂` with no matching of size two is at
most `|V₁| · 2^|V₂| + |V₂| · 2^|V₁|`.  For `V₁ = V₂ = Fin k` this is at
most `2k · 2^k`, a tighter bound than the paper's `(k!)² · 2^{k−1} · k`.

Proof: any such graph is a star around a `V₁`-vertex or a `V₂`-vertex
(`noMatchingSize2_star_classification`), and the count of each kind is
bounded above by the union-bound (`starsV{1,2}_card_le`).
-/
theorem hwLemma49 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] :
    ((Finset.univ : Finset (V₁ × V₂)).powerset.filter
        (fun G : Finset (V₁ × V₂) => noMatchingSize2 G)).card ≤
      Fintype.card V₁ * 2 ^ Fintype.card V₂ +
        Fintype.card V₂ * 2 ^ Fintype.card V₁ := by
  classical
  have h_subset :
      (Finset.univ : Finset (V₁ × V₂)).powerset.filter
          (fun G : Finset (V₁ × V₂) => noMatchingSize2 G) ⊆
        starsV1 V₁ V₂ ∪ starsV2 V₁ V₂ := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases noMatchingSize2_star_classification hG.2 with h1 | h2
    · exact Finset.mem_union_left _ ((mem_starsV1 G).mpr h1)
    · exact Finset.mem_union_right _ ((mem_starsV2 G).mpr h2)
  calc
    ((Finset.univ : Finset (V₁ × V₂)).powerset.filter
        (fun G : Finset (V₁ × V₂) => noMatchingSize2 G)).card
        ≤ (starsV1 V₁ V₂ ∪ starsV2 V₁ V₂).card := Finset.card_le_card h_subset
    _ ≤ (starsV1 V₁ V₂).card + (starsV2 V₁ V₂).card := Finset.card_union_le _ _
    _ ≤ Fintype.card V₁ * 2 ^ Fintype.card V₂ +
          Fintype.card V₂ * 2 ^ Fintype.card V₁ := by
          exact add_le_add starsV1_card_le starsV2_card_le

/-- **HW Lemma 4.9 specialized to `Fin k × Fin k`** for `k ≥ 1`.

The number of bipartite graphs on `Fin k × Fin k` without a matching of
size two is at most `2k · 2^k`. -/
theorem hwLemma49_finK {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
        (fun G : Finset (Fin k × Fin k) => noMatchingSize2 G)).card ≤
      2 * k * 2 ^ k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := hwLemma49 (V₁ := Fin k) (V₂ := Fin k)
  have h_card : Fintype.card (Fin k) = k := Fintype.card_fin k
  rw [h_card] at h
  linarith

/-! ### HW Theorem 4.10 — improved PCP soundness via Lemmas 4.6, 4.8, 4.9 -/

/-- **Two-bucket abstract sum bound.**

If the powerset of `E` is partitioned (by some property `P`) so that
non-empty `S`-terms with `P S` are bounded by `M_P` and non-empty `S`-terms
without `P S` are bounded by `M_nP`, and the count of `(S nonempty ∧ P S)`
is at most `N_P`, then
```
(1/2)^|E| · ∑_{S ⊆ E} δ S
  ≤ (1/2)^|E| + (1/2)^|E| · N_P · M_P + M_nP.
```

The last `+ M_nP` term arises from `(1/2)^|E| · (2^|E| − 1) · M_nP ≤ M_nP`.
The non-`P` term wraps `|{S nonempty ∧ ¬P S}| ≤ 2^|E| − 1` and folds the
`(1/2)^|E|` factor into a clean `M_nP` upper bound. -/
theorem two_pow_neg_sum_le_partition_bound
    {α : Type*} [DecidableEq α]
    (E : Finset α) (δ : Finset α → ℝ)
    (hδ_empty : δ ∅ = 1)
    (P : Finset α → Prop) [DecidablePred P]
    {M_P M_nP : ℝ} (_hM_P_nn : 0 ≤ M_P) (hM_nP_nn : 0 ≤ M_nP)
    (hδ_P : ∀ S ∈ E.powerset, S.Nonempty → P S → δ S ≤ M_P)
    (hδ_nP : ∀ S ∈ E.powerset, S.Nonempty → ¬ P S → δ S ≤ M_nP)
    {N_P : ℕ}
    (hN_P : (E.powerset.filter (fun S => S.Nonempty ∧ P S)).card ≤ N_P) :
    (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, δ S ≤
      (1 / 2 : ℝ) ^ E.card + (1 / 2 : ℝ) ^ E.card * (N_P : ℝ) * M_P + M_nP := by
  classical
  have h_empty_mem : (∅ : Finset α) ∈ E.powerset := Finset.empty_mem_powerset E
  have h_pow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ E.card := by positivity
  have h_pow_le_one : (1 / 2 : ℝ) ^ E.card ≤ 1 := by
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  -- `A := E.powerset \ {∅}`, the nonempty subsets.
  set A := E.powerset \ {∅} with hA_def
  have h_sum_split :
      ∑ S ∈ E.powerset, δ S = δ ∅ + ∑ S ∈ A, δ S :=
    by
      rw [hA_def, Finset.sdiff_singleton_eq_erase]
      exact (Finset.add_sum_erase E.powerset δ h_empty_mem).symm
  -- Filter `A` by `P` / `¬P`.
  have h_filter_split :
      ∑ S ∈ A, δ S =
        (∑ S ∈ A.filter P, δ S) + (∑ S ∈ A.filter (fun S => ¬ P S), δ S) := by
    rw [← Finset.sum_filter_add_sum_filter_not A P δ]
  -- Identify the `P`-filter with the version `(E.powerset.filter (S.Nonempty ∧ P))`.
  have h_filter_P_eq :
      A.filter P = E.powerset.filter (fun S => S.Nonempty ∧ P S) := by
    ext S
    simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.nonempty_iff_ne_empty]
    tauto
  -- Bound each filtered sum.
  have h_P_sum_le : (∑ S ∈ A.filter P, δ S) ≤ ((A.filter P).card : ℝ) * M_P := by
    calc (∑ S ∈ A.filter P, δ S)
        ≤ ∑ S ∈ A.filter P, M_P := by
          refine Finset.sum_le_sum ?_
          intro S hS
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hS
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS.1.2
          exact hδ_P S hS.1.1 hSne hS.2
      _ = ((A.filter P).card : ℝ) * M_P := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h_nP_sum_le :
      (∑ S ∈ A.filter (fun S => ¬ P S), δ S) ≤
        ((A.filter (fun S => ¬ P S)).card : ℝ) * M_nP := by
    calc (∑ S ∈ A.filter (fun S => ¬ P S), δ S)
        ≤ ∑ S ∈ A.filter (fun S => ¬ P S), M_nP := by
          refine Finset.sum_le_sum ?_
          intro S hS
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hS
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS.1.2
          exact hδ_nP S hS.1.1 hSne hS.2
      _ = ((A.filter (fun S => ¬ P S)).card : ℝ) * M_nP := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Cardinality bounds.
  have h_P_card_le : ((A.filter P).card : ℝ) ≤ (N_P : ℝ) := by
    rw [h_filter_P_eq]
    exact_mod_cast hN_P
  -- `|A.filter ¬P| ≤ |A| = 2^|E| - 1`.
  have h_A_card_nat : A.card = 2 ^ E.card - 1 := by
    rw [hA_def]
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h_empty_mem)]
    rw [Finset.card_powerset, Finset.card_singleton]
  have h_two_pow_ge_one : 1 ≤ 2 ^ E.card := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_nP_card_le_real :
      ((A.filter (fun S => ¬ P S)).card : ℝ) ≤ (2 : ℝ) ^ E.card - 1 := by
    have h1 : (A.filter (fun S => ¬ P S)).card ≤ A.card := Finset.card_filter_le _ _
    have h1_real : ((A.filter (fun S => ¬ P S)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast h1
    have h_A_card_real : (A.card : ℝ) = (2 : ℝ) ^ E.card - 1 := by
      rw [h_A_card_nat, Nat.cast_sub h_two_pow_ge_one]
      push_cast; ring
    linarith
  have h_half_pow_eq : (1 / 2 : ℝ) ^ E.card = 1 / (2 : ℝ) ^ E.card := by
    rw [div_pow, one_pow]
  have h_2pow_pos : (0 : ℝ) < (2 : ℝ) ^ E.card := pow_pos (by norm_num) _
  have h_2pow_ne : (2 : ℝ) ^ E.card ≠ 0 := ne_of_gt h_2pow_pos
  have h_factor :
      (1 / 2 : ℝ) ^ E.card * ((2 : ℝ) ^ E.card - 1) = 1 - (1 / 2 : ℝ) ^ E.card := by
    rw [h_half_pow_eq]; field_simp
  -- Combine: 1 + |B|·M_P + |C|·M_nP, then multiply by (1/2)^|E|.
  calc
    (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, δ S
        = (1 / 2 : ℝ) ^ E.card *
            (δ ∅ + ∑ S ∈ A, δ S) := by rw [h_sum_split]
    _ = (1 / 2 : ℝ) ^ E.card * (1 + ∑ S ∈ A, δ S) := by rw [hδ_empty]
    _ = (1 / 2 : ℝ) ^ E.card *
          (1 + ((∑ S ∈ A.filter P, δ S) +
            (∑ S ∈ A.filter (fun S => ¬ P S), δ S))) := by rw [h_filter_split]
    _ ≤ (1 / 2 : ℝ) ^ E.card *
          (1 + (((A.filter P).card : ℝ) * M_P +
            ((A.filter (fun S => ¬ P S)).card : ℝ) * M_nP)) := by
          apply mul_le_mul_of_nonneg_left _ h_pow_nn
          linarith
    _ ≤ (1 / 2 : ℝ) ^ E.card *
          (1 + ((N_P : ℝ) * M_P + ((2 : ℝ) ^ E.card - 1) * M_nP)) := by
          apply mul_le_mul_of_nonneg_left _ h_pow_nn
          have hP_step : ((A.filter P).card : ℝ) * M_P ≤ (N_P : ℝ) * M_P :=
            mul_le_mul_of_nonneg_right h_P_card_le _hM_P_nn
          have hnP_step :
              ((A.filter (fun S => ¬ P S)).card : ℝ) * M_nP ≤
                ((2 : ℝ) ^ E.card - 1) * M_nP :=
            mul_le_mul_of_nonneg_right h_nP_card_le_real hM_nP_nn
          linarith
    _ = (1 / 2 : ℝ) ^ E.card +
          (1 / 2 : ℝ) ^ E.card * (N_P : ℝ) * M_P +
          (1 / 2 : ℝ) ^ E.card * ((2 : ℝ) ^ E.card - 1) * M_nP := by ring
    _ = (1 / 2 : ℝ) ^ E.card +
          (1 / 2 : ℝ) ^ E.card * (N_P : ℝ) * M_P +
          (1 - (1 / 2 : ℝ) ^ E.card) * M_nP := by rw [h_factor]
    _ ≤ (1 / 2 : ℝ) ^ E.card +
          (1 / 2 : ℝ) ^ E.card * (N_P : ℝ) * M_P + M_nP := by
          have : (1 - (1 / 2 : ℝ) ^ E.card) * M_nP ≤ 1 * M_nP :=
            mul_le_mul_of_nonneg_right (by linarith) hM_nP_nn
          linarith

/--
**HW Theorem 4.10 (abstract form).**

Suppose
* the PCP graph test acceptance `acceptance` admits the product-expansion
  form `(1/2)^|E| · ∑_{S ⊆ E} δ S` with `δ ∅ = 1`,
* for every non-empty `S` with the "small" property `P S`, the Lemma 4.6
  bound `4ε · (δ S)² ≤ d_c` applies,
* for every non-empty `S` with `¬ P S`, the Lemma 4.8 (m=2) bound
  `(4ε)² · (δ S)² ≤ d_c²` applies.

Then the acceptance is at most
```
(1/2)^|E| + (1/2)^|E| · N_P · √(d_c / (4ε)) + d_c / (4ε)
```
where `N_P` is any upper bound on the number of non-empty
`P`-satisfying subsets of `E`.

Specializing `P := noMatchingSize2` and using `hwLemma49_finK` to take
`N_P := 2k · 2^k` for `K_{k,k}` (see `hwTheorem410_completeBipartite`)
recovers a strengthened form of the paper's bound. -/
theorem hwTheorem410_abstract
    {α : Type*} [DecidableEq α]
    (E : Finset α)
    (acceptance : ℝ)
    (δ : Finset α → ℝ)
    (hacceptance_eq :
      acceptance = (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {d_c : ℝ} (_hd_c_nn : 0 ≤ d_c)
    {ε : ℝ} (hε_pos : 0 < ε)
    (P : Finset α → Prop) [DecidablePred P]
    (hδ_lemma46 :
      ∀ S ∈ E.powerset, S.Nonempty → P S →
        4 * ε * (δ S) ^ 2 ≤ d_c)
    (hδ_lemma48 :
      ∀ S ∈ E.powerset, S.Nonempty → ¬ P S →
        (4 * ε) ^ 2 * (δ S) ^ 2 ≤ d_c ^ 2)
    {N_P : ℕ}
    (hN_P :
      (E.powerset.filter (fun S => S.Nonempty ∧ P S)).card ≤ N_P) :
    acceptance ≤
      (1 / 2 : ℝ) ^ E.card +
        (1 / 2 : ℝ) ^ E.card * (N_P : ℝ) *
          Real.sqrt (d_c / (4 * ε)) +
        d_c / (4 * ε) := by
  rw [hacceptance_eq]
  have h_4ε_pos : 0 < 4 * ε := by linarith
  have h_quot_nn : 0 ≤ d_c / (4 * ε) := by positivity
  have hM_P_nn : 0 ≤ Real.sqrt (d_c / (4 * ε)) := Real.sqrt_nonneg _
  have hM_nP_nn : 0 ≤ d_c / (4 * ε) := h_quot_nn
  -- Bound δ S for `P`-satisfying nonempty S (from Lemma 4.6).
  have h_δ_P_bound :
      ∀ S ∈ E.powerset, S.Nonempty → P S →
        δ S ≤ Real.sqrt (d_c / (4 * ε)) := by
    intro S hS hSne hP
    have h := hδ_lemma46 S hS hSne hP
    have h_sq_le : δ S ^ 2 ≤ d_c / (4 * ε) := by
      rw [le_div_iff₀ h_4ε_pos]; linarith
    have h_abs_le : |δ S| ≤ Real.sqrt (d_c / (4 * ε)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h_sq_le
    linarith [le_abs_self (δ S)]
  -- Bound δ S for ¬P nonempty S (from Lemma 4.8 with m = 2).
  have h_δ_nP_bound :
      ∀ S ∈ E.powerset, S.Nonempty → ¬ P S →
        δ S ≤ d_c / (4 * ε) := by
    intro S hS hSne hnP
    have h := hδ_lemma48 S hS hSne hnP
    have h_4ε_sq_pos : 0 < (4 * ε) ^ 2 := by positivity
    have h_sq_le : δ S ^ 2 ≤ d_c ^ 2 / (4 * ε) ^ 2 := by
      rw [le_div_iff₀ h_4ε_sq_pos]; linarith
    have h_eq :
        Real.sqrt (d_c ^ 2 / (4 * ε) ^ 2) = d_c / (4 * ε) := by
      rw [show d_c ^ 2 / (4 * ε) ^ 2 = (d_c / (4 * ε)) ^ 2 from by ring]
      exact Real.sqrt_sq h_quot_nn
    have h_abs_le : |δ S| ≤ d_c / (4 * ε) := by
      have h_abs := Real.sqrt_le_sqrt h_sq_le
      rw [Real.sqrt_sq_eq_abs, h_eq] at h_abs
      exact h_abs
    linarith [le_abs_self (δ S)]
  -- Apply the abstract two-pow partition bound.
  exact two_pow_neg_sum_le_partition_bound E δ hδ_empty P
    hM_P_nn hM_nP_nn h_δ_P_bound h_δ_nP_bound hN_P

/--
**HW Theorem 4.10 specialized to `K_{k,k}`.**

For the PCP graph test on the complete bipartite graph `K_{k,k}` (so
`|E| = k²`), the soundness is bounded by
```
2^{−k²} + 2^{−k²} · 2k · 2^k · √(d_c / (4ε)) + d_c / (4ε).
```

This uses `hwLemma49_finK` (count of subsets without a size-2 matching
is `≤ 2k · 2^k`) and `hwTheorem410_abstract`. -/
theorem hwTheorem410_completeBipartite
    {k : ℕ} (hk : 1 ≤ k)
    (acceptance : ℝ)
    (δ : Finset (Fin k × Fin k) → ℝ)
    (hacceptance_eq :
      acceptance =
        (1 / 2 : ℝ) ^ (k * k) *
          ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S)
    (hδ_empty : δ ∅ = 1)
    {d_c : ℝ} (hd_c_nn : 0 ≤ d_c)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hδ_lemma46 :
      ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset,
        S.Nonempty → noMatchingSize2 S → 4 * ε * (δ S) ^ 2 ≤ d_c)
    (hδ_lemma48 :
      ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset,
        S.Nonempty → ¬ noMatchingSize2 S →
          (4 * ε) ^ 2 * (δ S) ^ 2 ≤ d_c ^ 2) :
    acceptance ≤
      (1 / 2 : ℝ) ^ (k * k) +
        (1 / 2 : ℝ) ^ (k * k) * ((2 * k * 2 ^ k : ℕ) : ℝ) *
          Real.sqrt (d_c / (4 * ε)) +
        d_c / (4 * ε) := by
  have h_card : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hacc :
      acceptance =
        (1 / 2 : ℝ) ^ (Finset.univ : Finset (Fin k × Fin k)).card *
          ∑ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, δ S := by
    rw [h_card]; exact hacceptance_eq
  -- Use Lemma 4.9 to get the count bound `2k · 2^k`.
  have h_lemma49 := hwLemma49_finK hk
  -- The Lemma 4.9 filter is `noMatchingSize2`; ours is `S.Nonempty ∧ noMatchingSize2 S`.
  -- The latter is a subset of the former.
  have h_subset_filter :
      ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
          (fun S => S.Nonempty ∧ noMatchingSize2 S)) ⊆
        ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
          (fun S => noMatchingSize2 S)) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.2⟩
  have hN_no :
      ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
        (fun S => S.Nonempty ∧ noMatchingSize2 S)).card ≤ 2 * k * 2 ^ k := by
    calc ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
            (fun S => S.Nonempty ∧ noMatchingSize2 S)).card
        ≤ ((Finset.univ : Finset (Fin k × Fin k)).powerset.filter
            (fun S => noMatchingSize2 S)).card := Finset.card_le_card h_subset_filter
      _ ≤ 2 * k * 2 ^ k := h_lemma49
  have h := hwTheorem410_abstract
      (Finset.univ : Finset (Fin k × Fin k)) acceptance δ hacc hδ_empty
      hd_c_nn hε_pos noMatchingSize2 hδ_lemma46 hδ_lemma48 hN_no
  rw [h_card] at h
  exact h

end FourierIdentity

end

end PCPGraphTest
end
end PCP.HastadWigderson
