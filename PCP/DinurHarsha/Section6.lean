import PCP.DinurHarsha.Composition
import PCP.DinurHarsha.ReducedVerifier
import PCP.DinurHarsha.Regularization

/-!
# Section 6 of Dinur–Harsha: parameters for Theorem 1.3 (Theorem 6.1)

This file sets up **Section 6** of Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*: the iterative
composition of the manifold-vs-point robust PCP `V` with the manifold-vs-point
decodable PCP `D` produces, after enough iterations, the sub-constant-error
PCP needed for Theorem 1.3.  The file contains interfaces and parameter arithmetic only;
the iteration itself is not carried out.

**Scope.** The paper's Section 6 has two external building blocks
([Theorem 6.4] and [Theorem 6.5]) that are not formalised here; they are
constructions of the manifold-vs-point PCP / dPCP relying on low-degree
testing machinery from `[MR07, MR08a, MR08b, RS97, AS03]`. Both enter as
abstract inputs, the `OuterRobustPCP` / `InnerDPCP` structures.

## Main definitions

1. **`RobustPCPParams`** — a parameter bundle for a regular robust PCP
   (randomness, query, length, degree, alphabet size, soundness).
2. **`OuterRobustPCP`** — the building-block interface for Theorem 6.4.
3. **`InnerDPCP`** — the building-block interface for Theorem 6.5.
4. **`oneRoundParams`** and **`iterParams`** — a simplified numeric model of how the
   parameters change in one round `V_{i+1} := redᵢ₊₁(V_i ⊛ D)` and over many rounds
   (Lemma 6.6), with the closed forms `iterParams_soundness`, `iterParams_proofDeg`,
   `iterParams_queryComp`.
5. **`Theorem_6_1_statement`** — a placeholder: existence of an arbitrary
   `RobustPCPParams` record with `soundnessErr ≤ 1/g(n)`. It does not encode
   a verifier, iteration, or the paper's other parameter bounds.

A verifier-level round needs Lemma 5.8 at the `RobustPCPVerifier` layer (the `red_ε`
operator) rather than the `LabelCover` layer; `PCP.DinurHarsha.VerifierLift` builds it as
`verifierReduce`, and this file does not use it.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

/-- The numeric parameters of a regular robust PCP verifier:
- `randomness`   : log of the random-string space size
- `queryComp`    : number of proof positions read per random string
- `proofLen`     : length `m` of the proof oracle
- `proofDeg`     : proof-degree (each position read by exactly `proofDeg`-many random strings)
- `alphabetSize` : `|Σ|`
- `soundnessErr` : the robust soundness error `δ`

The record carries no constraints between the fields. -/
structure RobustPCPParams where
  randomness : ℕ
  queryComp : ℕ
  proofLen : ℕ
  proofDeg : ℕ
  alphabetSize : ℕ
  soundnessErr : ℝ

/-- **Outer robust PCP (Theorem 6.4) as an abstract input.** A `RobustPCPVerifier` on
`Stmt`, together with its completeness, regularity with some proof degree `D_deg`, and
robust soundness with some error `δ`; how it was constructed is not recorded.

Theorem 6.4 additionally gives, in terms of a parameter `ε`:
- `randomness = log n + b₂ · log(1/ε)`
- `queryComp = (1/ε)^{b₁}`
- `proofLen = n · (1/ε)^{b₂}`
- `alphabetSize = (1/ε)^{b₃}`
- `soundnessErr = ε`

These bounds are not fields of the structure. -/
structure OuterRobustPCP (Stmt α : Type*) (m q : ℕ) (Rand : Type*)
    [Fintype Rand] where
  /-- The robust PCP verifier. -/
  V : RobustPCPVerifier Stmt α m q Rand
  /-- Completeness: every valid statement admits a globally accepting proof. -/
  hComplete : V.Completeness
  /-- The verifier is regular with proof degree `D_deg`. -/
  D_deg : ℕ
  hRegular : ∀ x : Stmt, V.IsRegular x D_deg
  /-- Robust soundness `δ`. -/
  δ : ℝ
  hSound : ∀ [Fintype α] [DecidableEq α], V.RobustSoundness δ

/-- **Inner dPCP (Theorem 6.5) as an abstract input.** A `PCPDecoder` together with its
completeness and its robust soundness with list size `L` and error `δ`.

Theorem 6.5 additionally gives:
- input alphabet size = `n^γ`
- query complexity = `n^{1/8}`
- proof length = `n^{a₁}`
- randomness = `a₂ · log n`
- list size = `2/δ`
- robust soundness = `δ`

These bounds are not fields of the structure. The composition setup `CompositionSetup`
also requires the decoder's witness validity to agree with predicate satisfaction
(`D.validWitness f y ↔ f y`, its field `hValidWitness`); `InnerDPCP` does not record this. -/
structure InnerDPCP (Stmt α : Type*) (k : ℕ) (β : Type*) (m q : ℕ)
    (Rand : Type*) [Fintype Rand] where
  /-- The robust PCP decoder. -/
  D : PCPDecoder Stmt α k β m q Rand
  /-- Completeness. -/
  hComplete : D.Completeness
  /-- List size bound. -/
  L : ℕ
  /-- The robust soundness error `δ`. -/
  δ : ℝ
  /-- Robust soundness with list size `L`. -/
  hSound : ∀ [Fintype β] [DecidableEq β], D.RobustSoundness L δ

/-! ### One round of iteration: `V_{i+1} = red(V_i ⊛ D)`

The single iteration combines:
1. `CompositionSetup.compose` (Theorem 4.1) for `V_i` and `D` — the composed robust PCP.
2. Reduce — apply alphabet+degree reduction (Lemma 5.8) to bring the
   parameters back to `O(1/εᵢ₊₁⁶)` alphabet and `O(1/εᵢ₊₁²)` degree.

At the *verifier* layer, Lemma 5.8 (the `red_ε` operator) is `verifierReduce` in
`PCP.DinurHarsha.VerifierLift`; this file does not use it.  Here a round is described only
by its effect on the numeric parameters, `oneRoundParams`.
-/

/-- **`Lemma 6.6` (parameter statement, informal).**

Let `V` be a regular robust PCP, `D` an inner dPCP with appropriate input
alphabet, and `ε > 0` a target precision. Then `red_ε(V ⊛ D)` is again a
regular robust PCP with:

- query complexity bounded by `(1/ε)^{c₁}` for some constant `c₁`,
- robust soundness `2ε`,
- proof degree `c₃/ε²`,
- proof alphabet size `c₃/ε⁶`,
- randomness `log n + c₂ · Σⱼ log(1/εⱼ)`,
- proof length `n · ∏ⱼ (1/εⱼ)^{c₂}`.

`oneRoundParams` is a simplified numeric model of this update: soundness error grows by
`ε_next`, query complexity is multiplied by the proof degree, and proof degree and
alphabet size are kept fixed.  The paper's exact bounds involve the constants
`a₁, a₂, b₁, b₂, b₃, c₁, c₂, c₃, γ` of the base theorems and are not encoded.
-/
def oneRoundParams (params_i : RobustPCPParams) (ε_next : ℝ) : RobustPCPParams :=
  { -- Simplified forms of the paper's bounds (absolute constants dropped).
    randomness := params_i.randomness + params_i.proofLen.log2  -- log(proofLen) for D
    queryComp := params_i.proofDeg * params_i.queryComp  -- composed q × proof-deg-of-V
    proofLen := params_i.proofLen * params_i.alphabetSize  -- composed proof length
    proofDeg := params_i.proofDeg
    alphabetSize := params_i.alphabetSize  -- after reduce: O(1/ε⁶)
    soundnessErr := params_i.soundnessErr + ε_next }

/-! ### Theorem 6.1 (statement)

For every `g : ℕ → ℝ` with `1 < g(n) ≤ 2^{O((log n)^β)}`, CircuitSat has a
regular robust PCP verifier with:

- robust soundness error `1/g(n)`
- query complexity `g(n)^c` for some absolute constant `c`
- proof length `n^{1+o(1)}`
- randomness `log n + O((log n)^β)`

The proof is by choosing `i` such that `εᵢ ≤ 1/(2 g(n))` (which gives
`i ≤ O(log log n)` since `εᵢ = ε^{1/3^i}`), then taking `V_i` from
`Lemma 6.6`.

The outer and inner building blocks (Theorem 6.4, Theorem 6.5) are abstract inputs here.
-/

/-- **Skeletal placeholder for the soundness target of Theorem 6.1.**

Given the outer robust PCP `V` (Theorem 6.4) and the inner dPCP `D`
(Theorem 6.5), for every `g(n)` in the stated range, the iterated
composition `Vᵢ = redᵢ(V_{i-1} ⊛ D)` for `i ≤ O(log log n)` is a robust
PCP verifier for CircuitSat with the parameters claimed in the paper.

The proposition below only asks for an arbitrary parameter record with the
numeric soundness bound and a `True` conjunct, so it holds for every `n` and `g` (take
`soundnessErr := 1 / g n`). It has no outer/inner building-block arguments and asserts no
CircuitSat verifier, query bound, proof length, randomness bound, iteration count, or range
condition on `g`.
-/
def Theorem_6_1_statement
    (n : ℕ)
    (g : ℕ → ℝ) :
    Prop :=
  ∃ (params : RobustPCPParams),
    params.soundnessErr ≤ 1 / g n ∧
    -- The paper's query, length, and randomness bounds are not encoded here.
    True

/-! ### Parameter recurrence

`oneRoundParams` is purely arithmetic, so it can be iterated and given closed forms
without any PCP-specific machinery. -/

/-- Iterate `oneRoundParams` `n` times, applying a sequence of `ε`-values. -/
def iterParams (init : RobustPCPParams) (εs : ℕ → ℝ) : ℕ → RobustPCPParams
  | 0 => init
  | n + 1 => oneRoundParams (iterParams init εs n) (εs (n + 1))

/-- After `n` rounds the soundness error is `init.soundnessErr + Σᵢ₌₁ⁿ εᵢ`. -/
theorem iterParams_soundness
    (init : RobustPCPParams) (εs : ℕ → ℝ) (n : ℕ) :
    (iterParams init εs n).soundnessErr =
      init.soundnessErr + ∑ i ∈ Finset.range n, εs (i + 1) := by
  induction n with
  | zero => simp [iterParams]
  | succ k ih =>
    simp [iterParams, oneRoundParams, ih, Finset.sum_range_succ]
    ring

/-- After `n` rounds the proof degree is unchanged (each `red_ε` brings it
back to `c₃/ε²`; `oneRoundParams` models this by keeping it fixed). -/
theorem iterParams_proofDeg
    (init : RobustPCPParams) (εs : ℕ → ℝ) (n : ℕ) :
    (iterParams init εs n).proofDeg = init.proofDeg := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [iterParams, oneRoundParams, ih]

/-- After `n` rounds the query complexity is `q_n = init.queryComp · proofDeg^n`
(each composition multiplies by `proofDeg`). -/
theorem iterParams_queryComp
    (init : RobustPCPParams) (εs : ℕ → ℝ) (n : ℕ) :
    (iterParams init εs n).queryComp = init.queryComp * init.proofDeg ^ n := by
  induction n with
  | zero => simp [iterParams]
  | succ k ih =>
    simp [iterParams, oneRoundParams, ih]
    -- (iterParams init εs k).proofDeg = init.proofDeg by iterParams_proofDeg
    rw [iterParams_proofDeg]
    ring

/-! ### Iteration depth for `εᵢ = ε₀^{1/3ⁱ}`

Standalone arithmetic facts about the sequence `εᵢ := ε₀^{1/3ⁱ}` for `ε₀ ∈ (0, 1)`: it is
monotonically increasing in `i` (`epsilon_iter_mono`), so some `εᵢ` lies below a target
`t` iff `ε₀` does (`iteration_reaches_iff`).  The paper's bound `i ≤ O(log log n)` on the
number of rounds is not proved here.
-/

/-- **Iteration-depth: base case.** When the initial precision `ε₀` is already
below the target `t`, no iteration is needed (`i = 0`). -/
theorem iteration_depth_exists
    {ε₀ t : ℝ} (hε_le_t : ε₀ ≤ t) :
    ∃ i : ℕ, ε₀ ^ ((1 : ℝ) / (3 ^ i)) ≤ t := by
  refine ⟨0, ?_⟩
  -- ε₀ ^ (1/3⁰) = ε₀ ^ 1 = ε₀.
  simp
  exact hε_le_t

/-- **Monotonicity of `εᵢ = ε₀^{1/3ⁱ}`.** For `ε₀ ∈ (0, 1)` and `i ≤ j`,
`εᵢ ≤ εⱼ`. Equivalently, the iteration sequence is monotonically increasing,
so once it exceeds a target it cannot return. -/
theorem epsilon_iter_mono
    {ε₀ : ℝ} (hε_pos : 0 < ε₀) (hε_lt_one : ε₀ < 1)
    (i j : ℕ) (hij : i ≤ j) :
    ε₀ ^ ((1 : ℝ) / (3 ^ i)) ≤ ε₀ ^ ((1 : ℝ) / (3 ^ j)) := by
  -- The exponent shrinks from i to j (i ≤ j ⟹ 1/3ⁱ ≥ 1/3ʲ).
  -- For ε₀ < 1, x ↦ ε₀^x is *decreasing* in x ≥ 0, so a smaller exponent gives a
  -- larger value: ε₀^{1/3ⁱ} ≤ ε₀^{1/3ʲ} when 1/3ⁱ ≥ 1/3ʲ.
  have h_pow_i_pos : (0 : ℝ) < 3 ^ i := by positivity
  have h_pow_j_pos : (0 : ℝ) < 3 ^ j := by positivity
  have h_pow_le : (3 : ℝ) ^ i ≤ 3 ^ j := by
    have h_three : (1 : ℝ) ≤ 3 := by norm_num
    exact pow_le_pow_right₀ h_three hij
  have h_exp_ge : (1 : ℝ) / 3 ^ j ≤ 1 / 3 ^ i :=
    one_div_le_one_div_of_le h_pow_i_pos h_pow_le
  exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le h_exp_ge

/-- **Boundary criterion** for the iteration to reach a target.  Since the sequence
`εᵢ = ε₀^{1/3ⁱ}` is increasing in `i` and starts at `ε₀`, there is some `i` with `εᵢ ≤ t`
iff `ε₀ ≤ t`. -/
theorem iteration_reaches_iff
    {ε₀ t : ℝ} (hε_pos : 0 < ε₀) (hε_lt_one : ε₀ < 1) :
    (∃ i : ℕ, ε₀ ^ ((1 : ℝ) / (3 ^ i)) ≤ t) ↔ ε₀ ≤ t := by
  constructor
  · rintro ⟨i, hi⟩
    -- ε₀ ≤ ε₀^{1/3ⁱ} (since 1/3ⁱ ≤ 1, and ε₀ < 1).
    have h_le : ε₀ ≤ ε₀ ^ ((1 : ℝ) / (3 ^ i)) := by
      have h_pow_i_pos : (0 : ℝ) < 3 ^ i := by positivity
      have h_pow_i_ge_one : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
      have h_exp_le : (1 : ℝ) / 3 ^ i ≤ 1 := by
        rw [div_le_one h_pow_i_pos]
        exact h_pow_i_ge_one
      calc ε₀ = ε₀ ^ (1 : ℝ) := (Real.rpow_one ε₀).symm
        _ ≤ ε₀ ^ ((1 : ℝ) / 3 ^ i) :=
            Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le h_exp_le
    linarith
  · intro hε_le_t
    exact iteration_depth_exists hε_le_t

end

end
end PCP.DinurHarsha
