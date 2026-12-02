import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The skewed expander mixing lemma (Dinur–Reingold, Appendix A)

This file formalizes **Proposition A.12** of Dinur and Reingold, *Assignment Testers: Towards a
Combinatorial Proof of the PCP Theorem*: the expander mixing lemma for a *skewed* initial
distribution, the main analytic step of Appendix A's proof of Theorem 4.10 (proved for
rotation-consistent tables as `consistency_soundness_rotationConsistent`, and for the revised
test and an arbitrary table as `consistency_soundness_revised`). It also contains the fact
`‖p‖₂² ≤ ‖p‖_∞` for a probability vector `p` (`sum_sq_le_of_sum_eq_one`), through which
Proposition A.11 enters, and the numeric combination of Propositions A.10, A.11 and A.12
(`sum_le_three_quarters`, `one_quarter_le_sum_compl`).

## Setting

In Appendix A one fixes a coordinate `i₀` and a point `x₀`, and works on
`V₀ = V_{x₀,i₀} = {z̄ ∈ X̄ | z̄_{i₀} = x₀}` with

* `S_a = {z̄ ∈ V₀ | F(z̄)_{i₀} = a}`; here an arbitrary `S : Finset V₀`;
* `P_a`, a probability distribution on `V₀` obtained by Bayes' rule from the "mental
  experiment" test `T'`; here an arbitrary `P : V₀ → ℝ` with `∑ z, P z = 1`;
* `A₀ = A_{x₀,i₀}`, the Markov chain of Definition A.3; here an arbitrary additive operator
  `A0 : (V₀ → ℝ) → (V₀ → ℝ)` that fixes the uniform vector and satisfies
  `‖A0 g‖₂ ≤ lam * ‖g‖₂` on mean-zero `g` (the statement that `lam` bounds the second largest
  eigenvalue of `A₀`, i.e. the norm of `A₀` on the orthogonal complement of the constants).

The results here are stated for these abstract data. Their instances for the chain and the
distributions of Appendix A are in `PCP.DinurReingold.Aggregation.Basic` and
`PCP.DinurReingold.Aggregation.Markov`:

* `hA10` (**Proposition A.10**, `|S_a|/|V₀| ≤ 1/2`) is `card_sliceSet_div_le_half`, under
  `RotationConsistent ℓ F`. The paper derives it from Definition 4.9 (`pluralityScore` and
  `plurality`; `pluralityScore_le_plurality` says `plurality` maximizes `pluralityScore`) and the
  rotation consistency of `F`, which allows passing from the count
  `{(z̄,j) | j ∈ [ℓ], z̄ ∈ V_{x₀,j}}` over all coordinates `j` (what `pluralityScore` counts) to
  the single coordinate `j = i₀`.
* `hA11` (**Proposition A.11**, `‖P_a‖₂² ≤ 1/(16 |S_a| λ(A₀)²)`) is `sum_sq_condDist_le`, under
  its positivity, parameter and nonempty-slice assumptions. The paper derives it by Bayes' rule
  from the definition of `P_a` via `T'` (bounding `Pr[E | x̄ = z̄] ≤ α/16` using
  `1/k(z̄) ≤ α/16` on `S_a`, and `Pr[E] ≥ |S_a|/(|X̄| ℓ)` using `k(z̄) ≤ ℓ`), combined with
  `sum_sq_le_of_sum_eq_one`.
* The mean-zero operator bound (Proposition A.4) is `Gstep_l2sq_le_of_sum_eq_zero`.

`one_quarter_le_sum_compl_Gstep_condDist` combines these instances into Equation (4) of
Appendix A.

## Main results

* `sum_sq_le_of_sum_eq_one`: `‖p‖₂² ≤ M` for any probability vector `p` with `p ≤ M` pointwise
  (the paper's `∑ pᵢ² ≤ ∑ pᵢ · max pᵢ = max pᵢ`).
* `sum_le_sqrt_card_mul_sum_sq`: Cauchy–Schwarz against the characteristic vector of a `Finset`,
  `∑_{z ∈ S} h z ≤ √(|S| · ∑_z (h z)²)`.
* `sum_sq_sub_inv_card_le`: for a probability vector `P`, the mean-zero part `P - U` satisfies
  `‖P - U‖₂² ≤ ‖P‖₂²`.
* `skewedMixing_sum_le`: **Proposition A.12**,
  `∑_{z ∈ S} (A0 P) z ≤ |S|/|V₀| + lam · √(|S| · ‖P‖₂²)`.
* `sum_le_three_quarters`, `one_quarter_le_sum_compl`: given Propositions A.10 and A.11 as
  hypotheses, `∑_{z ∈ S} (A0 P) z ≤ 3/4`; equivalently, when `A0` preserves total mass, at least
  a `1/4` fraction of the mass of `A0 P` lies outside `S`.
-/

namespace PCP.DinurReingold
section

noncomputable section

variable {V₀ : Type*} [Fintype V₀]

/-! ## The ℓ₂ norm on a finite index type

We use the plain formula `√(∑ (g z)²)` rather than `EuclideanSpace`; the operator-norm bound of
`PCP.DinurReingold.Aggregation.Markov` is stated with sums of squares as well. -/

/-- The (unnormalized) ℓ₂ norm of a real vector indexed by a finite type. -/
def l2Norm (g : V₀ → ℝ) : ℝ := Real.sqrt (∑ z, (g z) ^ 2)

theorem l2Norm_nonneg (g : V₀ → ℝ) : 0 ≤ l2Norm g := Real.sqrt_nonneg _

theorem l2Norm_sq (g : V₀ → ℝ) : (l2Norm g) ^ 2 = ∑ z, (g z) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Probability vectors: `‖p‖₂² ≤ ‖p‖_∞`

The paper's final observation before Proposition A.12: "for every vector `p⃗` with `∑ pᵢ = 1`,
`‖p⃗‖₂² = ∑ pᵢ² ≤ ∑ pᵢ · max pᵢ = max pᵢ = ‖p⃗‖_∞`". We state it against an arbitrary pointwise
upper bound `M` rather than the literal maximum, which is both more general and exactly the form
in which Proposition A.11's conclusion (`max_z̄ P_a(z̄) ≤ 1/(16 |S_a| λ²)`) gets used. -/

/-- For a probability vector `p` (nonnegative, summing to `1`) bounded pointwise by `M`, the
squared ℓ₂ norm is at most `M`. Taking `M = max_z p z` recovers `‖p‖₂² ≤ ‖p‖_∞`. -/
theorem sum_sq_le_of_sum_eq_one {p : V₀ → ℝ} {M : ℝ} (hp0 : ∀ z, 0 ≤ p z)
    (hp1 : ∑ z, p z = 1) (hM : ∀ z, p z ≤ M) :
    ∑ z, (p z) ^ 2 ≤ M := by
  calc ∑ z, (p z) ^ 2 = ∑ z, p z * p z := by simp [sq]
    _ ≤ ∑ z, p z * M :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM z) (hp0 z)
    _ = M := by rw [← Finset.sum_mul, hp1, one_mul]

/-! ## Two elementary steps of Proposition A.12's proof -/

/-- **Cauchy–Schwarz against a characteristic vector.** This is the paper's
`⟨χ_a, h⟩ ≤ ‖χ_a‖₂ · ‖h‖₂ = √|S_a| · ‖h‖₂`, in the equivalent form
`∑_{z ∈ S} h z ≤ √(|S| · ∑_z (h z)²)`. -/
theorem sum_le_sqrt_card_mul_sum_sq (S : Finset V₀) (h : V₀ → ℝ) :
    ∑ z ∈ S, h z ≤ Real.sqrt ((S.card : ℝ) * ∑ z, (h z) ^ 2) := by
  have hsub : ∑ z ∈ S, (h z) ^ 2 ≤ ∑ z, (h z) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have key : (∑ z ∈ S, h z) ^ 2 ≤ (S.card : ℝ) * ∑ z, (h z) ^ 2 :=
    le_trans sq_sum_le_card_mul_sum_sq
      (mul_le_mul_of_nonneg_left hsub (by positivity))
  calc ∑ z ∈ S, h z ≤ |∑ z ∈ S, h z| := le_abs_self _
    _ = Real.sqrt ((∑ z ∈ S, h z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((S.card : ℝ) * ∑ z, (h z) ^ 2) := Real.sqrt_le_sqrt key

/-- The index type is nonempty as soon as it carries a probability vector. -/
theorem card_pos_of_sum_eq_one {P : V₀ → ℝ} (hP1 : ∑ z, P z = 1) :
    (0 : ℝ) < (Fintype.card V₀ : ℝ) := by
  have hne : Nonempty V₀ := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    simp at hP1
  exact_mod_cast Fintype.card_pos

/-- **The Pythagoras step.** Writing `P = U + P^⊥` with `U` the uniform vector and
`P^⊥ = P - U`, the decomposition is orthogonal (`⟨P^⊥, U⟩ = 0`), whence `‖P^⊥‖₂ ≤ ‖P‖₂`. We prove
the squared form directly by expanding, which also exhibits the exact defect
`‖P‖₂² - ‖P^⊥‖₂² = 1/|V₀| = ‖U‖₂²`. -/
theorem sum_sq_sub_inv_card_le {P : V₀ → ℝ} (hP1 : ∑ z, P z = 1) :
    ∑ z, (P z - (Fintype.card V₀ : ℝ)⁻¹) ^ 2 ≤ ∑ z, (P z) ^ 2 := by
  have hN : (0 : ℝ) < (Fintype.card V₀ : ℝ) := card_pos_of_sum_eq_one hP1
  have hexp : ∀ z : V₀, (P z - (Fintype.card V₀ : ℝ)⁻¹) ^ 2
      = (P z) ^ 2 - 2 * (Fintype.card V₀ : ℝ)⁻¹ * P z + ((Fintype.card V₀ : ℝ)⁻¹) ^ 2 :=
    fun z => by ring
  rw [Finset.sum_congr rfl fun z _ => hexp z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hP1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel : (Fintype.card V₀ : ℝ) * ((Fintype.card V₀ : ℝ)⁻¹) ^ 2
      = (Fintype.card V₀ : ℝ)⁻¹ := by
    field_simp
  rw [hcancel]
  have : (0 : ℝ) ≤ (Fintype.card V₀ : ℝ)⁻¹ := by positivity
  linarith

/-! ## Proposition A.12: the skewed expander mixing lemma -/

/-- **Proposition A.12** (Dinur–Reingold, Appendix A; the *skewed* expander mixing lemma).

For a vector `P` on `V₀` with `∑ P = 1`, a `Finset S ⊆ V₀`, and an additive operator `A0` that
fixes the uniform vector and contracts mean-zero vectors by a factor `lam ≥ 0`,
`Pr[A0 P ∈ S] = ∑_{z ∈ S} (A0 P) z ≤ |S|/|V₀| + lam · √(|S| · ‖P‖₂²)`.

Hypotheses, and where they come from in the paper:

* `hadd`: additivity of `A0` (the transition operator is linear; only additivity is used).
* `hstat`: `A0 U = U`, the uniform distribution is stationary for `A0` (the chain of
  Definition A.3 is doubly stochastic).
* `hop`: `‖A0 g‖₂ ≤ lam · ‖g‖₂` for every mean-zero `g`, i.e. `lam` bounds the second largest
  eigenvalue of `A0` (Proposition A.4 computes it to be `α`).
* `hP1`: `∑ P = 1`. Nonnegativity of `P` is not needed here (it is used in
  `sum_sq_le_of_sum_eq_one`, through which Proposition A.11 enters). -/
theorem skewedMixing_sum_le {S : Finset V₀} {P : V₀ → ℝ} {lam : ℝ}
    {A0 : (V₀ → ℝ) → (V₀ → ℝ)} (hlam : 0 ≤ lam) (hP1 : ∑ z, P z = 1)
    (hadd : ∀ g h : V₀ → ℝ, A0 (g + h) = A0 g + A0 h)
    (hstat : A0 (fun _ => (Fintype.card V₀ : ℝ)⁻¹) = fun _ => (Fintype.card V₀ : ℝ)⁻¹)
    (hop : ∀ g : V₀ → ℝ, (∑ z, g z) = 0 → l2Norm (A0 g) ≤ lam * l2Norm g) :
    ∑ z ∈ S, A0 P z
      ≤ (S.card : ℝ) / (Fintype.card V₀ : ℝ) + lam * Real.sqrt ((S.card : ℝ) * ∑ z, (P z) ^ 2) := by
  have hN : (0 : ℝ) < (Fintype.card V₀ : ℝ) := card_pos_of_sum_eq_one hP1
  -- The orthogonal decomposition `P = U + Q`, `Q = P^⊥` mean-zero.
  obtain ⟨Q, hQdef⟩ : ∃ Q : V₀ → ℝ, Q = fun z => P z - (Fintype.card V₀ : ℝ)⁻¹ := ⟨_, rfl⟩
  have hPUQ : P = (fun _ => (Fintype.card V₀ : ℝ)⁻¹) + Q := by
    funext z; simp [hQdef]
  have hQ0 : ∑ z, Q z = 0 := by
    simp only [hQdef]
    rw [Finset.sum_sub_distrib, hP1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hN), sub_self]
  -- `A0 P = U + A0 Q`, pointwise.
  have hAP : ∀ z, A0 P z = (Fintype.card V₀ : ℝ)⁻¹ + A0 Q z := by
    intro z
    rw [hPUQ, hadd, hstat]
    rfl
  have hsplit : ∑ z ∈ S, A0 P z
      = (S.card : ℝ) / (Fintype.card V₀ : ℝ) + ∑ z ∈ S, A0 Q z := by
    rw [Finset.sum_congr rfl fun z _ => hAP z, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [div_eq_mul_inv]
  -- Cauchy–Schwarz on the mean-zero part.
  have h1 : ∑ z ∈ S, A0 Q z ≤ Real.sqrt ((S.card : ℝ) * ∑ z, (A0 Q z) ^ 2) :=
    sum_le_sqrt_card_mul_sum_sq S _
  -- The eigenvalue bound, squared.
  have h2 : ∑ z, (A0 Q z) ^ 2 ≤ lam ^ 2 * ∑ z, (Q z) ^ 2 := by
    have hb := hop Q hQ0
    have hsq : (l2Norm (A0 Q)) ^ 2 ≤ (lam * l2Norm Q) ^ 2 := by
      have := mul_self_le_mul_self (l2Norm_nonneg (A0 Q)) hb
      nlinarith [this]
    rw [l2Norm_sq, mul_pow, l2Norm_sq] at hsq
    exact hsq
  -- Pythagoras: `‖Q‖₂ ≤ ‖P‖₂`.
  have h3 : ∑ z, (Q z) ^ 2 ≤ ∑ z, (P z) ^ 2 := by
    simp only [hQdef]
    exact sum_sq_sub_inv_card_le hP1
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h4 : (S.card : ℝ) * ∑ z, (A0 Q z) ^ 2
      ≤ lam ^ 2 * ((S.card : ℝ) * ∑ z, (P z) ^ 2) := by
    calc (S.card : ℝ) * ∑ z, (A0 Q z) ^ 2
        ≤ (S.card : ℝ) * (lam ^ 2 * ∑ z, (Q z) ^ 2) := mul_le_mul_of_nonneg_left h2 hcard
      _ ≤ (S.card : ℝ) * (lam ^ 2 * ∑ z, (P z) ^ 2) := by
          have : lam ^ 2 * ∑ z, (Q z) ^ 2 ≤ lam ^ 2 * ∑ z, (P z) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg lam)
          exact mul_le_mul_of_nonneg_left this hcard
      _ = lam ^ 2 * ((S.card : ℝ) * ∑ z, (P z) ^ 2) := by ring
  have h5 : Real.sqrt ((S.card : ℝ) * ∑ z, (A0 Q z) ^ 2)
      ≤ lam * Real.sqrt ((S.card : ℝ) * ∑ z, (P z) ^ 2) := by
    refine le_trans (Real.sqrt_le_sqrt h4) ?_
    rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  rw [hsplit]
  linarith

/-! ## Combining Propositions A.10, A.11 and A.12

The paper's closing numeric estimate: `|S_a|/|V₀| ≤ 1/2` (A.10) and
`lam · √(|S_a| · ‖P_a‖₂²) ≤ lam · √(1/(16 lam²)) = 1/4` (A.11), so `Pr[A₀ P_a ∈ S_a] ≤ 3/4` and
at least a quarter of the mass leaves `S_a`. -/

/-- The `A.11 ⟹ 1/4` step in isolation: if `‖P‖₂² ≤ 1/(16 |S| lam²)` then
`lam · √(|S| · ‖P‖₂²) ≤ 1/4`. Note this holds for `S = ∅` as well, where the hypothesis degenerates
(in Lean `1/0 = 0`) to `‖P‖₂² ≤ 0` but the conclusion is trivially true. -/
theorem lam_mul_sqrt_le_quarter {S : Finset V₀} {P : V₀ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA11 : ∑ z, (P z) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * lam ^ 2)) :
    lam * Real.sqrt ((S.card : ℝ) * ∑ z, (P z) ^ 2) ≤ 1 / 4 := by
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  have hprod : (S.card : ℝ) * ∑ z, (P z) ^ 2 ≤ 1 / (16 * lam ^ 2) := by
    rcases eq_or_lt_of_le hcard with h0 | hpos
    · have hzero : ∑ z, (P z) ^ 2 ≤ 0 := by
        refine le_trans hA11 (le_of_eq ?_)
        rw [← h0]
        norm_num
      have hnn : (0 : ℝ) ≤ ∑ z, (P z) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : ∑ z, (P z) ^ 2 = 0 := le_antisymm hzero hnn
      rw [this, mul_zero]
      positivity
    · calc (S.card : ℝ) * ∑ z, (P z) ^ 2
          ≤ (S.card : ℝ) * (1 / (16 * (S.card : ℝ) * lam ^ 2)) :=
            mul_le_mul_of_nonneg_left hA11 hcard
        _ = 1 / (16 * lam ^ 2) := by
            field_simp
  have hsq : (1 : ℝ) / (16 * lam ^ 2) = (1 / (4 * lam)) ^ 2 := by
    field_simp
    ring
  have hstep : Real.sqrt ((S.card : ℝ) * ∑ z, (P z) ^ 2) ≤ 1 / (4 * lam) := by
    refine le_trans (Real.sqrt_le_sqrt hprod) ?_
    rw [hsq, Real.sqrt_sq (by positivity)]
  calc lam * Real.sqrt ((S.card : ℝ) * ∑ z, (P z) ^ 2) ≤ lam * (1 / (4 * lam)) :=
        mul_le_mul_of_nonneg_left hstep hlam.le
    _ = 1 / 4 := by field_simp

/-- **The estimate of Appendix A's Equation (4).** Given Propositions A.10 (`hA10`:
`|S|/|V₀| ≤ 1/2`) and A.11 (`hA11`: `‖P‖₂² ≤ 1/(16 |S| lam²)`) as hypotheses, Proposition A.12
(`skewedMixing_sum_le`) gives that one step of `A0` from `P` stays inside `S` with probability
at most `3/4`. -/
theorem sum_le_three_quarters {S : Finset V₀} {P : V₀ → ℝ} {lam : ℝ}
    {A0 : (V₀ → ℝ) → (V₀ → ℝ)} (hlam : 0 < lam) (hP1 : ∑ z, P z = 1)
    (hadd : ∀ g h : V₀ → ℝ, A0 (g + h) = A0 g + A0 h)
    (hstat : A0 (fun _ => (Fintype.card V₀ : ℝ)⁻¹) = fun _ => (Fintype.card V₀ : ℝ)⁻¹)
    (hop : ∀ g : V₀ → ℝ, (∑ z, g z) = 0 → l2Norm (A0 g) ≤ lam * l2Norm g)
    (hA10 : (S.card : ℝ) / (Fintype.card V₀ : ℝ) ≤ 1 / 2)
    (hA11 : ∑ z, (P z) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * lam ^ 2)) :
    ∑ z ∈ S, A0 P z ≤ 3 / 4 := by
  have h12 := skewedMixing_sum_le hlam.le hP1 hadd hstat hop (S := S)
  have h11 := lam_mul_sqrt_le_quarter (S := S) (P := P) hlam hA11
  linarith

/-- The complementary form used by Lemma A.9: at least a `1/4` fraction of the mass of `A0 P`
lies outside `S`. The extra hypothesis `htot` (`A0` preserves total mass, so `A0 P` again sums to
`1`) holds for the Markov chain of Definition A.3 because its transition matrix is stochastic. -/
theorem one_quarter_le_sum_compl [DecidableEq V₀] {S : Finset V₀} {P : V₀ → ℝ} {lam : ℝ}
    {A0 : (V₀ → ℝ) → (V₀ → ℝ)} (hlam : 0 < lam) (hP1 : ∑ z, P z = 1)
    (hadd : ∀ g h : V₀ → ℝ, A0 (g + h) = A0 g + A0 h)
    (hstat : A0 (fun _ => (Fintype.card V₀ : ℝ)⁻¹) = fun _ => (Fintype.card V₀ : ℝ)⁻¹)
    (hop : ∀ g : V₀ → ℝ, (∑ z, g z) = 0 → l2Norm (A0 g) ≤ lam * l2Norm g)
    (hA10 : (S.card : ℝ) / (Fintype.card V₀ : ℝ) ≤ 1 / 2)
    (hA11 : ∑ z, (P z) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * lam ^ 2))
    (htot : ∑ z, A0 P z = 1) :
    1 / 4 ≤ ∑ z ∈ Sᶜ, A0 P z := by
  classical
  have hsum : ∑ z ∈ S, A0 P z + ∑ z ∈ Sᶜ, A0 P z = 1 := by
    rw [← htot, ← Finset.sum_add_sum_compl S]
  have hle := sum_le_three_quarters hlam hP1 hadd hstat hop hA10 hA11
  linarith

end

end
end PCP.DinurReingold
