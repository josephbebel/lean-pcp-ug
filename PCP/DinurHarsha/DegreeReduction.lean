import PCP.DinurHarsha.Definitions

/-!
# Section 5.1 — Degree Reduction (Theorem 5.4)

This file formalises **Theorem 5.4** of Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*: every
Label-Cover instance with average right degree `D` and value at most `δ` can
be transformed into a right-`d`-regular instance with value at most `δ + λ`,
provided we have access to `[D_v, d, λ]`-expanders for each right vertex `v`.

The construction replaces each right vertex `v` with the vertices of an
expander `H_v = ([D_v], E'')`, with edges defined via the expander's
neighborhood function `Γ_{H_v}`.

The soundness proof uses the **expander mixing lemma**:

```
|E(X, Y) − d|X||Y|/N| ≤ λ · √(|X||Y|)
```

The mixing bound is a field of the `Expander` structure below (an expander is given
together with its mixing bound), and the soundness chain is proved on top of it.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {U V α₁ α₂ : Type*}

/-! ### Expander structure -/

/--
An `[N, d, λ]`-expander on a finite vertex type `W` (`N = |W|`), given by:
- a neighborhood function `Γ : W → Fin d → W` (`d`-regular);
- the expander mixing lemma property: for any two subsets `X, Y ⊆ W`,
  the number of pairs `(x, k)` with `x ∈ X` and `Γ x k ∈ Y` is within `λ √(|X||Y|)` of
  the expected count `d|X||Y|/N`.

The mixing bound is part of the data rather than derived from a spectral gap. Here `λ` is not
normalized by `d`.
-/
structure Expander (W : Type*) [Fintype W] [DecidableEq W] (d : ℕ) (lam : ℝ) where
  /-- The `k`-th neighbor of `w`. -/
  Γ : W → Fin d → W
  /-- **Expander mixing lemma** as a property of the expander structure:
  the count of `(x, k)` pairs with `x ∈ X` and `Γ x k ∈ Y` is approximated
  by `d · |X| · |Y| / |W|` with error at most `λ · √(|X|·|Y|)`. -/
  mixing :
    ∀ X Y : Finset W,
      |(((X ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : W × Fin d => Γ p.1 p.2 ∈ Y)).card : ℝ) -
          (d : ℝ) * X.card * Y.card / Fintype.card W| ≤
      lam * Real.sqrt (X.card * Y.card)

/-! ### The degree-reduced Label-Cover instance -/

/--
**Degree reduction** at the right side.

For each right vertex `v ∈ V`, we are given an expander `H_v` on a vertex
type `Wv v`. Each `v` is "blown up" into the vertex set `Wv v`, yielding a
new right vertex type `Σ v, Wv v` (the disjoint union).

The new graph has edges defined by: the `k`-th neighbor in `G'` of `(v, i)`
is the `j`-th neighbor of `v` in the original `G`, where `j` is the `k`-th
neighbor of `i` in `H_v`.

This is a sigma-typed reformulation of the paper's `[D_v]`-cloud
construction.
-/
def degreeReduce
    [DecidableEq U] [Fintype V] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    -- The neighborhood map `Γ_G(v, ·)` from the right vertex `v` to its
    -- left neighbors. We supply this as data because `Games.LabelCover.edges`
    -- only gives us the edge multiset.
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v)) :
    LabelCover U (Σ v, Wv v) α₁ α₂ where
  edges := by
    classical
    -- Edges: (u, (v, i)) such that there exists k : Fin d with
    -- `rightNeighbor v (expanders v i k) = u`.
    -- Equivalently, image of (Σ v, Wv v × Fin d) under
    -- ((v, i, k) ↦ (rightNeighbor v (expanders v i k), (v, i))).
    exact (Finset.univ : Finset ((Σ v, Wv v) × Fin d)).image
      (fun p => (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1))
  proj := fun p α₀ => I.proj (p.1, p.2.1) α₀
  -- Inherit `validLeftLabel` from the input: degree reduction keeps U and α₁.
  validLeftLabel := I.validLeftLabel

/-! ### Completeness — value 1 is preserved -/

/-- If `(L₁, L₂)` satisfies every edge of `I`, the labeling
`(L₁, fun (v, i) => L₂ v)` satisfies every edge of `degreeReduce I …`. -/
theorem degreeReduce_complete
    [DecidableEq U] [Fintype V] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L : Labeling U V α₁ α₂)
    (h_rightNeighbor : ∀ v (j : Fin (rightDegree v)),
        (rightNeighbor v j, v) ∈ I.edges)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    ∀ e' ∈ (degreeReduce I rightDegree rightNeighbor expanders).edges,
      (degreeReduce I rightDegree rightNeighbor expanders).SatisfiesEdge
        (L.1, fun (vi : Σ v, Wv v) => L.2 vi.1) e' := by
  classical
  intro e' he'
  unfold degreeReduce at he' ⊢
  rcases Finset.mem_image.mp he' with ⟨⟨⟨v, i⟩, k⟩, _, rfl⟩
  show I.proj _ (L.1 _) = L.2 _
  -- the edge `(rightNeighbor v (expanders v i k), v)` lies in `I.edges`
  exact hL _ (h_rightNeighbor v (expanders v i k))

/-! ### Helpers for the soundness analysis -/
/-- **Cauchy–Schwarz for `Σ √(a i · b i)`** (auxiliary for Theorem 5.4).
For nonneg `a`, `b`: `Σ_i √(a i · b i) ≤ √(Σ_i a i) · √(Σ_i b i)`. -/
theorem sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  classical
  -- `(∑ √(a·b))² ≤ (∑ a) · (∑ b)` by Cauchy–Schwarz for `√a`, `√b`; then take square roots.
  have h_sum_a_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have h_sum_b_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  have h_lhs_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have h_rhs_nn : 0 ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [show Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) =
        Real.sqrt ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) from
      (Real.sqrt_mul h_sum_a_nn _).symm]
  rw [← Real.sqrt_sq h_lhs_nn]
  apply Real.sqrt_le_sqrt
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  have h_sqa : ∀ i ∈ s, (Real.sqrt (a i)) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
  have h_sqb : ∀ i ∈ s, (Real.sqrt (b i)) ^ 2 = b i := fun i hi => Real.sq_sqrt (hb i hi)
  rw [Finset.sum_congr rfl h_sqa, Finset.sum_congr rfl h_sqb] at h_cs
  have h_combine : (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) =
      ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_congr rfl (fun i hi => (Real.sqrt_mul (ha i hi) _).symm)
  rw [h_combine] at h_cs
  exact h_cs

variable {U V α₁ α₂ : Type*}

/-- The block `X_{v,σ} = {i ∈ Wv v : L₂'(v, i) = σ}` of the cloud of `v` on which the right
labeling `L₂'` takes the value `σ`. -/
noncomputable def Xvs
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)] [DecidableEq α₂]
    (L₂' : (Σ v, Wv v) → α₂) (v : V) (σ : α₂) : Finset (Wv v) :=
  (Finset.univ : Finset (Wv v)).filter (fun i => L₂' ⟨v, i⟩ = σ)

/-- `Xvs` partitions `Wv v` over `σ : α₂`: `Σ_σ |X_{v,σ}| = |Wv v|`. -/
theorem sum_Xvs_card
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    [DecidableEq α₂] [Fintype α₂]
    (L₂' : (Σ v, Wv v) → α₂) (v : V) :
    (∑ σ : α₂, ((Xvs L₂' v σ).card : ℝ)) = Fintype.card (Wv v) := by
  classical
  rw [← Nat.cast_sum]
  congr 1
  unfold Xvs
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun i : Wv v => L₂' ⟨v, i⟩)
        (t := (Finset.univ : Finset α₂))]
  · rfl
  · intros i _; exact Finset.mem_univ _

/-- `Xvs` has nonnegative cardinality (as a real number). -/
theorem Xvs_card_nonneg
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    [DecidableEq α₂]
    (L₂' : (Σ v, Wv v) → α₂) (v : V) (σ : α₂) :
    (0 : ℝ) ≤ (Xvs L₂' v σ).card := Nat.cast_nonneg _

/-- The block `Y_{v,σ} = {j : Fin (rightDegree v) : proj_{(u_j, v)}(L₁'(u_j)) = σ}`, where
`u_j = rightNeighbor v j`: the neighbours of `v` whose left label projects to `σ`. -/
noncomputable def Yvs
    [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (L₁' : U → α₁) (v : V) (σ : α₂) : Finset (Fin (rightDegree v)) := by
  classical
  exact (Finset.univ : Finset (Fin (rightDegree v))).filter
    (fun j => I.proj (rightNeighbor v j, v) (L₁' (rightNeighbor v j)) = σ)

/-- `Yvs` partitions `Fin (rightDegree v)` over `σ : α₂`. -/
theorem sum_Yvs_card
    [DecidableEq α₂] [Fintype α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (L₁' : U → α₁) (v : V) :
    (∑ σ : α₂, ((Yvs I rightDegree rightNeighbor L₁' v σ).card : ℝ)) = rightDegree v := by
  classical
  rw [← Nat.cast_sum]
  congr 1
  show (∑ σ : α₂, (Yvs I rightDegree rightNeighbor L₁' v σ).card) = rightDegree v
  unfold Yvs
  rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun j : Fin (rightDegree v) =>
          I.proj (rightNeighbor v j, v) (L₁' (rightNeighbor v j)))
        (t := (Finset.univ : Finset α₂))]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intros j _; exact Finset.mem_univ _

/-- `Yvs` has nonnegative cardinality (as a real number). -/
theorem Yvs_card_nonneg
    [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (L₁' : U → α₁) (v : V) (σ : α₂) :
    (0 : ℝ) ≤ (Yvs I rightDegree rightNeighbor L₁' v σ).card := Nat.cast_nonneg _

/-- **Cauchy–Schwarz bound for the `X`, `Y` partitions:**
`Σ_σ √(|X_{v,σ}|·|Y_{v,σ}|) ≤ |Wv v|`, provided `|Wv v| = rightDegree v`, so that both
partitions are of sets of the same size. -/
theorem sum_sqrt_X_Y_le
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    [DecidableEq α₂] [Fintype α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (L₁' : U → α₁) (L₂' : (Σ v, Wv v) → α₂) (v : V)
    (h_card : Fintype.card (Wv v) = rightDegree v) :
    (∑ σ : α₂,
      Real.sqrt ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁' v σ).card)) ≤
      Fintype.card (Wv v) := by
  classical
  have h_X_nn : ∀ σ ∈ (Finset.univ : Finset α₂), (0 : ℝ) ≤ (Xvs L₂' v σ).card :=
    fun σ _ => Xvs_card_nonneg L₂' v σ
  have h_Y_nn : ∀ σ ∈ (Finset.univ : Finset α₂),
      (0 : ℝ) ≤ (Yvs I rightDegree rightNeighbor L₁' v σ).card :=
    fun σ _ => Yvs_card_nonneg I rightDegree rightNeighbor L₁' v σ
  have h_cs := sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum
    (Finset.univ : Finset α₂)
    (fun σ => (Xvs L₂' v σ).card)
    (fun σ => (Yvs I rightDegree rightNeighbor L₁' v σ).card) h_X_nn h_Y_nn
  rw [sum_Xvs_card L₂' v, sum_Yvs_card I rightDegree rightNeighbor L₁' v] at h_cs
  -- `|Wv v| = rightDegree v`, so `√|Wv v| · √(rightDegree v) = rightDegree v`
  rw [h_card] at h_cs
  have h_card_nn : (0 : ℝ) ≤ (rightDegree v : ℝ) := Nat.cast_nonneg _
  have h_sqrt_sq : Real.sqrt (rightDegree v : ℝ) * Real.sqrt (rightDegree v : ℝ) =
      (rightDegree v : ℝ) := Real.mul_self_sqrt h_card_nn
  rw [h_sqrt_sq] at h_cs
  rw [h_card]
  exact h_cs

/-! The full soundness chain (per the paper):
1. Express `satFrac` via `X_{v,σ}` and `Y_{v,σ}` (the analogous f-induced partition).
2. Apply the expander mixing lemma to bound
   `|E(X_{v,σ}, Y_{v,σ}) - d|X_{v,σ}||Y_{v,σ}|/|Wv v|| ≤ λ √(|X_{v,σ}||Y_{v,σ}|)`.
3. Apply Cauchy–Schwarz to bound `∑_σ √(|X_{v,σ}||Y_{v,σ}|) ≤ |Wv v|`.
4. Compare to the "randomized" satFrac of `I` (sample `i ∈ Wv v` uniformly,
   set `π₂(v) := L₂'(v, i)`).
-/

/-! ### Theorem 5.4 — Soundness statement

The proof uses the expander mixing lemma to bound the discrepancy between
the "L₂'-induced" edge fraction on `degreeReduce I` and the analogous fraction
obtained by sampling `i ∈ Wv v` uniformly and looking at `L₂'(v, i)`.

For each right vertex `v` and each `σ ∈ α₂`, define:

- `X_{v,σ} := {i ∈ Wv v : L₂'(v, i) = σ}` (the L₂'-partition).
- `Y_{v,σ} := {i ∈ Wv v : f_{(rightNeighbor v i, v)}(L₁'(rightNeighbor v i)) = σ}`
  (the f-induced partition).

Then:
- The fraction of edges in `degreeReduce I` satisfied by `(L₁', L₂')` is
  `(1/|E'|) · ∑_v ∑_σ |E(X_{v,σ}, Y_{v,σ})|`
  where `E(X, Y)` counts `(i, k)` with `i ∈ X` and `Γ_{Hv} i k ∈ Y`.
- The randomized labeling `(L₁', fun v => L₂'(v, random i))` for `I`
  achieves value at least
  `(1/|E'|) · ∑_v ∑_σ |X_{v,σ}| · |Y_{v,σ}| · d / |Wv v|`.
- The expander mixing lemma bounds the difference between these two by
  `λ` (after Cauchy-Schwarz).

Hence `value(degreeReduce I) > δ + λ` implies `value(I) > δ`.
-/

/-- **Sub-lemma A.1:** the filtered-image cardinality equals the filtered
pre-image cardinality, via injectivity. -/
theorem degreeReduce_satFiltered_card_eq
    [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq α₂] [Fintype U]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (h_inj : Function.Injective
      (fun p : (Σ v, Wv v) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1))) :
    ((degreeReduce I rightDegree rightNeighbor expanders).edges.filter
        ((degreeReduce I rightDegree rightNeighbor expanders).SatisfiesEdge (L₁, L₂'))).card =
    ((Finset.univ : Finset ((Σ v, Wv v) × Fin d)).filter
      (fun p : (Σ v, Wv v) × Fin d =>
        I.proj (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1.1)
          (L₁ (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2))) = L₂' p.1)).card := by
  classical
  unfold degreeReduce LabelCover.SatisfiesEdge
  rw [Finset.filter_image, Finset.card_image_of_injective _ h_inj]

/-- **Sub-lemma A.2:** the per-`(v, i, k)` indicator can be regrouped by `σ`.
For any `i, k, σ`: the condition holds for `σ` iff `i ∈ X_{v,σ}` and
`expanders v i k ∈ Y_{v,σ}`. -/
theorem sat_indicator_eq_X_Y_indicator
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (v : V) (i : Wv v) (k : Fin d) (σ : α₂) :
    (L₂' ⟨v, i⟩ = σ ∧
      I.proj (rightNeighbor v (expanders v i k), v)
        (L₁ (rightNeighbor v (expanders v i k))) = σ) ↔
    (i ∈ Xvs L₂' v σ ∧ expanders v i k ∈ Yvs I rightDegree rightNeighbor L₁ v σ) := by
  unfold Xvs Yvs
  simp [Finset.mem_filter]

/-- **Sub-lemma A.3:** for each `v`, sum over `σ` of the indicator
`[L₂'(v, i) = σ ∧ projection(v, expanders v i k) = σ]` equals the
satFrac indicator for `(v, i, k)`. -/
theorem sum_sigma_sat_indicator
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂] [Fintype α₂]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (v : V) (i : Wv v) (k : Fin d) :
    (∑ σ : α₂, (if L₂' ⟨v, i⟩ = σ ∧
        I.proj (rightNeighbor v (expanders v i k), v)
          (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) =
    (if I.proj (rightNeighbor v (expanders v i k), v)
        (L₁ (rightNeighbor v (expanders v i k))) = L₂' ⟨v, i⟩ then (1 : ℝ) else 0) := by
  classical
  -- only `σ = L₂'(v, i)` contributes
  rw [Finset.sum_eq_single (L₂' ⟨v, i⟩)]
  · -- `σ = L₂'(v, i)`
    by_cases h : I.proj (rightNeighbor v (expanders v i k), v)
        (L₁ (rightNeighbor v (expanders v i k))) = L₂' ⟨v, i⟩
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun ⟨_, h'⟩ => h h'), ite_eq_right h]
  · -- `σ ≠ L₂'(v, i)`: the indicator is 0
    intros σ _ hne
    rw [ite_eq_right]
    intro ⟨h_eq, _⟩
    exact hne h_eq.symm
  · -- `L₂'(v, i) ∈ univ`
    intros h_notin
    exact absurd (Finset.mem_univ _) h_notin

/-- **Sub-lemma A.4:** the `(v, σ)`-block count expressed via `Xvs`, `Yvs`. -/
theorem per_v_sigma_count_eq_X_Y
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (v : V) (σ : α₂) :
    (∑ i : Wv v, ∑ k : Fin d,
      (if i ∈ Xvs L₂' v σ ∧ expanders v i k ∈ Yvs I rightDegree rightNeighbor L₁ v σ
        then (1 : ℝ) else 0)) =
    (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
      (fun p : Wv v × Fin d =>
        expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ) := by
  classical
  rw [← Finset.sum_product']
  rw [Finset.sum_boole]
  -- the two filtered sets are equal
  norm_cast
  apply Finset.card_bij (fun (p : Wv v × Fin d) _ => p)
  · -- maps into the target
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product]
    rw [Finset.mem_filter] at hp
    refine ⟨⟨hp.2.1, Finset.mem_univ _⟩, hp.2.2⟩
  · -- injective
    intros _ _ _ _ heq; exact heq
  · -- surjective
    intros p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨p, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.1, hp.2⟩

/-- **Soundness sub-claim A:** decomposition of `satFrac (degreeReduce I)`
into per-`(v, σ)` blocks `E(X_{v,σ}, Y_{v,σ})`.

For `Wv v = Fin (rightDegree v)` (paper case), the satisfied-edge count is
`Σ_v Σ_σ |E(X_{v,σ}, Y_{v,σ})|` where `E(X, Y) := #{(i, k) : i ∈ X, expanders v i k ∈ Y}`. -/
theorem satFrac_degreeReduce_eq_via_X_Y
    [DecidableEq U] [Fintype V] [DecidableEq V]
    [DecidableEq α₂] [Fintype α₂] [Fintype U]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (h_edges_pos : 0 < (degreeReduce I rightDegree rightNeighbor expanders).edges.card)
    (h_inj : Function.Injective
      (fun p : (Σ v, Wv v) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1))) :
    (degreeReduce I rightDegree rightNeighbor expanders).satFrac (L₁, L₂') =
      (∑ v : V, ∑ σ : α₂,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Wv v × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) /
        (degreeReduce I rightDegree rightNeighbor expanders).edges.card := by
  classical
  unfold LabelCover.satFrac
  rw [ite_eq_right h_edges_pos.ne']
  congr 1
  -- # satisfied edges = # preimages satisfying the condition (A.1)
  rw [degreeReduce_satFiltered_card_eq I rightDegree rightNeighbor expanders L₁ L₂' h_inj]
  rw [Finset.card_filter]
  push_cast
  -- `∑_p = ∑_{(vi, k)}`
  rw [show (Finset.univ : Finset ((Σ v, Wv v) × Fin d)) =
        (Finset.univ : Finset (Σ v, Wv v)) ×ˢ
          (Finset.univ : Finset (Fin d)) from (Finset.univ_product_univ).symm]
  rw [Finset.sum_product]
  -- `∑_{vi} ∑_k = ∑_v ∑_i ∑_k`
  rw [show ((Finset.univ : Finset (Σ v, Wv v)) =
        (Finset.univ : Finset V).sigma
          (fun v => (Finset.univ : Finset (Wv v)))) from by
      ext ⟨v, i⟩; simp]
  rw [Finset.sum_sigma]
  -- each indicator as a sum over `σ` (A.3)
  rw [show (∑ v : V, ∑ i : Wv v, ∑ k : Fin d,
        (if I.proj (rightNeighbor v (expanders v i k), v)
            (L₁ (rightNeighbor v (expanders v i k))) = L₂' ⟨v, i⟩ then (1 : ℝ) else 0)) =
      (∑ v : V, ∑ i : Wv v, ∑ k : Fin d,
        ∑ σ : α₂,
          (if L₂' ⟨v, i⟩ = σ ∧
              I.proj (rightNeighbor v (expanders v i k), v)
              (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) from by
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (sum_sigma_sat_indicator I rightDegree rightNeighbor expanders L₁ L₂' v i k).symm]
  -- move `σ` outermost: `∑_i ∑_k ∑_σ = ∑_σ ∑_i ∑_k`
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show (∑ i : Wv v, ∑ k : Fin d, ∑ σ : α₂,
        (if L₂' ⟨v, i⟩ = σ ∧
            I.proj (rightNeighbor v (expanders v i k), v)
            (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) =
      (∑ σ : α₂, ∑ i : Wv v, ∑ k : Fin d,
        (if L₂' ⟨v, i⟩ = σ ∧
            I.proj (rightNeighbor v (expanders v i k), v)
            (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) from by
    rw [show (∑ i : Wv v, ∑ k : Fin d, ∑ σ : α₂,
          (if L₂' ⟨v, i⟩ = σ ∧
              I.proj (rightNeighbor v (expanders v i k), v)
              (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) =
        (∑ i : Wv v, ∑ σ : α₂, ∑ k : Fin d,
          (if L₂' ⟨v, i⟩ = σ ∧
              I.proj (rightNeighbor v (expanders v i k), v)
              (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) from by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    exact Finset.sum_comm]
  -- regroup each `(v, σ)` block (A.2)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (∑ i : Wv v, ∑ k : Fin d,
        (if L₂' ⟨v, i⟩ = σ ∧
            I.proj (rightNeighbor v (expanders v i k), v)
            (L₁ (rightNeighbor v (expanders v i k))) = σ then (1 : ℝ) else 0)) =
      (∑ i : Wv v, ∑ k : Fin d,
        (if i ∈ Xvs L₂' v σ ∧ expanders v i k ∈ Yvs I rightDegree rightNeighbor L₁ v σ
          then (1 : ℝ) else 0)) from by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : L₂' ⟨v, i⟩ = σ ∧
        I.proj (rightNeighbor v (expanders v i k), v)
          (L₁ (rightNeighbor v (expanders v i k))) = σ
    · rw [ite_eq_left h]
      rw [ite_eq_left ((sat_indicator_eq_X_Y_indicator I rightDegree rightNeighbor expanders L₁ L₂' v i k σ).mp h)]
    · rw [ite_eq_right h]
      rw [ite_eq_right (fun hX => h ((sat_indicator_eq_X_Y_indicator I rightDegree rightNeighbor expanders L₁ L₂' v i k σ).mpr hX))]]
  -- the block count via `Xvs`, `Yvs` (A.4)
  exact per_v_sigma_count_eq_X_Y I rightDegree rightNeighbor expanders L₁ L₂' v σ

/-- **Soundness sub-claim B:** per-`(v, σ)` EML bound. -/
theorem E_X_Y_le_via_EML
    [Fintype V] [DecidableEq V]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ} {lam : ℝ}
    (expanders : ∀ v, Fin (rightDegree v) → Fin d → Fin (rightDegree v))
    (hExpanders : ∀ v, Expander (Fin (rightDegree v)) d lam)
    [DecidableEq α₂]
    (L₁ : U → α₁) (L₂' : (Σ v, Fin (rightDegree v)) → α₂)
    (v : V) (σ : α₂)
    (h_Γ : ∀ v i k, (hExpanders v).Γ i k = expanders v i k) :
    ((((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Fin (rightDegree v) × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
        / Fintype.card (Fin (rightDegree v)) +
      lam * Real.sqrt ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card) := by
  classical
  -- expander mixing for `X = Xvs`, `Y = Yvs`
  have h := (hExpanders v).mixing (Xvs L₂' v σ) (Yvs I rightDegree rightNeighbor L₁ v σ)
  have h_le := abs_le.mp h
  -- the neighbor predicate in the count is the expander's `Γ`
  have h_filter_eq :
      (Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Fin (rightDegree v) × Fin d =>
          (hExpanders v).Γ p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ) =
      (Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Fin (rightDegree v) × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ) := by
    apply Finset.filter_congr
    intro p _
    rw [h_Γ v p.1 p.2]
  rw [h_filter_eq] at h_le
  rw [Fintype.card_fin] at h_le
  have h_card_fin : (Fintype.card (Fin (rightDegree v)) : ℝ) = rightDegree v := by
    rw [Fintype.card_fin]
  rw [h_card_fin]
  linarith [h_le.2]

/-- **Soundness sub-claim B (general Wv):** per-`(v, σ)` EML bound, with a
supplied equivalence `Wv v ≃ Fin (rightDegree v)` that intertwines the supplied
`expanders` function with the `Expander`'s adjacency `Γ`. -/
theorem E_X_Y_le_via_EML_general
    [Fintype V] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ} {lam : ℝ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (hExpanders : ∀ v, Expander (Wv v) d lam)
    [DecidableEq α₂]
    (L₁ : U → α₁) (L₂' : (Σ v, Wv v) → α₂)
    (v : V) (σ : α₂)
    (h_equiv : Wv v ≃ Fin (rightDegree v))
    (h_compat : ∀ i k, expanders v i k = h_equiv ((hExpanders v).Γ i k)) :
    ((((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Wv v × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
        / (rightDegree v : ℝ) +
      lam * Real.sqrt ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card) := by
  classical
  -- pull `Yvs` back to `Wv v` along `h_equiv`
  set Y' : Finset (Wv v) :=
    (Yvs I rightDegree rightNeighbor L₁ v σ).image h_equiv.symm with hY'_def
  -- `expanders v i k ∈ Yvs ↔ Γ i k ∈ Y'`
  have h_pred_eq : ∀ (i : Wv v) (k : Fin d),
      (expanders v i k ∈ Yvs I rightDegree rightNeighbor L₁ v σ) ↔
        ((hExpanders v).Γ i k ∈ Y') := by
    intros i k
    rw [h_compat i k]
    refine ⟨?_, ?_⟩
    · intro h
      rw [hY'_def, Finset.mem_image]
      exact ⟨h_equiv ((hExpanders v).Γ i k), h, h_equiv.symm_apply_apply _⟩
    · intro h
      rw [hY'_def, Finset.mem_image] at h
      obtain ⟨y, hy_mem, hy_eq⟩ := h
      have h_apply : h_equiv ((hExpanders v).Γ i k) = y := by
        rw [← hy_eq, h_equiv.apply_symm_apply]
      rw [h_apply]
      exact hy_mem
  have h_filter_eq :
      (Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Wv v × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ) =
      (Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Wv v × Fin d =>
          (hExpanders v).Γ p.1 p.2 ∈ Y') := by
    apply Finset.filter_congr
    intros p _
    exact h_pred_eq p.1 p.2
  rw [h_filter_eq]
  -- expander mixing for `(Xvs, Y')`
  have h := (hExpanders v).mixing (Xvs L₂' v σ) Y'
  have h_le := abs_le.mp h
  have h_Y'_card : (Y'.card : ℝ) = (Yvs I rightDegree rightNeighbor L₁ v σ).card := by
    rw [hY'_def]
    rw [Finset.card_image_of_injective _ h_equiv.symm.injective]
  have h_Wv_card : (Fintype.card (Wv v) : ℝ) = (rightDegree v : ℝ) := by
    rw [Fintype.card_congr h_equiv, Fintype.card_fin]
  rw [h_Y'_card, h_Wv_card] at h_le
  linarith [h_le.2]

/-! ### Helpers for the random labeling argument -/

/-- The "edge bijection" hypothesis: `rightNeighbor v` is a bijection from
`Fin (rightDegree v)` to `{u : U | (u, v) ∈ I.edges}`. This means rightDegree
correctly counts neighbors and rightNeighbor enumerates them without duplicates. -/
structure rightNeighborBij {U V α₁ α₂ : Type*}
    (I : LabelCover U V α₁ α₂) (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U) : Prop where
  /-- Each `rightNeighbor v j` gives a valid edge `(u, v) ∈ I.edges`. -/
  edge_mem : ∀ v (j : Fin (rightDegree v)), (rightNeighbor v j, v) ∈ I.edges
  /-- `rightNeighbor v` is injective: distinct `j`s give distinct `u`s. -/
  injective : ∀ v, Function.Injective (rightNeighbor v)
  /-- `rightNeighbor v` is surjective onto the neighbors of `v`. -/
  surjective : ∀ v (u : U), (u, v) ∈ I.edges → ∃ j, rightNeighbor v j = u

/-- **Sub-lemma C.1:** the sum over edges `(u, v) ∈ I.edges` of `f (u, v)`
equals the sum over `(v, j)` indexing of `f (rightNeighbor v j, v)`,
when `rightNeighbor` is a bijection.

The proof groups edges by their right vertex `v` (using `sum_fiberwise`),
then for each `v` uses the bijection between `I.edges.filter (e.2 = v)` and
`Fin (rightDegree v)` (via `rightNeighbor v`). -/
theorem sum_edges_eq_sum_v_j
    [DecidableEq U] [DecidableEq V] [Fintype V]
    {β : Type*} [AddCommMonoid β]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (h_bij : rightNeighborBij I rightDegree rightNeighbor)
    (f : U × V → β) :
    (∑ e ∈ I.edges, f e) =
      ∑ v : V, ∑ j : Fin (rightDegree v), f (rightNeighbor v j, v) := by
  classical
  -- group the edges by their right vertex
  have h_fib :
      (∑ e ∈ I.edges, f e) =
      ∑ v : V, ∑ e ∈ I.edges.filter (fun e' => e'.2 = v), f e := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intros e _; exact Finset.mem_univ _
  rw [h_fib]
  -- for each `v`, `j ↦ (rightNeighbor v j, v)` is a bijection onto the edges at `v`
  refine Finset.sum_congr rfl fun v _ => ?_
  symm
  refine Finset.sum_bij
    (fun (j : Fin (rightDegree v)) (_ : j ∈ Finset.univ) => (rightNeighbor v j, v)) ?_ ?_ ?_ ?_
  · -- mem
    intros j _
    rw [Finset.mem_filter]
    exact ⟨h_bij.edge_mem v j, rfl⟩
  · -- inj
    intros j₁ _ j₂ _ heq
    have h : rightNeighbor v j₁ = rightNeighbor v j₂ :=
      (Prod.mk.injEq _ _ _ _).mp heq |>.1
    exact h_bij.injective v h
  · -- surj
    intros e he
    rcases Finset.mem_filter.mp he with ⟨h_edges, h_e2⟩
    have h_edge_uv : (e.1, v) ∈ I.edges := by rw [← h_e2]; exact h_edges
    rcases h_bij.surjective v e.1 h_edge_uv with ⟨j, h_j⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    show (rightNeighbor v j, v) = e
    rw [h_j]
    ext
    · rfl
    · exact h_e2.symm
  · -- compat
    intros j _; rfl

/-- **Construction injectivity from "simple" expanders.** Given the
neighborhood bijection `h_bij` and a "simple" expander assumption
`h_simple` (each `expanders v i` is injective in `k`), the construction
map `(v, i, k) ↦ (rightNeighbor v (expanders v i k), (v, i))` is injective.
This matches the paper's implicit assumption that Ramanujan-graph expanders
are simple, making `|E'| = |E| · d` an automatic consequence. -/
theorem degreeReduce_inj_of_simple
    [DecidableEq U] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (h_bij : rightNeighborBij I rightDegree rightNeighbor)
    (h_simple : ∀ v i, Function.Injective (expanders v i)) :
    Function.Injective
      (fun p : (Σ v, Wv v) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1)) := by
  intro p₁ p₂ h_eq
  have h_right : p₁.1 = p₂.1 := (Prod.mk.injEq _ _ _ _).mp h_eq |>.2
  have h_left : rightNeighbor p₁.1.1 (expanders p₁.1.1 p₁.1.2 p₁.2) =
                rightNeighbor p₂.1.1 (expanders p₂.1.1 p₂.1.2 p₂.2) :=
    (Prod.mk.injEq _ _ _ _).mp h_eq |>.1
  cases p₁ with
  | mk pf₁ k₁ =>
    cases p₂ with
    | mk pf₂ k₂ =>
      simp at h_right
      obtain ⟨v, i₁⟩ := pf₁
      obtain ⟨v₂, i₂⟩ := pf₂
      cases h_right
      have h_inner : expanders v i₁ k₁ = expanders v i₁ k₂ :=
        h_bij.injective v h_left
      have h_k : k₁ = k₂ := h_simple v i₁ h_inner
      rw [h_k]

/-- **Corollary of C.1:** when `rightNeighbor` is a bijection (`h_bij`), the
total number of edges equals the sum of right-degrees. This is the paper's
"`|V'| = D|V| = |E|`" observation, derived automatically from the bijection. -/
theorem card_edges_eq_sum_rightDegree
    [DecidableEq U] [DecidableEq V] [Fintype V]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (h_bij : rightNeighborBij I rightDegree rightNeighbor) :
    (I.edges.card : ℝ) = ∑ v : V, (rightDegree v : ℝ) := by
  classical
  have h := sum_edges_eq_sum_v_j (β := ℕ) I rightDegree rightNeighbor h_bij
    (fun _ => 1)
  have h_lhs : (∑ e ∈ I.edges, (1 : ℕ)) = I.edges.card := by
    simp
  have h_rhs : ∀ v : V, (∑ _j : Fin (rightDegree v), (1 : ℕ)) = rightDegree v := by
    intro v
    simp
  rw [h_lhs] at h
  rw [show (∑ v : V, ∑ _j : Fin (rightDegree v), (1 : ℕ)) =
        ∑ v : V, rightDegree v from
      Finset.sum_congr rfl fun v _ => h_rhs v] at h
  exact_mod_cast h

/-! ### Helpers for the C random-labeling argument -/

/-- **Sub-lemma C.2:** for each fixed `(u, v) ∈ I.edges`, the sum over
i : ∀ w, Fin (rightDegree w) of the indicator `L₂' ⟨v, i v⟩ = σ_{u,v}`
equals `|X_{v, σ_{u,v}}|` (because only the `v` coordinate of `i` matters). -/
theorem sum_i_indicator_eq_X_card
    [Fintype V] [DecidableEq V] [Fintype α₂] [DecidableEq α₂]
    (rightDegree : V → ℕ)
    (L₂' : (Σ v, Fin (rightDegree v)) → α₂)
    (v : V) (σ : α₂) :
    (∑ i ∈ (Finset.univ : Finset (∀ v, Fin (rightDegree v))),
      (if L₂' ⟨v, i v⟩ = σ then (1 : ℝ) else 0)) =
    ((Xvs L₂' v σ).card : ℝ) *
      (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) := by
  classical
  set e : (∀ w, Fin (rightDegree w)) ≃
      Fin (rightDegree v) × ((j : {w : V // w ≠ v}) → Fin (rightDegree j.val)) :=
    Equiv.piSplitAt v (fun w => Fin (rightDegree w)) with he_def
  have h_sum_eq :
      (∑ i ∈ (Finset.univ : Finset (∀ w, Fin (rightDegree w))),
        (if L₂' ⟨v, i v⟩ = σ then (1 : ℝ) else 0)) =
      (∑ p : Fin (rightDegree v) × ((j : {w : V // w ≠ v}) → Fin (rightDegree j.val)),
        (if L₂' ⟨v, p.1⟩ = σ then (1 : ℝ) else 0)) :=
    Equiv.sum_comp e
      (fun p : Fin (rightDegree v) ×
        ((j : {w : V // w ≠ v}) → Fin (rightDegree j.val)) =>
        (if L₂' ⟨v, p.1⟩ = σ then (1 : ℝ) else 0))
  rw [h_sum_eq]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have h_inner_eq : ∀ x : Fin (rightDegree v),
      (∑ _g : (j : {w : V // w ≠ v}) → Fin (rightDegree j.val),
          (if L₂' ⟨v, x⟩ = σ then (1 : ℝ) else 0)) =
      (if L₂' ⟨v, x⟩ = σ then (1 : ℝ) else 0) *
        ((Finset.univ : Finset ((j : {w : V // w ≠ v}) → Fin (rightDegree j.val))).card : ℝ) := by
    intro x
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [show (∑ x : Fin (rightDegree v),
        ∑ _g : (j : {w : V // w ≠ v}) → Fin (rightDegree j.val),
          (if L₂' ⟨v, x⟩ = σ then (1 : ℝ) else 0)) =
      ∑ x : Fin (rightDegree v),
        (if L₂' ⟨v, x⟩ = σ then (1 : ℝ) else 0) *
        ((Finset.univ : Finset ((j : {w : V // w ≠ v}) →
          Fin (rightDegree j.val))).card : ℝ) from
      Finset.sum_congr rfl fun x _ => h_inner_eq x]
  rw [← Finset.sum_mul]
  rw [Finset.sum_boole]
  have h_card_pi : ((Finset.univ : Finset
        ((j : {w : V // w ≠ v}) → Fin (rightDegree j.val))).card : ℝ) =
      ∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi]
    push_cast
    rw [show (∏ j : {w : V // w ≠ v}, ((Fintype.card (Fin (rightDegree j.val)) : ℕ) : ℝ)) =
          ∏ j : {w : V // w ≠ v}, ((rightDegree (j.val) : ℕ) : ℝ) from by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.card_fin]]
    rw [show (∏ j : {w : V // w ≠ v}, ((rightDegree (j.val) : ℕ) : ℝ)) =
          ∏ w ∈ (Finset.univ : Finset V).erase v, ((rightDegree w : ℕ) : ℝ) from by
      rw [show ((Finset.univ : Finset V).erase v) =
            (Finset.univ : Finset V).filter (fun w => w ≠ v) from by
        ext; simp [Finset.mem_filter, Finset.mem_erase, ne_comm]]
      symm
      exact Finset.prod_subtype ((Finset.univ : Finset V).filter (fun w => w ≠ v))
        (fun w => by simp) (fun w => ((rightDegree w : ℕ) : ℝ))]
  rw [h_card_pi]
  unfold Xvs
  push_cast
  congr 1

/-- **Sub-lemma C.3:** for each `v`, `Σ_j |X_{v, σ(rightNeighbor v j)}| = Σ_σ |X||Y|`.
Groups `j ∈ Fin (rightDegree v)` by the image projection σ. -/
theorem sum_j_X_card_eq_sum_sigma_X_Y
    [Fintype α₂] [DecidableEq α₂] [DecidableEq U] [DecidableEq V]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (L₁ : U → α₁) (L₂' : (Σ v, Fin (rightDegree v)) → α₂)
    (v : V) :
    (∑ j : Fin (rightDegree v),
      ((Xvs L₂' v
        (I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)))).card : ℝ)) =
    ∑ σ : α₂,
      ((Xvs L₂' v σ).card : ℝ) *
      ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ) := by
  classical
  -- group by `σ := I.proj (rightNeighbor v j, v) (L₁ ...)`
  have h_fib :
      (∑ j : Fin (rightDegree v),
        ((Xvs L₂' v
          (I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)))).card : ℝ)) =
      ∑ σ : α₂, ∑ j ∈ (Finset.univ : Finset (Fin (rightDegree v))).filter
        (fun j => I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)) = σ),
        ((Xvs L₂' v
          (I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)))).card : ℝ) := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intros j _; exact Finset.mem_univ _
  rw [h_fib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (∑ j ∈ (Finset.univ : Finset (Fin (rightDegree v))).filter
        (fun j => I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)) = σ),
        ((Xvs L₂' v
          (I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)))).card : ℝ)) =
      (∑ j ∈ (Finset.univ : Finset (Fin (rightDegree v))).filter
        (fun j => I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)) = σ),
        ((Xvs L₂' v σ).card : ℝ)) from by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]]
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold Yvs
  ring

/-- **Sub-lemma C.4:** for each v, `(∏_w rightDegree w) / rightDegree v = ∏_{w ≠ v} rightDegree w`
when `rightDegree v > 0`. -/
theorem prod_div_eq_prod_erase
    [Fintype V] [DecidableEq V]
    (rightDegree : V → ℕ)
    (v : V) (h_pos : 0 < rightDegree v) :
    ((∏ w : V, (rightDegree w : ℝ)) / (rightDegree v : ℝ)) =
      ∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ) := by
  classical
  have h_ne : (rightDegree v : ℝ) ≠ 0 := by exact_mod_cast h_pos.ne'
  have h_factored : (∏ w : V, (rightDegree w : ℝ)) =
      (rightDegree v : ℝ) *
        ∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ) :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ v) |>.symm
  rw [h_factored]
  field_simp

/-- **Soundness sub-claim C:** random labeling bound for `value(I)`.

`value(I)` is at least the avg over uniform `i ∈ Fin (rightDegree v)` of the
labeling `π₂(v) := L₂'(v, i)`. This gives the inequality
`value(I) ≥ (Σ_v Σ_σ |X_{v,σ}|·|Y_{v,σ}|) / (|I.edges| · rightDegree v)`.

Requires `h_bij` (rightNeighbor v is a bijection from Fin (rightDegree v) to
neighbors of v in I). -/
theorem value_I_ge_via_random_labeling
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    (h_bij : rightNeighborBij I rightDegree rightNeighbor)
    (L₁ : U → α₁) (L₂' : (Σ v, Fin (rightDegree v)) → α₂)
    {δ : ℝ}
    (h_random_bound : ∀ i : ∀ v, Fin (rightDegree v),
        I.satFrac (L₁, fun v => L₂' ⟨v, i v⟩) ≤ δ)
    (h_rd_pos : ∀ v, 0 < rightDegree v) :
    (∑ v : V, ∑ σ : α₂,
      ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card / rightDegree v : ℝ))
    ≤ δ * I.edges.card := by
  classical
  have h_card_edges : (I.edges.card : ℝ) = ∑ v : V, (rightDegree v : ℝ) :=
    card_edges_eq_sum_rightDegree I rightDegree rightNeighbor h_bij
  by_cases h_edges_pos : I.edges.card = 0
  · -- no edges: every `rightDegree v` is 0, so `Xvs` and `Yvs` are empty and both sides are 0
    have h_card_real : (I.edges.card : ℝ) = 0 := by exact_mod_cast h_edges_pos
    rw [h_card_edges] at h_card_real
    rw [h_edges_pos]; push_cast
    rw [mul_zero]
    apply Finset.sum_nonpos
    intros v _
    apply Finset.sum_nonpos
    intros σ _
    have hv : (rightDegree v : ℝ) = 0 := by
      have h_nn : ∀ w ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ (rightDegree w : ℝ) :=
        fun w _ => Nat.cast_nonneg _
      have hv_le := Finset.single_le_sum h_nn (Finset.mem_univ v)
      linarith [Finset.single_le_sum h_nn (Finset.mem_univ v)]
    rw [hv]
    have hX : (Xvs L₂' v σ).card = 0 := by
      have h_rd_zero : rightDegree v = 0 := by exact_mod_cast hv
      have h_card_eq : Fintype.card (Fin (rightDegree v)) = rightDegree v := Fintype.card_fin _
      have h_le : (Xvs L₂' v σ).card ≤ Fintype.card (Fin (rightDegree v)) := by
        unfold Xvs
        rw [← Finset.card_univ]
        exact Finset.card_filter_le _ _
      rw [h_card_eq] at h_le
      omega
    rw [hX]; simp
  push Not at h_edges_pos
  -- the random labelings `Π_i := (L₁, fun v => L₂' ⟨v, i v⟩)`
  set labeling : (∀ v, Fin (rightDegree v)) → Labeling U V α₁ α₂ :=
    fun i => (L₁, fun v => L₂' ⟨v, i v⟩) with h_lab_def
  have h_sat_le : ∀ i, I.satFrac (labeling i) ≤ δ := h_random_bound
  have h_total_pos : (0 : ℝ) < ∏ v : V, (rightDegree v : ℝ) := by
    apply Finset.prod_pos
    intros v _
    exact_mod_cast h_rd_pos v
  have h_total_ne : (∏ v : V, (rightDegree v : ℝ)) ≠ 0 := h_total_pos.ne'
  have h_card_pi : (Fintype.card (∀ v, Fin (rightDegree v)) : ℝ) =
      ∏ v : V, (rightDegree v : ℝ) := by
    rw [Fintype.card_pi]
    push_cast
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fintype.card_fin]
  have h_sat_unfold : ∀ i,
      I.satFrac (labeling i) =
      ((I.edges.filter (I.SatisfiesEdge (labeling i))).card : ℝ) / I.edges.card := by
    intro i
    unfold LabelCover.satFrac
    rw [ite_eq_right h_edges_pos]
  have h_E_card_pos : 0 < I.edges.card := Nat.pos_of_ne_zero h_edges_pos
  have h_E_card_ne : (I.edges.card : ℝ) ≠ 0 := by exact_mod_cast h_edges_pos
  have h_E_card_pos_R : (0 : ℝ) < I.edges.card := by exact_mod_cast h_E_card_pos
  -- Sum of the satisfied counts over all `i`: swap `Σ_i` and `Σ_e`;
  -- for each `e = (u, v)`, `Σ_i [...] = |X_{v, σ_e}| · ∏_{w≠v} rd_w` (C.2);
  -- `Σ_e = Σ_v Σ_j` (C.1), and `Σ_j |X_{v, σ_{rn v j, v}}| = Σ_σ |X||Y|` (C.3).
  have h_sum_sat_eq :
      (∑ i, (((I.edges.filter (I.SatisfiesEdge (labeling i))).card : ℝ))) =
      ∑ v : V, (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) *
        (∑ σ : α₂,
          ((Xvs L₂' v σ).card : ℝ) *
          ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ)) := by
    rw [show (∑ i, (((I.edges.filter (I.SatisfiesEdge (labeling i))).card : ℝ))) =
          (∑ i, ∑ e ∈ I.edges,
            (if I.SatisfiesEdge (labeling i) e then (1 : ℝ) else 0)) from by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]; push_cast; rfl]
    rw [Finset.sum_comm]
    have h_per_edge : ∀ e ∈ I.edges,
        (∑ i : ∀ v, Fin (rightDegree v),
          (if I.SatisfiesEdge (labeling i) e then (1 : ℝ) else 0)) =
        ((Xvs L₂' e.2 (I.proj e (L₁ e.1))).card : ℝ) *
        ∏ w ∈ (Finset.univ : Finset V).erase e.2, (rightDegree w : ℝ) := by
      intros e _
      have h_rewrite : ∀ i : ∀ v, Fin (rightDegree v),
          (if I.SatisfiesEdge (labeling i) e then (1 : ℝ) else 0) =
          (if L₂' ⟨e.2, i e.2⟩ = I.proj e (L₁ e.1) then (1 : ℝ) else 0) := by
        intro i
        show (if I.proj e (L₁ e.1) = L₂' ⟨e.2, i e.2⟩ then (1 : ℝ) else 0) = _
        by_cases h : I.proj e (L₁ e.1) = L₂' ⟨e.2, i e.2⟩
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
      rw [Finset.sum_congr rfl (fun i _ => h_rewrite i)]
      exact sum_i_indicator_eq_X_card rightDegree L₂' e.2 (I.proj e (L₁ e.1))
    rw [show (∑ e ∈ I.edges, ∑ i,
          (if I.SatisfiesEdge (labeling i) e then (1 : ℝ) else 0)) =
        ∑ e ∈ I.edges,
          ((Xvs L₂' e.2 (I.proj e (L₁ e.1))).card : ℝ) *
          ∏ w ∈ (Finset.univ : Finset V).erase e.2, (rightDegree w : ℝ) from
      Finset.sum_congr rfl h_per_edge]
    -- C.1
    rw [sum_edges_eq_sum_v_j I rightDegree rightNeighbor h_bij
      (fun e => ((Xvs L₂' e.2 (I.proj e (L₁ e.1))).card : ℝ) *
        ∏ w ∈ (Finset.univ : Finset V).erase e.2, (rightDegree w : ℝ))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show (∑ j : Fin (rightDegree v),
            ((Xvs L₂' (rightNeighbor v j, v).2 (I.proj (rightNeighbor v j, v)
              (L₁ (rightNeighbor v j, v).1))).card : ℝ) *
              ∏ w ∈ (Finset.univ : Finset V).erase (rightNeighbor v j, v).2,
                (rightDegree w : ℝ)) =
          (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) *
          (∑ j : Fin (rightDegree v),
            ((Xvs L₂' v (I.proj (rightNeighbor v j, v) (L₁ (rightNeighbor v j)))).card : ℝ)) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show ((Xvs L₂' v _).card : ℝ) * _ = _
      ring]
    -- C.3
    rw [sum_j_X_card_eq_sum_sigma_X_Y I rightDegree rightNeighbor L₁ L₂' v]
  -- averaging: `Σ_i satFrac (Π_i) ≤ δ · #i`
  have h_sum_sat_le :
      (∑ i, I.satFrac (labeling i)) ≤ δ * Fintype.card (∀ v, Fin (rightDegree v)) := by
    calc (∑ i, I.satFrac (labeling i))
        ≤ ∑ _i : ∀ v, Fin (rightDegree v), δ :=
          Finset.sum_le_sum (fun i _ => h_sat_le i)
      _ = δ * Fintype.card (∀ v, Fin (rightDegree v)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_lhs_eq : (∑ i, I.satFrac (labeling i)) =
      (∑ v : V, (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) *
        (∑ σ : α₂,
          ((Xvs L₂' v σ).card : ℝ) *
          ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ))) / I.edges.card := by
    calc (∑ i, I.satFrac (labeling i))
        = ∑ i,
            ((I.edges.filter (I.SatisfiesEdge (labeling i))).card : ℝ) / I.edges.card :=
          Finset.sum_congr rfl fun i _ => h_sat_unfold i
      _ = (∑ i, ((I.edges.filter (I.SatisfiesEdge (labeling i))).card : ℝ)) / I.edges.card := by
          rw [Finset.sum_div]
      _ = _ := by rw [h_sum_sat_eq]
  rw [h_lhs_eq, h_card_pi] at h_sum_sat_le
  -- `∏_{w≠v} rd_w = (∏ rd) / rd_v` (C.4)
  have h_prod_eq : ∀ v ∈ (Finset.univ : Finset V),
      (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) =
      (∏ w : V, (rightDegree w : ℝ)) / (rightDegree v : ℝ) := by
    intros v _
    exact (prod_div_eq_prod_erase rightDegree v (h_rd_pos v)).symm
  rw [show (∑ v : V, (∏ w ∈ (Finset.univ : Finset V).erase v, (rightDegree w : ℝ)) *
        (∑ σ : α₂,
          ((Xvs L₂' v σ).card : ℝ) *
          ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ))) =
        (∑ v : V, ((∏ w : V, (rightDegree w : ℝ)) / (rightDegree v : ℝ)) *
          (∑ σ : α₂,
            ((Xvs L₂' v σ).card : ℝ) *
            ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ))) from
      Finset.sum_congr rfl fun v hv => by rw [h_prod_eq v hv]] at h_sum_sat_le
  rw [show (∑ v : V, ((∏ w : V, (rightDegree w : ℝ)) / (rightDegree v : ℝ)) *
          (∑ σ : α₂,
            ((Xvs L₂' v σ).card : ℝ) *
            ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ))) =
        (∏ w : V, (rightDegree w : ℝ)) *
          (∑ v : V, (∑ σ : α₂,
            ((Xvs L₂' v σ).card : ℝ) *
            ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ)) /
            (rightDegree v : ℝ)) from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp] at h_sum_sat_le
  rw [show (∑ v : V, (∑ σ : α₂,
          ((Xvs L₂' v σ).card : ℝ) *
          ((Yvs I rightDegree rightNeighbor L₁ v σ).card : ℝ)) /
          (rightDegree v : ℝ)) =
        (∑ v : V, ∑ σ : α₂,
          ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card /
            rightDegree v : ℝ)) from by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_div]] at h_sum_sat_le
  -- clear `|E|`, then divide by `∏ rd > 0`
  rw [div_le_iff₀ h_E_card_pos_R] at h_sum_sat_le
  have h_mul_pos : 0 < (∏ v : V, (rightDegree v : ℝ)) := h_total_pos
  nlinarith [h_sum_sat_le, h_mul_pos]

/-- **Theorem 5.4, for clouds `Wv v = Fin (rightDegree v)`.**

When the cloud of each right vertex `v` is `Fin (rightDegree v)` and each expander's
adjacency `Γ` is the supplied map `expanders v`, the degree-reduced instance has value at most
`δ + λ`. The hypotheses: `rightNeighbor` enumerates the neighbours of each `v` bijectively
(`h_bij`), every right degree is positive, the map `(v, i, k) ↦ (u, (v, i))` defining the
edges is injective (`h_inj`, which holds for simple expanders, see
`degreeReduce_inj_of_simple`), `0 < d` and `0 ≤ λ`. The proof combines:

- A) `satFrac_degreeReduce_eq_via_X_Y`: satFrac decomposition.
- B) `E_X_Y_le_via_EML`: per-`(v, σ)` expander mixing bound.
- CS) `sum_sqrt_X_Y_le`: Cauchy–Schwarz inequality.
- C) `value_I_ge_via_random_labeling`: random labeling argument.

Since `λ` in `Expander` is not normalized by `d`, the argument gives `δ + λ/d`, which is at
most `δ + λ`.
-/
theorem degreeReduce_soundness_specialized
    [DecidableEq U] [Fintype V] [DecidableEq V]
    [DecidableEq α₂] [Fintype α₁] [Fintype α₂] [Fintype U] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ} {lam δ : ℝ}
    (expanders : ∀ v, Fin (rightDegree v) → Fin d → Fin (rightDegree v))
    (hExpanders : ∀ v, Expander (Fin (rightDegree v)) d lam)
    (h_bij : rightNeighborBij I rightDegree rightNeighbor)
    (h_rd_pos : ∀ v, 0 < rightDegree v)
    (hδ : I.ValueAtMost δ)
    -- The construction's image map is injective.
    (h_inj : Function.Injective
      (fun p : (Σ v, Fin (rightDegree v)) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1)))
    -- The Γ field of the expander matches the construction.
    (h_Γ : ∀ v i k, (hExpanders v).Γ i k = expanders v i k)
    (hd_pos : 0 < d)
    (hlam_nn : 0 ≤ lam) :
    (degreeReduce I rightDegree rightNeighbor expanders).ValueAtMost (δ + lam) := by
  have h_rightNeighbor : ∀ v (j : Fin (rightDegree v)),
      (rightNeighbor v j, v) ∈ I.edges := h_bij.edge_mem
  have h_card_edges : (I.edges.card : ℝ) = ∑ v : V, (rightDegree v : ℝ) :=
    card_edges_eq_sum_rightDegree I rightDegree rightNeighbor h_bij
  classical
  intro L h_valid_red
  obtain ⟨L₁, L₂'⟩ := L
  -- degree reduction keeps the left labeling and its validity
  have h_valid_I : I.validLeftLabel L₁ := h_valid_red
  by_cases h_edges_pos : 0 < (degreeReduce I rightDegree rightNeighbor expanders).edges.card
  swap
  · -- no edges: the value is 0, and `0 ≤ δ + lam`
    push Not at h_edges_pos
    have h_edges_zero : (degreeReduce I rightDegree rightNeighbor expanders).edges.card = 0 :=
      Nat.eq_zero_of_le_zero h_edges_pos
    unfold LabelCover.satFrac
    rw [ite_eq_left h_edges_zero]
    -- `0 ≤ δ`, from `hδ` on `(L₁, fun _ => σ₀)`
    rcases ‹Nonempty α₂› with ⟨σ₀⟩
    have h_const_sat := hδ (L₁, fun _ => σ₀) h_valid_I
    have h_const_nn : 0 ≤ I.satFrac (L₁, fun _ => σ₀) := by
      unfold LabelCover.satFrac
      by_cases he : I.edges.card = 0
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  -- decompose the value over the blocks `(Xvs, Yvs)` (sub-claim A)
  rw [satFrac_degreeReduce_eq_via_X_Y I rightDegree rightNeighbor expanders L₁ L₂'
      h_edges_pos h_inj]
  -- per-`(v, σ)` expander mixing bound (sub-claim B)
  have h_per_block : ∀ v σ,
      ((((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Fin (rightDegree v) × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
        / (rightDegree v : ℝ) +
      lam * Real.sqrt ((Xvs L₂' v σ).card *
        (Yvs I rightDegree rightNeighbor L₁ v σ).card) := by
    intros v σ
    have h := E_X_Y_le_via_EML I rightDegree rightNeighbor expanders hExpanders L₁ L₂' v σ h_Γ
    rw [Fintype.card_fin] at h
    exact h
  have h_sum_le :
      (∑ v : V, ∑ σ : α₂,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Fin (rightDegree v) × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      ∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card)) := by
    apply Finset.sum_le_sum
    intros v _
    apply Finset.sum_le_sum
    intros σ _
    exact h_per_block v σ
  -- distribute, and Cauchy–Schwarz for each `v`
  have h_dist : (∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) ≤
      (d : ℝ) * (∑ v : V, ∑ σ : α₂,
        ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ))) +
      lam * (∑ v : V, (rightDegree v : ℝ)) := by
    rw [show (∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) =
        (∑ v : V, ∑ σ : α₂,
          ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
            / (rightDegree v : ℝ))) +
        (∑ v : V, ∑ σ : α₂,
          lam * Real.sqrt ((Xvs L₂' v σ).card *
            (Yvs I rightDegree rightNeighbor L₁ v σ).card)) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_add_distrib]]
    refine add_le_add ?_ ?_
    · -- the `d`-terms agree termwise
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [show (d : ℝ) * ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card /
            (rightDegree v : ℝ)) =
            (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card /
              (rightDegree v : ℝ) from by ring]
    · -- `Σ_v Σ_σ lam·√(...) ≤ lam · Σ_v rightDeg` by Cauchy–Schwarz (`sum_sqrt_X_Y_le`)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hlam_nn
      have h_cs_v := sum_sqrt_X_Y_le (Wv := fun v => Fin (rightDegree v))
        I rightDegree rightNeighbor L₁ L₂' v (Fintype.card_fin _)
      rw [Fintype.card_fin] at h_cs_v
      exact h_cs_v
  -- random labeling bound (sub-claim C); each labeling `(L₁, fun v => L₂' ⟨v, i v⟩)` has
  -- the same `L₁`, hence is valid
  have h_C := value_I_ge_via_random_labeling I rightDegree rightNeighbor h_bij
    L₁ L₂' (fun i => hδ _ h_valid_I) h_rd_pos
  -- `Σ_v Σ_σ E(X,Y) ≤ d · (Σ_v Σ_σ |X||Y|/N) + lam · (Σ_v N) ≤ d · δ · |E| + lam · |E|`
  -- and `|E'| = |E| · d`, so the value is at most `δ + lam/d ≤ δ + lam`.
  have h_edges'_card_eq : ((degreeReduce I rightDegree rightNeighbor expanders).edges.card : ℝ) =
      (∑ v : V, (rightDegree v : ℝ)) * d := by
    unfold degreeReduce
    rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_sigma]
    push_cast
    simp only [Fintype.card_fin]
  have h_d_pos_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have h_edges_pos_real : (0 : ℝ) < (degreeReduce I rightDegree rightNeighbor expanders).edges.card := by
    exact_mod_cast h_edges_pos
  rw [div_le_iff₀ h_edges_pos_real]
  calc (∑ v : V, ∑ σ : α₂,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Fin (rightDegree v) × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ))
      ≤ _ := h_sum_le
    _ ≤ (d : ℝ) * (∑ v : V, ∑ σ : α₂,
          ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
            / (rightDegree v : ℝ))) +
        lam * (∑ v : V, (rightDegree v : ℝ)) := h_dist
    _ ≤ (d : ℝ) * (δ * I.edges.card) + lam * (∑ v : V, (rightDegree v : ℝ)) := by
        have h_mul := mul_le_mul_of_nonneg_left h_C h_d_pos_real.le
        linarith
    _ = (d : ℝ) * δ * I.edges.card + lam * I.edges.card := by
        rw [← h_card_edges]; ring
    _ = (d : ℝ) * δ * (∑ v : V, (rightDegree v : ℝ)) +
          lam * (∑ v : V, (rightDegree v : ℝ)) := by rw [h_card_edges]
    _ ≤ (δ + lam) * ((∑ v : V, (rightDegree v : ℝ)) * d) := by
        have h_card_nn : (0 : ℝ) ≤ ∑ v : V, (rightDegree v : ℝ) :=
          Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _)
        -- `(δ + lam) · sum · d - (d·δ·sum + lam·sum) = lam·sum·(d - 1) ≥ 0`
        have hd_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
        nlinarith [h_card_nn, hlam_nn, hd_ge_one,
          mul_nonneg hlam_nn h_card_nn]
    _ = (δ + lam) * (degreeReduce I rightDegree rightNeighbor expanders).edges.card := by
        rw [h_edges'_card_eq]

/-- **Theorem 5.4 (Degree Reduction).** Given a Label-Cover instance `I` of
value at most `δ` and, for each right vertex `v`, an expander `H_v` of degree `d` and mixing
parameter `λ` on a cloud `Wv v` of size `rightDegree v`, the degree-reduced instance has value
at most `δ + λ`.

The clouds are identified with `Fin (rightDegree v)` by `h_equiv`, and `h_compat` states that
the supplied `expanders` map is the expander's adjacency `Γ` transported along `h_equiv`. The
remaining hypotheses are those of `degreeReduce_soundness_specialized`.
-/
theorem degreeReduce_soundness
    [DecidableEq U] [Fintype V] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    [DecidableEq α₂] [Fintype α₁] [Fintype α₂] [Fintype U] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂)
    (rightDegree : V → ℕ)
    (rightNeighbor : ∀ v, Fin (rightDegree v) → U)
    {d : ℕ} {lam δ : ℝ}
    (expanders : ∀ v, Wv v → Fin d → Fin (rightDegree v))
    (hExpanders : ∀ v, Expander (Wv v) d lam)
    (h_bij : rightNeighborBij I rightDegree rightNeighbor)
    (h_rd_pos : ∀ v, 0 < rightDegree v)
    (h_equiv : ∀ v, Wv v ≃ Fin (rightDegree v))
    (h_compat : ∀ v i k, expanders v i k = h_equiv v ((hExpanders v).Γ i k))
    (h_inj : Function.Injective
      (fun p : (Σ v, Wv v) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1)))
    (hd_pos : 0 < d)
    (hlam_nn : 0 ≤ lam)
    (hδ : I.ValueAtMost δ) :
    (degreeReduce I rightDegree rightNeighbor expanders).ValueAtMost (δ + lam) := by
  classical
  have h_card_edges : (I.edges.card : ℝ) = ∑ v : V, (rightDegree v : ℝ) :=
    card_edges_eq_sum_rightDegree I rightDegree rightNeighbor h_bij
  intro L h_valid_red
  obtain ⟨L₁, L₂'⟩ := L
  -- degree reduction keeps the left labeling and its validity
  have h_valid_I : I.validLeftLabel L₁ := h_valid_red
  by_cases h_edges_pos : 0 < (degreeReduce I rightDegree rightNeighbor expanders).edges.card
  swap
  · -- no edges: the value is 0, and `0 ≤ δ + lam`
    push Not at h_edges_pos
    have h_edges_zero : (degreeReduce I rightDegree rightNeighbor expanders).edges.card = 0 :=
      Nat.eq_zero_of_le_zero h_edges_pos
    unfold LabelCover.satFrac
    rw [ite_eq_left h_edges_zero]
    rcases ‹Nonempty α₂› with ⟨σ₀⟩
    have h_const_sat := hδ (L₁, fun _ => σ₀) h_valid_I
    have h_const_nn : 0 ≤ I.satFrac (L₁, fun _ => σ₀) := by
      unfold LabelCover.satFrac
      by_cases he : I.edges.card = 0
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  -- decompose the value over the blocks `(Xvs, Yvs)` (sub-claim A)
  rw [satFrac_degreeReduce_eq_via_X_Y I rightDegree rightNeighbor expanders L₁ L₂'
      h_edges_pos h_inj]
  -- per-`(v, σ)` expander mixing bound, transported along `h_equiv`
  have h_per_block : ∀ v σ,
      ((((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun p : Wv v × Fin d =>
          expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
        / (rightDegree v : ℝ) +
      lam * Real.sqrt ((Xvs L₂' v σ).card *
        (Yvs I rightDegree rightNeighbor L₁ v σ).card) := by
    intros v σ
    exact E_X_Y_le_via_EML_general I rightDegree rightNeighbor expanders hExpanders
      L₁ L₂' v σ (h_equiv v) (h_compat v)
  have h_sum_le :
      (∑ v : V, ∑ σ : α₂,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Wv v × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      ∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card)) := by
    apply Finset.sum_le_sum
    intros v _
    apply Finset.sum_le_sum
    intros σ _
    exact h_per_block v σ
  have h_dist : (∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) ≤
      (d : ℝ) * (∑ v : V, ∑ σ : α₂,
        ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ))) +
      lam * (∑ v : V, (rightDegree v : ℝ)) := by
    rw [show (∑ v : V, ∑ σ : α₂,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) =
        (∑ v : V, ∑ σ : α₂,
          ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
            / (rightDegree v : ℝ))) +
        (∑ v : V, ∑ σ : α₂,
          lam * Real.sqrt ((Xvs L₂' v σ).card *
            (Yvs I rightDegree rightNeighbor L₁ v σ).card)) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_add_distrib]]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [show (d : ℝ) * ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card /
            (rightDegree v : ℝ)) =
            (d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card /
              (rightDegree v : ℝ) from by ring]
    · -- `Σ_v Σ_σ lam·√(...) ≤ lam · Σ_v rightDeg` by Cauchy–Schwarz (`sum_sqrt_X_Y_le`)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hlam_nn
      have h_card_v : Fintype.card (Wv v) = rightDegree v := by
        rw [Fintype.card_congr (h_equiv v), Fintype.card_fin]
      have h_cs_v := sum_sqrt_X_Y_le (Wv := Wv) I rightDegree rightNeighbor L₁ L₂' v h_card_v
      rw [h_card_v] at h_cs_v
      exact h_cs_v
  -- random labeling bound, transporting `L₂'` along `h_equiv` to `Fin (rightDegree v)`
  set L₂'' : (Σ v, Fin (rightDegree v)) → α₂ :=
    fun p => L₂' ⟨p.1, (h_equiv p.1).symm p.2⟩ with hL₂''_def
  have h_Xvs_card : ∀ v σ, (Xvs L₂'' v σ).card = (Xvs L₂' v σ).card := by
    intros v σ
    unfold Xvs
    apply Finset.card_bij (fun (j : Fin (rightDegree v)) _ => (h_equiv v).symm j)
    · intros j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intros j₁ _ j₂ _ h_eq
      exact (h_equiv v).symm.injective h_eq
    · intros i hi
      rw [Finset.mem_filter] at hi
      refine ⟨h_equiv v i, ?_, (h_equiv v).symm_apply_apply i⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show L₂' ⟨v, (h_equiv v).symm (h_equiv v i)⟩ = σ
      rw [(h_equiv v).symm_apply_apply]
      exact hi.2
  have h_C := value_I_ge_via_random_labeling I rightDegree rightNeighbor h_bij
    L₁ L₂'' (fun i => hδ _ h_valid_I) h_rd_pos
  rw [show (∑ v : V, ∑ σ : α₂,
        ((Xvs L₂'' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card / rightDegree v : ℝ)) =
       (∑ v : V, ∑ σ : α₂,
        ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card / rightDegree v : ℝ)) from by
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h_Xvs_card v σ]] at h_C
  -- `|E'| = |E| · d`
  have h_edges'_card_eq : ((degreeReduce I rightDegree rightNeighbor expanders).edges.card : ℝ) =
      (∑ v : V, (rightDegree v : ℝ)) * d := by
    unfold degreeReduce
    rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_sigma]
    push_cast
    simp only [Fintype.card_fin]
    have h_card_v : ∀ v, (Fintype.card (Wv v) : ℝ) = (rightDegree v : ℝ) := fun v => by
      rw [Fintype.card_congr (h_equiv v), Fintype.card_fin]
    rw [show (∑ v : V, (Fintype.card (Wv v) : ℝ)) = ∑ v : V, (rightDegree v : ℝ) from
      Finset.sum_congr rfl fun v _ => h_card_v v]
  have h_d_pos_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have h_edges_pos_real : (0 : ℝ) < (degreeReduce I rightDegree rightNeighbor expanders).edges.card := by
    exact_mod_cast h_edges_pos
  rw [div_le_iff₀ h_edges_pos_real]
  calc (∑ v : V, ∑ σ : α₂,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Wv v × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ))
      ≤ _ := h_sum_le
    _ ≤ (d : ℝ) * (∑ v : V, ∑ σ : α₂,
          ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
            / (rightDegree v : ℝ))) +
        lam * (∑ v : V, (rightDegree v : ℝ)) := h_dist
    _ ≤ (d : ℝ) * (δ * I.edges.card) + lam * (∑ v : V, (rightDegree v : ℝ)) := by
        have h_mul := mul_le_mul_of_nonneg_left h_C h_d_pos_real.le
        linarith
    _ = (d : ℝ) * δ * I.edges.card + lam * I.edges.card := by
        rw [← h_card_edges]; ring
    _ = (d : ℝ) * δ * (∑ v : V, (rightDegree v : ℝ)) +
          lam * (∑ v : V, (rightDegree v : ℝ)) := by rw [h_card_edges]
    _ ≤ (δ + lam) * ((∑ v : V, (rightDegree v : ℝ)) * d) := by
        have h_card_nn : (0 : ℝ) ≤ ∑ v : V, (rightDegree v : ℝ) :=
          Finset.sum_nonneg (fun v _ => Nat.cast_nonneg _)
        have hd_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
        nlinarith [h_card_nn, hlam_nn, hd_ge_one,
          mul_nonneg hlam_nn h_card_nn]
    _ = (δ + lam) * (degreeReduce I rightDegree rightNeighbor expanders).edges.card := by
        rw [h_edges'_card_eq]

end

end
end PCP.DinurHarsha
