import PCP.DinurHarsha.Definitions
import PCP.DinurHarsha.ListDecoding
import Probability.Events.FiniteField

/-!
# Section 5.2 — Alphabet Reduction (Theorem 5.7)

This file formalises **Theorem 5.7** of Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*: given a code
`C : α₂ → Fin k → σ` of (relative) distance `1 - η³` with `0 < η < 1/4`, every
Label-Cover instance `I` over alphabets `(α₁, α₂)` with `ValueAtMost δ` is
reduced to a Label-Cover `alphabetReduce I C` over `(α₁, σ)` with
`ValueAtMost (δ + 3η)` (`alphabetReduce_soundness`); completeness is
`alphabetReduce_complete`.

The proof follows the paper's counting argument and uses **Fact 5.5**
(`fact_5_5`, proved in `PCP.DinurHarsha.ListDecoding`).

The reduction is purely combinatorial: edges are duplicated `k`-fold (one per
code coordinate) and the projection on each new edge encodes the original
projection via the code.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {U V α₁ α₂ σ : Type*} {k : ℕ}

/-! ### The reduced Label-Cover instance -/

/--
**Alphabet reduction.** Given an `(α₁, α₂)`-Label-Cover instance and a
code `C : α₂ → Fin k → σ`, build a new `(α₁, σ)`-Label-Cover whose right
vertices are pairs `(v, i)` (where `i ∈ Fin k` indexes the code) and whose
projections read off the `i`-th symbol of the encoded original projection.
-/
def alphabetReduce
    [DecidableEq U] [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ) :
    LabelCover U (V × Fin k) α₁ σ where
  edges := by
    classical
    exact (I.edges ×ˢ (Finset.univ : Finset (Fin k))).image
      (fun p : (U × V) × Fin k => (p.1.1, (p.1.2, p.2)))
  proj := fun p α₀ => C (I.proj (p.1, p.2.1) α₀) p.2.2
  -- Inherit `validLeftLabel` from the input: alphabet reduction keeps the
  -- left vertex set (U) and left alphabet (α₁) unchanged.
  validLeftLabel := I.validLeftLabel

/-! ### Membership characterisation of the reduced edge set -/

/-- An edge `(u, (v, i))` is in `alphabetReduce I C` iff `(u, v)` is in `I`. -/
theorem mem_alphabetReduce_edges
    [DecidableEq U] [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (u : U) (v : V) (i : Fin k) :
    (u, (v, i)) ∈ (alphabetReduce I C).edges ↔ (u, v) ∈ I.edges := by
  classical
  unfold alphabetReduce
  simp [Finset.mem_image, Finset.mem_product]

/-! ### Edge cardinality identity -/

/-- The reduced edge set has `k · |I.edges|` edges. -/
theorem alphabetReduce_edges_card
    [DecidableEq U] [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ) :
    (alphabetReduce I C).edges.card = I.edges.card * k := by
  classical
  unfold alphabetReduce
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  · intro p q hpq
    -- Image map: `((u, v), i) ↦ (u, (v, i))`. Injective from product structure.
    obtain ⟨⟨u₁, v₁⟩, i₁⟩ := p
    obtain ⟨⟨u₂, v₂⟩, i₂⟩ := q
    simp at hpq
    obtain ⟨hu, hv, hi⟩ := hpq
    subst hu; subst hv; subst hi; rfl

/-! ### Code distance -/

/-- A function `C : α → Fin k → σ` is a **`d`-relative-distance code**
when any two distinct symbols' encodings agree on at most a `d`-fraction
of the `k` coordinates. -/
def IsRelativeDistance [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)] [DecidableEq σ]
    (C : α₂ → Fin k → σ) (d : ℝ) : Prop :=
  ∀ ⦃a⦄ ⦃b⦄, a ≠ b → agrPair (C a) (C b) ≤ d

/-! ### Completeness — value 1 is preserved -/

/--
**Completeness of alphabet reduction.** If `(L₁, L₂)` satisfies every edge of
`I`, then the lifted labeling `(L₁, fun (v, i) => C (L₂ v) i)` satisfies every
edge of `alphabetReduce I C`.
-/
theorem alphabetReduce_complete
    [DecidableEq U] [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (L : Labeling U V α₁ α₂)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    ∀ e' ∈ (alphabetReduce I C).edges,
      (alphabetReduce I C).SatisfiesEdge (L.1, fun (vi : V × Fin k) => C (L.2 vi.1) vi.2) e' := by
  classical
  intro e' he'
  unfold alphabetReduce at he' ⊢
  rcases Finset.mem_image.mp he' with ⟨⟨⟨u, v⟩, i⟩, hin, rfl⟩
  rcases Finset.mem_product.mp hin with ⟨huv, _⟩
  have h_sat : I.SatisfiesEdge L (u, v) := hL _ huv
  show C (I.proj (u, v) (L.1 u)) i = C (L.2 v) i
  rw [h_sat]

/-! ### Soundness analysis — helper quantities

The paper's proof of soundness for the alphabet-reduced instance defines, for
each right vertex `v ∈ V` and each `β ∈ α₂`:

```
δᵥ(β) = Pr_{u ∈ Γ(v)}[ f_{(u,v)}(π₁(u)) = β ]
```

This is the fraction of `v`'s edges whose `α₁`-side, projected via `f`, equals
`β`. We denote it `deltaV` below.

The fraction of edges in `alphabetReduce I C` satisfied by labeling `(π₁, π₂')`
is then `E_v[ δ'ᵥ ]` (weighted by `|Γ(v)|`), where

```
δ'ᵥ = ∑_β δᵥ(β) · Pr_i[ π₂'(v, i) = C(β)_i ].
```

The argmax labeling for `I` is `π₂(v) := argmax_β δᵥ(β)`, giving
`satFrac I (π₁, π₂) = E_v[ max_β δᵥ(β) ]`.

The key per-`v` bound — proved via Fact 5.5 — is `δ'ᵥ ≤ δᵥ + 3η`.

The structure of the proof is:

1. Decompose `δ'ᵥ` into `β ∈ list(v)` vs `β ∉ list(v)`, where
   `list(v) = {β : Pr_i[π₂'(v, i) = C(β)_i] ≥ η}`.
2. Bound `|list(v)| ≤ 2/η` via Fact 5.5 with code distance `1 − η³`.
3. The `β ∉ list(v)` contribution is at most `η · 1 = η`.
4. The `β ∈ list(v)` contribution is at most
   `δᵥ_max · (1 + ∑_{β₁ ≠ β₂ ∈ list(v)} Pr_i[C(β₁)_i = C(β₂)_i])`
   by inclusion-exclusion.
5. Each pairwise term is at most `η³` (code distance), and
   `binom |list(v)| 2 ≤ |list(v)|² / 2 ≤ 2 / η²`, giving a total
   contribution of `δᵥ_max · (1 + 2η)` for the in-list part.
6. Combining: `δ'ᵥ ≤ δᵥ_max + 2η + η ≤ δᵥ + 3η`.
-/

/-- Right-vertex neighborhood: the Finset of edges `(u, v) ∈ I.edges`
with right-coordinate `v`. -/
noncomputable def rightNeighEdges
    [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (v : V) : Finset (U × V) := by
  classical
  exact I.edges.filter (fun e => e.2 = v)

/-- Right-vertex degree. -/
noncomputable def rightDegV
    [DecidableEq V]
    (I : LabelCover U V α₁ α₂) (v : V) : ℕ :=
  (rightNeighEdges I v).card

/-- Per-vertex base-rate: `deltaV I π₁ v β` is the fraction of `v`'s incoming
edges `(u, v)` whose projection `f_{(u,v)}(π₁(u))` equals `β`. Returns `0`
when `v` has no incoming edges. -/
noncomputable def deltaV
    [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) (β : α₂) : ℝ := by
  classical
  exact
    ((rightNeighEdges I v).filter
      (fun e => I.proj e (π₁ e.1) = β)).card / (rightDegV I v : ℝ)

/-! ### Basic properties of `deltaV` -/

/-- `deltaV` is nonnegative. -/
theorem deltaV_nonneg
    [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) (β : α₂) :
    0 ≤ deltaV I π₁ v β := by
  unfold deltaV
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The sum of `deltaV(β)` over `β : α₂` is `1` when `v` has at least one
incoming edge, `0` otherwise. -/
theorem sum_deltaV_eq
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) :
    (∑ β : α₂, deltaV I π₁ v β) =
      if rightDegV I v = 0 then 0 else 1 := by
  classical
  unfold deltaV
  -- ∑_β (#filtered) / |neigh| = (∑_β #filtered) / |neigh| = (#neigh) / |neigh|
  rw [show (∑ β : α₂,
        (((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card : ℝ) /
          (rightDegV I v : ℝ)) =
        (∑ β : α₂,
          (((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card : ℝ)) /
          (rightDegV I v : ℝ) from by
    rw [← Finset.sum_div]]
  have h_partition :
      ∑ β : α₂, ((rightNeighEdges I v).filter
        (fun e => I.proj e (π₁ e.1) = β)).card =
      (rightNeighEdges I v).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun e => I.proj e (π₁ e.1))
          (t := (Finset.univ : Finset α₂))]
    intros e _
    exact Finset.mem_univ _
  have h_cast : (∑ β : α₂,
      (((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card : ℝ)) =
      ((rightNeighEdges I v).card : ℝ) := by
    exact_mod_cast h_partition
  rw [h_cast]
  by_cases h : rightDegV I v = 0
  · rw [ite_eq_left h]
    have h_card_zero : ((rightNeighEdges I v).card : ℝ) = 0 := by
      rw [show (rightNeighEdges I v).card = rightDegV I v from rfl]
      exact_mod_cast h
    rw [h_card_zero]
    simp
  · rw [ite_eq_right h]
    have hcard_ne : ((rightDegV I v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
    rw [show ((rightNeighEdges I v).card : ℝ) = (rightDegV I v : ℝ) from rfl]
    exact div_self hcard_ne

/-- Each `deltaV(β)` is at most `1`. -/
theorem deltaV_le_one
    [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) (β : α₂) :
    deltaV I π₁ v β ≤ 1 := by
  unfold deltaV
  by_cases h : rightDegV I v = 0
  · -- if degree 0, the filtered set has card ≤ |neigh| = 0, so ratio = 0/0 = 0 ≤ 1.
    have h_filt_zero :
        (((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card : ℝ) = 0 := by
      have hle : ((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card ≤
          (rightNeighEdges I v).card := Finset.card_filter_le _ _
      have : ((rightNeighEdges I v).filter (fun e => I.proj e (π₁ e.1) = β)).card = 0 := by
        unfold rightDegV at h
        omega
      exact_mod_cast this
    rw [h_filt_zero]
    simp
  · have hcard_pos : (0 : ℝ) < rightDegV I v := by
      have : 0 < rightDegV I v := Nat.pos_of_ne_zero h
      exact_mod_cast this
    rw [div_le_one hcard_pos]
    exact_mod_cast Finset.card_filter_le _ _

/-! ### Code-image Finset and Fact 5.5 application -/

/-- The Finset of codewords obtained by applying `C` to each `β : α₂`. -/
noncomputable def codewordsFinset
    [Fintype α₂] [DecidableEq (Fin k → σ)]
    (C : α₂ → Fin k → σ) : Finset (Fin k → σ) :=
  (Finset.univ : Finset α₂).image C

/-- Under `IsRelativeDistance C d` with `d < 1`, the function `C` is injective. -/
theorem injective_of_isRelativeDistance
    [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)] [DecidableEq σ]
    [Nonempty (Fin k)]
    {C : α₂ → Fin k → σ} {d : ℝ}
    (hCode : IsRelativeDistance C d) (hd : d < 1) :
    Function.Injective C := by
  intro a b heq
  by_contra hne
  have h := hCode hne
  rw [heq] at h
  -- agrPair (C b) (C b) = 1, contradicting agrPair ≤ d < 1.
  have h1 : agrPair (C b) (C b) = 1 := by
    unfold agrPair Probability.eventProb Probability.avg
    have hk_pos : 0 < Fintype.card (Fin k) := Fintype.card_pos
    have hk_ne : (Fintype.card (Fin k) : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have : ((∑ ω : Fin k, if (C b) ω = (C b) ω then (1 : ℝ) else 0) /
        (Fintype.card (Fin k) : ℝ)) = 1 := by
      have h_sum : (∑ ω : Fin k, if (C b) ω = (C b) ω then (1 : ℝ) else 0) =
          (Fintype.card (Fin k) : ℝ) := by simp
      rw [h_sum]; exact div_self hk_ne
    convert this using 2
    simp
  linarith

/-- The codewords Finset has the `IsCode` structure with the same distance. -/
theorem isCode_of_isRelativeDistance
    [Fintype α₂] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)] [DecidableEq σ]
    [Nonempty (Fin k)]
    {C : α₂ → Fin k → σ} {d : ℝ}
    (hCode : IsRelativeDistance C d) :
    IsCode (codewordsFinset C) d := by
  classical
  intro c₁ hc₁ c₂ hc₂ hne
  unfold codewordsFinset at hc₁ hc₂
  rcases Finset.mem_image.mp hc₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨b, _, rfl⟩
  have hab : a ≠ b := by
    intro h; rw [h] at hne; exact hne rfl
  exact hCode hab

/-! ### The `list(v)` set and its cardinality bound -/

/-- The "list at `v`": those `β : α₂` whose codeword agrees with the row
`fun i => π₂'(v, i)` on at least an `η`-fraction of coordinates. -/
noncomputable def listV
    [Fintype α₂] [DecidableEq α₂] [DecidableEq σ]
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V) (η : ℝ) : Finset α₂ :=
  (Finset.univ : Finset α₂).filter
    (fun β => η ≤ agrPair (fun i => π₂' (v, i)) (C β))

/-- `codeAgr C π₂' v β` is the fraction of coordinates `i` on which the row
`fun i => π₂'(v, i)` agrees with the codeword `C β`. -/
noncomputable def codeAgr
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V) (β : α₂) : ℝ :=
  agrPair (fun i => π₂' (v, i)) (C β)

/-- Under `IsRelativeDistance C η³` and `η < 1/4`, the list `listV(v, η)` has
at most `2/η` elements. This uses Fact 5.5 with `δ := η³`. -/
theorem listV_card_le
    [Fintype α₂] [DecidableEq α₂] [DecidableEq σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V)
    {η : ℝ} (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4) :
    ((listV C π₂' v η).card : ℝ) ≤ 2 / η := by
  classical
  -- `C` is injective, since its relative distance is `η³ > 0` and `η³ < 1`.
  have hη_cube_lt : η^3 < 1 := by
    have hη_lt_one : η < 1 := by linarith
    have hη_nn : 0 ≤ η := hη_pos.le
    nlinarith [sq_nonneg η, sq_nonneg (η - 1)]
  have hC_inj : Function.Injective C :=
    injective_of_isRelativeDistance hCode hη_cube_lt
  -- Fact 5.5 for the code `codewordsFinset C` and the word `i ↦ π₂'(v, i)`.
  have h_isCode : IsCode (codewordsFinset C) (η^3) :=
    isCode_of_isRelativeDistance hCode
  have h_cube_nn : 0 ≤ η^3 := by positivity
  -- 2√(η³) < η iff 4η³ < η² iff η < 1/4 (for η > 0).
  have h_sqrt_lt : 2 * Real.sqrt (η^3) < η := by
    have h4 : 4 * η^3 < η^2 := by
      have h1 : 4 * η < 1 := by linarith
      have h2 : 4 * η^3 < η^2 := by
        have hη_pos2 : 0 < η^2 := by positivity
        have h3 : 4 * η^3 = (4 * η) * η^2 := by ring
        rw [h3]
        calc (4 * η) * η^2 < 1 * η^2 := by
              apply mul_lt_mul_of_pos_right h1 hη_pos2
          _ = η^2 := by ring
      exact h2
    have h_sqrt_sq : Real.sqrt (η^3) ^ 2 = η^3 := Real.sq_sqrt h_cube_nn
    have h_2sqrt_nn : 0 ≤ 2 * Real.sqrt (η^3) := by positivity
    have h_sq_lt : (2 * Real.sqrt (η^3))^2 < η^2 := by
      rw [mul_pow, h_sqrt_sq]; nlinarith
    have h_η_nn : 0 ≤ η := hη_pos.le
    have := abs_lt_of_sq_lt_sq' h_sq_lt h_η_nn
    linarith [this.2]
  have h_fact := fact_5_5 (C := codewordsFinset C) h_isCode h_cube_nn hη_pos
    h_sqrt_lt (fun i => π₂' (v, i))
  -- `|listV| = |C(listV)| = |ηList|`, since `C` is injective.
  have h_image_eq : (listV C π₂' v η).image C =
      ηList (codewordsFinset C) (fun i => π₂' (v, i)) η := by
    ext c
    simp only [Finset.mem_image, listV, Finset.mem_filter, Finset.mem_univ,
      true_and, ηList, codewordsFinset]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      refine ⟨?_, hβ⟩
      exact ⟨β, rfl⟩
    · rintro ⟨⟨β, hβc⟩, h⟩
      refine ⟨β, ?_, hβc⟩
      rw [← hβc] at h; exact h
  have h_card_eq : (listV C π₂' v η).card = ((listV C π₂' v η).image C).card := by
    rw [Finset.card_image_of_injective _ hC_inj]
  rw [h_card_eq, h_image_eq]
  exact h_fact

/-! ### `δ'_v` and its decomposition -/

/-- The reduced-instance per-vertex agreement:
`δ'_v = ∑_β δ_v(β) · Pr_i[π₂'(v, i) = C(β)_i]`. -/
noncomputable def deltaPrimeV
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ) (v : V) : ℝ :=
  ∑ β : α₂, deltaV I π₁ v β * codeAgr C π₂' v β

/-- The maximum of `δ_v(β)` over `β : α₂` (using `Finset.sup'` with the
universal Finset). Requires `α₂` to be nonempty. -/
noncomputable def deltaMaxV
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) : ℝ :=
  (Finset.univ : Finset α₂).sup' Finset.univ_nonempty (deltaV I π₁ v)

/-- `deltaV ≤ deltaMaxV` for every `β`. -/
theorem deltaV_le_deltaMaxV
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) (β : α₂) :
    deltaV I π₁ v β ≤ deltaMaxV I π₁ v := by
  unfold deltaMaxV
  exact Finset.le_sup' _ (Finset.mem_univ _)

/-- `deltaMaxV ≤ 1`. -/
theorem deltaMaxV_le_one
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) :
    deltaMaxV I π₁ v ≤ 1 := by
  unfold deltaMaxV
  refine Finset.sup'_le _ _ ?_
  intros β _
  exact deltaV_le_one I π₁ v β

/-- `deltaMaxV ≥ 0`. -/
theorem deltaMaxV_nonneg
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (v : V) :
    0 ≤ deltaMaxV I π₁ v := by
  rcases ‹Nonempty α₂› with ⟨β⟩
  exact le_trans (deltaV_nonneg I π₁ v β) (deltaV_le_deltaMaxV I π₁ v β)

/-- `codeAgr` is nonnegative. -/
theorem codeAgr_nonneg
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V) (β : α₂) :
    0 ≤ codeAgr C π₂' v β := agrPair_nonneg _ _

theorem codeAgr_le_one
    [Nonempty (Fin k)]
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V) (β : α₂) :
    codeAgr C π₂' v β ≤ 1 := agrPair_le_one _ _

/-! ### Bound on the out-of-list contribution to `δ'_v` -/

/-- The sum of `δ_v(β) · codeAgr(β)` over `β ∉ listV` is bounded by `η`. -/
theorem deltaPrimeV_out_listV_le
    [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [DecidableEq σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ) (v : V) {η : ℝ}
    (hη_nn : 0 ≤ η) :
    (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
        deltaV I π₁ v β * codeAgr C π₂' v β) ≤ η := by
  classical
  -- For each β ∉ listV, codeAgr(β) < η. So δ_v(β) · codeAgr(β) ≤ δ_v(β) · η.
  have h_each : ∀ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
      deltaV I π₁ v β * codeAgr C π₂' v β ≤ deltaV I π₁ v β * η := by
    intro β hβ
    rw [Finset.mem_sdiff] at hβ
    obtain ⟨_, hβ_not⟩ := hβ
    have h_agr_lt : codeAgr C π₂' v β < η := by
      unfold codeAgr
      by_contra h_ge
      push Not at h_ge
      apply hβ_not
      unfold listV
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h_ge⟩
    have h_dv_nn : 0 ≤ deltaV I π₁ v β := deltaV_nonneg I π₁ v β
    exact mul_le_mul_of_nonneg_left h_agr_lt.le h_dv_nn
  calc (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
          deltaV I π₁ v β * codeAgr C π₂' v β)
      ≤ ∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
          deltaV I π₁ v β * η := Finset.sum_le_sum h_each
    _ = (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
            deltaV I π₁ v β) * η := by rw [← Finset.sum_mul]
    _ ≤ 1 * η := by
        apply mul_le_mul_of_nonneg_right _ hη_nn
        calc (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
                deltaV I π₁ v β)
            ≤ ∑ β : α₂, deltaV I π₁ v β :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.sdiff_subset)
                (fun β _ _ => deltaV_nonneg I π₁ v β)
          _ ≤ 1 := by
              rw [sum_deltaV_eq]
              by_cases h : rightDegV I v = 0
              · rw [ite_eq_left h]; linarith
              · rw [ite_eq_right h]
    _ = η := one_mul η

/-! ### Bound on the in-list contribution to `δ'_v`

The in-list contribution decomposes via inclusion-exclusion:

```
∑_{β ∈ listV} Pr_i[π₂'(v, i) = C(β)_i]
  ≤ Pr_i[∃ β ∈ listV, π₂'(v, i) = C(β)_i] + ∑_{β₁ ≠ β₂ ∈ listV} Pr_i[C(β₁)_i = C(β₂)_i]
  ≤ 1 + (|listV| choose 2) · η³
```

Each pairwise term is at most `η³` (code distance), and `(|listV| choose 2)`
is at most `|listV|²/2 ≤ (2/η)²/2 = 2/η²`, so the second sum is at most `2η`.
-/

/-- `codeAgr C π₂' v β = Probability.eventProb (fun i => π₂'(v, i) = C(β)(i))`. -/
theorem codeAgr_eq_eventProb
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V) (β : α₂) :
    codeAgr C π₂' v β = Probability.eventProb (fun i : Fin k => π₂' (v, i) = C β i) := by
  unfold codeAgr agrPair; rfl

/-- The in-list `codeAgr` sum is bounded by `1 + (l(l-1)/2) · η³`
where `l = |listV|`, by the Bonferroni inequality and the code distance. -/
theorem sum_codeAgr_in_listV_le
    [Fintype α₂] [DecidableEq α₂] [DecidableEq σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (C : α₂ → Fin k → σ) (π₂' : V × Fin k → σ) (v : V)
    {η : ℝ} (hCode : IsRelativeDistance C (η^3))
    (hη_nn : 0 ≤ η) :
    (∑ β ∈ listV C π₂' v η, codeAgr C π₂' v β) ≤
      1 + ((listV C π₂' v η).card * ((listV C π₂' v η).card - 1) / 2 : ℝ) * η^3 := by
  classical
  set L := listV C π₂' v η
  rw [show (∑ β ∈ L, codeAgr C π₂' v β) =
        ∑ β ∈ L, Probability.eventProb (fun i : Fin k => π₂' (v, i) = C β i) from
      Finset.sum_congr rfl (fun β _ => codeAgr_eq_eventProb C π₂' v β)]
  have h_bonf := Probability.eventProb_exists_ge_sum_sub_offDiag (Ω := Fin k) (β := α₂)
    L (fun β i => π₂' (v, i) = C β i)
  -- Bonferroni: `∑ Pr[A β] - (∑ pairs Pr[∩]) / 2 ≤ Pr[∃ β ∈ L, A β]`,
  -- so `∑ Pr[A β] ≤ 1 + (∑ pairs) / 2`.
  have h_exists_le_one : Probability.eventProb (fun i : Fin k => ∃ β ∈ L, π₂' (v, i) = C β i) ≤ 1 :=
    Probability.eventProb_le_one _
  have h_pair_bound : ∀ p ∈ L.offDiag,
      Probability.eventProb (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i) ≤ η^3 := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hp₁, hp₂, hne⟩
    -- If π₂'(v, i) = C(p.1)(i) and = C(p.2)(i), then C(p.1)(i) = C(p.2)(i).
    have h_mono : ∀ i : Fin k,
        (π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i) → C p.1 i = C p.2 i := by
      intro i ⟨h1, h2⟩; rw [← h1, ← h2]
    have h_mono_event : Probability.eventProb
        (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i) ≤
        Probability.eventProb (fun i : Fin k => C p.1 i = C p.2 i) :=
      Probability.eventProb_mono h_mono
    have h_dist : Probability.eventProb (fun i : Fin k => C p.1 i = C p.2 i) ≤ η^3 := by
      have := hCode hne
      unfold agrPair at this
      exact this
    linarith
  have h_pair_sum :
      (∑ p ∈ L.offDiag,
        Probability.eventProb (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i)) ≤
      (L.offDiag.card : ℝ) * η^3 := by
    calc (∑ p ∈ L.offDiag,
          Probability.eventProb (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i))
        ≤ ∑ _p ∈ L.offDiag, η^3 := Finset.sum_le_sum h_pair_bound
      _ = (L.offDiag.card : ℝ) * η^3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h_offDiag_card : (L.offDiag.card : ℝ) = L.card * (L.card - 1) := by
    rw [Finset.offDiag_card]
    by_cases h : L.card = 0
    · rw [h]; simp
    · have h_le : L.card ≤ L.card * L.card :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
      push_cast [Nat.cast_sub h_le]; ring
  have h_eta_cube_nn : 0 ≤ η^3 := by positivity
  have h_step1 : (∑ β ∈ L, Probability.eventProb (fun i : Fin k => π₂' (v, i) = C β i)) ≤
      Probability.eventProb (fun ω : Fin k => ∃ β ∈ L, π₂' (v, ω) = C β ω) +
      (∑ p ∈ L.offDiag,
        Probability.eventProb (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i)) / 2 := by
    linarith
  have h_step2 : Probability.eventProb (fun ω : Fin k => ∃ β ∈ L, π₂' (v, ω) = C β ω) +
      (∑ p ∈ L.offDiag,
        Probability.eventProb (fun i : Fin k => π₂' (v, i) = C p.1 i ∧ π₂' (v, i) = C p.2 i)) / 2 ≤
      1 + (L.offDiag.card * η^3) / 2 := by linarith
  have h_step3 : 1 + (L.offDiag.card * η^3 : ℝ) / 2 =
      1 + (L.card * (L.card - 1) / 2 : ℝ) * η^3 := by
    rw [h_offDiag_card]; ring
  linarith

/-- The in-list contribution to `δ'_v` is bounded by `deltaMaxV · (1 + 2η)`. -/
theorem deltaPrimeV_in_listV_le
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    [DecidableEq σ] [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ) (v : V)
    {η : ℝ} (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4) :
    (∑ β ∈ listV C π₂' v η,
        deltaV I π₁ v β * codeAgr C π₂' v β) ≤
      deltaMaxV I π₁ v * (1 + 2 * η) := by
  classical
  set L := listV C π₂' v η
  -- each term `δ_v(β) · codeAgr(β) ≤ deltaMaxV · codeAgr(β)`
  have h_each : ∀ β ∈ L,
      deltaV I π₁ v β * codeAgr C π₂' v β ≤
      deltaMaxV I π₁ v * codeAgr C π₂' v β := by
    intro β _
    have h_dvb : deltaV I π₁ v β ≤ deltaMaxV I π₁ v := deltaV_le_deltaMaxV I π₁ v β
    have h_agr_nn : 0 ≤ codeAgr C π₂' v β := codeAgr_nonneg C π₂' v β
    exact mul_le_mul_of_nonneg_right h_dvb h_agr_nn
  have h_sum_le_dmv_codeAgr :
      (∑ β ∈ L, deltaV I π₁ v β * codeAgr C π₂' v β) ≤
      ∑ β ∈ L, deltaMaxV I π₁ v * codeAgr C π₂' v β :=
    Finset.sum_le_sum h_each
  rw [show (∑ β ∈ L, deltaMaxV I π₁ v * codeAgr C π₂' v β) =
        deltaMaxV I π₁ v * (∑ β ∈ L, codeAgr C π₂' v β) from by
    rw [Finset.mul_sum]] at h_sum_le_dmv_codeAgr
  -- `∑ codeAgr ≤ 1 + (l(l-1)/2) η³`
  have h_codeAgr_sum := sum_codeAgr_in_listV_le C π₂' v hCode hη_pos.le
  -- `(l(l-1)/2) η³ ≤ 2η`, using `l ≤ 2/η`
  have h_listV_card := listV_card_le C π₂' v hCode hη_pos hη_lt
  have h_pairs_le_2η : ((L.card * (L.card - 1) / 2 : ℝ)) * η^3 ≤ 2 * η := by
    have hL_card_nn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    have hL_card_sub_le : (L.card - 1 : ℝ) ≤ L.card := by linarith
    rcases le_or_gt 0 (L.card - 1 : ℝ) with h_nn | h_neg
    · -- `l ≥ 1`: bound by `l²/2 · η³`
      have h_lsq : (L.card * (L.card - 1) / 2 : ℝ) ≤ (L.card * L.card / 2 : ℝ) := by
        have : (L.card : ℝ) * (L.card - 1) ≤ (L.card : ℝ) * L.card :=
          mul_le_mul_of_nonneg_left hL_card_sub_le hL_card_nn
        linarith
      have hη_cube_pos : 0 < η^3 := by positivity
      have h_lsq_eta3 : (L.card * (L.card - 1) / 2 : ℝ) * η^3 ≤
          (L.card * L.card / 2 : ℝ) * η^3 :=
        mul_le_mul_of_nonneg_right h_lsq hη_cube_pos.le
      have h_l_le : (L.card : ℝ) ≤ 2 / η := h_listV_card
      have h_lsq_le : (L.card : ℝ) * L.card ≤ (2/η) * (2/η) := by
        apply mul_le_mul h_l_le h_l_le hL_card_nn
        positivity
      have hη_pow : (2/η) * (2/η) = 4 / η^2 := by
        field_simp; ring
      have h_eta_sq_pos : 0 < η^2 := by positivity
      have h_eta_cube_eq : η^3 = η^2 * η := by ring
      calc (L.card * (L.card - 1) / 2 : ℝ) * η^3
          ≤ (L.card * L.card / 2 : ℝ) * η^3 := h_lsq_eta3
        _ ≤ ((2/η) * (2/η) / 2 : ℝ) * η^3 := by
            have : (L.card : ℝ) * L.card / 2 ≤ (2/η) * (2/η) / 2 :=
              div_le_div_of_nonneg_right h_lsq_le (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right this hη_cube_pos.le
        _ = 2 * η := by
            rw [hη_pow]; field_simp; ring
    · -- `l = 0`
      have h_card_zero : (L.card : ℝ) = 0 := by
        have : (L.card : ℝ) < 1 := by linarith
        have : L.card = 0 := by exact_mod_cast (Nat.lt_one_iff.mp (by exact_mod_cast this))
        exact_mod_cast this
      rw [h_card_zero]
      simp
      positivity
  have h_dmv_nn : 0 ≤ deltaMaxV I π₁ v := deltaMaxV_nonneg I π₁ v
  calc (∑ β ∈ L, deltaV I π₁ v β * codeAgr C π₂' v β)
      ≤ deltaMaxV I π₁ v * (∑ β ∈ L, codeAgr C π₂' v β) := h_sum_le_dmv_codeAgr
    _ ≤ deltaMaxV I π₁ v *
          (1 + (L.card * (L.card - 1) / 2 : ℝ) * η^3) := by
        apply mul_le_mul_of_nonneg_left h_codeAgr_sum h_dmv_nn
    _ ≤ deltaMaxV I π₁ v * (1 + 2 * η) := by
        apply mul_le_mul_of_nonneg_left _ h_dmv_nn
        linarith

/-- **Per-vertex key inequality:** `δ'_v ≤ δ_v_max + 3η`. -/
theorem deltaPrimeV_le_deltaMaxV_plus_three_eta
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    [DecidableEq σ] [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ) (v : V)
    {η : ℝ} (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4) :
    deltaPrimeV I C π₁ π₂' v ≤ deltaMaxV I π₁ v + 3 * η := by
  classical
  -- split the sum into `β ∈ listV` and `β ∉ listV`
  have h_split : deltaPrimeV I C π₁ π₂' v =
      (∑ β ∈ listV C π₂' v η, deltaV I π₁ v β * codeAgr C π₂' v β) +
      (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
        deltaV I π₁ v β * codeAgr C π₂' v β) := by
    unfold deltaPrimeV
    rw [← Finset.sum_sdiff (Finset.subset_univ (listV C π₂' v η))]
    ring
  rw [h_split]
  -- in-list part `≤ deltaMaxV · (1 + 2η)`, out-of-list part `≤ η`
  have h_in := deltaPrimeV_in_listV_le I C π₁ π₂' v hCode hη_pos hη_lt
  have h_out := deltaPrimeV_out_listV_le I C π₁ π₂' v hη_pos.le
  have h_dmv_le : deltaMaxV I π₁ v ≤ 1 := deltaMaxV_le_one I π₁ v
  have h_dmv_nn : 0 ≤ deltaMaxV I π₁ v := deltaMaxV_nonneg I π₁ v
  -- `deltaMaxV · (1 + 2η) + η ≤ deltaMaxV + 3η`, using `deltaMaxV ≤ 1`
  calc (∑ β ∈ listV C π₂' v η, deltaV I π₁ v β * codeAgr C π₂' v β) +
        (∑ β ∈ (Finset.univ : Finset α₂) \ listV C π₂' v η,
          deltaV I π₁ v β * codeAgr C π₂' v β)
      ≤ deltaMaxV I π₁ v * (1 + 2 * η) + η := by linarith
    _ ≤ deltaMaxV I π₁ v + 3 * η := by nlinarith [h_dmv_le, h_dmv_nn, hη_pos]

/-! ### `satFrac` for the alphabet-reduced instance

The fraction of edges satisfied by `(π₁, π₂')` on `alphabetReduce I C` equals
the weighted average of `δ'_v` over `v ∈ V`, weighted by the right-degree
`|Γ_R(v)|`. We establish this via two steps:

1. Express `satFrac` as a Finset sum over `I.edges × Fin k`.
2. Reorder the sum to per-`v` blocks, then express the per-`v` count via `δ'_v`.
-/

/-- The sum of right-degrees over `v ∈ V` equals `|I.edges|`. -/
theorem sum_rightDegV_eq_edges_card
    [Fintype V] [DecidableEq V]
    (I : LabelCover U V α₁ α₂) :
    (∑ v : V, (rightDegV I v : ℝ)) = I.edges.card := by
  classical
  rw [← Nat.cast_sum]
  congr 1
  show (∑ v : V, (rightDegV I v : ℕ)) = I.edges.card
  -- rightDegV I v = (I.edges.filter (fun e => e.2 = v)).card; Σ_v of fiber size = total.
  unfold rightDegV rightNeighEdges
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun e : U × V => e.2)
        (t := (Finset.univ : Finset V))]
  intros e _
  exact Finset.mem_univ _

/-- **Count of satisfied `(u, v, i)` triples by per-`v` block.**

The number of triples `((u, v), i) ∈ I.edges × Fin k` such that
`C(I.proj(u, v)(π₁ u))_i = π₂'(v, i)` equals
`Σ_v |Γ_R(v)| · k · deltaPrimeV(v)`.

The proof groups the edges by their right endpoint `v`, and then the edges at `v` by
`β = I.proj e (π₁ e.1)`, so that each class is counted by `deltaV`. -/
theorem count_satisfied_triples
    [Fintype U] [DecidableEq U] [DecidableEq V] [Fintype V]
    [DecidableEq α₂] [Fintype α₂] [DecidableEq σ] [Fintype σ]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ) :
    ((((I.edges ×ˢ (Finset.univ : Finset (Fin k))).filter
        (fun p : (U × V) × Fin k =>
          C (I.proj p.1 (π₁ p.1.1)) p.2 = π₂' (p.1.2, p.2))).card : ℝ)) =
      (∑ v : V, (rightDegV I v : ℝ) * (k : ℝ) * deltaPrimeV I C π₁ π₂' v) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  -- group the edges by their right endpoint `e.2`
  have h_fiber_v :
      (∑ e ∈ I.edges, ∑ y : Fin k,
        if C (I.proj e (π₁ e.1)) y = π₂' (e.2, y) then (1 : ℝ) else 0) =
      ∑ v : V, ∑ e ∈ I.edges.filter (fun e' => e'.2 = v), ∑ y : Fin k,
        if C (I.proj e (π₁ e.1)) y = π₂' (e.2, y) then (1 : ℝ) else 0 := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intros e _; exact Finset.mem_univ _
  rw [h_fiber_v]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h_inner_eq :
      (∑ e ∈ I.edges.filter (fun e' => e'.2 = v),
        ∑ i : Fin k, if C (I.proj e (π₁ e.1)) i = π₂' (e.2, i) then (1 : ℝ) else 0) =
      (∑ e ∈ I.edges.filter (fun e' => e'.2 = v),
        ∑ i : Fin k, if C (I.proj e (π₁ e.1)) i = π₂' (v, i) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have h_e2 : e.2 = v := (Finset.mem_filter.mp he).2
    rw [h_e2]
  rw [h_inner_eq]
  -- group the edges at `v` by `β = I.proj e (π₁ e.1)`
  have h_fiber_beta :
      (∑ e ∈ I.edges.filter (fun e' => e'.2 = v), ∑ i : Fin k,
        if C (I.proj e (π₁ e.1)) i = π₂' (v, i) then (1 : ℝ) else 0) =
      ∑ β : α₂, ∑ e ∈ (I.edges.filter (fun e' => e'.2 = v)).filter
          (fun e => I.proj e (π₁ e.1) = β),
        ∑ i : Fin k,
          if C (I.proj e (π₁ e.1)) i = π₂' (v, i) then (1 : ℝ) else 0 := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intros e _; exact Finset.mem_univ _
  rw [h_fiber_beta]
  have h_beta_eq :
      (∑ β : α₂,
        ∑ e ∈ (I.edges.filter (fun e' => e'.2 = v)).filter
            (fun e => I.proj e (π₁ e.1) = β),
          ∑ i : Fin k,
            if C (I.proj e (π₁ e.1)) i = π₂' (v, i) then (1 : ℝ) else 0) =
      (∑ β : α₂,
        ∑ e ∈ (I.edges.filter (fun e' => e'.2 = v)).filter
            (fun e => I.proj e (π₁ e.1) = β),
          ∑ i : Fin k,
            if C β i = π₂' (v, i) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun e he => ?_
    have h_proj : I.proj e (π₁ e.1) = β := (Finset.mem_filter.mp he).2
    rw [h_proj]
  rw [h_beta_eq]
  -- the inner sum over `i` does not depend on `e`, so the sum over `e` is
  -- (number of edges) · (inner sum)
  rw [show (∑ β : α₂,
        ∑ e ∈ (I.edges.filter (fun e' => e'.2 = v)).filter
            (fun e => I.proj e (π₁ e.1) = β),
          ∑ i : Fin k, if C β i = π₂' (v, i) then (1 : ℝ) else 0) =
      (∑ β : α₂,
        (((I.edges.filter (fun e' => e'.2 = v)).filter
            (fun e => I.proj e (π₁ e.1) = β)).card : ℝ) *
        (∑ i : Fin k, if C β i = π₂' (v, i) then (1 : ℝ) else 0)) from by
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_const]; rw [nsmul_eq_mul]]
  -- the number of edges is `rightDegV · deltaV`
  have h_card_eq : ∀ β : α₂,
      (((I.edges.filter (fun e' => e'.2 = v)).filter
          (fun e => I.proj e (π₁ e.1) = β)).card : ℝ) =
      (rightDegV I v : ℝ) * deltaV I π₁ v β := by
    intro β
    unfold deltaV rightDegV rightNeighEdges
    by_cases h : (I.edges.filter (fun e' => e'.2 = v)).card = 0
    · have hsub_le : ((I.edges.filter (fun e' => e'.2 = v)).filter
          (fun e => I.proj e (π₁ e.1) = β)).card ≤
          (I.edges.filter (fun e' => e'.2 = v)).card :=
        Finset.card_filter_le _ _
      have h_sub_zero : ((I.edges.filter (fun e' => e'.2 = v)).filter
          (fun e => I.proj e (π₁ e.1) = β)).card = 0 := by omega
      rw [h_sub_zero]
      push_cast; rw [h]; ring
    · have hcard_ne : ((I.edges.filter (fun e' => e'.2 = v)).card : ℝ) ≠ 0 := by
        exact_mod_cast h
      field_simp
  rw [Finset.sum_congr rfl (fun β _ => by rw [h_card_eq β])]
  -- `∑_i [C β i = π₂'(v, i)] = k · codeAgr`
  have h_codeAgr_unfold : ∀ β : α₂,
      (∑ i : Fin k, if C β i = π₂' (v, i) then (1 : ℝ) else 0) =
      (k : ℝ) * codeAgr C π₂' v β := by
    intro β
    have h_codeAgr : codeAgr C π₂' v β =
        (∑ i : Fin k, if π₂' (v, i) = C β i then (1 : ℝ) else 0) / (k : ℝ) := by
      unfold codeAgr agrPair Probability.eventProb Probability.avg
      rw [Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : π₂' (v, i) = C β i
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have h_sym : ∀ i : Fin k,
        (if C β i = π₂' (v, i) then (1 : ℝ) else 0) =
        (if π₂' (v, i) = C β i then (1 : ℝ) else 0) := by
      intro i
      by_cases h : C β i = π₂' (v, i)
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    rw [h_codeAgr, Finset.sum_congr rfl (fun i _ => h_sym i)]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp
  rw [Finset.sum_congr rfl (fun β _ => by
    rw [show ((rightDegV I v : ℝ) * deltaV I π₁ v β) *
            (∑ i : Fin k, if C β i = π₂' (v, i) then (1 : ℝ) else 0) =
          ((rightDegV I v : ℝ) * deltaV I π₁ v β) *
            ((k : ℝ) * codeAgr C π₂' v β) from by rw [h_codeAgr_unfold β]])]
  rw [show (∑ β : α₂,
        (rightDegV I v : ℝ) * deltaV I π₁ v β *
          ((k : ℝ) * codeAgr C π₂' v β)) =
      (rightDegV I v : ℝ) * (k : ℝ) *
        (∑ β : α₂, deltaV I π₁ v β * codeAgr C π₂' v β) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring]
  rfl

/-- **`satFrac` formula for `alphabetReduce`.** The fraction of edges
satisfied by `(π₁, π₂')` on `alphabetReduce I C` equals
`(Σ_v rightDegV(v) · δ'_v(v)) / |I.edges|` when `|I.edges| > 0`. -/
theorem satFrac_alphabetReduce_eq
    [Fintype U] [DecidableEq U] [DecidableEq V] [Fintype V]
    [DecidableEq α₂] [Fintype α₂] [DecidableEq σ] [Fintype σ]
    [Nonempty (Fin k)]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ)
    (π₁ : U → α₁) (π₂' : V × Fin k → σ)
    (h_edges_pos : 0 < I.edges.card) :
    (alphabetReduce I C).satFrac (π₁, π₂') =
      (∑ v : V, (rightDegV I v : ℝ) * deltaPrimeV I C π₁ π₂' v) / I.edges.card := by
  classical
  unfold LabelCover.satFrac
  -- |edges'| = |I.edges| · k > 0.
  have h_alph_card : (alphabetReduce I C).edges.card = I.edges.card * k :=
    alphabetReduce_edges_card I C
  have h_alph_pos : (alphabetReduce I C).edges.card ≠ 0 := by
    rw [h_alph_card]
    by_cases hk : k = 0
    · -- `k = 0` is impossible: `Nonempty (Fin k)` is assumed.
      exfalso
      rcases ‹Nonempty (Fin k)› with ⟨⟨i, hi⟩⟩
      omega
    · exact Nat.mul_ne_zero h_edges_pos.ne' hk
  rw [ite_eq_right h_alph_pos]
  -- (alphabetReduce I C).edges.filter (...) is in bijection with
  -- (I.edges × Fin k).filter (...).
  have h_filter_card :
      ((alphabetReduce I C).edges.filter
        ((alphabetReduce I C).SatisfiesEdge (π₁, π₂'))).card =
      ((I.edges ×ˢ (Finset.univ : Finset (Fin k))).filter
        (fun p : (U × V) × Fin k =>
          C (I.proj p.1 (π₁ p.1.1)) p.2 = π₂' (p.1.2, p.2))).card := by
    -- Bijection: (u, (v, i)) ↔ ((u, v), i).
    unfold alphabetReduce LabelCover.SatisfiesEdge
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective]
    intro p₁ p₂ hp
    obtain ⟨⟨u₁, v₁⟩, i₁⟩ := p₁
    obtain ⟨⟨u₂, v₂⟩, i₂⟩ := p₂
    simp at hp
    obtain ⟨hu, hv, hi⟩ := hp
    subst hu
    subst hv
    subst hi
    rfl
  rw [h_filter_card]
  have h_count := count_satisfied_triples I C π₁ π₂'
  rw [h_count]
  rw [h_alph_card]
  have hk_pos : 0 < k := by
    rcases ‹Nonempty (Fin k)› with ⟨⟨i, hi⟩⟩; omega
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  have h_card_ne : (I.edges.card : ℝ) ≠ 0 := by exact_mod_cast h_edges_pos.ne'
  rw [show (∑ v : V, (rightDegV I v : ℝ) * (k : ℝ) * deltaPrimeV I C π₁ π₂' v) =
        k * ∑ v : V, (rightDegV I v : ℝ) * deltaPrimeV I C π₁ π₂' v from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      ring]
  push_cast
  field_simp

/-- **General `satFrac` formula for `I`.** For any labeling `(π₁, π₂)`,
`satFrac` equals `(Σ_v rightDegV(v) · deltaV(v, π₂ v)) / |I.edges|`. -/
theorem satFrac_eq_sum_deltaV
    [Fintype U] [DecidableEq U] [DecidableEq V] [Fintype V]
    [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁) (π₂ : V → α₂)
    (h_edges_pos : 0 < I.edges.card) :
    I.satFrac (π₁, π₂) =
      (∑ v : V, (rightDegV I v : ℝ) * deltaV I π₁ v (π₂ v)) / I.edges.card := by
  classical
  unfold LabelCover.satFrac
  rw [ite_eq_right h_edges_pos.ne']
  congr 1
  rw [Finset.card_filter]
  push_cast
  have h_indicator_unfold : ∀ e : U × V,
      (if I.SatisfiesEdge (π₁, π₂) e then (1 : ℝ) else 0) =
      (if I.proj e (π₁ e.1) = π₂ e.2 then (1 : ℝ) else 0) := by
    intro e; rfl
  rw [Finset.sum_congr rfl (fun e _ => h_indicator_unfold e)]
  -- group the edges by their right endpoint `e.2`
  have h_fiber :
      (∑ e ∈ I.edges,
        (if I.proj e (π₁ e.1) = π₂ e.2 then (1 : ℝ) else 0)) =
      ∑ v : V, ∑ e ∈ I.edges.filter (fun e' => e'.2 = v),
        (if I.proj e (π₁ e.1) = π₂ e.2 then (1 : ℝ) else 0) := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intros e _; exact Finset.mem_univ _
  rw [h_fiber]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h_inner_eq :
      (∑ e ∈ I.edges.filter (fun e' => e'.2 = v),
        (if I.proj e (π₁ e.1) = π₂ e.2 then (1 : ℝ) else 0)) =
      (∑ e ∈ I.edges.filter (fun e' => e'.2 = v),
        (if I.proj e (π₁ e.1) = π₂ v then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have h_e2 : e.2 = v := (Finset.mem_filter.mp he).2
    rw [h_e2]
  rw [h_inner_eq]
  -- count the edges at `v` whose projection is `π₂ v`
  rw [Finset.sum_boole]
  unfold deltaV rightDegV rightNeighEdges
  by_cases h : (I.edges.filter (fun e' => e'.2 = v)).card = 0
  · -- Empty: both sides 0.
    have hsub_le : ((I.edges.filter (fun e' => e'.2 = v)).filter
        (fun e => I.proj e (π₁ e.1) = π₂ v)).card ≤
        (I.edges.filter (fun e' => e'.2 = v)).card :=
      Finset.card_filter_le _ _
    have h_sub_zero : ((I.edges.filter (fun e' => e'.2 = v)).filter
        (fun e => I.proj e (π₁ e.1) = π₂ v)).card = 0 := by omega
    rw [h_sub_zero]
    push_cast; rw [h]; ring
  · have hcard_ne : ((I.edges.filter (fun e' => e'.2 = v)).card : ℝ) ≠ 0 := by
      exact_mod_cast h
    field_simp

/-- **`satFrac` of an argmax labeling of `I`.** For every left labeling `π₁` of an
instance with at least one edge, there is a right labeling `π₂` (an argmax of `deltaV` at
each `v`) with `satFrac (π₁, π₂) = (Σ_v rightDegV(v) · deltaMaxV(v)) / |I.edges|`. -/
theorem satFrac_argmaxLabeling_eq
    [Fintype U] [DecidableEq U] [DecidableEq V] [Fintype V]
    [DecidableEq α₂] [Fintype α₂] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂) (π₁ : U → α₁)
    (h_edges_pos : 0 < I.edges.card) :
    ∃ π₂ : V → α₂,
      I.satFrac (π₁, π₂) =
        (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) / I.edges.card := by
  classical
  -- For each v, choose π₂(v) = argmax_β δ_v(β) via Finset.exists_max_image.
  refine ⟨fun v => Classical.choose (Finset.exists_max_image
    (Finset.univ : Finset α₂) (deltaV I π₁ v) Finset.univ_nonempty), ?_⟩
  rw [satFrac_eq_sum_deltaV I π₁ _ h_edges_pos]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  -- the argmax attains the maximum, so `deltaV(argmax) = deltaMaxV`
  unfold deltaMaxV
  obtain ⟨h_mem, h_argmax⟩ := Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset α₂) (deltaV I π₁ v) Finset.univ_nonempty)
  apply le_antisymm
  · -- the value at the argmax is at most the supremum
    exact Finset.le_sup' _ h_mem
  · -- and the supremum is attained at the argmax
    refine Finset.sup'_le _ _ ?_
    intros β hβ
    exact h_argmax β hβ

/-! ### Theorem 5.7 — Soundness statement

The full soundness theorem is:

If `I` has value at most `δ` and `C : α₂ → Fin k → σ` has relative distance
at least `1 − η³` with `0 < η < 1/4`, then `alphabetReduce I C` has value at
most `δ + 3η`.

The proof, a purely combinatorial chain of inequalities, follows the paper's
argument: define `δ'_v` and `deltaMaxV(v)` per right vertex, decompose
`satFrac` via these per-vertex quantities (`satFrac_alphabetReduce_eq`),
bound `δ'_v ≤ deltaMaxV(v) + 3η` using Fact 5.5 and inclusion-exclusion
(`deltaPrimeV_le_deltaMaxV_plus_three_eta`), then chain through the
argmax labeling for the original instance.
-/

/-- **Theorem 5.7 (Alphabet Reduction).** Given a Label-Cover instance `I` with
value at most `δ` and a code `C : α₂ → Fin k → σ` with relative distance at
least `1 − η³`, the alphabet-reduced instance `alphabetReduce I C` has value
at most `δ + 3η` (whenever `0 < η < 1/4`). -/
theorem alphabetReduce_soundness
    [Fintype U] [Fintype V] [Fintype α₁] [Fintype α₂] [Nonempty α₂] [Fintype σ]
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂] [DecidableEq σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (I : LabelCover U V α₁ α₂) (C : α₂ → Fin k → σ) {δ η : ℝ}
    (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4)
    (hδ : I.ValueAtMost δ) :
    (alphabetReduce I C).ValueAtMost (δ + 3 * η) := by
  classical
  intro L' h_valid
  obtain ⟨π₁, π₂'⟩ := L'
  -- `(alphabetReduce I C).validLeftLabel π₁` reduces to `I.validLeftLabel π₁`
  -- by definition (we set `validLeftLabel := I.validLeftLabel`).
  have h_valid_I : I.validLeftLabel π₁ := h_valid
  by_cases h_edges_pos : I.edges.card = 0
  · -- no edges: the reduced instance has no edges either, so its value is 0
    unfold LabelCover.satFrac
    have h_alph_card : (alphabetReduce I C).edges.card = 0 := by
      rw [alphabetReduce_edges_card]
      rw [h_edges_pos]
      ring
    rw [ite_eq_left h_alph_card]
    -- it remains `0 ≤ δ + 3η`; `0 ≤ δ` by `hδ` on the labeling `(π₁, fun _ => β₀)`
    rcases ‹Nonempty α₂› with ⟨β₀⟩
    have hsat : I.satFrac (π₁, fun _ => β₀) ≤ δ := hδ _ h_valid_I
    have hsat_nn : 0 ≤ I.satFrac (π₁, fun _ => β₀) := by
      unfold LabelCover.satFrac
      by_cases he : I.edges.card = 0
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        apply div_nonneg
        · exact Nat.cast_nonneg _
        · exact Nat.cast_nonneg _
    linarith
  · push Not at h_edges_pos
    have h_edges_pos : 0 < I.edges.card := Nat.pos_of_ne_zero h_edges_pos
    rw [satFrac_alphabetReduce_eq I C π₁ π₂' h_edges_pos]
    -- the argmax labeling `π₂` and its satisfied fraction
    obtain ⟨π₂, h_argmax_sat⟩ := satFrac_argmaxLabeling_eq I π₁ h_edges_pos
    -- per-vertex bound `δ'_v ≤ deltaMaxV + 3η`
    have h_per_v : ∀ v : V,
        (rightDegV I v : ℝ) * deltaPrimeV I C π₁ π₂' v ≤
        (rightDegV I v : ℝ) * (deltaMaxV I π₁ v + 3 * η) := by
      intro v
      have h_dpv := deltaPrimeV_le_deltaMaxV_plus_three_eta I C π₁ π₂' v hCode hη_pos hη_lt
      have h_deg_nn : (0 : ℝ) ≤ (rightDegV I v : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left h_dpv h_deg_nn
    have h_card_pos : (0 : ℝ) < I.edges.card := by exact_mod_cast h_edges_pos
    have h_sum_le :
        (∑ v : V, (rightDegV I v : ℝ) * deltaPrimeV I C π₁ π₂' v) ≤
        (∑ v : V, (rightDegV I v : ℝ) * (deltaMaxV I π₁ v + 3 * η)) :=
      Finset.sum_le_sum (fun v _ => h_per_v v)
    have h_distribute :
        (∑ v : V, (rightDegV I v : ℝ) * (deltaMaxV I π₁ v + 3 * η)) =
        (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) +
        3 * η * (∑ v : V, (rightDegV I v : ℝ)) := by
      have h_each : ∀ v : V, (rightDegV I v : ℝ) * (deltaMaxV I π₁ v + 3 * η) =
            (rightDegV I v : ℝ) * deltaMaxV I π₁ v + (rightDegV I v : ℝ) * (3 * η) := by
        intro v; ring
      rw [Finset.sum_congr rfl (fun v _ => h_each v)]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      ring
    have h_sum_deg := sum_rightDegV_eq_edges_card I
    -- after multiplying by `|E| > 0` it suffices that
    -- `Σ_v rightDeg · δ'_v ≤ Σ_v rightDeg · deltaMaxV + 3η · |E|`.
    have h_main_le :
        (∑ v : V, (rightDegV I v : ℝ) * deltaPrimeV I C π₁ π₂' v) / I.edges.card ≤
        (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) / I.edges.card + 3 * η := by
      have h_combined :
          (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) / I.edges.card + 3 * η =
          ((∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) +
              3 * η * I.edges.card) / I.edges.card := by
        field_simp
      rw [h_combined]
      apply div_le_div_of_nonneg_right _ h_card_pos.le
      have h_eq : (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) + 3 * η * I.edges.card =
          (∑ v : V, (rightDegV I v : ℝ) * deltaMaxV I π₁ v) +
            3 * η * (∑ v : V, (rightDegV I v : ℝ)) := by
        rw [h_sum_deg]
      rw [h_eq, ← h_distribute]
      exact h_sum_le
    -- `hδ` on the argmax labeling, which has the same `π₁`
    have hargmax_le : I.satFrac (π₁, π₂) ≤ δ := hδ _ h_valid_I
    rw [h_argmax_sat] at hargmax_le
    linarith

end

end
end PCP.DinurHarsha
