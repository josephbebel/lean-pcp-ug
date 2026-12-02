import PCP.DinurHarsha.DegreeReduction
import PCP.DinurHarsha.AlphabetReduction

/-!
# Section 5.4 — Regularization of Label-Cover instances (Lemma 5.9)

This file formalises **Lemma 5.9** of Dinur-Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*: every
Label-Cover instance can be transformed into a regular instance (both
left- and right-regular) via the chain:

1. `degreeReduce`  — makes right-regular (added in Section 5.1).
2. `flipSides`     — swaps `U`/`V`, lifting right alphabet to `Option α₁`.
3. `degreeReduce`  — makes right-regular again on the flipped instance.
4. `alphabetReduce` — reduces back to a smaller right alphabet.

The new construction here is **flip sides**: it takes a right-`d`-regular
instance `I = (G = (U, V, E), α₁, α₂, F)` and produces
`flipSides I = (G' = (V, U, E), α₁^d, Option α₁, F')` where
- The left labeling `(a_1, …, a_d) ∈ α₁^d` at `v ∈ V` is interpreted as an
  assignment to `v`'s `d` neighbors in the original instance.
- The right labeling `c ∈ Option α₁` at `u ∈ U` is the "claimed" `α₁`-value
  for `u` (or `none` for "unset").
- The projection on edge `(v, u_i)` returns `Some(a_i)` if the labels
  `(a_1, …, a_d)` are **`v`-consistent** (all `f_{(u_j, v)}(a_j)` agree on
  some common `α₂`-value), else `None`.

**Soundness caveat:** the paper assumes implicitly that the right labeling
`L'₂` never uses `None` (the "fail" marker). Without this, a labeling
`L'₂ ≡ None` with all `v`-inconsistent `L'₁` could trivially satisfy every
edge. We expose this assumption explicitly via the
`∀ u, (L'.2 u).isSome` hypothesis in `flipSides_soundness_some_only`.

The definitions and completeness results for `flipSides` and `regularizeLC`,
and the soundness of `flipSides` under its explicit `isSome` condition, are proved
below. `regularizeLC_soundness` proves the estimate `δ + 2λ + 3η` from the hypothesis
`h_argmax_someOnly`, which is the full bound `I₃.ValueAtMost (δ + 2λ)` for the second
degree-reduced instance. The Some-only chain proved here gives only
`ValueAtMost_someOnly I₃ (δ + 2λ)`; deriving the full bound from it is not done.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {U V α₁ α₂ : Type*}

/-! ### Flip Sides operation -/

/-- The projection function used by `flipSides`. Returns `Some (a i_u)` if
`(a_1, …, a_d)` is `v`-consistent (i.e., all projections at `v` agree on a
common `α₂`-value) and `u = rightNeighbor v i_u` for some `i_u`; else `None`. -/
def flipSidesProj
    [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ)
    (rightNeighbor : V → Fin d → U)
    (vu : V × U) (a : Fin d → α₁) : Option α₁ := by
  classical
  exact
    if _h_cons :
        ∃ b : α₂, ∀ j : Fin d, I.proj (rightNeighbor vu.1 j, vu.1) (a j) = b then
      if h_idx : ∃ i : Fin d, rightNeighbor vu.1 i = vu.2 then
        some (a h_idx.choose)
      else
        none
    else
      none

/--
**Flip Sides** (the only new step in Section 5.4).

Convert a right-`d`-regular Label-Cover `I` into the flipped instance
`flipSides I d rightNeighbor` whose left vertex set is `V` (original right)
and whose right vertex set is `U` (original left). New left alphabet is
`Fin d → α₁` (a vector of `d` original left-labels), new right alphabet is
`Option α₁`.
-/
def flipSides
    [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ)
    (rightNeighbor : V → Fin d → U) :
    LabelCover V U (Fin d → α₁) (Option α₁) where
  edges :=
    (Finset.univ : Finset (V × Fin d)).image
      (fun p => (p.1, rightNeighbor p.1 p.2))
  proj := flipSidesProj I d rightNeighbor
  -- The flipped graph has new left/right vertex sets; we use the default
  -- (no restriction) `validLeftLabel`. The "validity" semantics for the
  -- flipped instance differs from the original (left labels are now d-tuples
  -- at right-vertex `v`, not single labels at U).
  validLeftLabel := fun _ => True

/-- Evaluation lemma: when `(a_1, …, a_d)` is `v`-consistent and
`u = rightNeighbor v i`, `flipSidesProj` returns `Some (a i)`. -/
theorem flipSidesProj_eval_some
    [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ) (rightNeighbor : V → Fin d → U)
    (h_inj : ∀ v, Function.Injective (rightNeighbor v))
    (v : V) (i : Fin d) (a : Fin d → α₁)
    (h_cons : ∃ b : α₂, ∀ j : Fin d,
        I.proj (rightNeighbor v j, v) (a j) = b) :
    flipSidesProj I d rightNeighbor (v, rightNeighbor v i) a = some (a i) := by
  classical
  unfold flipSidesProj
  rw [dite_eq_left h_cons]
  have h_idx : ∃ i₀ : Fin d, rightNeighbor v i₀ = rightNeighbor v i := ⟨i, rfl⟩
  rw [dite_eq_left h_idx]
  congr 1
  -- `rightNeighbor v` is injective, so the chosen index is `i`
  have h_choose : rightNeighbor v h_idx.choose = rightNeighbor v i := h_idx.choose_spec
  exact congrArg a (h_inj v h_choose)

/-! ### Completeness of flipSides — value 1 is preserved -/

/-- If `L = (L₁, L₂)` satisfies every edge of `I` (a right-`d`-regular
LabelCover), the lifted labeling
`L'₁ v := fun j => L₁ (rightNeighbor v j)`, `L'₂ u := some (L₁ u)`
satisfies every edge of `flipSides I d rightNeighbor`. -/
theorem flipSides_complete
    [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ)
    (rightNeighbor : V → Fin d → U)
    (h_inj : ∀ v, Function.Injective (rightNeighbor v))
    (h_edges : ∀ v (j : Fin d), (rightNeighbor v j, v) ∈ I.edges)
    (L : Labeling U V α₁ α₂)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    ∀ e' ∈ (flipSides I d rightNeighbor).edges,
      (flipSides I d rightNeighbor).SatisfiesEdge
        (⟨fun v (j : Fin d) => L.1 (rightNeighbor v j),
          fun u => some (L.1 u)⟩ : Labeling V U (Fin d → α₁) (Option α₁))
        e' := by
  classical
  intro e' he'
  -- `e' = (v, rightNeighbor v i)` for some `v`, `i`
  unfold flipSides at he'
  rcases Finset.mem_image.mp he' with ⟨⟨v, i⟩, _, rfl⟩
  show (flipSides I d rightNeighbor).proj (v, rightNeighbor v i)
        (fun j : Fin d => L.1 (rightNeighbor v j)) = some (L.1 (rightNeighbor v i))
  show flipSidesProj I d rightNeighbor (v, rightNeighbor v i)
        (fun j : Fin d => L.1 (rightNeighbor v j)) = some (L.1 (rightNeighbor v i))
  -- the tuple at `v` is consistent, with common value `b := L.2 v`
  apply flipSidesProj_eval_some I d rightNeighbor h_inj v i
  refine ⟨L.2 v, ?_⟩
  intro j
  exact hL _ (h_edges v j)

/-! ### Soundness of flipSides — restricted to non-`None` right labelings -/

/-- When `L'₂(u)` is always `Some x_u`, each `flipSides`-satisfied edge
`(v, u_i)` forces `v` to be consistent at `L'₁(v)` and `L'₁(v)_i = x_{u_i}`. -/
theorem flipSides_satEdge_implies
    [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ) (rightNeighbor : V → Fin d → U)
    (h_inj : ∀ v, Function.Injective (rightNeighbor v))
    (v : V) (i : Fin d)
    (L'₁ : V → Fin d → α₁) (L'₂ : U → Option α₁) {x : α₁}
    (h_L'₂ : L'₂ (rightNeighbor v i) = some x)
    (h_sat : (flipSides I d rightNeighbor).proj (v, rightNeighbor v i) (L'₁ v) =
              L'₂ (rightNeighbor v i)) :
    (∃ b : α₂, ∀ j : Fin d,
        I.proj (rightNeighbor v j, v) (L'₁ v j) = b) ∧ L'₁ v i = x := by
  classical
  rw [h_L'₂] at h_sat
  show
    (∃ b, ∀ j, I.proj (rightNeighbor v j, v) (L'₁ v j) = b) ∧ L'₁ v i = x
  -- case split inside `flipSidesProj`
  have : (flipSides I d rightNeighbor).proj (v, rightNeighbor v i) (L'₁ v) =
          flipSidesProj I d rightNeighbor (v, rightNeighbor v i) (L'₁ v) := rfl
  rw [this] at h_sat
  unfold flipSidesProj at h_sat
  by_cases h_cons :
      ∃ b : α₂, ∀ j : Fin d, I.proj (rightNeighbor v j, v) (L'₁ v j) = b
  swap
  · rw [dite_eq_right h_cons] at h_sat
    simp at h_sat
  rw [dite_eq_left h_cons] at h_sat
  have h_idx : ∃ i₀ : Fin d, rightNeighbor v i₀ = rightNeighbor v i := ⟨i, rfl⟩
  rw [dite_eq_left h_idx] at h_sat
  have h_chosen_eq : h_idx.choose = i :=
    h_inj v h_idx.choose_spec
  refine ⟨h_cons, ?_⟩
  rw [h_chosen_eq] at h_sat
  exact Option.some.inj h_sat

/-- **Soundness of flipSides (restricted form):** if `I` has value at most `δ`
and `L'` is a flipped-instance labeling whose right component never uses
`None`, then `L'` satisfies at most a `δ`-fraction of edges in `flipSides I`.

This matches the paper's implicit assumption that the right labeling is in
`α₁` (not `Option α₁`); without this restriction, a labeling could trivially
satisfy edges from `v`-inconsistent vertices by setting `L'₂ ≡ None`. -/
theorem flipSides_soundness_some_only
    [DecidableEq U] [Fintype V] [DecidableEq V]
    [DecidableEq α₁] [DecidableEq α₂] [Nonempty α₁] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ)
    (rightNeighbor : V → Fin d → U)
    (h_inj : ∀ v, Function.Injective (rightNeighbor v))
    (h_edges : ∀ v (j : Fin d), (rightNeighbor v j, v) ∈ I.edges)
    (h_edges_eq : I.edges = (Finset.univ : Finset (V × Fin d)).image
        (fun p => (rightNeighbor p.1 p.2, p.1)))
    -- Every left labeling of `I` is valid (as for `validLeftLabel = fun _ => True`).
    (h_valid_all : ∀ L₁ : U → α₁, I.validLeftLabel L₁)
    {δ : ℝ} (hδ : I.ValueAtMost δ)
    (L' : Labeling V U (Fin d → α₁) (Option α₁))
    (h_some : ∀ u, (L'.2 u).isSome) :
    (flipSides I d rightNeighbor).satFrac L' ≤ δ := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α₁›
  obtain ⟨β₀⟩ := ‹Nonempty α₂›
  -- `x : U → α₁` strips `some` from `L'.2`
  let x : U → α₁ := fun u => (L'.2 u).getD a₀
  have h_eq_some : ∀ u, L'.2 u = some (x u) := by
    intro u
    have hs := h_some u
    rcases h_u : L'.2 u with _ | y
    · simp [h_u] at hs
    · simp [x, h_u]
  -- `L₂ v` is the common value `b` when the tuple at `v` is consistent, `β₀` otherwise
  let L₂ : V → α₂ := fun v =>
    if h : ∃ b : α₂, ∀ j : Fin d, I.proj (rightNeighbor v j, v) (L'.1 v j) = b then
      h.choose
    else
      β₀
  let L : Labeling U V α₁ α₂ := (x, L₂)
  -- `|I.edges| = |I'.edges|`
  have h_inj1 : Function.Injective
      (fun p : V × Fin d => (p.1, rightNeighbor p.1 p.2)) := by
    intros p₁ p₂ h
    obtain ⟨v₁, i₁⟩ := p₁
    obtain ⟨v₂, i₂⟩ := p₂
    simp at h
    obtain ⟨h_v, h_u⟩ := h
    subst h_v
    have h_i : i₁ = i₂ := h_inj v₁ h_u
    subst h_i
    rfl
  have h_inj2 : Function.Injective
      (fun p : V × Fin d => (rightNeighbor p.1 p.2, p.1)) := by
    intros p₁ p₂ h
    obtain ⟨v₁, i₁⟩ := p₁
    obtain ⟨v₂, i₂⟩ := p₂
    simp at h
    obtain ⟨h_u, h_v⟩ := h
    subst h_v
    have h_i : i₁ = i₂ := h_inj v₁ h_u
    subst h_i
    rfl
  have h_card_eq : I.edges.card = (flipSides I d rightNeighbor).edges.card := by
    rw [h_edges_eq]
    show ((Finset.univ : Finset (V × Fin d)).image _).card =
          ((Finset.univ : Finset (V × Fin d)).image _).card
    rw [Finset.card_image_of_injective _ h_inj2,
        Finset.card_image_of_injective _ h_inj1]
  -- Each satisfied edge of `I'` gives a satisfied edge of `I` under `(v, u) ↦ (u, v)`,
  -- so `# I'-sat ≤ # I-sat ≤ δ · |I.edges| = δ · |I'.edges|`.
  by_cases h_E'_zero : (flipSides I d rightNeighbor).edges.card = 0
  · -- no edges: the value is 0
    unfold LabelCover.satFrac
    rw [ite_eq_left h_E'_zero]
    -- `0 ≤ δ`, from `hδ` on `(x, L₂)`
    have h_L_sat := hδ L (h_valid_all _)
    have h_L_sat_nn : 0 ≤ I.satFrac L := by
      unfold LabelCover.satFrac
      by_cases h_I_zero : I.edges.card = 0
      · rw [ite_eq_left h_I_zero]
      · rw [ite_eq_right h_I_zero]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  push Not at h_E'_zero
  have h_E'_pos : 0 < (flipSides I d rightNeighbor).edges.card :=
    Nat.pos_of_ne_zero h_E'_zero
  have h_I_pos : 0 < I.edges.card := by rw [h_card_eq]; exact h_E'_pos
  have h_I_card_ne : (I.edges.card : ℝ) ≠ 0 := by exact_mod_cast h_I_pos.ne'
  unfold LabelCover.satFrac
  rw [ite_eq_right h_E'_zero]
  have h_L_sat := hδ L (h_valid_all _)
  unfold LabelCover.satFrac at h_L_sat
  rw [ite_eq_right h_I_pos.ne'] at h_L_sat
  let swap : V × U → U × V := fun e' => (e'.2, e'.1)
  have h_swap_inj : Function.Injective swap := by
    intros e₁ e₂ heq
    obtain ⟨v₁, u₁⟩ := e₁
    obtain ⟨v₂, u₂⟩ := e₂
    simp [swap] at heq
    obtain ⟨h₁, h₂⟩ := heq
    simp [h₁, h₂]
  -- the swap of an `I'`-satisfied edge is an `I`-satisfied edge
  have h_image_sub :
      ((flipSides I d rightNeighbor).edges.filter
        ((flipSides I d rightNeighbor).SatisfiesEdge L')).image swap ⊆
      I.edges.filter (I.SatisfiesEdge L) := by
    intros y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨e', he', rfl⟩
    rw [Finset.mem_filter] at he'
    rcases he' with ⟨he'_mem, he'_sat⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · -- `swap e' = (e'.2, e'.1) ∈ I.edges`
      unfold flipSides at he'_mem
      rcases Finset.mem_image.mp he'_mem with ⟨⟨v, i⟩, _, heq⟩
      simp [swap]
      rw [← heq]; exact h_edges v i
    · -- `L` satisfies `swap e'` in `I`
      unfold flipSides at he'_mem
      rcases Finset.mem_image.mp he'_mem with ⟨⟨v, i⟩, _, heq⟩
      subst heq
      show I.proj (rightNeighbor v i, v) (x (rightNeighbor v i)) = L₂ v
      have h_sat_eq : (flipSides I d rightNeighbor).proj (v, rightNeighbor v i) (L'.1 v) =
          L'.2 (rightNeighbor v i) := he'_sat
      have h_ext := flipSides_satEdge_implies I d rightNeighbor h_inj v i
        L'.1 L'.2 (h_eq_some (rightNeighbor v i)) h_sat_eq
      obtain ⟨h_cons, h_L'₁_eq⟩ := h_ext
      have h_chosen := h_cons.choose_spec i
      rw [← h_L'₁_eq]
      show I.proj (rightNeighbor v i, v) (L'.1 v i) = L₂ v
      rw [h_chosen]
      show h_cons.choose = L₂ v
      show h_cons.choose = (if h : ∃ b, ∀ j, I.proj (rightNeighbor v j, v) (L'.1 v j) = b
                            then h.choose else β₀)
      rw [dite_eq_left h_cons]
  have h_sat_le : ((flipSides I d rightNeighbor).edges.filter
      ((flipSides I d rightNeighbor).SatisfiesEdge L')).card ≤
      (I.edges.filter (I.SatisfiesEdge L)).card := by
    calc ((flipSides I d rightNeighbor).edges.filter
            ((flipSides I d rightNeighbor).SatisfiesEdge L')).card
        = (((flipSides I d rightNeighbor).edges.filter
            ((flipSides I d rightNeighbor).SatisfiesEdge L')).image swap).card :=
          (Finset.card_image_of_injective _ h_swap_inj).symm
      _ ≤ (I.edges.filter (I.SatisfiesEdge L)).card :=
          Finset.card_le_card h_image_sub
  rw [h_card_eq] at h_L_sat
  calc ((flipSides I d rightNeighbor).edges.filter
          ((flipSides I d rightNeighbor).SatisfiesEdge L')).card /
        ((flipSides I d rightNeighbor).edges.card : ℝ)
      ≤ (I.edges.filter (I.SatisfiesEdge L)).card /
          ((flipSides I d rightNeighbor).edges.card : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by exact_mod_cast h_E'_pos.le)
        exact_mod_cast h_sat_le
    _ ≤ δ := h_L_sat

/-! ### The combined regularizing transformation (Lemma 5.9) -/

/--
**Lemma 5.9 (Regularizing transformation).**

The full regularization chain composes:
1. `degreeReduce` — makes I right-regular with right degree `d`,
2. `flipSides`   — swaps `U`/`V`, lifting right alphabet to `Option α₁`,
3. `degreeReduce` — restores right regularity on the swapped graph,
4. `alphabetReduce` — shrinks the right alphabet via a code.

Because `flipSides` returns a `LabelCover` over `(V_post_deg, U)` with
alphabet `(Fin d → α₁, Option α₁)`, the second `degreeReduce` and
`alphabetReduce` operate on that swapped graph. The overall vertex and
alphabet types are determined by the choices of expanders/codes; the
soundness chain accumulates `2λ + 3η` over the input soundness `δ`.
-/
noncomputable def regularizeLC
    [DecidableEq U] [Fintype U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    -- Setup for first degree reduction
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree₁ : V → ℕ)
    (rightNeighbor₁ : ∀ v, Fin (rightDegree₁ v) → U)
    {d : ℕ}
    (expanders₁ : ∀ v, Wv v → Fin d → Fin (rightDegree₁ v))
    -- The first degreeReduce output is right-d-regular.
    -- For flipSides we need a `rightNeighbor` of type `(Σ v, Wv v) → Fin d → U`.
    -- This comes from `rightNeighbor₁ v ∘ expanders₁ v i : Fin d → U`.
    -- (i.e., neighbors of new right vertex (v, i) in the degree-reduced graph.)
    -- Setup for second degree reduction
    {W₂ : U → Type*} [∀ u, Fintype (W₂ u)] [∀ u, DecidableEq (W₂ u)]
    (rightDegree₂ : U → ℕ)
    (rightNeighbor₂ : ∀ u, Fin (rightDegree₂ u) → (Σ v, Wv v))
    (expanders₂ : ∀ u, W₂ u → Fin d → Fin (rightDegree₂ u))
    -- Setup for alphabet reduction at the end
    [DecidableEq α₁]
    {σ : Type*} {k : ℕ}
    (C : Option α₁ → Fin k → σ) :
    LabelCover (Σ v, Wv v) ((Σ u, W₂ u) × Fin k) (Fin d → α₁) σ :=
  let I₁ := degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁
  -- `I₁ : LabelCover U (Σ v, Wv v) α₁ α₂`
  let I₂ : LabelCover (Σ v, Wv v) U (Fin d → α₁) (Option α₁) :=
    flipSides I₁ d (fun (vw : Σ v, Wv v) (k : Fin d) =>
      rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 k))
  let I₃ := degreeReduce I₂ rightDegree₂ rightNeighbor₂ expanders₂
  -- `I₃ : LabelCover (Σ v, Wv v) (Σ u, W₂ u) (Fin d → α₁) (Option α₁)`
  let I₄ := alphabetReduce I₃ C
  -- `I₄ : LabelCover (Σ v, Wv v) ((Σ u, W₂ u) × Fin k) (Fin d → α₁) σ`
  I₄

/-! ### Restricted ValueAtMost for chaining soundness through flipSides

Because `flipSides` uses `Option α₁` as its right alphabet, the unrestricted
`ValueAtMost` on flipped instances does not propagate cleanly: a labeling
`L'₂ ≡ none` together with an inconsistent `L'₁` can game the construction.
We introduce a restricted notion that quantifies only over labelings whose
right component is `Some`-valued everywhere, which is the regime in which the
paper's value-preservation argument applies. -/

/-- `ValueAtMost_someOnly I δ` says every labeling `L` of `I` (which has
`Option β` as its right alphabet) whose right component never returns `none`
has `satFrac L ≤ δ`. -/
def ValueAtMost_someOnly {U₀ V₀ αL β : Type*} [DecidableEq β]
    (I : LabelCover U₀ V₀ αL (Option β)) (δ : ℝ) : Prop :=
  ∀ L : Labeling U₀ V₀ αL (Option β),
    (∀ v : V₀, (L.2 v).isSome) → I.satFrac L ≤ δ

/-- `flipSides_soundness_some_only` stated as a `ValueAtMost_someOnly` conclusion: if `I` is
right-`d`-regular with edges listed injectively by `rightNeighbor`, every left labeling of `I`
is valid, and `I` has value at most `δ`, then `flipSides I` has Some-only value at most `δ`. -/
theorem flipSides_someOnly_of_valueAtMost
    [DecidableEq U] [Fintype V] [DecidableEq V]
    [DecidableEq α₁] [DecidableEq α₂] [Nonempty α₁] [Nonempty α₂]
    (I : LabelCover U V α₁ α₂)
    (d : ℕ)
    (rightNeighbor : V → Fin d → U)
    (h_inj : ∀ v, Function.Injective (rightNeighbor v))
    (h_edges : ∀ v (j : Fin d), (rightNeighbor v j, v) ∈ I.edges)
    (h_edges_eq : I.edges = (Finset.univ : Finset (V × Fin d)).image
        (fun p => (rightNeighbor p.1 p.2, p.1)))
    (h_valid_all : ∀ L₁ : U → α₁, I.validLeftLabel L₁)
    {δ : ℝ} (hδ : I.ValueAtMost δ) :
    ValueAtMost_someOnly (flipSides I d rightNeighbor) δ := by
  intro L h_some
  exact flipSides_soundness_some_only I d rightNeighbor h_inj h_edges h_edges_eq h_valid_all hδ L h_some

/-! ### Some-only soundness of degreeReduce — chain step 3

The chain `flipSides → degreeReduce → alphabetReduce` needs a version of
`degreeReduce_soundness` that preserves the Some-only bound. The proof has the same structure
as `degreeReduce_soundness` (general Wv); only the hypothesis
that drives `value_I_ge_via_random_labeling` changes from
`I.ValueAtMost δ` to a `Some`-only version. The constructed I-labeling
inside the random-labeling argument is `Some`-only whenever the original
`L_2'` is, so that hypothesis applies to it. -/

/-- **Some-only degreeReduce soundness** (chain step 3, general Wv form,
specialized to `α₂ = Option β` right alphabet).

Given `ValueAtMost_someOnly I δ` and the standard `degreeReduce` setup,
the degree-reduced instance also satisfies `ValueAtMost_someOnly (· · ·) (δ+λ)`.

The proof follows `degreeReduce_soundness`: it case-splits on `|E'| = 0`,
decomposes `satFrac` via the `X, Y` partitions, applies the expander mixing lemma blockwise,
and closes with `value_I_ge_via_random_labeling` using the `Some`-only
hypothesis applied to the constructed random labelings (which are
`Some`-only).
-/
theorem degreeReduce_soundness_someOnly
    [DecidableEq U] [Fintype V] [DecidableEq V]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    {β : Type*} [DecidableEq β]
    [Fintype β] [Fintype α₁] [Fintype U] [Nonempty α₁] [Nonempty β]
    (I : LabelCover U V α₁ (Option β))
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
    (hδ_some : ValueAtMost_someOnly I δ) :
    ValueAtMost_someOnly (degreeReduce I rightDegree rightNeighbor expanders) (δ + lam) := by
  classical
  have h_card_edges : (I.edges.card : ℝ) = ∑ v : V, (rightDegree v : ℝ) :=
    card_edges_eq_sum_rightDegree I rightDegree rightNeighbor h_bij
  intro L h_some_L
  obtain ⟨L₁, L₂'⟩ := L
  by_cases h_edges_pos : 0 < (degreeReduce I rightDegree rightNeighbor expanders).edges.card
  swap
  · -- no edges: the value is 0, and `0 ≤ δ + lam`
    push Not at h_edges_pos
    have h_edges_zero : (degreeReduce I rightDegree rightNeighbor expanders).edges.card = 0 :=
      Nat.eq_zero_of_le_zero h_edges_pos
    unfold LabelCover.satFrac
    rw [ite_eq_left h_edges_zero]
    rcases ‹Nonempty β› with ⟨β₀⟩
    -- `0 ≤ δ`, from `hδ_some` on the constant labeling `(L₁, fun _ => some β₀)`
    have h_const_sat := hδ_some (L₁, fun _ => some β₀) (fun _ => rfl)
    have h_const_nn : 0 ≤ I.satFrac (L₁, fun _ => some β₀) := by
      unfold LabelCover.satFrac
      by_cases he : I.edges.card = 0
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  -- decompose the value over the blocks `(Xvs, Yvs)`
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
      (∑ v : V, ∑ σ : Option β,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Wv v × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ)) ≤
      ∑ v : V, ∑ σ : Option β,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card)) := by
    apply Finset.sum_le_sum
    intros v _
    apply Finset.sum_le_sum
    intros σ _
    exact h_per_block v σ
  have h_dist : (∑ v : V, ∑ σ : Option β,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) ≤
      (d : ℝ) * (∑ v : V, ∑ σ : Option β,
        ((Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ))) +
      lam * (∑ v : V, (rightDegree v : ℝ)) := by
    rw [show (∑ v : V, ∑ σ : Option β,
        ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
          / (rightDegree v : ℝ) +
        lam * Real.sqrt ((Xvs L₂' v σ).card *
          (Yvs I rightDegree rightNeighbor L₁ v σ).card))) =
        (∑ v : V, ∑ σ : Option β,
          ((d : ℝ) * (Xvs L₂' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card
            / (rightDegree v : ℝ))) +
        (∑ v : V, ∑ σ : Option β,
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
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hlam_nn
      have h_card_v : Fintype.card (Wv v) = rightDegree v := by
        rw [Fintype.card_congr (h_equiv v), Fintype.card_fin]
      have h_cs_v := sum_sqrt_X_Y_le (Wv := Wv) I rightDegree rightNeighbor L₁ L₂' v h_card_v
      rw [h_card_v] at h_cs_v
      exact h_cs_v
  -- random labeling bound, transporting `L₂'` along `h_equiv` to `Fin (rightDegree v)`
  set L₂'' : (Σ v, Fin (rightDegree v)) → Option β :=
    fun p => L₂' ⟨p.1, (h_equiv p.1).symm p.2⟩ with hL₂''_def
  have h_some_L₂'' : ∀ p : Σ v, Fin (rightDegree v), (L₂'' p).isSome := by
    intro p
    exact h_some_L ⟨p.1, (h_equiv p.1).symm p.2⟩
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
  -- random labeling bound, with each random labeling `Some`-only
  have h_random : ∀ idx : ∀ v, Fin (rightDegree v),
      I.satFrac (L₁, fun v => L₂'' ⟨v, idx v⟩) ≤ δ := by
    intro idx
    apply hδ_some
    intro v
    exact h_some_L₂'' ⟨v, idx v⟩
  have h_C := value_I_ge_via_random_labeling I rightDegree rightNeighbor h_bij
    L₁ L₂'' h_random h_rd_pos
  rw [show (∑ v : V, ∑ σ : Option β,
        ((Xvs L₂'' v σ).card * (Yvs I rightDegree rightNeighbor L₁ v σ).card / rightDegree v : ℝ)) =
       (∑ v : V, ∑ σ : Option β,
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
  calc (∑ v : V, ∑ σ : Option β,
        (((Xvs L₂' v σ ×ˢ (Finset.univ : Finset (Fin d))).filter
          (fun p : Wv v × Fin d =>
            expanders v p.1 p.2 ∈ Yvs I rightDegree rightNeighbor L₁ v σ)).card : ℝ))
      ≤ _ := h_sum_le
    _ ≤ (d : ℝ) * (∑ v : V, ∑ σ : Option β,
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

/-- **Completeness for `regularizeLC`.** A labeling `L = (L₁, L₂)` satisfying
every edge of `I` lifts through the four-step chain to a labeling of
`regularizeLC` satisfying every edge.

The lifted labeling has:
- left component `L'₁ : (Σ v, Wv v) → Fin d → α₁`,
  `L'₁ vw j := L.1 (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j))`,
- right component encoded via the code `C` applied to `some (L.1 u_orig)`.

The hypotheses give membership of the intermediate right-neighbor maps at each step
of the chain.
-/
theorem regularizeLC_complete
    [DecidableEq U] [Fintype U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree₁ : V → ℕ)
    (rightNeighbor₁ : ∀ v, Fin (rightDegree₁ v) → U)
    {d : ℕ}
    (expanders₁ : ∀ v, Wv v → Fin d → Fin (rightDegree₁ v))
    {W₂ : U → Type*} [∀ u, Fintype (W₂ u)] [∀ u, DecidableEq (W₂ u)]
    (rightDegree₂ : U → ℕ)
    (rightNeighbor₂ : ∀ u, Fin (rightDegree₂ u) → (Σ v, Wv v))
    (expanders₂ : ∀ u, W₂ u → Fin d → Fin (rightDegree₂ u))
    [DecidableEq α₁]
    {σ : Type*} {k : ℕ}
    (C : Option α₁ → Fin k → σ)
    (L : Labeling U V α₁ α₂)
    -- Right-neighbor membership at each chain step.
    (h_rightNbr₁ : ∀ v (j : Fin (rightDegree₁ v)),
        (rightNeighbor₁ v j, v) ∈ I.edges)
    (h_rightNbr₂ : ∀ u (j : Fin (rightDegree₂ u)),
        (rightNeighbor₂ u j, u) ∈
          (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
            (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j))).edges)
    (h_flip_inj : ∀ vw : Σ v, Wv v, Function.Injective
        (fun (j : Fin d) =>
          rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)))
    (h_flip_edges : ∀ vw : Σ v, Wv v, ∀ j : Fin d,
        (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j), vw) ∈
          (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁).edges)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    ∀ e₄ ∈ (regularizeLC I rightDegree₁ rightNeighbor₁ expanders₁
              rightDegree₂ rightNeighbor₂ expanders₂ C).edges,
      (regularizeLC I rightDegree₁ rightNeighbor₁ expanders₁
              rightDegree₂ rightNeighbor₂ expanders₂ C).SatisfiesEdge
        (⟨fun vw j => L.1 (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)),
          fun (uwk : (Σ u, W₂ u) × Fin k) =>
            C (some (L.1 uwk.1.1)) uwk.2⟩ :
          Labeling (Σ v, Wv v) ((Σ u, W₂ u) × Fin k) (Fin d → α₁) σ)
        e₄ := by
  classical
  -- lift `L` through `I₁ = degreeReduce I`
  have hL₁ : ∀ e ∈ (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁).edges,
      (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁).SatisfiesEdge
        ((L.1, fun (vw : Σ v, Wv v) => L.2 vw.1) :
         Labeling U (Σ v, Wv v) α₁ α₂) e :=
    degreeReduce_complete I rightDegree₁ rightNeighbor₁ expanders₁ L h_rightNbr₁ hL
  -- lift through `I₂ = flipSides I₁`
  have hL₂ : ∀ e ∈ (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
        (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j))).edges,
      (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
        (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j))).SatisfiesEdge
        (⟨fun vw j =>
            (L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1
              (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)),
          fun u => some
            ((L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1 u)⟩ :
          Labeling (Σ v, Wv v) U (Fin d → α₁) (Option α₁)) e :=
    flipSides_complete (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
      (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j))
      h_flip_inj h_flip_edges
      (L.1, fun (vw : Σ v, Wv v) => L.2 vw.1) hL₁
  -- lift through `I₃ = degreeReduce I₂`
  have hL₃ := degreeReduce_complete
    (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
      (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)))
    rightDegree₂ rightNeighbor₂ expanders₂
    (⟨fun vw j =>
        (L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1
          (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)),
      fun u => some
        ((L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1 u)⟩ :
      Labeling (Σ v, Wv v) U (Fin d → α₁) (Option α₁))
    h_rightNbr₂ hL₂
  -- lift through `I₄ = alphabetReduce I₃`
  have hL₄ := alphabetReduce_complete
    (degreeReduce (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
        (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)))
      rightDegree₂ rightNeighbor₂ expanders₂)
    C
    (⟨fun vw j =>
        (L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1
          (rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)),
      fun (uw : Σ u, W₂ u) => some
        ((L.1, fun (vw' : Σ v, Wv v) => L.2 vw'.1).1 uw.1)⟩ :
      Labeling (Σ v, Wv v) (Σ u, W₂ u) (Fin d → α₁) (Option α₁))
    hL₃
  intros e₄ he₄
  unfold regularizeLC
  exact hL₄ e₄ he₄

/-! ### Full soundness chain for `regularizeLC` (Lemma 5.9)

The chain composes:
- step 1: `degreeReduce_soundness` on `I → I₁` adds `λ`.
- step 2: `flipSides_someOnly_of_valueAtMost` lifts `I₁.ValueAtMost (δ+λ)` to
  `ValueAtMost_someOnly I₂ (δ+λ)`.
- step 3: `degreeReduce_soundness_someOnly` preserves the someOnly bound,
  giving `ValueAtMost_someOnly I₃ (δ+2λ)`.
- step 4 (alphabet reduction): requires lifting from `ValueAtMost_someOnly`
  back to `ValueAtMost` on `alphabetReduce I₃`. The standard
  `alphabetReduce_soundness` proof uses the argmax labeling internally;
  the Some-only analysis must be strengthened. Despite its name,
  `h_argmax_someOnly` supplies the full `I₃.ValueAtMost (δ + 2λ)` bound,
  rather than a property of an argmax labeling. The theorem below applies
  step 4 to that input; it does not derive it from steps 1–3.

The final bound is `δ + 2λ + 3η`, matching Figure 3 in the paper. -/

/-- **Lemma 5.9 (Regularizing transformation, soundness chain).**

Given `h_argmax_someOnly : I₃.ValueAtMost (δ + 2λ)` for the second
degree-reduced instance and the code-distance/η hypotheses, alphabet
reduction yields soundness `δ + 2λ + 3η`. This declaration does not derive
the full `ValueAtMost` input from the preceding Some-only bounds.
-/
theorem regularizeLC_soundness
    [DecidableEq U] [Fintype U] [Fintype V] [DecidableEq V] [DecidableEq α₂]
    [Fintype α₂] [Fintype α₁] [Nonempty α₂] [Nonempty α₁]
    {Wv : V → Type*} [∀ v, Fintype (Wv v)] [∀ v, DecidableEq (Wv v)]
    (I : LabelCover U V α₁ α₂)
    (rightDegree₁ : V → ℕ)
    (rightNeighbor₁ : ∀ v, Fin (rightDegree₁ v) → U)
    {d : ℕ}
    (expanders₁ : ∀ v, Wv v → Fin d → Fin (rightDegree₁ v))
    {W₂ : U → Type*} [∀ u, Fintype (W₂ u)] [∀ u, DecidableEq (W₂ u)]
    (rightDegree₂ : U → ℕ)
    (rightNeighbor₂ : ∀ u, Fin (rightDegree₂ u) → (Σ v, Wv v))
    (expanders₂ : ∀ u, W₂ u → Fin d → Fin (rightDegree₂ u))
    [DecidableEq α₁]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {k : ℕ} [Nonempty (Fin k)] [Fintype (Fin k → σ)]
    [DecidableEq (Fin k → σ)] [Fintype (Option α₁)] [DecidableEq (Option α₁)]
    [Nonempty (Option α₁)]
    (C : Option α₁ → Fin k → σ)
    -- hypotheses for the alphabet reduction
    {δ η lam : ℝ}
    (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4)
    -- Full soundness of the second degree-reduced instance is supplied here.
    -- It is not derived from the Some-only chain.
    (h_argmax_someOnly :
      (degreeReduce
        (flipSides (degreeReduce I rightDegree₁ rightNeighbor₁ expanders₁) d
          (fun vw j => rightNeighbor₁ vw.1 (expanders₁ vw.1 vw.2 j)))
        rightDegree₂ rightNeighbor₂ expanders₂).ValueAtMost (δ + 2 * lam)) :
    (regularizeLC I rightDegree₁ rightNeighbor₁ expanders₁
      rightDegree₂ rightNeighbor₂ expanders₂ C).ValueAtMost (δ + 2 * lam + 3 * η) := by
  classical
  unfold regularizeLC
  exact alphabetReduce_soundness _ C hCode hη_pos hη_lt h_argmax_someOnly

/-! The chain pieces (steps 1–3) that the caller can use to establish
`h_argmax_someOnly`:

- `degreeReduce_soundness I … hδ : I₁.ValueAtMost (δ + λ)` (step 1)
- `flipSides_someOnly_of_valueAtMost … : ValueAtMost_someOnly I₂ (δ + λ)` (step 2)
- `degreeReduce_soundness_someOnly … : ValueAtMost_someOnly I₃ (δ + 2λ)` (step 3)

To obtain the standard `I₃.ValueAtMost (δ + 2λ)` needed by step 4, one must
justify a bound for all right labelings, including those using `none`.
An argument about Some-valued argmax choices alone is not the full
`ValueAtMost` assertion supplied by `h_argmax_someOnly`. No such upgrade
is proved here. -/

end

end
end PCP.DinurHarsha
