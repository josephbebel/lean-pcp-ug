import PCP.DinurHarsha.AlphabetReduction
import PCP.DinurHarsha.DegreeReduction

/-!
# Section 5.3 — Reduced Verifier (Lemma 5.8)

This file combines the alphabet reduction (Theorem 5.7) and degree reduction
(Theorem 5.4) into a single transformation `reduceLC`, which sequentially:

1. Applies `alphabetReduce` (proof-alphabet reduction via a code).
2. Applies `degreeReduce` (proof-degree reduction via expanders).

The composed soundness loss is `3η + λ`.

In the language of robust PCPs (Lemma 5.8 of the paper), this corresponds to a
verifier `red_ε V` with proof alphabet of size `O(1/ε⁶)`, proof degree
`O(1/ε²)`, and soundness error increased by `O(ε)` (taking `η = ε/4` and
`λ = ε/4`).
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

variable {U V α₁ α₂ σ : Type*} {k : ℕ}

/-! ### The reduced Label-Cover instance -/

/--
**Reduced Label-Cover instance** (Lemma 5.8). Apply alphabet reduction with
code `C : α₂ → Fin k → σ`, then degree reduction with expander map
`expanders` on the resulting graph's right side `V × Fin k`.

Returns a Label-Cover with both reduced alphabet and bounded right-degree.
-/
def reduceLC
    [DecidableEq U] [Fintype V] [DecidableEq V]
    (I : LabelCover U V α₁ α₂)
    (C : α₂ → Fin k → σ)
    {Wv : (V × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    -- Right neighbourhoods of the alphabet-reduced instance, used by the degree reduction.
    (rightDegree : V × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → U)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi)) :
    LabelCover U (Σ vi, Wv vi) α₁ σ :=
  degreeReduce (alphabetReduce I C) rightDegree rightNeighbor expanders

/-! ### Completeness — value 1 is preserved -/

/-- Completeness of `reduceLC`: a satisfying labeling for `I` lifts to a
satisfying labeling for the reduced instance. -/
theorem reduceLC_complete
    [DecidableEq U] [Fintype V] [DecidableEq V]
    (I : LabelCover U V α₁ α₂)
    (C : α₂ → Fin k → σ)
    {Wv : (V × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : V × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → U)
    {d : ℕ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (L : Labeling U V α₁ α₂)
    (h_rightNeighbor : ∀ vi (j : Fin (rightDegree vi)),
        (rightNeighbor vi j, vi) ∈ (alphabetReduce I C).edges)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    ∀ e' ∈ (reduceLC I C rightDegree rightNeighbor expanders).edges,
      (reduceLC I C rightDegree rightNeighbor expanders).SatisfiesEdge
        (L.1,
          fun (vi_w : Σ vi, Wv vi) => C (L.2 vi_w.1.1) vi_w.1.2)
        e' := by
  classical
  -- Step 1: alphabetReduce_complete gives the lifted (α₁, σ)-labeling.
  have h_alph_complete := alphabetReduce_complete I C L hL
  -- Step 2: degreeReduce_complete lifts further to (Σ vi, Wv vi).
  have h_deg_complete :=
    degreeReduce_complete (alphabetReduce I C) rightDegree rightNeighbor expanders
      (L.1, fun (vi : V × Fin k) => C (L.2 vi.1) vi.2)
      h_rightNeighbor h_alph_complete
  -- Step 3: assemble.
  intro e' he'
  unfold reduceLC
  exact h_deg_complete e' he'

/-! ### Soundness — Lemma 5.8 -/

/-- **Lemma 5.8 (Reduced Verifier).** Given `I` of value at most `δ`, a code
`C` of relative distance at least `1 - η³` with `0 < η < 1/4`, and expanders with
second-eigenvalue parameter `λ ≥ 0` on the right neighbourhoods of `alphabetReduce I C`
(compatible with `rightNeighbor`, which must enumerate the neighbourhoods bijectively), the
reduced instance has value at most `δ + 3η + λ`.

The proof composes `alphabetReduce_soundness` and `degreeReduce_soundness`.
-/
theorem reduceLC_soundness
    [Fintype U] [Fintype V] [Fintype α₁] [Fintype α₂] [Nonempty α₂] [Fintype σ]
    [Nonempty σ]
    [DecidableEq U] [DecidableEq V] [DecidableEq α₂] [DecidableEq σ]
    [Nonempty (Fin k)] [Fintype (Fin k → σ)] [DecidableEq (Fin k → σ)]
    (I : LabelCover U V α₁ α₂)
    (C : α₂ → Fin k → σ)
    {Wv : (V × Fin k) → Type*}
    [∀ vi, Fintype (Wv vi)] [∀ vi, DecidableEq (Wv vi)]
    (rightDegree : V × Fin k → ℕ)
    (rightNeighbor : ∀ vi, Fin (rightDegree vi) → U)
    {d : ℕ} {lam δ η : ℝ}
    (expanders : ∀ vi, Wv vi → Fin d → Fin (rightDegree vi))
    (hExpanders : ∀ vi, Expander (Wv vi) d lam)
    (h_bij : rightNeighborBij (alphabetReduce I C) rightDegree rightNeighbor)
    (h_rd_pos : ∀ vi, 0 < rightDegree vi)
    (h_equiv : ∀ vi, Wv vi ≃ Fin (rightDegree vi))
    (h_compat : ∀ vi i k, expanders vi i k = h_equiv vi ((hExpanders vi).Γ i k))
    (h_inj : Function.Injective
      (fun p : (Σ vi, Wv vi) × Fin d =>
        (rightNeighbor p.1.1 (expanders p.1.1 p.1.2 p.2), p.1)))
    (hd_pos : 0 < d)
    (hlam_nn : 0 ≤ lam)
    (hCode : IsRelativeDistance C (η^3))
    (hη_pos : 0 < η) (hη_lt : η < 1/4)
    (hδ : I.ValueAtMost δ) :
    (reduceLC I C rightDegree rightNeighbor expanders).ValueAtMost (δ + 3 * η + lam) := by
  classical
  -- Step 1: alphabetReduce_soundness bounds the value of `alphabetReduce I C`
  -- by `δ + 3η`.
  have h_alph_sound : (alphabetReduce I C).ValueAtMost (δ + 3 * η) :=
    alphabetReduce_soundness I C hCode hη_pos hη_lt hδ
  -- Step 2: degreeReduce_soundness on top adds `λ`.
  have h_red_sound := degreeReduce_soundness (alphabetReduce I C)
    rightDegree rightNeighbor expanders hExpanders h_bij h_rd_pos h_equiv h_compat
    h_inj hd_pos hlam_nn h_alph_sound
  show (degreeReduce (alphabetReduce I C) _ _ _).ValueAtMost _
  exact h_red_sound

end

end
end PCP.DinurHarsha
