import Grassmann.Pseudorandom.Expansion.Theorem24

/-!
# Theorem 1.8: non-expanding sets are dense on a zoom slice

Theorem 1.8 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006):

> For every constant `0 < α < 1` there exist a constant `ε > 0` and an integer
> `r ≥ 0` such that for all sufficiently large `ℓ` and (after fixing it) for all
> sufficiently large `k`: if `S ⊆ Gr_{k,ℓ}` has `Φ(S) ≤ α` then there are subspaces
> `A ⊆ B ⊆ F₂^k` with `dim A + codim B ≤ r` and
> `|S ∩ Gr_{k,ℓ}[A,B]| / |Gr_{k,ℓ}[A,B]| ≥ ε`.

It is the contrapositive of Theorem 2.4 (`theorem24`), applied with `ζ = (1 - α)/2`. With this
choice a pseudorandom `S` has `Φ(S) ≥ 1 - ζ = (1 + α)/2 > α`, contradicting `Φ(S) ≤ α`; the value
`ζ = 1 - α` would only give `Φ(S) ≥ α`, which is no contradiction.

**Degenerate cases.** `grExpansion m ∅ = 1` (`grExpansion_empty`), so the hypothesis
`Φ(S) ≤ α < 1` excludes `S = ∅`. `grLocalDensity` divides by `|Gr_{k,ℓ}[A,B]|` and returns `0`
on an empty slice, so no positivity of slice cardinalities is needed. The conclusion
`eps ≤ grLocalDensity S A B` is non-strict, matching the paper's `≥ ε`; it follows from the
negation of `GrPseudorandom S r eps` (Definition 2.3, density `≤ eps` on every admissible slice).
The hypothesis `0 < α` is not used by the proof; it is kept because the paper states it.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- **Theorem 1.8 of TR18-006.** For `0 < α < 1` there are `ε > 0` and `r` such that for all
large enough `ℓ`, and then all large enough `m`, every set `S` of `ℓ`-dimensional subspaces of an
`F₂`-space `V` of dimension `ℓ + m` with expansion `grExpansion m S ≤ α` has density at least `ε` on
some slice `Gr[A, B]` with `A ≤ B` and `dim A + codim B ≤ r`. -/
theorem theorem18 {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (eps : ℝ) (r : ℕ), 0 < eps ∧
      ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
        ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
          ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V],
            Module.finrank F2 V = ell + m →
            ∀ S : Finset (GrVertex ell V), grExpansion m S ≤ α →
              ∃ A B : Submodule F2 V, A ≤ B ∧
                Module.finrank F2 A + submoduleCodim B ≤ r ∧
                eps ≤ grLocalDensity S A B := by
  have hζ : 0 < (1 - α) / 2 := by linarith
  obtain ⟨eps, r, heps, ell0, hmain⟩ := theorem24.{u} hζ
  refine ⟨eps, r, heps, ell0, fun ell hell => ?_⟩
  obtain ⟨m0, hm⟩ := hmain ell hell
  refine ⟨m0, fun m hmm V _ _ _ _ hrank S hΦ => ?_⟩
  by_contra hcon
  -- If no admissible slice has density `≥ eps`, every one has density `< eps`, so `S` is
  -- `(r, eps)`-pseudorandom.
  have hpr : GrPseudorandom S r eps := by
    intro A B hAB hbudget
    by_contra hlt
    exact hcon ⟨A, B, hAB, hbudget, le_of_lt (lt_of_not_ge hlt)⟩
  have hlow : 1 - (1 - α) / 2 ≤ grExpansion m S := hm m hmm V hrank S hpr
  linarith

end Grassmann.Pseudorandom
