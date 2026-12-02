import Grassmann.Pseudorandom.FourCorrelation.Expansion
import Grassmann.Pseudorandom.Expansion.Lemma27
import Grassmann.Graph.StarPseudorandom

/-!
# Theorem 2.4 of Khot–Minzer–Safra: pseudorandom sets expand

Theorem 2.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006):

> For every constant `ζ > 0` there exist a constant `ε > 0` and an integer `r ≥ 0`
> such that for all sufficiently large `ℓ` and (after fixing it) for all
> sufficiently large `k`: if `S ⊆ Gr_{k,ℓ}` is `(r, ε)`-pseudorandom then
> `Φ(S) ≥ 1 - ζ`.

**Quantifier order.** The `∃ k₀` sits inside the `∀ ℓ`, so the threshold on `k` may depend on
`ℓ`; this is what "and (after fixing it) for all sufficiently large `k`" means. Moving `k₀`
outside the `∀ ℓ` binder would give a stronger statement than the paper's. We parametrize the
ambient dimension as `k = ell + m` (so `∃ k₀, ∀ k ≥ k₀` becomes `∃ m₀, ∀ m ≥ m₀`), which keeps
truncated subtraction out of every exponent.

The proof is the paper's: Lemma 2.8 turns Grassmann pseudorandomness of `S` into
`H`-pseudorandomness of `S*`, Theorem 2.6 bounds `Φ(S*)`, and Lemma 2.7 transfers the bound back.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-! ## Dyadic thresholds

Both error terms of Lemma 2.7 are of the form `2 ^ (-n)`, so the only analytic input the proof
of Theorem 2.4 needs is that `2 ^ (-n)` eventually drops below any positive constant. -/

/-- For every `c > 0` there is `N` with `2 ^ (-N) ≤ c`. -/
theorem exists_inv_two_pow_le {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ((2 : ℝ) ^ N)⁻¹ ≤ c := by
  obtain ⟨N, hN⟩ := exists_nat_gt c⁻¹
  refine ⟨N, ?_⟩
  have hlt : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have h : c⁻¹ ≤ (2 : ℝ) ^ N := le_of_lt (hN.trans hlt)
  have hcpos : (0 : ℝ) < c⁻¹ := inv_pos.mpr hc
  calc ((2 : ℝ) ^ N)⁻¹ ≤ (c⁻¹)⁻¹ := by
        exact inv_anti₀ hcpos h
    _ = c := inv_inv c

/-- `2 ^ (-n)` is antitone in `n`. -/
theorem inv_two_pow_le_of_le {N n : ℕ} (h : N ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- The `y ∈ L` error of Lemma 2.7, rewritten free of the ambient dimension. -/
theorem two_pow_div_two_pow_add (ell m : ℕ) :
    (2 : ℝ) ^ ell / (2 : ℝ) ^ (ell + m) = ((2 : ℝ) ^ m)⁻¹ := by
  have h : ((2 : ℝ) ^ ell) ≠ 0 := by positivity
  rw [pow_add, div_mul_eq_div_div, div_self h, one_div]

/-- **Theorem 2.4 of Khot–Minzer–Safra** (the contrapositive form of Theorem 1.8). For every
`ζ > 0` there are `ε > 0` and `r` such that for all large `ell`, and then all large `m`, every
`(r, ε)`-pseudorandom set `S` of `ell`-dimensional subspaces of a space of dimension `ell + m`
over `F₂` has expansion `grExpansion m S ≥ 1 - ζ`. -/
theorem theorem24 {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (eps : ℝ) (r : ℕ), 0 < eps ∧
      ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
        ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
          ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V],
            Module.finrank F2 V = ell + m →
            ∀ S : Finset (GrVertex ell V), GrPseudorandom S r eps →
              1 - ζ ≤ grExpansion m S := by
  classical
  -- The error `ζ` is split as `ζ/2` for Theorem 2.6, `ζ/4` for the term `2^(-ell)` of
  -- Lemma 2.7 and `ζ/8` for each copy of `2^(-m)` in its term `2 · 2^ell / 2^(ell+m)`.
  -- Lemma 2.8 holds with the same `ε`, so it adds no error.
  obtain ⟨r, epsBudget, hpos, hmain⟩ :=
    FourCorrelation.theorem26.{u} (ζ := ζ / 2) (by linarith)
  obtain ⟨N1, hN1⟩ := exists_inv_two_pow_le (c := ζ / 4) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_inv_two_pow_le (c := ζ / 8) (by linarith)
  refine ⟨epsBudget, r, hpos, max (2 * r + 1) N1, fun ell hell => ?_⟩
  -- `m0` is chosen *after* `ell`, as the paper's "and (after fixing it)" demands.
  refine ⟨max 1 N2, fun m hm V _ _ _ _ hrank S hS => ?_⟩
  have hmax1 : 2 * r + 1 ≤ ell := le_of_max_le_left hell
  have hlr : 2 * r ≤ ell := by omega
  have hrlt : r < ell + 1 := by omega
  have hell_pos : 0 < ell := by omega
  have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_of_max_le_left hm)
  have : FiniteDimensional F2 V :=
    (Module.finite_iff_finite (R := F2) (M := V)).mpr inferInstance
  -- Lemma 2.8 (sharp form) followed by Theorem 2.6 on `S*`.
  have hstar : HPseudorandom (grStar S) r epsBudget := hS.hPseudorandom_grStar
  have h26 : hGraphExpansion (grStar S) ≥ 1 - ζ / 2 :=
    hmain (selfDualPairing V) (selfDualPairing_orthogonal V) (grStar S)
      (grStar_basisInvariant S) (grStar_boolean S) hrlt hlr epsBudget (le_of_lt hpos) le_rfl
      hstar
  -- Lemma 2.7 transfers the bound back to the Grassmann graph.
  have h27 := lemma27 hrank hell_pos hm_pos S
  rw [hrank, two_pow_div_two_pow_add] at h27
  have hb1 : ((2 : ℝ) ^ ell)⁻¹ ≤ ζ / 4 :=
    (inv_two_pow_le_of_le (le_of_max_le_right hell)).trans hN1
  have hb2 : ((2 : ℝ) ^ m)⁻¹ ≤ ζ / 8 :=
    (inv_two_pow_le_of_le (le_of_max_le_right hm)).trans hN2
  have habs := abs_le.mp h27
  linarith [habs.2]

end Grassmann.Pseudorandom
