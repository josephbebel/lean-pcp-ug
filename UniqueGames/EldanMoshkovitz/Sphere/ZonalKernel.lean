import UniqueGames.EldanMoshkovitz.Sphere.Law
import Gaussian.Sphere.Zonal

/-!
# Replacing an invariant kernel by its zonal polynomial inside a `σ`-integral

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
Lemma 6.2 is proved from the identity

```
∫∫ f(x) f(y) g(⟨x,y⟩) dσ(x)dσ(y) = ∑_{i ≤ ℓ} α_i ‖Proj_{S_i} f‖²_{L²(σ)},
```

which the paper obtains from Schur's lemma / the Funk–Hecke formula.  `Gaussian.Sphere.Zonal`
proves an elementary replacement: an `O(n)`-invariant kernel `K` whose `e_i`-section is a
polynomial `p` satisfies `K x y = q(⟨x,y⟩)` for a one-variable polynomial `q` with
`deg q ≤ deg p`, for unit vectors `x, y`.

This file transfers that pointwise statement to integrals against the uniform measure
`σ = sphereLaw n`.  Since `σ` is carried by the unit sphere (`ae_dotProduct_self_sphereLaw`), the
pointwise identity holds `σ ⊗ σ`-a.e. and the two iterated integrals agree.  No integrability
hypothesis is needed, because the integrands are equal almost everywhere.

The weight is an arbitrary `F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ`; Lemma 6.2 uses
`F x y = f x * f y`.  The kernel `K x y = ⟨x,y⟩^m` satisfies the hypotheses, with `p = X_i^m`
(`Gaussian.exists_zonal_polynomial_dotProduct_pow`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open MeasureTheory Matrix

noncomputable section

variable {n : ℕ}

/-- The dimension is positive as soon as there is an index. -/
lemma pos_of_fin (i : Fin n) : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt

/-- **Inside a `σ`-integral, an `O(n)`-invariant kernel may be replaced by its zonal polynomial.**

`K` is assumed invariant under every co-isometry on unit vectors (`IsCoIsometry Q` unfolds to
`Q Qᵀ = 1`), and its section at the basis vector `e_i` is given by a polynomial `p`:
`K e_i y = p(y)`.  Two distinct indices `i ≠ j` are required, so `n ≥ 2`.  Then there is a
one-variable polynomial `q` of degree at most `p.totalDegree` such that the iterated
`σ`-integrals of `K x y * F x y` and of `q(⟨x,y⟩) * F x y` agree. -/
theorem exists_zonal_polynomial_sphereLaw {K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ a b,
      a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → K (Q *ᵥ a) (Q *ᵥ b) = K a b)
    {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ y, K (Pi.single i (1 : ℝ)) y = MvPolynomial.eval y p)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∃ q : Polynomial ℝ, q.degree ≤ (p.totalDegree : WithBot ℕ) ∧
      ∫ x, ∫ y, K x y * F x y ∂(sphereLaw n) ∂(sphereLaw n)
        = ∫ x, ∫ y, q.eval (x ⬝ᵥ y) * F x y ∂(sphereLaw n) ∂(sphereLaw n) := by
  obtain ⟨q, hq, hval⟩ := Gaussian.exists_zonal_polynomial hK hij p hp
  refine ⟨q, hq, ?_⟩
  have hae := ae_dotProduct_self_sphereLaw (n := n) (pos_of_fin i)
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hae] with y hy
  rw [hval x y hx hy]

end

end UniqueGames.EldanMoshkovitz
