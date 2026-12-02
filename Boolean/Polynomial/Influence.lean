import Boolean.Polynomial.Basic

/-!
# Influences of a multilinear polynomial

The influence `Σ_{S ∋ i} c_S²` of a coordinate, the total influence, the maximum influence, and
the predicate `hasInfluenceBound`.
-/

namespace Boolean
/-- The influence of coordinate i on a multilinear polynomial p is the sum of squared
coefficients of monomials containing i.

For boolean cube: Inf_i[f] = E_{x_{-i}}[(f(x)|_{xᵢ=1} - f(x)|_{xᵢ=-1})²/4]

For multilinear p = Σ_S c_S · ∏_{j∈S} xⱼ:
  Inf_i[p] = Σ_{S ∋ i} c_S² -/
noncomputable def influence {n : ℕ} (p : MultilinearPoly n) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if i ∈ S then (p.coeff S)^2 else 0

/-- Total influence is the sum of all coordinate influences. -/
noncomputable def totalInfluence {n : ℕ} (p : MultilinearPoly n) : ℝ :=
  ∑ i : Fin n, influence p i

/-- Maximum influence over all coordinates. Returns 0 if n = 0. -/
noncomputable def maxInfluence {n : ℕ} (p : MultilinearPoly n) : ℝ :=
  if hn : 0 < n then
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    Finset.sup' Finset.univ Finset.univ_nonempty (fun i => influence p i)
  else 0

/-- A polynomial has τ-bounded influences if all coordinate influences are at most τ. -/
def hasInfluenceBound {n : ℕ} (p : MultilinearPoly n) (τ : ℝ) : Prop :=
  ∀ i : Fin n, influence p i ≤ τ
end Boolean
