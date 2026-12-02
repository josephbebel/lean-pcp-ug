import Games.Fortification.TensorRecursion

/-!
# Unfolding the robustness recursion

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Corollary C.2 (Appendix C, *Parallel repetition from fortification*), and
BSVV Theorem 1.4 (Moshkovitz, *Parallel Repetition from Fortification*: parallel repetition for
robust projection games).

`Games.Fortification.value_tensor_le` gives the one-step recursion

`v (k+1) ≤ v k · (val G + ε) + δ · |A|^k · |B|^k`.

Once the per-step additive error is bounded by a single constant `d`, unfolding the recursion is
a numerical induction, `recursion_bound`:

`v k ≤ c^k + k · d`,

which is BSVV's `val(G^k) ≤ (val(G) + ε)^k + k · ε`. The file also proves the geometric form
`v k ≤ c^k + d / (1 - c)` for `c < 1` (`recursion_bound_geom`).
-/

namespace Games.Fortification

open scoped BigOperators

/-- **Unfolding a contractive affine recursion.**

If `0 ≤ c ≤ 1`, `0 ≤ d`, `v 0 ≤ 1`, and `v (k+1) ≤ v k · c + d` for all `k`, then

`v k ≤ c ^ k + k · d`.

With `c = val(G) + ε` and `d = ε` this is exactly the parallel-repetition bound
`val(G^k) ≤ (val(G) + ε)^k + k · ε` of BSVV / Moshkovitz. -/
theorem recursion_bound {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (v : ℕ → ℝ) (h0 : v 0 ≤ 1) (hstep : ∀ k, v (k + 1) ≤ v k * c + d) :
    ∀ k, v k ≤ c ^ k + k * d := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
      have hkd : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd
      have h1 : v (k + 1) ≤ v k * c + d := hstep k
      have h2 : v k * c ≤ (c ^ k + k * d) * c := mul_le_mul_of_nonneg_right ih hc0
      have h3 : (c ^ k + (k : ℝ) * d) * c = c ^ (k + 1) + ((k : ℝ) * d) * c := by ring
      have h4 : ((k : ℝ) * d) * c ≤ (k : ℝ) * d := by
        nlinarith
      have h5 : ((k : ℕ) + 1 : ℝ) * d = (k : ℝ) * d + d := by ring
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, h5]
      linarith [h1, h2, h3 ▸ h2, h4]

/-- **Unfolding a strictly contractive affine recursion, geometrically.**

If `0 ≤ c < 1`, `0 ≤ d`, `v 0 ≤ 1`, and `v (k+1) ≤ c · v k + d`, then

`v k ≤ c ^ k + d / (1 − c)`.

This is sharper than `recursion_bound` when `c` is bounded away from `1`: the additive term does
not grow with `k`.  With `c = 1 − Δ` and `d = 2ρΔ` this is `(1−Δ)^k + 2ρ`, the corrected
repetition bound of erratum E103 in `Games/MoshkovitzSSE/ERRATA.md`. -/
theorem recursion_bound_geom {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (v : ℕ → ℝ) (h0 : v 0 ≤ 1) (hstep : ∀ k, v (k + 1) ≤ c * v k + d) :
    ∀ k, v k ≤ c ^ k + d / (1 - c) := by
  have hpos : 0 < 1 - c := by linarith
  have hquot : 0 ≤ d / (1 - c) := div_nonneg hd hpos.le
  intro k
  induction k with
  | zero => simpa using by linarith [h0, hquot]
  | succ k ih =>
      have h1 : v (k + 1) ≤ c * v k + d := hstep k
      have h2 : c * v k ≤ c * (c ^ k + d / (1 - c)) := mul_le_mul_of_nonneg_left ih hc0
      -- `c · (c^k + d/(1−c)) + d = c^(k+1) + d/(1−c)` exactly.
      have hexact : c * (c ^ k + d / (1 - c)) + d = c ^ (k + 1) + d / (1 - c) := by
        field_simp
        ring
      linarith [h1, h2, hexact]

/-- The bound of `recursion_bound` when the additive errors `e k` vary with `k` but are all at most
`d` (for instance `e k = δ · N k` for an alphabet count `N k`). -/
theorem recursion_bound_of_le {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (v : ℕ → ℝ) (e : ℕ → ℝ) (h0 : v 0 ≤ 1)
    (hstep : ∀ k, v (k + 1) ≤ v k * c + e k) (he : ∀ k, e k ≤ d) :
    ∀ k, v k ≤ c ^ k + k * d :=
  recursion_bound hc0 hc1 hd v h0 (fun k => (hstep k).trans (by linarith [he k]))

end Games.Fortification
