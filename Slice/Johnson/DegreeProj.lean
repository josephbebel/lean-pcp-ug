import Slice.Basic
import Slice.Profile.Identity
import Slice.Johnson.Lagrange

/-!
# Degree projections on the slice

The spectral projection `degreeProj d` (notation `f^{=d}`) onto the `d`-th eigenspace of the
Johnson Markov operator, defined by evaluating the Lagrange polynomial `lagrangeProj` at the
operator, together with its linearity lemmas.
-/

namespace Slice

/--
The degree-`d` spectral projection `f^{=d}`, defined by polynomial functional calculus as
`q_d(P) f`, where `P` is the Markov operator of the Johnson walk and `q_d = lagrangeProj m k d` is
the Lagrange polynomial with `q_d(λ_e) = δ_{de}` on the eigenvalues `λ_0, ..., λ_t`. Since `P` is
self-adjoint, `q_d(P)` is the orthogonal projection onto the `λ_d`-eigenspace.

For `0 < k < m` and `d, e ≤ maxDeg m k` this projection is idempotent (`degreeProj_idempotent`),
the projections for `d ≠ e` are orthogonal (`degreeProj_orthog`,
`degreeProj_orthogonal_of_ne`), and `f = ∑_d f^{=d}` (`degreeProj_complete`).
-/
noncomputable def degreeProj {m k : ℕ} [DecidableEq (Fin m)] (d : ℕ) :
    (Slice m k → ℝ) → (Slice m k → ℝ) :=
  fun f => Polynomial.aeval (markovOpLinear (n := m) (m := k)) (lagrangeProj m k d) f

notation:max f "^{=" d "}" => degreeProj d f

/-! ### Linearity of `degreeProj`

`degreeProj d` is the linear map `aeval markovOpLinear (lagrangeProj n r d)`; these lemmas state
its linearity explicitly. -/

/-- `degreeProj d` is additive. -/
lemma degreeProj_map_add {n r d : ℕ} (f g : Slice n r → ℝ) :
    degreeProj d (f + g) = degreeProj d f + degreeProj d g := by
  unfold degreeProj
  rw [map_add]

/-- `degreeProj d` commutes with scalar multiplication. -/
lemma degreeProj_map_smul {n r d : ℕ} (c : ℝ) (f : Slice n r → ℝ) :
    degreeProj d (c • f) = c • degreeProj d f := by
  unfold degreeProj
  rw [map_smul]

/-- `degreeProj d` distributes over finite sums. -/
lemma degreeProj_map_sum {n r d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Slice n r → ℝ) :
    degreeProj d (∑ i ∈ s, f i) = ∑ i ∈ s, degreeProj d (f i) := by
  unfold degreeProj
  rw [map_sum]
end Slice
