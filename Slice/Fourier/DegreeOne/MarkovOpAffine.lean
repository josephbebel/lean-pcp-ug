import Slice.Fourier.DegreeOne.MarkovOpDecomp

/-!
# The Markov operator on the first filtration level

For `f ∈ polyFilt m k 1` with constant part `c`, the Markov operator of the Johnson walk acts
affinely: `P f = c + λ₁ (f - c)` (`markovOp_on_polyFilt_one`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- For `0 < k < m` and `f ∈ polyFilt m k 1` there is a constant `c` (the constant part of `f`)
with `P f = c + λ₁ (f - c)`, equivalently `P f = (1 - λ₁) c + λ₁ f`.

This is a rearrangement of `markovOpLinear_polyFilt_one_decomp`. -/
lemma markovOp_on_polyFilt_one (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ) (hf : f ∈ polyFilt m k 1) :
    ∃ c : ℝ, markovOpLinear f = (fun _ => c) + lambdaDeg m k 1 • (f - (fun _ => c)) := by
  obtain ⟨c, coeffs, hf_decomp, hPf⟩ := markovOpLinear_polyFilt_one_decomp m k hk hkm f hf
  use c
  -- The degree-1 part is f - c
  have h_deg1 : (fun S => ∑ i : Fin m, coeffs i * centeredCoordIndicator i S) = f - (fun _ => c) := by
    ext S
    simp only [Pi.sub_apply]
    have := congr_fun hf_decomp S
    simp only [Pi.add_apply] at this
    linarith
  rw [hPf, h_deg1]


end EigenspaceDimension

end Slice.Fourier
