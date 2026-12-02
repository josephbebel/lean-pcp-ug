import Slice.Fourier.Monomial.DegreeBound

/-!
# The Markov operator preserves the polynomial filtration

Each level `polyFilt m k d` is mapped into itself by the Markov operator of the Johnson walk
(`markovOpLinear_map_polyFilt`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- The polynomial filtration level `polyFilt m k d` is mapped into itself by `markovOpLinear`.

It suffices to check the spanning monomials `x_I` with `|I| ≤ d`, and
`markovOpLinear_monomial_degree` puts the image of `x_I` in `polyFilt m k |I|`. -/
lemma markovOpLinear_map_polyFilt (m k d : ℕ) (hk : 0 < k) (hkm : k < m) :
    ∀ f ∈ polyFilt m k d, markovOpLinear f ∈ polyFilt m k d := by
  have h_map_le : Submodule.map markovOpLinear (polyFilt m k d) ≤ polyFilt m k d := by
    rw [polyFilt, Submodule.map_span]
    apply Submodule.span_le.mpr
    intro g hg
    obtain ⟨f, ⟨I, hI_card, hf_eq⟩, hg_eq⟩ := hg
    subst hf_eq hg_eq
    have hmono := markovOpLinear_monomial_degree m k I.card hk hkm I rfl
    exact polyFilt_le_of_le m k hI_card hmono
  intro f hf
  exact h_map_le (Submodule.mem_map_of_mem hf)

end Slice.Fourier
