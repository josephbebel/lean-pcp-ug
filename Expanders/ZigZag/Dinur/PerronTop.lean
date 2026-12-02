import Expanders.ZigZag.Dinur.EdgeExpander
import Expanders.ZigZag.Dinur.SignedEigenvalue
import PCP.Dinur.Spectral.PerronAllOnes

/-!
# The all-ones Perron top eigenvector `htop` for RVW expanders

The conversion `edgeExpansion_ge_of_lambda2_lt_one` (`Expanders.ZigZag.Dinur.EdgeExpander`) of a
Reingold–Vadhan–Wigderson (RVW) spectral expander into a Dinur edge expander
takes a hypothesis `htop`: at a top eigenindex `i₀` of the converted Dinur graph
`toConstraintGraph G`, the orthonormal eigenbasis member is *exactly* the
normalized all-ones vector `(√|V|)⁻¹ • 𝟙_univ`.  This is the Perron–Frobenius
fact "the top eigenvector of a connected nonnegative regular graph is the positive
all-ones vector".

The Dinur development proves the Perron-uniqueness reduction
`exists_top_index_eigenvectorBasis_eq_normalizedAllOnes`
(`PCP.Dinur.Spectral.PerronAllOnes`): from
* `hreg : G.IsRegularWithLoops d`  (here supplied by `isRegular_toConstraintGraph`,
  `d = 2*D`),
* `hirr : G.adjCountMatrix.IsIrreducible`  (connectivity), and
* `hsign`  (the Perron-positivity sign normalization — mathlib's sorted eigenbasis leaves
  the global sign of the all-ones scale undetermined),

it produces a top index `i₀` with `eigenvalues i₀ = d` and `htop(i₀)`.

This file specializes that to `toConstraintGraph G`: regularity holds by
`isRegular_toConstraintGraph` (`d = 2*D`), so only the connectivity hypothesis `hirr` and the
sign normalization `hsign` remain.  `exists_top_index_htop` gives `∃ i₀, htop(i₀)` in the
form `edgeExpansion_ge_of_lambda2_lt_one` takes, and `edgeExpansion_ge_of_connected` gives
`edgeExpansion ≥ D·(1 − λ) > 0` with `htop` proved.  `Expanders.ZigZag.Dinur.PerronSign`
removes the `hsign` hypothesis.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- **The all-ones Perron top eigenvector for the converted RVW graph.**

For an RVW rotation graph `G : RotationGraph V D` on a nonempty vertex type, whose
Dinur conversion `toConstraintGraph G` has an *irreducible* (connected) adjacency
matrix (`hirr`) and satisfies the Perron-positivity sign normalization
(`hsign`), there is a top eigenindex `i₀` whose orthonormal eigenbasis member is
*exactly* the normalized all-ones vector `(√|V|)⁻¹ • 𝟙_univ`.

Regularity (`isRegular_toConstraintGraph`) needs no hypothesis; the only hypotheses are
connectivity `hirr` and the sign normalization `hsign`.  The conclusion is the `htop`
hypothesis of `edgeExpansion_ge_of_lambda2_lt_one`. -/
theorem exists_top_index_htop [Nonempty V] (G : RotationGraph V D)
    (hirr : (toConstraintGraph G).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : V) (c : ℝ),
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V) → 0 ≤ c) :
    ∃ i₀ : V,
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V) := by
  obtain ⟨i₀, _, htop⟩ :=
    exists_top_index_eigenvectorBasis_eq_normalizedAllOnes
      (isRegular_toConstraintGraph G) hirr hsign
  exact ⟨i₀, htop⟩

/-- **RVW spectral expander ⟶ Dinur edge expander, without the hypothesis `htop`.**

An RVW rotation graph `G` with `0 < D` on a vertex type of size `≥ 2`, whose
conversion `toConstraintGraph G` is connected (`hirr`) and satisfies the
Perron sign normalization (`hsign`), and whose Dinur signed second eigenvalue at the
Perron top index is bounded by `2D·λ` with `λ < 1` (`hμ`, `hlam`), yields a
constraint graph with *strictly positive* edge expansion
`edgeExpansion ≥ D·(1 − λ) > 0`.

This is `edgeExpansion_ge_of_lambda2_lt_one` with its `htop` hypothesis obtained
from connectivity via `exists_top_index_htop`.  The eigenvalue hypothesis `hμ` is stated
for every index `i₀` at which the eigenbasis member is the normalized all-ones vector. -/
theorem edgeExpansion_ge_of_lambda2_lt_one_of_connected [Nonempty V] (hD : 0 < D)
    (G : RotationGraph V D) (hV2 : 2 ≤ Fintype.card V) (lam : ℝ)
    (hirr : (toConstraintGraph G).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : V) (c : ℝ),
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V) → 0 ≤ c)
    (hμ : ∀ i₀ : V,
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V) →
        (toConstraintGraph G).secondSignedEigenvalue i₀ ≤ (2 * D : ℝ) * lam)
    (hlam : lam < 1) :
    (D : ℝ) * (1 - lam) ≤ (toConstraintGraph G).edgeExpansion ∧
      0 < (toConstraintGraph G).edgeExpansion := by
  obtain ⟨i₀, htop⟩ := exists_top_index_htop G hirr hsign
  exact edgeExpansion_ge_of_lambda2_lt_one hD G i₀ hV2 lam htop (hμ i₀ htop) hlam

/-- **RVW spectral expander ⟶ Dinur edge expander, without the hypotheses `htop` and
`hμ`.**

A connected (`hirr`) RVW rotation graph with `0 < D`, vertex count `≥ 2`, and spectral gap
`lambda2 G < 1` yields a constraint graph with strictly positive edge expansion
`edgeExpansion ≥ D·(1 − lambda2 G) > 0`.

This plugs `exists_top_index_htop` (the all-ones top eigenvector, from
connectivity) into `edgeExpansion_ge_of_lambda2`
(`Expanders.ZigZag.Dinur.SignedEigenvalue`), whose eigenvalue-correspondence
hypothesis `hμ` is proved there (`secondSignedEigenvalue_le_lambda2`).  The remaining
hypotheses are connectivity `hirr`, the Perron sign normalization `hsign`, the size bound
`hV2`, and the spectral gap `hlam`. -/
theorem edgeExpansion_ge_of_connected [Nonempty V] (hD : 0 < D)
    (G : RotationGraph V D) (hV2 : 2 ≤ Fintype.card V)
    (hirr : (toConstraintGraph G).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : V) (c : ℝ),
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V) → 0 ≤ c)
    (hlam : lambda2 G < 1) :
    (D : ℝ) * (1 - lambda2 G) ≤ (toConstraintGraph G).edgeExpansion ∧
      0 < (toConstraintGraph G).edgeExpansion := by
  obtain ⟨i₀, htop⟩ := exists_top_index_htop G hirr hsign
  exact edgeExpansion_ge_of_lambda2 hD G i₀ hV2 htop hlam

end Expanders.ZigZag
