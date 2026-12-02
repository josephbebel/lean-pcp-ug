import Slice.SymmetricGroup.AnalyticContraction

/-!
# Fourth moment of analytically global functions on the symmetric group

Corollary 6.12 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*:
if `F : S_n → ℝ` has degree at most `d`, `d + 10 ≤ n`, and `F` has an analytically global
layered normalized representation with parameter `ε`, then `E[F⁴] ≤ 2^(40 d²) ε²`
(`pow_four_mean_le_of_analyticallyGlobal`). The proof is
`AnalyticContraction.layered_permFourthMoment_le`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- Filmus–Kindler–Lifshitz–Minzer, §6, Corollary 6.12: for `d + 10 ≤ n`, a function of degree
at most `d` on `S_n` with an analytically global layered normalized representation has fourth
moment at most `2^(40*d^2)*ε^2`. -/
theorem pow_four_mean_le_of_analyticallyGlobal {n d : ℕ} {ε : ℝ}
    (hdn : d + 10 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ)
    (_hdeg : F ∈ Slice.SymmetricGroup.permDegreeLE n d)
    (a : ∀ k, Slice.SymmetricGroup.OrderedTuple k n → Slice.SymmetricGroup.OrderedTuple k n → ℝ)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hglobal : Slice.SymmetricGroup.IsAnalyticallyGlobal d ε a) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := by
  exact Slice.SymmetricGroup.AnalyticContraction.layered_permFourthMoment_le (by omega) F a hrep hglobal

end

end Slice.SymmetricGroup
