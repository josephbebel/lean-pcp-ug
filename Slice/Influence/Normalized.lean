import Slice.Walk
open Finset

/-! # Normalized influence

The normalized influence of coordinate `i` on a function on the slice: the contribution to the
Dirichlet energy from transitions of the slice walk that remove `i`. Summed over `i` it gives twice
the energy (`sum_normalizedInfluence_eq_two_energy`).
-/

namespace Slice

open BigOperators

variable {n r : ℕ}

noncomputable section

/-- The normalized influence of coordinate `i`: the contribution to the energy from
transitions `S → S' = (S \ {a}) ∪ {b}` of the slice walk with `a = i`,

`Inf^norm_i(f) = (1 / (|Slice n r| · r(n - r))) ∑_S ∑_{(a,b), a = i} (f(S) - f(S'))²`,

that is, `𝔼_{S,(a,b)}[(f(S) - f(S'))² · 1_{a=i}]` for a uniform state and a uniform transition out
of it. With this normalization `∑_i Inf^norm_i(f) = 2 ℰ(f)`
(`sum_normalizedInfluence_eq_two_energy`). -/
def normalizedInfluence (f : Slice n r → ℝ) (i : Fin n) : ℝ :=
  (Finset.univ : Finset (Slice n r)).sum fun S =>
    ((transitions S).filter (fun ab => ab.1 = i)).attach.sum fun ab =>
      by
        have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
          have : ab.1 ∈ (transitions S).filter (fun ab => ab.1 = i) := ab.2
          exact Finset.mem_filter.mp this |>.1
        exact (f S - f (step S ab.1.1 ab.1.2 hmem)) ^ 2
  / ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))

end
end Slice
