import Invariance.FKMW.Applications.Defs

/-!
# Wilson's eigenvalues for `t`-intersecting families

The eigenvalue formula of Wilson's matrix (Theorem 9.5 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*, after Wilson 1984), used for Lemmas 9.6–9.8 there.  The sign
`(-1)^{t-1-e}` of the paper is written as `(-1)^{t+1+e}` (same parity), which avoids a truncated
subtraction.
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

/-- Wilson's eigenvalue `λ_e` of the `t`-intersection matrix on `([n] choose k)`. -/
def wilsonEigenvalue (t k n e : ℕ) : ℝ :=
  1 + (-1 : ℝ) ^ (t + 1 + e) *
    ∑ i ∈ Finset.range t, (-1 : ℝ) ^ i * (Nat.choose (k - 1 - i) (k - t) : ℝ) *
      (Nat.choose (k - e) i : ℝ) * (Nat.choose (n - k - e + i) (k - e) : ℝ) /
        (Nat.choose (n - k - t + i) (k - t) : ℝ)

/-! The paper's Theorem 9.5 and Lemmas 9.6 and 9.7 are false (or meaningless) at `k = t + 1`,
where `λ_{t+2}` is not an eigenvalue and `C(·, k-t-2)` truncates (`ERRATA.md` E135).  The
formalized versions, with that case handled, are `wilson_matrix'`, `stability_fourier'`,
`wilson_eigenvalue_props'`, `wilson_ev_lower_all` and `measure_deficit'`. -/

end

end Applications

end

end Invariance.FKMW
