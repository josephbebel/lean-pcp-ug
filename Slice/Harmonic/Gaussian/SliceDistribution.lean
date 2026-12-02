import Slice.Harmonic.Extension.Shift
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Distribution of harmonic functions on Gaussian space and Gaussian slices

A placeholder for Lemma 3.3 of Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance principle
on the slice*. The distribution identity itself is not formalized here.
-/

/-- **Placeholder for the distribution identity** (FKMW Lemma 3.3).

The declaration below concludes only `True`; it does not state or prove equality
of distributions. The intended measure-theoretic result is as follows:

For a harmonic multilinear polynomial f, the distributions of f under Gaussian
measure G_p and under the Gaussian slice measure γ_{p,q} are identical.

This is a consequence of harmonicExtension_shift_invariant: if we sample from
γ_{p,q} (which is G_p conditioned on ∑xᵢ = qn) and add a Gaussian shift Y ~ N(p-q, p(1-p)/n)
to each coordinate, we get G_p. But by shift invariance, F(X + Y) = F(X).

**Reference**: Filmus, Kindler, Mossel, Wimmer, *Invariance principle on the slice*
(CCC 2016), Lemma 3.3. -/
theorem harmonic_gauss_distribution_eq {n r : ℕ} (_f : Slice n r → ℝ) :
    True := by
  trivial

end Slice
