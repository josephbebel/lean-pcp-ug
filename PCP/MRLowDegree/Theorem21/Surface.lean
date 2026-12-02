import PCP.MRLowDegree.ManifoldLDT.Nonzero
import PCP.MRLowDegree.Theorem21.Parameters

/-!
# Shared MR Theorem 21 definitions

This file contains the definitions used both by the MR Theorem 21 extraction theorem and by
the nonzero-sampler comparison argument: the error constant `mrTheorem21ErrorConstant` and the
canonical heavy lists for the nonzero sampler.  They are kept in a separate small module so
that the comparison files can refer to them without importing the Theorem 21 proof.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F]
variable [Fintype Fˣ]
variable {m d0 : ℕ}

/--
A named constant (`10^6`) for the `O(δ)` loss in MR Theorem 21.

The proof in the MR low-degree-test paper gives an absolute constant after
propagating the graph partition, list-decoding, dimension-induction, and
degree-reduction losses.  The constant is fixed explicitly here (and generously), so
later theorems do not take an unspecified "MR bound" as a hypothesis.
-/
def mrTheorem21ErrorConstant : ℝ := 10 ^ 6

theorem mrTheorem21ErrorConstant_pos : 0 < mrTheorem21ErrorConstant := by
  norm_num [mrTheorem21ErrorConstant]

/-- Canonical MR Theorem 21 heavy list at threshold `δ` (`mrTheorem21CanonicalHeavyList`),
under the name used for the nonzero sampler. -/
def mrTheorem21CanonicalNonzeroHeavyList
    (B : ManifoldAmbient F m → F) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ) :
    LowDegreeHeavyList (K := F) (n := m) B d0 δ :=
  mrTheorem21CanonicalHeavyList
    (K := K) (F := F) (m := m) (d := d0) (δ := δ) (τ := δ) B
    hδ_pos hδ_lt_two hm hδ_bound

/-- Canonical MR Theorem 21 heavy list at threshold `δ` under the paper's
(coefficient-1) lower bound `mrTheorem21DeltaLowerBoundPaper`, under the name used for the
nonzero sampler. -/
def mrTheorem21CanonicalNonzeroHeavyListPaper
    (B : ManifoldAmbient F m → F) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm3 : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ δ) :
    LowDegreeHeavyList (K := F) (n := m) B d0 δ :=
  mrTheorem21CanonicalHeavyListPaper
    (K := K) (F := F) (m := m) (d := d0) (δ := δ) (τ := δ) B
    hδ_pos hδ_lt_two hm3 hδ_bound

end

end
end PCP.MRLowDegree
