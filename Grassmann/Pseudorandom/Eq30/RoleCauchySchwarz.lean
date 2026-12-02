import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# Equation (30) Cauchy--Schwarz on the paper frequency roles

The eleven free blocks of equation (29) admit two useful regroupings.  For
Lemma 7.2 they split into a common M1/M3 frequency and independent M1 and M3
private frequencies.  For Lemma 7.3 they split analogously for M4/M2.  This
file performs those two exact finite reindexings around the final
Cauchy--Schwarz inequality.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm
namespace Eq29.PaperFrequency

open Boolean
open scoped BigOperators

/-- TR18-006 equation (30), at the eleven-block Fourier-frequency level.

After Cauchy--Schwarz pairs K1 with K3 and K4 with K2, the two sums of squares
factor along the two paper role decompositions. -/
theorem roleCauchySchwarz
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (f1 : (ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V) → ℝ)
    (f2 : (ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) → ℝ)
    (f3 : (ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) → ℝ)
    (f4 : (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → V) → ℝ)
    (baseOneLeft : ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (baseOneResidual : TermOneResidual V sigma3 sigma4 psi7a delta1)
    (baseTwoLeft : ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1)
    (baseTwoResidual : TermTwoResidual V d0Right psi7a delta1) :
    (∑ freq : Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1,
        |f1 (kSourceFourOfProduct freq).1 *
          f2 (kSourceFourOfProduct freq).2.1 *
          f3 (kSourceFourOfProduct freq).2.2.1 *
          f4 (kSourceFourOfProduct freq).2.2.2|) ≤
      Real.sqrt
          (∑ shared : ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
            (∑ left : ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
                (f1 (termOneK1SourceOfRoles shared left baseOneResidual)) ^ 2) *
              ∑ residual : TermOneResidual V sigma3 sigma4 psi7a delta1,
                (f3 (termOneK3SourceOfRoles shared baseOneLeft residual)) ^ 2) *
        Real.sqrt
          (∑ shared : ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
            (∑ left : ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
                (f4 (termTwoK4SourceOfRoles shared left baseTwoResidual)) ^ 2) *
              ∑ residual : TermTwoResidual V d0Right psi7a delta1,
                (f2 (termTwoK2SourceOfRoles shared baseTwoLeft residual)) ^ 2) := by
  classical
  let source :
      Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 →
        ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 :=
    kSourceFourOfProduct
  have htermOne :
      (∑ freq : Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1,
          (f1 (source freq).1 * f3 (source freq).2.2.1) ^ 2) =
        ∑ shared : ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right,
          (∑ left : ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
              (f1 (termOneK1SourceOfRoles shared left baseOneResidual)) ^ 2) *
            ∑ residual : TermOneResidual V sigma3 sigma4 psi7a delta1,
              (f3 (termOneK3SourceOfRoles shared baseOneLeft residual)) ^ 2 := by
    rw [← Equiv.sum_comp
      (productEquivTermOneRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm]
    simp only [Fintype.sum_prod_type, source]
    apply Finset.sum_congr rfl
    intro shared _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro left _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro residual _
    change
      (f1 (termOneK1SourceOfRoles shared left residual) *
          f3 (termOneK3SourceOfRoles shared left residual)) ^ 2 = _
    rw [termOneK1SourceOfRoles_residual_irrel shared left residual baseOneResidual,
      termOneK3SourceOfRoles_left_irrel shared left baseOneLeft residual]
    ring
  have htermTwo :
      (∑ freq : Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1,
          (f2 (source freq).2.1 * f4 (source freq).2.2.2) ^ 2) =
        ∑ shared : ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
          (∑ left : ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
              (f4 (termTwoK4SourceOfRoles shared left baseTwoResidual)) ^ 2) *
            ∑ residual : TermTwoResidual V d0Right psi7a delta1,
              (f2 (termTwoK2SourceOfRoles shared baseTwoLeft residual)) ^ 2 := by
    rw [← Equiv.sum_comp
      (productEquivTermTwoRoles V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm]
    simp only [Fintype.sum_prod_type, source]
    apply Finset.sum_congr rfl
    intro shared _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro left _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro residual _
    change
      (f2 (termTwoK2SourceOfRoles shared left residual) *
          f4 (termTwoK4SourceOfRoles shared left residual)) ^ 2 = _
    rw [termTwoK4SourceOfRoles_residual_irrel shared left residual baseTwoResidual,
      termTwoK2SourceOfRoles_left_irrel shared left baseTwoLeft residual]
    ring
  refine (sum_abs_four_factor_le_sqrt_pair_product
    (fun freq => f1 (source freq).1)
    (fun freq => f2 (source freq).2.1)
    (fun freq => f3 (source freq).2.2.1)
    (fun freq => f4 (source freq).2.2.2)).trans_eq ?_
  rw [htermOne, htermTwo]

end Eq29.PaperFrequency
end Fourier.NormalForm
end Grassmann.Pseudorandom
