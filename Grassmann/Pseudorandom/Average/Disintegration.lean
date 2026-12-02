import Probability.Average.Basic
import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration

/-!
# TR18-006 Lemma 7.2 signed companion disintegration

This leaf contains the active equation-(30) Term1 proof surface after signed
square formation and before the M3 companion reindex.  Keeping that surface in
a separate module avoids rebuilding either the legacy Theorem 2.15 monolith or
the complete signed-square development while the final finite transport is
proved.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

open Fourier.NormalForm in
/-- The signed Term1 role-pair mass in the paper's outer expectation order.
The physical prefix is outermost, followed by the private `Qt` tail and the
residual static kernel that remains coupled to the M3 autocorrelation. -/
noncomputable def termOneD1SignedPrefixTailKernelMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg
    (fun a : HVertex (Fin (termOneD1PrefixLength data)) V =>
      Probability.avg
        (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          Probability.avg
            (fun kernel :
                TermOneD1StaticPrefixTailKernel (V := V) data hb =>
              let static :=
                (termOneD1StaticPrefixTailKernelEquiv data hb).symm
                  ((a, Qt), kernel)
              ∑ role1 : TermOneD1RoleAssignment data V,
                ∑ role2 : TermOneD1RoleAssignment data V,
                  termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
                    termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
                      termOneD1RowTwoFixedStaticRoleAutocorrelation data B F
                        static role1 role2)))

open Fourier.NormalForm in
/-- Exact signed-square formation followed by the finite static Fubini split
used in TR18-006 Lemma 7.2.  No M3 Parseval or absolute-value majorant has been
applied, so the shared-frequency companion information is still present. -/
theorem termOneD1SignedFiberSquareMass_eq_prefixTailKernelMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    termOneD1SignedFiberSquareMass data B F =
      termOneD1SignedPrefixTailKernelMass hnormal data hb B F := by
  rw [termOneD1SignedFiberSquareMass_eq_sum_rolePairKernel
    data B hB F hb]
  exact sum_sum_termOneD1K3RolePairKernel_eq_avg_prefix_tail_kernel
    data hb B F

open Fourier.NormalForm in
/-- The physical M1/M3 pair square is exactly the signed fiber square formed in
TR18-006 Lemma 7.2.  In particular, no coefficientwise absolute-value
majorant is introduced before the M1 Fourier square is formed. -/
theorem termOneD1PairSquare_eq_signedFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (termOneCreprFin data) 0 2 =
      termOneD1SignedFiberSquareMass data B F := by
  calc
    MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (termOneCreprFin data) 0 2 =
        MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F :=
      (MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_pairSqMass
        data F).symm
    _ = ∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x :=
      MainTheorem.SignedSquare.termOne_D1_commonAmbientRowProduct_eq_fixedStaticShiftedCompanionMass
        data hb B hB F
    _ = termOneD1SignedFiberSquareMass data B F :=
      sum_termOneD1FirstPairCoeff_mul_fixedStaticCompanion_eq_signedFiberSq
        data B F

end Grassmann.Pseudorandom
