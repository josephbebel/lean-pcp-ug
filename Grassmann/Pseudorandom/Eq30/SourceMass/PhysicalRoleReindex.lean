import Grassmann.Pseudorandom.Eq30.Physical.ConstraintGuard

/-!
# Physical square guard reindexed into equation-(29) roles

The genuine fourth-row live target guard is converted into the eleven
equation-(29) frequency roles while the retained fourth static frequency
remains outside.  This is an exact complete-source identity.  It must not be
specialized to a target-dependent square-root mass: doing so repeats the
physical target over its complete-source fiber underneath the square root.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The genuine fourth-live target guard reindexes exactly into the eleven
equation-(29) roles, with the complete fourth source retained outside. -/
theorem MainTheorem.Eq30.sum_clean_fourthLiveGuard_eq_paperRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype
      (MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V)]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight :
      MainTheorem.Eq30.FirstCleanFrequency data V →
        MainTheorem.Eq30.SecondCleanFrequency data V →
          MainTheorem.Eq30.ThirdCleanFrequency data V →
            MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V → ℝ) :
    (∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
      ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
        ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ fourth : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
            weight first second third fourth *
              if data.source.fourthLiveFrequency A hnormal data.hUsup fourth =
                  dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
                    dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
                      dualFrequencyAction
                        (Basis26.ThirdRow.k3Map data) third
                then 1 else 0) =
      data.source.paperReindexedConstraintSum A hnormal data.hUsup
        (fun source =>
          weight source.1.1 source.1.2.1 source.1.2.2.1
            (data.source.completeFourthFrequency source)) := by
  classical
  calc
    (∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
          ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
            ∑ fourth :
                MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
              weight first second third fourth *
                if data.source.fourthLiveFrequency A hnormal data.hUsup fourth =
                    dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
                      dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
                        dualFrequencyAction
                          (Basis26.ThirdRow.k3Map data) third
                  then 1 else 0) =
        data.source.physicalConstraintSum A hnormal data.hUsup
          (fun source =>
            weight source.1.1 source.1.2.1 source.1.2.2.1
              (data.source.completeFourthFrequency source)) :=
      MainTheorem.Eq30.sum_clean_fourthLiveGuard_eq_physicalConstraint
        data hnormal weight
    _ = data.source.paperReindexedConstraintSum
          A hnormal data.hUsup
          (fun source =>
            weight source.1.1 source.1.2.1 source.1.2.2.1
              (data.source.completeFourthFrequency source)) :=
      data.source.physicalFourSourceConstraint_reindex
        A hnormal data.hUsup B hB _

end Grassmann.Pseudorandom
