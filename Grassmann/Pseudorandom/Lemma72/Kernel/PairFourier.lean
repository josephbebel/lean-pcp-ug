import Grassmann.Pseudorandom.Lemma72.Kernel.PairRelationExpansion
import Grassmann.Pseudorandom.Lemma72.FirstCoefficient
import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixPair

/-!
# Fourier expansion of the common-prefix static-pair average in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). In the paper, the first term `Term₁` of equation (30)
(`termOne`) is an average over pairs of static assignments (assignments to the basis-(26)
coordinates held fixed while the live variables `K₁, …, K₄` are Fourier-expanded) with a common
prefix and zero first residual kernel (the `M₁` assignment has zero residual-kernel component).
This file expands that average into a sum over four static frequencies of Fourier coefficients
times the average of a character over the same pairs
(`avg_termOneStaticPairWeight_fourierExpansion`), and identifies the static Fourier coefficients
of the fixed-static row coefficients with full form-(18) coefficients.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v w

/-- Static Fourier transform of one fixed-static form-(18) row coefficient.
The result is the full common-ambient coefficient at the combined
static/live frequency. -/
theorem fourierCoeff_fixedStaticSplitRowCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (staticFrequency : termOneD1StaticIndex data → V)
    (liveFrequency : termOneD1LiveIndex data → V) :
    fourierCoeff B
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor
                data F row static live)
            liveFrequency)
        staticFrequency =
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) row)
        (fun coord =>
          Sum.elim staticFrequency liveFrequency
            (termOneReprSplit data coord)) := by
  exact fourierCoeff_fixedStaticFourierCoeff_ofSplit B
    (termOneReprSplit data)
    (CommonAmbient.Factor.commonAmbientFactor F idx
      (termOneCreprFin data) row)
    staticFrequency liveFrequency

/-- The shared-prefix static-pair average expands into a sum over four static frequencies, whose
kernel is the character average over the pairs satisfying "zero first residual kernel and equal
prefix". -/
theorem avg_termOneStaticPairWeight_fourierExpansion
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {Pair : Type w} [Fintype Pair]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstAssignment thirdAssignment :
      Pair → HVertex (termOneD1StaticIndex data) V) :
    Probability.avg
        (fun pair : Pair =>
          termOneStaticPairWeight data B F
            (firstAssignment pair) (thirdAssignment pair)) =
      ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ left :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5
              data.HN.carriers.phi6,
          ∑ residual :
              Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
            ∑ complement : TermOneD1K3ComplementAssignment data V,
              let firstCoefficient :
                  HVertex (termOneD1StaticIndex data) V → ℝ :=
                fun static =>
                  termOneD1FixedStaticRolePrefixCoeff data B F static
                    (shared, left)
              let thirdCoefficient :
                  HVertex (termOneD1StaticIndex data) V → ℝ :=
                fun static =>
                  fourierCoeff B
                    (fun live : HVertex (termOneD1LiveIndex data) V =>
                      termOneD1CommonAmbientSplitRowFactor
                        data F 2 static live)
                    (eq29ClearedK3TargetPAssemble
                      data.HN.carriers.sigma1 data.HN.carriers.sigma2
                      data.HN.carriers.sigma3 data.HN.carriers.sigma4
                      data.HN.carriers.phi5 data.HN.carriers.phi6
                      data.HN.carriers.psi7a data.HN.carriers.d0Right
                      data.HN.carriers.delta1
                      (Eq29.PaperFrequency.termOneK3SourceOfRoles
                        shared
                        ({ Q := 0, N := 0, P := 0, T := 0 } :
                          Eq29.ClearedFrequency.TermOneLeft V
                            data.HN.carriers.psi7a
                            data.HN.carriers.delta1
                            data.HN.carriers.phi5
                            data.HN.carriers.phi6)
                        residual)
                      complement)
              ∑ fourth : termOneD1StaticIndex data → V,
                ∑ thirdFrequency : termOneD1StaticIndex data → V,
                  ∑ second : termOneD1StaticIndex data → V,
                    ∑ firstFrequency : termOneD1StaticIndex data → V,
                      fourierCoeff B firstCoefficient firstFrequency *
                        fourierCoeff B firstCoefficient second *
                        fourierCoeff B thirdCoefficient thirdFrequency *
                        fourierCoeff B thirdCoefficient fourth *
                        Probability.avg
                          (fun pair : Pair =>
                            hCharacter B
                                (fun i => firstFrequency i + second i)
                                (firstAssignment pair) *
                              hCharacter B
                                (fun i => thirdFrequency i + fourth i)
                                (thirdAssignment pair)) := by
  classical
  unfold termOneStaticPairWeight
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro shared _
  have hexpand :
      (fun pair : Pair =>
        (∑ left :
            Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
              data.HN.carriers.delta1 data.HN.carriers.phi5
              data.HN.carriers.phi6,
          (termOneD1FixedStaticRolePrefixCoeff data B F
            (firstAssignment pair)
            (shared, left)) ^ 2) *
          ∑ residual :
              Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
            ∑ complement : TermOneD1K3ComplementAssignment data V,
              (fourierCoeff B
                (fun live : HVertex (termOneD1LiveIndex data) V =>
                  termOneD1CommonAmbientSplitRowFactor
                    data F 2 (thirdAssignment pair) live)
                (eq29ClearedK3TargetPAssemble
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1
                  (Eq29.PaperFrequency.termOneK3SourceOfRoles
                    shared
                    ({ Q := 0, N := 0, P := 0, T := 0 } :
                      Eq29.ClearedFrequency.TermOneLeft V
                        data.HN.carriers.psi7a data.HN.carriers.delta1
                        data.HN.carriers.phi5 data.HN.carriers.phi6)
                    residual)
                  complement)) ^ 2) =
        fun pair =>
          ∑ left :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5
                data.HN.carriers.phi6,
            ∑ residual :
                Eq29.PaperFrequency.TermOneResidual V
                  data.HN.carriers.sigma3 data.HN.carriers.sigma4
                  data.HN.carriers.psi7a data.HN.carriers.delta1,
              ∑ complement : TermOneD1K3ComplementAssignment data V,
                (termOneD1FixedStaticRolePrefixCoeff data B F
                  (firstAssignment pair)
                  (shared, left)) ^ 2 *
                  (fourierCoeff B
                    (fun live : HVertex (termOneD1LiveIndex data) V =>
                      termOneD1CommonAmbientSplitRowFactor
                      data F 2 (thirdAssignment pair) live)
                    (eq29ClearedK3TargetPAssemble
                      data.HN.carriers.sigma1 data.HN.carriers.sigma2
                      data.HN.carriers.sigma3 data.HN.carriers.sigma4
                      data.HN.carriers.phi5 data.HN.carriers.phi6
                      data.HN.carriers.psi7a data.HN.carriers.d0Right
                      data.HN.carriers.delta1
                      (Eq29.PaperFrequency.termOneK3SourceOfRoles
                        shared
                        ({ Q := 0, N := 0, P := 0, T := 0 } :
                          Eq29.ClearedFrequency.TermOneLeft V
                            data.HN.carriers.psi7a
                            data.HN.carriers.delta1
                            data.HN.carriers.phi5
                            data.HN.carriers.phi6)
                        residual)
                      complement)) ^ 2 := by
    funext pair
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro left _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro residual _
    rw [Finset.mul_sum]
  rw [hexpand]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro left _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro residual _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro complement _
  dsimp only
  exact avg_pair_sq_mul_sq_eq_fourierKernel B hB
    firstAssignment
    thirdAssignment
    (fun static =>
      termOneD1FixedStaticRolePrefixCoeff data B F static (shared, left))
    (fun static =>
      fourierCoeff B
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 2 static live)
        (eq29ClearedK3TargetPAssemble
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1
          (Eq29.PaperFrequency.termOneK3SourceOfRoles
            shared
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a data.HN.carriers.delta1
                data.HN.carriers.phi5 data.HN.carriers.phi6)
            residual)
          complement))

/-- The static Fourier transform of the paper's fixed-static M₁ coefficient is
the full row-zero form-(18) coefficient.  Its frequency combines the
free static frequency with the retained equation-(29) role frequency. -/
theorem fourierCoeff_fixedStaticFirstCoefficient
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5
        data.HN.carriers.phi6)
    (staticFrequency : termOneD1StaticIndex data → V) :
    fourierCoeff B
        (fun static =>
          termOneD1FixedStaticRolePrefixCoeff data B F static (shared, left))
        staticFrequency =
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) 0)
        (fun coord =>
          Sum.elim staticFrequency
            (termOneD1RoleLiveShift data (shared, left))
            (termOneReprSplit data coord)) := by
  rw [show
    (fun static =>
      termOneD1FixedStaticRolePrefixCoeff data B F static (shared, left)) =
      (fun static =>
        fourierCoeff B
          (fun live =>
            termOneD1CommonAmbientSplitRowFactor data F 0 static live)
          (termOneD1RoleLiveShift data (shared, left))) by
      funext static
      exact fixedStaticFirstCoefficient_eq_liveCoeff
        data hb B F static shared left]
  exact fourierCoeff_fixedStaticSplitRowCoeff data B F 0
    staticFrequency (termOneD1RoleLiveShift data (shared, left))

end Grassmann.Pseudorandom
