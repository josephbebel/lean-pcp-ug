import Probability.Average.Basic
import Grassmann.Pseudorandom.Lemma72.FullKernelTermOne
import Grassmann.Pseudorandom.Lemma72.Kernel.PairFourier
import Grassmann.Pseudorandom.Eq30.RowSource

/-!
# Lemma 7.2 clean frequency kernel

Fourier expansion of the common-prefix presentation of Term1.  This is the
clean side of the paper's triangular change from the translated
`V₁,V₃` frequencies to their shared `(W,Y,D)` form.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The static character kernel expressing equality of the two physical
prefixes after both row squares are Fourier-expanded. -/
noncomputable def MainTheorem.Eq30.cleanPrefixCharacterKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (first₁ first₂ third₁ third₂ :
      HVertex (termOneD1StaticIndex data) V) : ℝ :=
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  Probability.avg (fun pair : FullSharedPrefixPair e =>
    hCharacter B (first₁ + first₂) pair.1.1 *
      hCharacter B (third₁ + third₂) pair.1.2)

/-- The clean, shared-role Fourier kernel on the right side of the paper's
`V₁,V₃` triangular change of variables. -/
noncomputable def MainTheorem.Eq30.cleanFirstThirdFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ := by
  classical
  exact
    ∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∑ left :
          Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5
            data.HN.carriers.phi6,
        ∑ residual :
            Eq29.PaperFrequency.TermOneResidual V data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.psi7a
              data.HN.carriers.delta1,
          ∑ complement : TermOneD1K3ComplementAssignment data V,
            ∑ fourth : termOneD1StaticIndex data → V,
              ∑ third : termOneD1StaticIndex data → V,
                ∑ second : termOneD1StaticIndex data → V,
                  ∑ first : termOneD1StaticIndex data → V,
                    fourierCoeff B
                          (CommonAmbient.Factor.commonAmbientFactor
                            F idx (termOneCreprFin data) 0)
                          (MainTheorem.Eq30.rawSplitFrequency data first
                            (termOneD1RoleLiveShift data (shared, left))) *
                        fourierCoeff B
                          (CommonAmbient.Factor.commonAmbientFactor
                            F idx (termOneCreprFin data) 0)
                          (MainTheorem.Eq30.rawSplitFrequency data second
                            (termOneD1RoleLiveShift data (shared, left))) *
                      fourierCoeff B
                        (CommonAmbient.Factor.commonAmbientFactor
                          F idx (termOneCreprFin data) 2)
                        (MainTheorem.Eq30.rawSplitFrequency data third
                          (eq29ClearedK3TargetPAssemble
                            data.HN.carriers.sigma1
                            data.HN.carriers.sigma2
                            data.HN.carriers.sigma3
                            data.HN.carriers.sigma4
                            data.HN.carriers.phi5
                            data.HN.carriers.phi6
                            data.HN.carriers.psi7a
                            data.HN.carriers.d0Right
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
                            complement)) *
                    fourierCoeff B
                      (CommonAmbient.Factor.commonAmbientFactor
                        F idx (termOneCreprFin data) 2)
                      (MainTheorem.Eq30.rawSplitFrequency data fourth
                        (eq29ClearedK3TargetPAssemble
                          data.HN.carriers.sigma1
                          data.HN.carriers.sigma2
                          data.HN.carriers.sigma3
                          data.HN.carriers.sigma4
                          data.HN.carriers.phi5
                          data.HN.carriers.phi6
                          data.HN.carriers.psi7a
                          data.HN.carriers.d0Right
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
                          complement)) *
                      MainTheorem.Eq30.cleanPrefixCharacterKernel
                        data hb B first second third fourth

/-- The common-prefix representation of Term1 has exactly the clean
four-frequency expansion used after the paper clears the `sigma` shifts. -/
theorem MainTheorem.Eq30.avg_termOneFactors_eq_cleanFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          ∑ shared :
              Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
            termOneD1PrefixFirstFactor data B F pref shared *
              termOneD1M3PaperFixedStaticSharedFrequencyMass
                data hb B F pref shared) =
      MainTheorem.Eq30.cleanFirstThirdFrequencyMass
        data hb B F := by
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  calc
    _ = fullKernelPairWeightAverage e
          (termOneStaticPairWeight data B F) :=
      avg_termOneFactors_eq_fullKernelStaticPairs
        data hb B F
    _ = Probability.avg (fun pair : FullSharedPrefixPair e =>
          termOneStaticPairWeight data B F pair.1.1 pair.1.2) :=
      fullKernelPairWeightAverage_eq_avg_fullSharedPrefixPair
        e (termOneStaticPairWeight data B F)
    _ = _ := by
      rw [avg_termOneStaticPairWeight_fourierExpansion
        data B hB F
          (fun pair : FullSharedPrefixPair e => pair.1.1)
          (fun pair : FullSharedPrefixPair e => pair.1.2)]
      unfold MainTheorem.Eq30.cleanFirstThirdFrequencyMass
        MainTheorem.Eq30.cleanPrefixCharacterKernel
      dsimp only [e]
      apply Finset.sum_congr rfl
      intro shared _
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro residual _
      apply Finset.sum_congr rfl
      intro complement _
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [fourierCoeff_fixedStaticFirstCoefficient data hb B F shared left first]
      rw [fourierCoeff_fixedStaticFirstCoefficient data hb B F shared left second]
      rw [fourierCoeff_fixedStaticSplitRowCoeff data B F 2 third]
      rw [fourierCoeff_fixedStaticSplitRowCoeff data B F 2 fourth]
      rfl

end Grassmann.Pseudorandom
