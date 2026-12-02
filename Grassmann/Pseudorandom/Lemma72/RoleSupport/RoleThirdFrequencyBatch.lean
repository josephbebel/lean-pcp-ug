import Grassmann.Pseudorandom.Lemma72.Disintegration.SemanticAnchorDifference

/-!
# Lemma 7.2: fixed-role products of the M₁ and M₃ squares

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30). At fixed Term₁
roles (the frequency blocks of equation (29)), this file defines the product of the
final-coordinate M₁ and M₃ partial-Fourier squares, proves that its average over the private P/Q
batches (the `P` and `Q` copies of the static coordinates private to one factor) is invariant
under the simultaneous P/Q shear, defines the fixed-`(W,Y,D)` static-pair weight and shows it
does not depend on the first residual kernel, and defines the role expansions of the
fixed-shared M₁/M₃ product. It also contains the finite Fubini identities used to expose the
private batches, that is, to write the static assignment with them as separate arguments so that
they can be averaged.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Finite Fubini for two square masses with a common outer triple and
independent Gamma/Delta batches. -/
theorem avg_avg_avg_doubleAverage_mul_eq_privateBatchAverage
    {Common First Third Gamma Delta : Type*}
    [Fintype Common] [Fintype First] [Fintype Third]
    [Fintype Gamma] [Fintype Delta] [Nonempty Gamma] [Nonempty Delta]
    (firstWeight thirdWeight :
      Common → First → Third → Gamma → Delta → ℝ) :
    Probability.avg (fun common : Common =>
      Probability.avg (fun first : First =>
        Probability.avg (fun third : Third =>
          Probability.avg (fun gamma : Gamma =>
              Probability.avg (fun delta : Delta =>
                firstWeight common first third gamma delta)) *
            Probability.avg (fun gamma : Gamma =>
              Probability.avg (fun delta : Delta =>
                thirdWeight common first third gamma delta))))) =
      Probability.avg (fun common : Common =>
        Probability.avg (fun first : First =>
          Probability.avg (fun third : Third =>
            Probability.avg (fun deltaP : Delta =>
              Probability.avg (fun deltaQ : Delta =>
                Probability.avg (fun gamma : Gamma =>
                    firstWeight common first third gamma deltaP) *
                  Probability.avg (fun gamma : Gamma =>
                    thirdWeight common first third gamma deltaQ)))))) := by
  simp_rw [Probability.avg_avg_comm (α := Gamma) (β := Delta)]
  simp_rw [← avg_avg_mul_separable]

/-- The product of the final-coordinate M₁ and M₃ partial-Fourier squares, each averaged over
the `FinalStaticGammaBar` values, at one common prefix coordinate and one private P/Q batch. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (common : HVertex (Fin (termOneD1PrefixLength data)) V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) : ℝ :=
  let outer :=
    (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm common,
          batch.1.1.1),
        batch.1.1.2)
  Probability.avg (fun gammaBarValues :
      MainTheorem.Eq30.FinalStaticGammaBar data V =>
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
      data hnormal B F shared left outer gammaBarValues batch.1.2) *
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
        data hnormal B F shared residual outer gammaBarValues batch.2)

/-- At a fixed common prefix and fixed paper roles, the average of
`paperFixedRolesFinalBatchSquareProduct` over the four private P/Q batches is invariant under the
simultaneous P/Q shear `termOneFixedPrefixPQBatchShear`. -/
theorem MainTheorem.Eq30.avg_paperFixedRolesFinalBatchSquareProduct_comp_shear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (common : HVertex (Fin (termOneD1PrefixLength data)) V) :
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
              data hnormal B F shared left residual common
              (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V
                (((first, third), deltaP), deltaQ)))))) =
      Probability.avg (fun first :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
                data hnormal B F shared left residual common
                (((first, third), deltaP), deltaQ))))) := by
  exact
    MainTheorem.Eq30.avg_avg_avg_avg_comp_termOneFixedPrefixPQBatchShear
      data
      (MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
        data hnormal B F shared left residual common)

/-- The fixed-role correlation before the P/Q shear: the average over the common prefix and the
four private P/Q batches of `paperFixedRolesFinalBatchSquareProduct`. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  Probability.avg (fun common :
      HVertex (Fin (termOneD1PrefixLength data)) V =>
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
              data hnormal B F shared left residual common
              (((first, third), deltaP), deltaQ))))))

/-- The fixed-role correlation after the paper's simultaneous P/Q change of variables: the average
of `paperFixedRolesFinalBatchSquareProduct` at the sheared batch `termOneFixedPrefixPQBatchShear`.
Both partial-Fourier squares are left unexpanded. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesShearedPhysicalCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  Probability.avg (fun common :
      HVertex (Fin (termOneD1PrefixLength data)) V =>
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperFixedRolesFinalBatchSquareProduct
              data hnormal B F shared left residual common
              (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V
                (((first, third), deltaP), deltaQ)))))))

/-- The first change of variables in Lemma 7.2: the unsheared fixed-role
correlation equals the sheared one, i.e. the four private P/Q batches can be sheared jointly before
either partial-Fourier square is expanded. -/
theorem MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation_eq_sheared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation
        data hnormal B F shared left residual =
      MainTheorem.Eq30.paperFixedRolesShearedPhysicalCorrelation
        data hnormal B F shared left residual := by
  classical
  unfold MainTheorem.Eq30.paperFixedRolesFinalUnshearedBatchCorrelation
    MainTheorem.Eq30.paperFixedRolesShearedPhysicalCorrelation
  apply congrArg Probability.avg
  funext common
  exact
    (MainTheorem.Eq30.avg_paperFixedRolesFinalBatchSquareProduct_comp_shear
      data hnormal B F shared left residual common).symm


/-- Finite Fubini for the product of two role sums under a common uniform
average. -/
theorem avg_sum_mul_sum_eq_sum_sum_avg_mul
    {Outer Left Residual : Type*}
    [Fintype Outer] [Fintype Left] [Fintype Residual]
    (first : Outer → Left → ℝ) (third : Outer → Residual → ℝ) :
    Probability.avg (fun outer => (∑ left, first outer left) *
      ∑ residual, third outer residual) =
      ∑ left, ∑ residual,
        Probability.avg (fun outer => first outer left * third outer residual) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Probability.avg_sum_comm]

/-- Finite Fubini when the second role has an additional complement
coordinate. -/
theorem sum_sum_sum_avg_mul_eq_avg_sum_mul_sum_sum
    {Outer Left Residual Complement : Type*}
    [Fintype Outer] [Fintype Left] [Fintype Residual] [Fintype Complement]
    (first : Outer → Left → ℝ)
    (third : Outer → Residual → Complement → ℝ) :
    (∑ left, ∑ residual, ∑ complement,
      Probability.avg (fun outer =>
        first outer left * third outer residual complement)) =
      Probability.avg (fun outer =>
        (∑ left, first outer left) *
          ∑ residual, ∑ complement, third outer residual complement) := by
  rw [avg_sum_mul_sum_eq_sum_sum_avg_mul]
  simp_rw [Finset.mul_sum, Probability.avg_sum_comm]

/-- The summand of the Term₁ static-pair weight at a fixed shared `(W,Y,D)` frequency: the sum
over left roles of the squared fixed-static role-prefix coefficient at `firstStatic`, times the sum
over residual roles and K3-complement assignments of the squared Fourier coefficient of the row-2
split factor at `thirdStatic`. -/
noncomputable def MainTheorem.Eq30.termOneStaticPairSharedWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  (∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6,
    termOneD1FixedStaticRolePrefixCoeff
      data B F firstStatic (shared, left) ^ 2) *
    ∑ residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1,
      ∑ complement : TermOneD1K3ComplementAssignment data V,
        fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor
                data F 2 thirdStatic live)
            (eq29ClearedK3TargetPAssemble
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.phi5 data.HN.carriers.phi6
              data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1
              (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.HN.carriers.psi7a data.HN.carriers.delta1
                    data.HN.carriers.phi5 data.HN.carriers.phi6)
                residual)
              complement) ^ 2

/-- At fixed `(W,Y,D)`, the static-pair weight is independent of the first
assignment's residual kernel, exactly as in the full Term₁ weight. -/
theorem MainTheorem.Eq30.termOneStaticPairSharedWeight_firstKernel_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (values : TermOneD1PrefixTailAssignment data V)
    (firstKernel secondKernel :
      TermOneD1StaticPrefixTailKernel (V := V) data hb)
    (thirdStatic : HVertex (termOneD1StaticIndex data) V) :
    MainTheorem.Eq30.termOneStaticPairSharedWeight data B F
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, firstKernel))
        thirdStatic shared =
      MainTheorem.Eq30.termOneStaticPairSharedWeight data B F
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, secondKernel))
        thirdStatic shared := by
  unfold MainTheorem.Eq30.termOneStaticPairSharedWeight
  apply congrArg₂ (· * ·)
  · apply Finset.sum_congr rfl
    intro left _
    apply congrArg (· ^ 2)
    rw [termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
      data hb B F values.1 values.2 firstKernel (shared, left)]
    rw [termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
      data hb B F values.1 values.2 secondKernel (shared, left)]
  · rfl

/-- The average of `termOneStaticPairSharedWeight` over all shared-prefix pairs
(`FullSharedPrefixPair`) equals its average over the pairs with zero first kernel
(`TermOneD1SharedPrefixStaticPair`), because the weight does not depend on the first residual
kernel. -/
theorem MainTheorem.Eq30.avg_fullSharedPrefixPair_sharedWeight_eq_zeroKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    Probability.avg (fun pair : FullSharedPrefixPair
        (termOneD1StaticPrefixTailKernelEquiv
          (V := V) data hb) =>
      MainTheorem.Eq30.termOneStaticPairSharedWeight
        data B F pair.1.1 pair.1.2 shared) =
      Probability.avg (fun pair :
          TermOneD1SharedPrefixStaticPair (V := V) data hb =>
        MainTheorem.Eq30.termOneStaticPairSharedWeight
          data B F pair.1.1 pair.1.2 shared) := by
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  let weight := fun firstStatic thirdStatic =>
    MainTheorem.Eq30.termOneStaticPairSharedWeight
      data B F firstStatic thirdStatic shared
  calc
    _ = fullKernelPairWeightAverage e weight :=
      (fullKernelPairWeightAverage_eq_avg_fullSharedPrefixPair
        e weight).symm
    _ = _ := (avg_sharedPrefixPairWeight_eq_fullKernel e weight
      (fun values firstKernel thirdStatic =>
        MainTheorem.Eq30.termOneStaticPairSharedWeight_firstKernel_independent data hb B F shared values firstKernel 0
          thirdStatic)).symm

/-- The average over static outer coordinates of the product of the M₁ and M₃ shared square
masses at one fixed shared `(W,Y,D)` frequency. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    MainTheorem.Eq30.firstSharedSquareMass data hnormal B F outer
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared) *
      MainTheorem.Eq30.thirdSharedSquareMass data hnormal B F outer
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared))

/-- The fixed-shared M₁/M₃ product written, after finite Fubini, as a double sum over the
M₁-left and M₃-residual equation-(29) roles. Each summand averages over static outer coordinates
the product of the averaged squared row source fibers `paperRowSourceFiber` of rows 0 and 2.
The equality with `firstThirdFixedSharedProduct` is
`MainTheorem.Eq30.firstThirdFixedSharedProduct_eq_roleCorrelation`. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  ∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6,
    ∑ residual : Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count,
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRowSourceFiber data B F
                (data.paperRows hnormal) 0
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 delta 0)
                (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                  (Eq29.PaperFrequency.termOneK1SourceOfRoles
                    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                    left
                    ({ Z := 0, B := 0, S := 0, X := 0 } :
                      Eq29.PaperFrequency.TermOneResidual V
                        data.source.sharedA2.n3 data.source.sharedA2.n4
                        data.source.a7Rank data.source.delta1Count))) ^ 2)) *
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.paperRowSourceFiber data B F
                  (data.paperRows hnormal) 2
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues 0 0 delta)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data)
                    (Eq29.PaperFrequency.termOneK3SourceOfRoles
                      ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                      ({ Q := 0, N := 0, P := 0, T := 0 } :
                        Eq29.ClearedFrequency.TermOneLeft V
                          data.source.a7Rank data.source.delta1Count
                          data.source.sharedA2.n5 data.source.sharedA2.n6)
                      residual)) ^ 2)))

/-- The fixed-shared role correlation with each row source fiber replaced by the split-row
Fourier coefficient `paperSplitRowFourierCoeff`, i.e. after the paper's delta-fiber Fourier
identities for M₁ and M₃. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  ∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6,
    ∑ residual : Eq29.PaperFrequency.TermOneResidual V
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.a7Rank data.source.delta1Count,
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                (data.paperRows hnormal) 0
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 delta 0)
                (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                  (Eq29.PaperFrequency.termOneK1SourceOfRoles
                    ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                    left
                    ({ Z := 0, B := 0, S := 0, X := 0 } :
                      Eq29.PaperFrequency.TermOneResidual V
                        data.source.sharedA2.n3 data.source.sharedA2.n4
                        data.source.a7Rank data.source.delta1Count))) ^ 2)) *
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
                  (data.paperRows hnormal) 2
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues 0 0 delta)
                  (dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data)
                    (Eq29.PaperFrequency.termOneK3SourceOfRoles
                      ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
                      ({ Q := 0, N := 0, P := 0, T := 0 } :
                        Eq29.ClearedFrequency.TermOneLeft V
                          data.source.a7Rank data.source.delta1Count
                          data.source.sharedA2.n5 data.source.sharedA2.n6)
                      residual)) ^ 2)))


end Grassmann.Pseudorandom
