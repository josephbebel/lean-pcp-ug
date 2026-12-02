import Grassmann.Pseudorandom.Eq30.StaticPQ.Separation
import Grassmann.Pseudorandom.Eq30.StaticBatch.Shear
import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport
import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierSquare
import Grassmann.Pseudorandom.Eq30.Physical.CleanFrequencySum
import Grassmann.Pseudorandom.Eq30.Physical.DeltaDependence
import Grassmann.Pseudorandom.Eq30.Diagonal.SourceFiberParseval
import Grassmann.Pseudorandom.Eq30.StaticBatch.Orthogonality
import Grassmann.Pseudorandom.Lemma72.RoleSupport.AffineRoleReindex
import Grassmann.Pseudorandom.Lemma72.Disintegration.AnchorCollapse
import Grassmann.Pseudorandom.Lemma72.Kernel.BatchPair
import Grassmann.Pseudorandom.Lemma72.CountTransport
import Grassmann.Pseudorandom.Lemma72.Kernel.FourGuard
import Grassmann.Pseudorandom.Lemma72.FullKernelTermOne
import Grassmann.Pseudorandom.Lemma72.Kernel.GuardedPairCharacter
import Grassmann.Pseudorandom.Lemma72.Kernel.JointBatchCovariance
import Grassmann.Pseudorandom.Lemma72.Kernel.K3Complement
import Grassmann.Pseudorandom.Lemma72.Kernel.Restoration
import Grassmann.Pseudorandom.Lemma72.OuterSplit
import Grassmann.Pseudorandom.Lemma72.Kernel.PairFourier
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FrequencyPairShear
import Grassmann.Pseudorandom.Lemma72.Disintegration.RawFrequencyFiber
import Grassmann.Pseudorandom.Lemma72.Disintegration.RawSourceFubini
import Grassmann.Pseudorandom.Lemma72.Kernel.RoleCharacterRegrouping
import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixSubmodule
import Grassmann.Pseudorandom.Lemma72.SharedRoleFactorization
import Grassmann.Pseudorandom.Lemma72.Disintegration.StaticFiberProjection

/-!
# Common-prefix outer factoring

Steps of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the pairing of
the factors for `M₁` and `M₃` (`A 0`, `A 2`). The *outer* assignment is the assignment of the
static coordinates (those held fixed while the live ones are Fourier-expanded); its coordinates
are *common* (read by both factors: `g`, `r(3)`, `Γ`) or *private* to one factor (`M₁`:
`r(1) \ r(3)`, `v`, `Ω₁`, `Ω₂`; `M₃`: `w`, `Ω₁`, `Ω₂`). The common outer block has the length
of the adapted `M₁` prefix, and the outer average is factored in common-coordinate,
`M₁`-private, `M₃`-private order. The file then defines the `M₁` and `M₃` partial-Fourier
coefficient squares at fixed equation-(29) roles, before and after the static basis change of
§5.5 Step 3 (which moves a subset `Γ̄₀` of the remaining `u` variables `u_{Γ̄}` into `Γ`), the
two sides of the P/Q shear identity at fixed roles (`paperFixedRolesPhysicalCorrelation`,
written in the original static batches, and `paperFixedRolesStaticCorrelation`, written over
pairs with a common adapted prefix), and the P/Q batch shear itself: the involution that adds
the `p`-copy of the private `Ω` and `Δ_{[2:m]}` coordinates to the `q`-copy.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The common outer block has the length `termOnePrefixLength` of the paper's adapted prefix. -/
theorem MainTheorem.Eq30.termOnePrefixLength_eq_commonOuterCount
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    termOneD1PrefixLength data =
      data.HN.carriers.g +
        (data.HN.carriers.rRows - data.HN.carriers.r13) +
          data.HN.carriers.gamma := by
  have hcard := Fintype.card_congr data.firstRowEquiv
  simp only [Fintype.card_fin, Fintype.card_sum] at hcard
  have hr13 : data.HN.carriers.r13 ≤ data.HN.carriers.rRows := by
    rw [data.HN.carriers.r13_eq_n2]
    dsimp [NormalForm.Blocks.rRows]
    omega
  unfold termOneD1PrefixLength
  rw [data.HN.carriers.hpsi]
  omega

/-- An equivalence between the common equation-(30) outer assignment and a tuple of the length of
the adapted `M₁` prefix, matching cardinalities and block order.

It does not match the semantic common coordinates pointwise with the adapted `M₁` prefix rows. -/
def MainTheorem.Eq30.termOneCommonOuterEquivPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ≃
      HVertex (Fin (termOneD1PrefixLength data)) V := by
  let indexEquiv :
      MainTheorem.Eq30.TermOneCommonOuterIndex data ≃
        Fin (termOneD1PrefixLength data) :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
      finSumFinEquiv).trans
        (finCongr
          (MainTheorem.Eq30.termOnePrefixLength_eq_commonOuterCount
            data).symm)
  exact Equiv.arrowCongr indexEquiv (Equiv.refl V)

/-- Finite Fubini for the static outer average in common-coordinate, `M₁`-private, `M₃`-private
order.

The first coordinate is indexed by a tuple of the length of the adapted `M₁` prefix (via
`termOneCommonOuterEquivPrefix`), not by the adapted prefix readout of the form-(18) assignment. -/
theorem MainTheorem.Eq30.avg_termOneStaticOuter_eq_prefix_first_third
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    (data : Basis26.NormalForm A)
    (weight : MainTheorem.Eq30.FinalStaticOuter data V → ℝ) :
    Probability.avg weight =
      Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun first :
                MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
              Probability.avg
                (fun third :
                    MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                  weight ((MainTheorem.Eq30.termOneStaticOuterEquiv
                    data V).symm
                      (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix
                        data V).symm pref, first), third))))) := by
  rw [MainTheorem.Eq30.avg_termOneStaticOuter_eq_common_first_third]
  let e := MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V
  let commonWeight :
      (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) → ℝ :=
    fun common =>
      Probability.avg
        (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
          Probability.avg
            (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              weight ((MainTheorem.Eq30.termOneStaticOuterEquiv
                data V).symm ((common, first), third))))
  change Probability.avg commonWeight =
    Probability.avg (fun pref => commonWeight (e.symm pref))
  have h := avg_comp_equiv e (fun pref => commonWeight (e.symm pref))
  simp only [e.symm_apply_apply] at h
  exact h

/-- Finite reindexing from the `M₁`-prefix coordinate back to the semantic common coordinate,
with both private batches kept. -/
theorem MainTheorem.Eq30.avg_termOnePrefix_eq_common_first_third
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    (data : Basis26.NormalForm A)
    (scalar : ℝ)
    (weight :
      (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) →
        (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) →
          (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) → ℝ) :
    scalar * Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun first :
                MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
              Probability.avg
                (fun third :
                    MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                  weight
                    ((MainTheorem.Eq30.termOneCommonOuterEquivPrefix
                      data V).symm pref)
                    first third))) =
      scalar * Probability.avg
        (fun common :
            MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
          Probability.avg
            (fun first :
                MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
              Probability.avg
                (fun third :
                    MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                  weight common first third))) := by
  let e := MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V
  let commonWeight :=
    fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      Probability.avg
        (fun first :
            MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
          Probability.avg
            (fun third :
                MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
              weight common first third))
  change scalar * Probability.avg (fun pref => commonWeight (e.symm pref)) =
    scalar * Probability.avg commonWeight
  have h := avg_comp_equiv e
    (fun pref => commonWeight (e.symm pref))
  simp only [e.symm_apply_apply] at h
  exact congrArg (fun value => scalar * value) h.symm

/-- The reindexing `avg_termOnePrefix_eq_common_first_third` under the four fixed raw
frequency sums of the Lemma 7.2 kernel. -/
theorem MainTheorem.Eq30.sum_four_mul_avg_termOnePrefix_eq_common
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    {I₁ I₂ I₃ I₄ : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]
    (data : Basis26.NormalForm A)
    (scalar : I₁ → I₂ → I₃ → I₄ → ℝ)
    (weight :
      I₁ → I₂ → I₃ → I₄ →
        (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) →
          (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) →
            (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) → ℝ) :
    (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄,
      scalar i₁ i₂ i₃ i₄ *
        Probability.avg
          (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
            Probability.avg
              (fun first :
                  MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
                Probability.avg
                  (fun third :
                      MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                    weight i₁ i₂ i₃ i₄
                      ((MainTheorem.Eq30.termOneCommonOuterEquivPrefix
                        data V).symm pref)
                      first third)))) =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄,
        scalar i₁ i₂ i₃ i₄ *
          Probability.avg
            (fun common :
                MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
              Probability.avg
                (fun first :
                    MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
                  Probability.avg
                    (fun third :
                        MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
                      weight i₁ i₂ i₃ i₄ common first third))) := by
  apply Finset.sum_congr rfl
  intro i₁ _
  apply Finset.sum_congr rfl
  intro i₂ _
  apply Finset.sum_congr rfl
  intro i₃ _
  apply Finset.sum_congr rfl
  intro i₄ _
  exact MainTheorem.Eq30.avg_termOnePrefix_eq_common_first_third
    data (scalar i₁ i₂ i₃ i₄) (weight i₁ i₂ i₃ i₄)

/-- A fixed-live paper partial Fourier coefficient, after the
basis-(26)/form-(18) coordinate change, is the sum over the corresponding raw
fixed-live frequency fiber. This is used after the simultaneous P/Q batch
shear in Lemma 7.2. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_rawFrequencyFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) s static liveFrequency =
      ∑ raw : MainTheorem.Eq30.SemanticStaticFrequencyFiber
          data hnormal liveFrequency,
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) s)
            (MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2) *
          hCharacter B
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm raw).1 static := by
  classical
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_form18FiberSum
    data hnormal B hB F]
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal liveFrequency).symm]
  apply Finset.sum_congr rfl
  intro raw _
  rw [MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv_symm_apply
    data hnormal liveFrequency raw]
  rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    data hnormal liveFrequency raw]

/-- Multiplying two terms in a Fourier square forms the coefficient product
and the character at the summed frequency. -/
theorem MainTheorem.Eq30.fourierWeightedCharacters_mul
    {I : Type*} {V : Type v} [Fintype I] [Fintype V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (weight : (I → V) → ℝ)
    (frequency₁ frequency₂ assignment : I → V) :
    (weight frequency₁ * hCharacter B frequency₁ assignment) *
        (weight frequency₂ * hCharacter B frequency₂ assignment) =
      (weight frequency₁ * weight frequency₂) *
        hCharacter B (frequency₁ + frequency₂) assignment := by
  change
    (weight frequency₁ * hCharacter B frequency₁ assignment) *
        (weight frequency₂ * hCharacter B frequency₂ assignment) =
      (weight frequency₁ * weight frequency₂) *
        hCharacter B (fun i => frequency₁ i + frequency₂ i) assignment
  rw [hCharacter_add]
  ring


/-- The `M₁` partial-Fourier coefficient square at fixed paper roles and fixed
static batches. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquare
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
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) : ℝ :=
  MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 0
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues 0 delta 0)
      (dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (Eq29.PaperFrequency.termOneK1SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count))) ^ 2

/-- The `M₃` partial-Fourier coefficient square at fixed paper roles and fixed
static batches. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquare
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
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) : ℝ :=
  MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 2
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues 0 0 delta)
      (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
        (Eq29.PaperFrequency.termOneK3SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6)
          ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))) ^ 2

/-- The `M₁` coefficient square after the static basis change of §5.5 Step 3. The enlarged final
`Γ` block is part of `outer`; only the final `Γ̄` block is the private argument. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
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
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (delta : MainTheorem.Eq30.FinalStaticDelta data V) : ℝ :=
  MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 0
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues 0 delta 0)
      (dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (Eq29.PaperFrequency.termOneK1SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count))) ^ 2

/-- The `M₃` coefficient square after the static basis change of §5.5 Step 3. The enlarged final
`Γ` block stays shared in `outer`. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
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
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (delta : MainTheorem.Eq30.FinalStaticDelta data V) : ℝ :=
  MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 2
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues 0 0 delta)
      (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
        (Eq29.PaperFrequency.termOneK3SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6)
          ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))) ^ 2

/-- One side of the P/Q shear identity at fixed equation-(29) roles: the average over the static
outer assignment of the product of the averaged `M₁` and `M₃` coefficient squares
(`paperFixedRolesFirstCoefficientSquare`, `paperFixedRolesThirdCoefficientSquare`). -/
noncomputable def MainTheorem.Eq30.paperFixedRolesPhysicalCorrelation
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
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquare
          data hnormal B F shared left outer gammaBarValues delta)) *
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquare
            data hnormal B F shared residual outer gammaBarValues delta)))

/-- The other side of the P/Q shear identity at fixed equation-(29) roles: the sum over
`K₃`-complement assignments (of the live coordinates outside the image of the `M₃` variables
`K₃`) of the average, over pairs of static assignments with a common adapted prefix, of the
product of the squared `M₁` prefix coefficient and the squared `M₃` Fourier coefficient. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesStaticCorrelation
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
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  ∑ complement : TermOneD1K3ComplementAssignment data V,
    Probability.avg (fun pair : FullSharedPrefixPair
        (termOneD1StaticPrefixTailKernelEquiv
          (V := V) data hb) =>
      termOneD1FixedStaticRolePrefixCoeff
            data B F pair.1.1 (shared, left) ^ 2 *
        fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor
                data F 2 pair.1.2 live)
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
              complement) ^ 2)


/-- The variables changed by the static P/Q shear at a fixed common-coordinate tuple:
the `M₁`- and `M₃`-private outer assignments and the `p`- and `q`-copies of the static
`Δ_{[2:m]}` assignment. -/
abbrev MainTheorem.Eq30.TermOneFixedPrefixPQBatch
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
      (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)) ×
    MainTheorem.Eq30.StaticDelta data V) ×
  MainTheorem.Eq30.StaticDelta data V

/-- The P/Q batch shear at a fixed common-coordinate tuple: it replaces the `Ω₁ ⊕ Ω₂` part of the
`M₃`-private assignment by its sum with the `M₁`-private one, and the `q`-copy of the
`Δ_{[2:m]}` assignment by the sum of both copies, leaving the other components unchanged. -/
def MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [Add V]
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V := by
  rcases batch with ⟨⟨⟨first, third⟩, deltaP⟩, deltaQ⟩
  exact ⟨⟨⟨first, fun coordinate =>
    match coordinate with
    | Sum.inl w => third (Sum.inl w)
    | Sum.inr omega =>
        first (Sum.inr omega) + third (Sum.inr omega)⟩, deltaP⟩,
    fun delta => deltaP delta + deltaQ delta⟩

/-- The P/Q batch shear is an involution over `F₂`. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun_involutive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V
        (MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch) =
      batch := by
  rcases batch with ⟨⟨⟨first, third⟩, deltaP⟩, deltaQ⟩
  simp only [MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun]
  congr 4
  · funext coordinate
    rcases coordinate with w | omega
    · rfl
    · change first (Sum.inr omega) +
          (first (Sum.inr omega) + third (Sum.inr omega)) =
        third (Sum.inr omega)
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  · funext delta
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]


end Grassmann.Pseudorandom
