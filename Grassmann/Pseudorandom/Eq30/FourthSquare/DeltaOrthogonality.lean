import Grassmann.Pseudorandom.Eq30.FourthSquare.PaperPairSignature
import Grassmann.Pseudorandom.Eq30.FourthPsi.K4Square

/-!
# Private-Delta orthogonality for the M₄ square

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The Cauchy–Schwarz steps for
Term₂ (`λ₄` paired with `λ₂`) produce the square of the `M₄` factor, which is expanded as a sum
over pairs of fourth-row frequencies. After it is expanded over `Psi7b` (the `z_{Ψ₇b}`
coordinates of the rows `A₇b` of the §5.5 Step 2 split of `A₇`), orthogonality of the private-Q
characters (on the static `q_{Δ[2:m]}` coordinates) keeps only
pairs with equal Q-tail frequencies. The triangular fourth-source signature
(`Grassmann.Pseudorandom.Eq30.FourthSource.Signature`, through the Lemma A.3 tail shear) then
forces equal P-tail (`p_{Δ[2:m]}`) frequencies, so the remaining private-P characters cancel in
characteristic two.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The two private-Delta characters factor out of one fourth-row source amplitude: the
amplitude at the private-Delta assignment `(deltaP, deltaQ)` is the product of the private-P
character, the private-Q character and the amplitude at `(0, 0)`. -/
theorem MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F
        (data.paperRows hnormal) 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 deltaP deltaQ) frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency)
          (((((0, 0), 0), deltaP), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency)
          (((((0, 0), 0), 0), deltaQ)) *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 0 0) frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.StaticPsi data V)), 0), 0) :
        CleanKStaticBatchAssignment V
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A)
          data.source.a7KernelCount) = 0 := rfl
  rw [hzero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring

/-- If two fourth-row frequencies have equal live frequencies and equal `Psi7b` static
frequencies, then averaging the product of their source amplitudes over private Q gives the
same value for every private-P assignment `deltaP` as for `deltaP = 0`.  If the Q frequencies
differ, orthogonality kills both sides; if they agree, the triangular fourth-source signature
also matches the P frequencies. -/
theorem MainTheorem.Eq30.avg_fourthSourceAmplitude_pair_qDelta_eq_clear_pDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP : MainTheorem.Eq30.StaticDelta data V)
    (first second : Fin idx.1 → V)
    (hlive :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 first =
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 deltaP deltaQ) first *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 deltaP deltaQ) second) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ) first *
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ) second) := by
  classical
  let firstStatic :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 first
  let secondStatic :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 second
  by_cases hq :
      MainTheorem.Eq30.staticQDeltaFrequency data firstStatic =
        MainTheorem.Eq30.staticQDeltaFrequency data secondStatic
  · have hp :
        MainTheorem.Eq30.staticPDeltaFrequency data firstStatic =
          MainTheorem.Eq30.staticPDeltaFrequency data secondStatic :=
      MainTheorem.Eq30.fourthPaperPair_pDelta_eq_of_live_psi_q
        data hnormal first second hlive hpsi hq
    apply congrArg Probability.avg
    funext deltaQ
    have hleftFirst :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues deltaP deltaQ first
    have hleftSecond :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues deltaP deltaQ second
    have hrightFirst :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues 0 deltaQ first
    have hrightSecond :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues 0 deltaQ second
    rw [hleftFirst, hleftSecond, hrightFirst, hrightSecond]
    rw [MainTheorem.Eq30.staticBatchCharacter_pDelta]
    rw [MainTheorem.Eq30.staticBatchCharacter_pDelta]
    dsimp [firstStatic, secondStatic] at hp
    rw [hp]
    ring_nf
    rw [hCharacter_sq]
    have hfirstZero :=
      MainTheorem.Eq30.staticBatchCharacter_zero data B firstStatic
    have hsecondZero :=
      MainTheorem.Eq30.staticBatchCharacter_zero data B secondStatic
    change MainTheorem.Eq30.staticBatchCharacter data B firstStatic
      (((((0, 0), 0), 0), 0)) = 1 at hfirstZero
    change MainTheorem.Eq30.staticBatchCharacter data B secondStatic
      (((((0, 0), 0), 0), 0)) = 1 at hsecondZero
    rw [hfirstZero, hsecondZero]
    ring
  · have havgZero (p : MainTheorem.Eq30.StaticDelta data V) :
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) second) = 0 := by
      have hfirstFactor (deltaQ : MainTheorem.Eq30.StaticDelta data V) :=
        MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
          data hnormal B F outer gammaBarValues p deltaQ first
      have hsecondFactor (deltaQ : MainTheorem.Eq30.StaticDelta data V) :=
        MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
          data hnormal B F outer gammaBarValues p deltaQ second
      rw [show (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) second) =
          fun deltaQ =>
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second) by
        funext deltaQ
        rw [hfirstFactor deltaQ, hsecondFactor deltaQ]]
      rw [show (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second)) =
          fun deltaQ =>
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second) *
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ))) by
        funext deltaQ
        ring]
      rw [Probability.avg_mul_left]
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq
        data B hB firstStatic secondStatic]
      simp [hq]
    rw [havgZero deltaP, havgZero 0]

/-- Variant of `avg_fourthSourceAmplitude_pair_qDelta_eq_clear_pDelta` with the live-frequency
hypothesis replaced by equality of the `K4` source frequencies (`fourthK4SourceMap`): averaging
over private Q makes the product of the two fourth-row source amplitudes independent of the
private-P assignment. -/
theorem MainTheorem.Eq30.avg_fourthSourceAmplitude_pair_qDelta_eq_clear_pDelta_of_k4
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP : MainTheorem.Eq30.StaticDelta data V)
    (first second : Fin idx.1 → V)
    (hk4 :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 deltaP deltaQ) first *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 deltaP deltaQ) second) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ) first *
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ) second) := by
  classical
  let firstStatic :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 first
  let secondStatic :=
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 second
  by_cases hq :
      MainTheorem.Eq30.staticQDeltaFrequency data firstStatic =
        MainTheorem.Eq30.staticQDeltaFrequency data secondStatic
  · have hp :
        MainTheorem.Eq30.staticPDeltaFrequency data firstStatic =
          MainTheorem.Eq30.staticPDeltaFrequency data secondStatic :=
      MainTheorem.Eq30.fourthPaperPair_pDelta_eq_of_k4_psi_q
        data hnormal first second hk4 hpsi hq
    apply congrArg Probability.avg
    funext deltaQ
    have hleftFirst :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues deltaP deltaQ first
    have hleftSecond :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues deltaP deltaQ second
    have hrightFirst :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues 0 deltaQ first
    have hrightSecond :=
      MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
        data hnormal B F outer gammaBarValues 0 deltaQ second
    rw [hleftFirst, hleftSecond, hrightFirst, hrightSecond]
    rw [MainTheorem.Eq30.staticBatchCharacter_pDelta]
    rw [MainTheorem.Eq30.staticBatchCharacter_pDelta]
    dsimp [firstStatic, secondStatic] at hp
    rw [hp]
    ring_nf
    rw [hCharacter_sq]
    have hfirstZero :=
      MainTheorem.Eq30.staticBatchCharacter_zero data B firstStatic
    have hsecondZero :=
      MainTheorem.Eq30.staticBatchCharacter_zero data B secondStatic
    change MainTheorem.Eq30.staticBatchCharacter data B firstStatic
      (((((0, 0), 0), 0), 0)) = 1 at hfirstZero
    change MainTheorem.Eq30.staticBatchCharacter data B secondStatic
      (((((0, 0), 0), 0), 0)) = 1 at hsecondZero
    rw [hfirstZero, hsecondZero]
    ring
  · have havgZero (p : MainTheorem.Eq30.StaticDelta data V) :
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) second) = 0 := by
      have hfirstFactor (deltaQ : MainTheorem.Eq30.StaticDelta data V) :=
        MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
          data hnormal B F outer gammaBarValues p deltaQ first
      have hsecondFactor (deltaQ : MainTheorem.Eq30.StaticDelta data V) :=
        MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
          data hnormal B F outer gammaBarValues p deltaQ second
      rw [show (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 p deltaQ) second) =
          fun deltaQ =>
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second) by
        funext deltaQ
        rw [hfirstFactor deltaQ, hsecondFactor deltaQ]]
      rw [show (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second)) =
          fun deltaQ =>
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), p), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second) *
            (MainTheorem.Eq30.staticBatchCharacter data B firstStatic
                (((((0, 0), 0), 0), deltaQ)) *
              MainTheorem.Eq30.staticBatchCharacter data B secondStatic
                (((((0, 0), 0), 0), deltaQ))) by
        funext deltaQ
        ring]
      rw [Probability.avg_mul_left]
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq
        data B hB firstStatic secondStatic]
      simp [hq]
    rw [havgZero deltaP, havgZero 0]

end Grassmann.Pseudorandom
