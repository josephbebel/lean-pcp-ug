import PCP.QueryReduction.ReaderConstruction
import PCP.DHK.HadLR.ConcreteReaderCertificate

/-!
# List-decoder certificates as symbol-reader LDRCs

A locally-decode-or-reject code (LDRC) in the sense of Moshkovitz–Raz is modelled by
`PCP.QueryReduction.BipartiteLDRC`. `PCP.QueryReduction.ReaderConstruction` builds one
(`symbolReaderLDRC`) over a symbol-reader base verifier and proves
`BipartiteLDRC.SoundnessAgainst` for it (`symbolReaderLDRC_soundnessAgainst`); its reader-error
hypothesis is a bound on an event over the product randomness `BaseRand × CheckRand`.

The list decoders of Dinur–Harsha–Kindler (DHK) state their guarantee as an
`ExternalIngredients.ListDecoderCertificate` over a single randomness type `Rand`. This file
turns such a certificate into a `BipartiteLDRC` (`certificateLDRC`) with base randomness `Rand`
and an independent coordinate `CheckRand` that the certificate ignores, and shows that its reader
error is at most the certificate's `listError` (`certificateLDRC_soundnessAgainst`). With a
soundness bound `εBase` for the base verifier, which is a hypothesis, the reduced verifier is
`listError + |Candidate| · εBase`-sound (`soundness_of_certificateLDRC`). The last section
applies this to the Had-LR certificate
`hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget`.
-/

namespace PCP.DHK
section
namespace QueryReduction
namespace ReaderConstruction
open Codes PCP.QueryReduction PCP.QueryReduction.ReaderConstruction Probability

noncomputable section

open scoped BigOperators

variable {Stmt : Type*}
variable {Rand CheckRand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype CheckRand] [Fintype Candidate]

/--
The symbol-reader LDRC built from a `ListDecoderCertificate` over `Rand`: its base randomness is
`Rand`, its reader randomness `CheckRand` is an independent coordinate, and the acceptance,
observed-value and candidate-value data are the certificate's, ignoring the statement and the
`CheckRand` coordinate.
-/
def certificateLDRC
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol) :
    BipartiteLDRC Stmt Candidate Candidate Rand CheckRand Candidate :=
  symbolReaderLDRC
    (Stmt := Stmt) (Symbol := Symbol)
    (BaseRand := Rand) (CheckRand := CheckRand) (Candidate := Candidate)
    (fun _φ ω => C.accepts ω.1)
    (fun _φ R => C.observed R)
    (fun _φ i R => C.candidateValue i R)

/--
The symbol-reader base verifier that `certificateLDRC` is sound against:
on candidate `i` and base random string `R`, accept exactly when the
certificate's observed value matches the candidate value.
-/
def certificateVerifier
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol) :
    PCPVerifier Stmt Candidate Rand :=
  symbolReaderVerifier
    (Stmt := Stmt) (Symbol := Symbol)
    (BaseRand := Rand) (Candidate := Candidate)
    (fun _φ R => C.observed R)
    (fun _φ i R => C.candidateValue i R)

/--
The certificate's bound on the decode-miss event over `Rand` gives the same bound over
`Rand × CheckRand`, as required by `symbolReaderLDRC_soundnessAgainst`.
-/
theorem certificate_outsideListBound_prod
    [Nonempty CheckRand]
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    (_φ : Stmt) :
    eventProb (fun ω : Rand × CheckRand =>
        C.accepts ω.1 ∧
          Codes.ListSoundness.missesAll (fun R => C.observed R)
            (fun i R => C.candidateValue i R) ω.1) ≤ C.listError := by
  classical
  have hpull :
      eventProb (fun ω : Rand × CheckRand =>
          C.accepts ω.1 ∧
            Codes.ListSoundness.missesAll (fun R => C.observed R)
              (fun i R => C.candidateValue i R) ω.1) =
        eventProb (fun R : Rand =>
          C.accepts R ∧
            Codes.ListSoundness.missesAll (fun R => C.observed R)
              (fun i R => C.candidateValue i R) R) :=
    BipartiteLDRC.eventProb_prod_fst_eq
      (BaseRand := Rand) (CheckRand := CheckRand)
      (fun R : Rand =>
        C.accepts R ∧
          Codes.ListSoundness.missesAll (fun R => C.observed R)
            (fun i R => C.candidateValue i R) R)
  rw [hpull]
  have hev :
      (fun R : Rand =>
          C.accepts R ∧
            Codes.ListSoundness.missesAll (fun R => C.observed R)
              (fun i R => C.candidateValue i R) R) =
        (fun R : Rand =>
          C.accepts R ∧
            Codes.ListSoundness.missesAll C.observed C.candidateValue R) := rfl
  rw [hev]
  exact C.outsideListBound

/--
`certificateLDRC` is sound against `certificateVerifier` with LDRC error the certificate's
`listError`.
-/
theorem certificateLDRC_soundnessAgainst
    [Nonempty CheckRand]
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol) :
    (certificateLDRC (Stmt := Stmt) (CheckRand := CheckRand) C).SoundnessAgainst
      (certificateVerifier (Stmt := Stmt) C)
      C.listError := by
  classical
  exact symbolReaderLDRC_soundnessAgainst
    (Stmt := Stmt) (Symbol := Symbol)
    (BaseRand := Rand) (CheckRand := CheckRand) (Candidate := Candidate)
    (fun _φ ω => C.accepts ω.1)
    (fun _φ R => C.observed R)
    (fun _φ i R => C.candidateValue i R)
    (fun φ => certificate_outsideListBound_prod (Stmt := Stmt) (CheckRand := CheckRand) C φ)

/--
Moshkovitz–Raz query-reduction soundness for a `ListDecoderCertificate`: if the base verifier
`certificateVerifier` has soundness `εBase` and `listError + |Candidate| · εBase ≤ εFinal`, then
the reduced verifier obtained from `certificateLDRC` has soundness `εFinal`. The proof combines
`certificateLDRC_soundnessAgainst` with `BipartiteLDRC.soundness_of_LDRC`.
-/
theorem soundness_of_certificateLDRC
    [Nonempty CheckRand] [Nonempty Candidate]
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    {εBase εFinal : ℝ}
    (hVsound : (certificateVerifier (Stmt := Stmt) C).Soundness εBase)
    (hbudget : C.listError + (Fintype.card Candidate : ℝ) * εBase ≤ εFinal) :
    ((certificateLDRC (Stmt := Stmt) (CheckRand := CheckRand) C).toPCP
      (certificateVerifier (Stmt := Stmt) C)).Soundness εFinal := by
  classical
  exact
    BipartiteLDRC.soundness_of_LDRC
      (V := certificateVerifier (Stmt := Stmt) C)
      (C := certificateLDRC (Stmt := Stmt) (CheckRand := CheckRand) C)
      hVsound
      (certificateLDRC_soundnessAgainst (Stmt := Stmt) (CheckRand := CheckRand) C)
      hbudget

end

end ReaderConstruction
end QueryReduction
end
end PCP.DHK

/-!
## The Had-LR instance

The construction above applied to the Had-LR list-decoder certificate
`hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget`, whose `listError` is
`3 * δ + C * δInside`.
-/

namespace PCP.DHK
namespace HadLintest
namespace ConcreteReadCertificate

noncomputable section

open scoped BigOperators

variable {F : Type*} {m k : ℕ}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

open PCP.DHK.QueryReduction.ReaderConstruction

/--
The Had-LR symbol-reader LDRC: `certificateLDRC` applied to the Had-LR list-decoder
certificate. Its base randomness is the Had-LR sample type
`HadLRIndexedLeft F m ι × HadLREdgeParam F k`, its candidates are the heavy global linear
candidates of `f`, and its reader randomness is an arbitrary `CheckRand`.
-/
def hadLRCertificateLDRC
    {Stmt CheckRand : Type*} [Fintype CheckRand]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    PCP.QueryReduction.BipartiteLDRC Stmt
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      (HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      CheckRand
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))} :=
  certificateLDRC (Stmt := Stmt) (CheckRand := CheckRand)
    (hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget)

/--
`hadLRCertificateLDRC` is sound against the certificate's base verifier with LDRC error
`3 * δ + C * δInside`.
-/
theorem hadLRCertificateLDRC_soundnessAgainst
    {Stmt CheckRand : Type*} [Fintype CheckRand] [Nonempty CheckRand]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    (hadLRCertificateLDRC (F := F) (m := m) (k := k)
      (Stmt := Stmt) (CheckRand := CheckRand) (ι := ι)
      tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget).SoundnessAgainst
      (certificateVerifier (Stmt := Stmt)
        (hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget
          (F := F) (m := m) (k := k) (ι := ι)
          tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget))
      (3 * δ + C * δInside) :=
  certificateLDRC_soundnessAgainst (Stmt := Stmt) (CheckRand := CheckRand)
    (hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget)

end

end ConcreteReadCertificate
end HadLintest
end PCP.DHK
