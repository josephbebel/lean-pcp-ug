import PCP.MRTwoQuery.Section10.LDTBridge
import PCP.LinearAlgebra.LinearFunctionalAgreement
import PCP.DHK.HadLR.ConcreteReaderCertificate

/-!
# Hadamard list decoding for Lemma 8.3

Lemma 8.3 of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error", builds a locally
decode/reject code (LDRC) from the Hadamard code; its Section 11 construction is called Had-LR
here. This file states the Had-LR list-decoding bound in the `FunctionDomain` /
`LDTListDecodingClause` language of `UniformLeftReaderLDRC`, using the finite list-decoding
certificate of `PCP.DHK.HadLR.ConcreteReaderCertificate` (from the Dinur–Harsha–Kindler
component). That certificate's candidates are the heavy global linear maps, its observed symbol
is the tuple decoded from the local left linear answer, and its outside-list event is the
read-coherent decode-miss event.

## Main results

* `hadamardFunctionDomain`: the Hadamard function domain `⟨F^m, F, linear maps, linear maps⟩`.
* `hadamardCandidateMessages`: the list of decoded messages given by a finite set of candidate
  linear maps.
* `listDecoderCertificate_to_clause`: a finite list-decoding certificate gives an
  `LDTListDecodingClause`.
* the field-size inequalities implied by Lemma 8.3's threshold `δ_min = 2·|F|^{-1/6}`.
* `hadLRReadCoherent_to_hadamardClause`: for `δ_min ≤ δ < 1`, the read-coherent no-message event
  has probability at most `4δ` against a list of at most `2/δ³` messages.

The theorem is stated for the read-coherent event `hadLRReadCoherentNoMessageReads`. Identifying
it with the bad event (satisfied edge, projection, evaluation) of the Section 11 graph is not
done in this file.
-/

namespace PCP.MRTwoQuery
section

open DHK DHK.HadLintest

open scoped BigOperators
open Codes Probability

noncomputable section

/-! ## The Hadamard function domain -/

/--
The Hadamard `FunctionDomain` `⟨F^m, F, Had, Had⟩` of Definition 7.3.

Both encoded and decoded messages are linear maps `F^m → F`, represented as
their evaluation tables on `HadAmbient F m`. This is the source domain of the
Had-LR construction in Lemma 8.3.
-/
def hadamardFunctionDomain
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    FunctionDomain where
  Point := HadAmbient F m
  Value := F
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := {f | ∃ L : HadAmbient F m →ₗ[F] F, f = fun x => L x}
  decoded := {f | ∃ L : HadAmbient F m →ₗ[F] F, f = fun x => L x}
  encoded_subset_decoded := Set.Subset.refl _

/-- A linear map `F^m → F` as a decoded message of `hadamardFunctionDomain`. -/
def hadamardDecodedEval
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (L : HadAmbient F m →ₗ[F] F) :
    (hadamardFunctionDomain F m).Decoded :=
  ⟨fun x : HadAmbient F m => L x, ⟨L, rfl⟩⟩

/-- Distinct decoded messages of `hadamardFunctionDomain` agree on at most a `1 / |F|` fraction
of the points. -/
theorem hadamardFunctionDomain_decoded_agreement_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f g : (hadamardFunctionDomain F m).Decoded) (hfg : f ≠ g) :
    Probability.eventProb (fun x : (hadamardFunctionDomain F m).Point => f.1 x = g.1 x)
      ≤ 1 / (Fintype.card F : ℝ) := by
  rcases f.2 with ⟨Lf, hLf⟩
  rcases g.2 with ⟨Lg, hLg⟩
  have hlin : Lf ≠ Lg := by
    intro h
    apply hfg
    apply Subtype.ext
    funext x
    rw [hLf, hLg, h]
  have hevent :
      (fun x : (hadamardFunctionDomain F m).Point => f.1 x = g.1 x) =
        (fun x : HadAmbient F m => Lf x = Lg x) := by
    funext x
    rw [hLf, hLg]
    exact propext Iff.rfl
  rw [hevent]
  exact PCP.HadLintest.linearMap_agreement_eventProb_le (K := F) (V := HadAmbient F m) hlin

/--
The list of decoded messages given by a finite type `Candidate` of linear maps (via
`toLinear`), in the order of `Finset.univ.toList`.

In `hadLRReadCoherent_to_hadamardClause`, `Candidate` is the subtype of heavy linear maps
(`heavyLinearCandidates`) and `toLinear` is the subtype projection.
-/
def hadamardCandidateMessages
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (Candidate : Type) [Fintype Candidate] [DecidableEq Candidate]
    (toLinear : Candidate → HadAmbient F m →ₗ[F] F) :
    List (hadamardFunctionDomain F m).Decoded :=
  (Finset.univ : Finset Candidate).toList.map fun c =>
    hadamardDecodedEval (F := F) (m := m) (toLinear c)

/-- The candidate message list has one entry per candidate. -/
theorem hadamardCandidateMessages_length
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (Candidate : Type) [Fintype Candidate] [DecidableEq Candidate]
    (toLinear : Candidate → HadAmbient F m →ₗ[F] F) :
    (hadamardCandidateMessages (F := F) (m := m) Candidate toLinear).length =
      Fintype.card Candidate := by
  simp [hadamardCandidateMessages]

/-- Every indexed Hadamard candidate appears in its decoded-message list. -/
theorem hadamardDecodedEval_mem_candidateMessages
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (Candidate : Type) [Fintype Candidate] [DecidableEq Candidate]
    (toLinear : Candidate → HadAmbient F m →ₗ[F] F) (c : Candidate) :
    hadamardDecodedEval (F := F) (m := m) (toLinear c) ∈
      hadamardCandidateMessages (F := F) (m := m) Candidate toLinear := by
  simp [hadamardCandidateMessages]

/-! ## From a finite certificate to a list-decoding clause -/

/--
A finite `ListDecoderCertificate` gives the list-decoding clause `LDTListDecodingClause` used by
`UniformLeftReaderLDRC`, with the list `toMessage` applied to all candidates.

The hypothesis `badToCertificate` says that the clause's bad event (no listed message explains
the sample) implies the certificate's event (accepted and outside the list). The list-size and
error bounds come from the certificate, under `hlist` and `herror`.
-/
theorem listDecoderCertificate_to_clause
    {Rand Candidate Symbol : Type}
    [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]
    (cert : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    (D : FunctionDomain)
    (SigmaADec TargetDec : Type)
    (edgeBad :
      TargetDec → List D.Decoded → SigmaADec → Rand → Prop)
    (deltaMin soundnessConstant : ℝ) (lMax : ℝ → ℝ)
    (CB : TargetDec) {δ : ℝ}
    (toMessage : Candidate → D.Decoded)
    (hlist : cert.listSizeBudget ≤ lMax δ)
    (herror : cert.listError ≤ soundnessConstant * δ)
    (badToCertificate :
      ∀ (CA : SigmaADec) (R : Rand),
        edgeBad CB
            ((Finset.univ : Finset Candidate).toList.map toMessage) CA R →
          cert.accepts R ∧
            ListSoundness.missesAll cert.observed cert.candidateValue R) :
    LDTListDecodingClause D Rand SigmaADec TargetDec edgeBad
      deltaMin soundnessConstant lMax CB δ := by
  intro _hδ_min _hδ_lt
  refine ⟨(Finset.univ : Finset Candidate).toList.map toMessage, ?_, ?_⟩
  · calc
      (((Finset.univ : Finset Candidate).toList.map toMessage).length : ℝ)
          = (Fintype.card Candidate : ℝ) := by simp
      _ ≤ cert.listSizeBudget := cert.card_bound
      _ ≤ lMax δ := hlist
  · intro CA
    calc
      @eventProb Rand _
          (fun R : Rand =>
            edgeBad CB ((Finset.univ : Finset Candidate).toList.map toMessage) CA R)
          ≤ @eventProb Rand _
              (fun R : Rand =>
                cert.accepts R ∧
                  ListSoundness.missesAll cert.observed cert.candidateValue R) :=
            eventProb_mono (badToCertificate CA)
      _ ≤ cert.listError := cert.outsideListBound
      _ ≤ soundnessConstant * δ := herror

/-! ## The read-coherent no-message event of Section 11 -/

/--
The Section 11 no-message bad event for a list `messages` of decoded Hadamard messages.

A sample (left vertex, edge) is bad when the edge is accepted by the Had-LR line test, the local
left linear answer agrees with the right Hadamard value at the queried point, and no message in
the list agrees with the tuple decoded from the left answer.
-/
def hadLRReadCoherentNoMessageReads
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {ι : Type}
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (messages : List (hadamardFunctionDomain F m).Decoded)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) : Prop :=
  (hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
    hadLRIndexedLeftReadMatchesRight
      (F := F) (m := m) (k := k) tuple f leftLinear sample) ∧
    ∀ message, message ∈ messages →
      ¬ ∀ j : Fin k,
        leftLinear sample.1 (hadLRTupleEvalParam (F := F) j) =
          message.1 (tuple sample.1.1 j)

/--
For the list of heavy linear maps (`heavyLinearCandidates f (δ³)`), the no-message event implies
the outside-list event of the read-coherent certificate of
`PCP.DHK.HadLR.ConcreteReaderCertificate`.
-/
theorem hadLRReadCoherentNoMessageReads_to_certificateMisses
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {ι : Type}
    [Fintype ι] [Nonempty ι]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ : ℝ}
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k)
    (hbad :
      hadLRReadCoherentNoMessageReads
        (F := F) (m := m) (k := k) tuple f Oracle leftLinear
        (hadamardCandidateMessages
          (F := F) (m := m)
          {candidate : HadAmbient F m →ₗ[F] F //
            candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
          (fun candidate => candidate.1))
        sample) :
    (hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
      hadLRIndexedLeftReadMatchesRight
        (F := F) (m := m) (k := k) tuple f leftLinear sample) ∧
      ListSoundness.missesAll
        (ConcreteReadCertificate.hadLRDecodedTuple
          (F := F) (m := m) (k := k) leftLinear)
        (fun (candidate :
          {candidate : HadAmbient F m →ₗ[F] F //
            candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}) =>
          ConcreteReadCertificate.hadLRGlobalCandidateTuple
            (F := F) (m := m) (k := k) tuple candidate.1)
        sample := by
  classical
  rcases hbad with ⟨haccepts, hmissMessages⟩
  refine ⟨haccepts, ?_⟩
  intro candidate hmatch
  have hmem :
      hadamardDecodedEval (F := F) (m := m) candidate.1 ∈
        hadamardCandidateMessages
          (F := F) (m := m)
          {candidate : HadAmbient F m →ₗ[F] F //
            candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
          (fun candidate => candidate.1) :=
    hadamardDecodedEval_mem_candidateMessages
      (F := F) (m := m)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      (fun candidate => candidate.1) candidate
  exact hmissMessages (hadamardDecodedEval (F := F) (m := m) candidate.1) hmem (by
    intro j
    exact congrFun hmatch j)

/--
The restriction-collision term of Proposition 11.0.4 is at most `δ`: a list of size `2/δ³` times
the pair-collision probability `2/|F|` is at most `δ` when `0 < δ ≤ 1` and `1/|F| ≤ δ⁶/4`.
-/
theorem hadLR_restrictionBudget_le_delta_of_plotkinField
    {F : Type} [Fintype F] {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_delta :
      1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4) :
    (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ δ := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδ3_pos : 0 < δ ^ (3 : ℕ) := by positivity
  have hδ3_nonneg : 0 ≤ δ ^ (3 : ℕ) := le_of_lt hδ3_pos
  have hmul :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤
        (2 / δ ^ (3 : ℕ)) * (2 * (δ ^ (6 : ℕ) / 4)) := by
    have hcoef : 0 ≤ 2 / δ ^ (3 : ℕ) := by positivity
    have htwo :
        2 / (Fintype.card F : ℝ) ≤ 2 * (δ ^ (6 : ℕ) / 4) := by
      calc
        2 / (Fintype.card F : ℝ) = 2 * (1 / (Fintype.card F : ℝ)) := by ring
        _ ≤ 2 * (δ ^ (6 : ℕ) / 4) :=
          mul_le_mul_of_nonneg_left hfield_delta (by norm_num)
    exact mul_le_mul_of_nonneg_left htwo hcoef
  have htoCube :
      (2 / δ ^ (3 : ℕ)) * (2 * (δ ^ (6 : ℕ) / 4)) = δ ^ (3 : ℕ) := by
    field_simp [ne_of_gt hδ3_pos]
    ring
  have hcube_le : δ ^ (3 : ℕ) ≤ δ := by
    have hδ_sq_le_one : δ ^ (2 : ℕ) ≤ 1 := by
      exact pow_le_one₀ hδ_nonneg hδ_le_one
    calc
      δ ^ (3 : ℕ) = δ * δ ^ (2 : ℕ) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_sq_le_one hδ_nonneg
      _ = δ := by ring
  calc
    (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ))
        ≤ (2 / δ ^ (3 : ℕ)) * (2 * (δ ^ (6 : ℕ) / 4)) := hmul
    _ = δ ^ (3 : ℕ) := htoCube
    _ ≤ δ := hcube_le

/--
The sixth power of Lemma 8.3's threshold `δ_min = 2·|F|^{-1/6}` is `64 / |F|`.
-/
theorem hadLRDeltaMin_pow_six_eq (source : HadamardDomainProfile) :
    hadLRDeltaMin source ^ (6 : ℕ) =
      64 * ((1 : ℝ) / (source.fieldCard : ℝ)) := by
  have hcard_pos : (0 : ℝ) < source.fieldCard := by
    exact_mod_cast Nat.lt_trans Nat.zero_lt_one source.one_lt_fieldCard
  have hbase_nonneg : 0 ≤ (1 : ℝ) / (source.fieldCard : ℝ) := by
    positivity
  have hroot :
      Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 6) ^ (6 : ℕ) =
        (1 : ℝ) / (source.fieldCard : ℝ) := by
    rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hbase_nonneg (by norm_num)
  unfold hadLRDeltaMin
  rw [mul_pow, hroot]
  norm_num

/--
If `δ` is at least Lemma 8.3's threshold `δ_min = 2·|F|^{-1/6}`, then `1 / |F| ≤ δ⁶ / 64`.
-/
theorem hadLR_inv_fieldCard_le_delta_six_div_sixtyfour_of_deltaMin_le
    (source : HadamardDomainProfile) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ) :
    (1 : ℝ) / (source.fieldCard : ℝ) ≤ δ ^ (6 : ℕ) / 64 := by
  have hmin_pos : 0 < hadLRDeltaMin source := hadLRDeltaMin_pos source
  have hpow : hadLRDeltaMin source ^ (6 : ℕ) ≤ δ ^ (6 : ℕ) :=
    pow_le_pow_left₀ hmin_pos.le hδ 6
  rw [hadLRDeltaMin_pow_six_eq] at hpow
  nlinarith

/--
`hadLR_inv_fieldCard_le_delta_six_div_sixtyfour_of_deltaMin_le` for a finite field `F` with
`|F| = source.fieldCard`.
-/
theorem hadLR_inv_card_le_delta_six_div_sixtyfour_of_deltaMin_le
    {F : Type} [Fintype F] (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ) :
    (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 64 := by
  rw [hcard]
  exact hadLR_inv_fieldCard_le_delta_six_div_sixtyfour_of_deltaMin_le source hδ

/--
If `δ_min ≤ δ`, then `1 / |F| ≤ δ⁶ / 4`, the hypothesis of
`hadLR_restrictionBudget_le_delta_of_plotkinField`.
-/
theorem hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
    {F : Type} [Fintype F] (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ) :
    (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 := by
  have h64 :
      (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 64 :=
    hadLR_inv_card_le_delta_six_div_sixtyfour_of_deltaMin_le
      (F := F) source hcard hδ
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ
  have hδ6_nonneg : 0 ≤ δ ^ (6 : ℕ) := pow_nonneg hδ_pos.le 6
  nlinarith

/--
If `δ_min ≤ δ ≤ 1`, then `1 / |F| ≤ δ³`; this absorbs the `1 / |F|` loss of conditioning in
the line test into the cubic error scale of the folded-linearity certificate.
-/
theorem hadLR_inv_card_le_delta_cube_of_deltaMin_le
    {F : Type} [Fintype F] (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ) (hδ_le_one : δ ≤ 1) :
    (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ
  have hfield :
      (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 64 :=
    hadLR_inv_card_le_delta_six_div_sixtyfour_of_deltaMin_le
      (F := F) source hcard hδ
  have hpow_le : δ ^ (6 : ℕ) ≤ δ ^ (3 : ℕ) := by
    have hδ3_le_one : δ ^ (3 : ℕ) ≤ 1 :=
      pow_le_one₀ (n := 3) hδ_pos.le hδ_le_one
    calc
      δ ^ (6 : ℕ) = δ ^ (3 : ℕ) * δ ^ (3 : ℕ) := by ring
      _ ≤ δ ^ (3 : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left hδ3_le_one (by positivity)
      _ = δ ^ (3 : ℕ) := by ring
  have hdiv : δ ^ (6 : ℕ) / 64 ≤ δ ^ (3 : ℕ) := by
    nlinarith [hpow_le, pow_nonneg hδ_pos.le 3]
  exact hfield.trans hdiv

/--
If `δ_min ≤ δ`, then `|F|^{-1/2} ≤ δ³`, the field-size condition of the folded random-filler
bound for homogeneous words.
-/
theorem hadLR_inv_sqrt_card_le_delta_cube_of_deltaMin_le
    {F : Type} [Fintype F] (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ) :
    (1 : ℝ) / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ
  have hcard_pos : (0 : ℝ) < Fintype.card F := by
    have hcard_nat_pos : 0 < Fintype.card F := by
      rw [hcard]
      exact Nat.lt_trans Nat.zero_lt_one source.one_lt_fieldCard
    exact_mod_cast hcard_nat_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card F : ℝ) :=
    Real.sqrt_pos.2 hcard_pos
  have hleft_nonneg : 0 ≤ (1 : ℝ) / Real.sqrt (Fintype.card F : ℝ) := by
    positivity
  have hright_nonneg : 0 ≤ δ ^ (3 : ℕ) := by
    positivity
  have hsquare_left :
      ((1 : ℝ) / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ) =
        (1 : ℝ) / (Fintype.card F : ℝ) := by
    have hsqrt_sq :
        Real.sqrt (Fintype.card F : ℝ) ^ (2 : ℕ) =
          (Fintype.card F : ℝ) :=
      Real.sq_sqrt hcard_pos.le
    calc
      ((1 : ℝ) / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ)
          = (1 : ℝ) / (Real.sqrt (Fintype.card F : ℝ) ^ (2 : ℕ)) := by
            field_simp [ne_of_gt hsqrt_pos]
      _ = (1 : ℝ) / (Fintype.card F : ℝ) := by rw [hsqrt_sq]
  have hsquare_right : (δ ^ (3 : ℕ)) ^ (2 : ℕ) = δ ^ (6 : ℕ) := by
    ring
  have hfield :
      (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 64 :=
    hadLR_inv_card_le_delta_six_div_sixtyfour_of_deltaMin_le
      (F := F) source hcard hδ
  have hsquare_le :
      ((1 : ℝ) / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ) ≤
        (δ ^ (3 : ℕ)) ^ (2 : ℕ) := by
    rw [hsquare_left, hsquare_right]
    have hdiv : δ ^ (6 : ℕ) / 64 ≤ δ ^ (6 : ℕ) := by
      nlinarith [pow_nonneg hδ_pos.le 6]
    exact hfield.trans hdiv
  exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare_le

/--
If `δ_min ≤ δ ≤ 1`, the fixed-left restriction-collision term of Proposition 11.0.4 is at most
`δ`: the list size `2/δ³` times the collision probability `2/|F|` is at most `δ`.
-/
theorem hadLR_restrictionBudget_le_delta_of_deltaMin_le
    {F : Type} [Fintype F] (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard) {δ : ℝ}
    (hδ : hadLRDeltaMin source ≤ δ)
    (hδ_le_one : δ ≤ 1) :
    (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ δ := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ
  exact
    hadLR_restrictionBudget_le_delta_of_plotkinField
      (F := F) hδ_pos hδ_le_one
      (hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
        (F := F) source hcard hδ)

/--
The Had-LR read-coherent list-decoding certificate with the restriction-collision term of
Proposition 11.0.4 bounded by `δ`, so that its list error is `4δ`. It assumes `0 < δ ≤ 1`,
`1/|F| ≤ δ⁸/16`, a homogeneous word `f`, and enough coordinate directions (`hDir`).
-/
def hadLRReadCoherentListDecoderCertificate_fourDelta
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {ι : Type}
    [Fintype ι] [Nonempty ι]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    ExternalIngredients.ListDecoderCertificate
      (HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      (Fin k → F) :=
  ConcreteReadCertificate.hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget
    (F := F) (m := m) (k := k) (ι := ι)
    tuple f Oracle leftLinear
    (δ := δ) (C := 1) (δInside := δ)
    hf hm hδ_pos hδ_le_one hfield_power hDir
    (by
      have hfield_delta :
          1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 :=
        inv_card_le_delta_six_div_four_of_inv_card_le_delta_eight_div_sixteen
          (F := F) hδ_pos hδ_le_one hfield_power
      simpa using
        hadLR_restrictionBudget_le_delta_of_plotkinField
          (F := F) hδ_pos hδ_le_one hfield_delta)

/--
The Had-LR list-decoding clause for Lemma 8.3.

For a homogeneous word `f`, `|F| = source.fieldCard`, enough coordinate directions (`hDir`) and
`4 ≤ soundnessConstant`: for every `δ` with `δ_min ≤ δ < 1` there is a list of at most `2/δ³`
Hadamard messages (the heavy linear maps) such that the read-coherent no-message event has
probability at most `soundnessConstant · δ`. The proof uses the folded-linearity certificate,
whose error is `3δ + δ`.
-/
theorem hadLRReadCoherent_to_hadamardClause
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {ι : Type}
    [Fintype ι] [Nonempty ι]
    [Nonempty (HadAmbient F m)]
    [Fintype (HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (source : HadamardDomainProfile)
    (hcard : Fintype.card F = source.fieldCard)
    {δ soundnessConstant : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hsound : 4 ≤ soundnessConstant) :
    LDTListDecodingClause
      (hadamardFunctionDomain F m)
      (HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      Unit Unit
      (fun _ messages _ sample =>
        hadLRReadCoherentNoMessageReads
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear messages sample)
      (hadLRDeltaMin source) soundnessConstant twoOverDeltaCubedListMax
      () δ := by
  classical
  intro hδ_min hδ_lt
  have hδ_pos : 0 < δ := lt_of_lt_of_le (hadLRDeltaMin_pos source) hδ_min
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt
  let Candidate :=
    {candidate : HadAmbient F m →ₗ[F] F //
      candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
  let cert :=
    ConcreteReadCertificate.hadLRReadCoherentListDecoderCertificate_foldedConcrete
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear
      (δ := δ) (C := 1) (δInside := δ)
      hf hm hδ_pos hδ_le_one
      (hadLR_inv_card_le_delta_six_div_four_of_deltaMin_le
        (F := F) source hcard hδ_min)
      (hadLR_inv_card_le_delta_cube_of_deltaMin_le
        (F := F) source hcard hδ_min hδ_le_one)
      (hadLR_inv_sqrt_card_le_delta_cube_of_deltaMin_le
        (F := F) source hcard hδ_min)
      hDir
      (by
        simpa using
          hadLR_restrictionBudget_le_delta_of_deltaMin_le
            (F := F) source hcard hδ_min hδ_le_one)
  have hlist : cert.listSizeBudget ≤ twoOverDeltaCubedListMax δ := by
    rfl
  have herror : cert.listError ≤ soundnessConstant * δ := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    change 3 * δ + 1 * δ ≤ soundnessConstant * δ
    have hfour : 3 * δ + 1 * δ = 4 * δ := by ring
    rw [hfour]
    exact mul_le_mul_of_nonneg_right hsound hδ_nonneg
  refine
    listDecoderCertificate_to_clause
      (Rand := HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      (Candidate := Candidate) (Symbol := Fin k → F)
      cert
      (D := hadamardFunctionDomain F m)
      (SigmaADec := Unit) (TargetDec := Unit)
      (edgeBad := fun _ messages _ sample =>
        hadLRReadCoherentNoMessageReads
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear messages sample)
      (deltaMin := hadLRDeltaMin source)
      (soundnessConstant := soundnessConstant)
      (lMax := twoOverDeltaCubedListMax)
      (CB := ()) (δ := δ)
      (toMessage := fun candidate =>
        hadamardDecodedEval (F := F) (m := m) candidate.1)
      hlist herror ?_
      hδ_min hδ_lt
  intro _CA sample hbad
  exact
    hadLRReadCoherentNoMessageReads_to_certificateMisses
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear (δ := δ) sample hbad

end

end
end PCP.MRTwoQuery
