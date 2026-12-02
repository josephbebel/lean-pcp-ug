import PCP.DHK.HadLR.ConcreteCertificate

/-!
# Had-LR list-decoder certificate

This file packages the Had-LR decode-failure bound of `PCP.DHK.HadLR.ConcreteCertificate` as a
`ListDecoderCertificate`, the finite candidate list used by the Moshkovitz–Raz reader
construction in Dinur–Harsha–Kindler (DHK). A sample is accepted when its edge is satisfied and
the left answer reads the right value; the observed symbol is the tuple decoded from the left
linear answer, and the candidate symbols are the values of the heavy global linear candidates
on the tuple. The list error is `3δ + C · δInside` and the list size is at most `2/δ³`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

variable {F : Type*} {m k : ℕ}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

namespace ConcreteReadCertificate
open Codes Probability

/-- The tuple decoded from the Had-LR left linear answer: its values at the parameters
`hadLRTupleEvalParam j`. -/
def hadLRDecodedTuple {ι : Type*}
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) :
    Fin k → F :=
  fun j => leftLinear sample.1 (hadLRTupleEvalParam (F := F) j)

/-- Evaluation of a global Hadamard linear candidate on the sampled tuple. -/
def hadLRGlobalCandidateTuple {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (candidate : HadAmbient F m →ₗ[F] F)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) :
    Fin k → F :=
  fun j => candidate (tuple sample.1.1 j)

/--
The Had-LR list-decoder certificate under the field-size conditions `1/|F| ≤ δ⁶/4`,
`1/|F| ≤ δ³` and `1/√|F| ≤ δ³`: accepted samples are satisfied edges whose left answer reads the
right value, the list consists of the heavy candidates `heavyLinearCandidates f (δ³)`, the list
error is `3δ + C · δInside` (by
`eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le_foldedConcrete`), and
the list size is at most `2/δ³`.
-/
def hadLRReadCoherentListDecoderCertificate_foldedConcrete
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    ExternalIngredients.ListDecoderCertificate
      (HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      (Fin k → F) where
  accepts := fun sample =>
    hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
      hadLRIndexedLeftReadMatchesRight
        (F := F) (m := m) (k := k) tuple f leftLinear sample
  observed := hadLRDecodedTuple (F := F) (m := m) (k := k) leftLinear
  candidateValue := fun candidate =>
    hadLRGlobalCandidateTuple (F := F) (m := m) (k := k) tuple candidate.1
  listError := 3 * δ + C * δInside
  listSizeBudget := 2 / δ ^ (3 : ℕ)
  outsideListBound := by
    refine (eventProb_mono ?_).trans
      (eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le_foldedConcrete
        (F := F) (m := m) (k := k) (ι := ι)
        tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one
        hfield_delta hcard_delta hsqrt_delta hDir hbudget)
    intro sample hsample
    rcases hsample with ⟨⟨hsatisfied, hread⟩, hmiss⟩
    exact ⟨hsatisfied, hread, by
      intro candidate
      change hadLRDecodedTuple (F := F) (m := m) (k := k) leftLinear sample ≠
        hadLRGlobalCandidateTuple
          (F := F) (m := m) (k := k) tuple (candidate : HadAmbient F m →ₗ[F] F) sample
      exact hmiss candidate⟩
  card_bound := by
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
          2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta
    rw [Fintype.card_subtype]
    simpa [heavyLinearCandidates] using hheavy

/--
The Had-LR list-decoder certificate under the single field-size condition `1/|F| ≤ δ⁸/16`, with
the same accepted samples, list, list error `3δ + C · δInside` (by
`eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le`) and list size `2/δ³`.
-/
def hadLRReadCoherentListDecoderCertificate_foldedConcrete_fieldPowerBudget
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
    ExternalIngredients.ListDecoderCertificate
      (HadLRIndexedLeft F m ι × HadLREdgeParam F k)
      {candidate : HadAmbient F m →ₗ[F] F //
        candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      (Fin k → F) where
  accepts := fun sample =>
    hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
      hadLRIndexedLeftReadMatchesRight
        (F := F) (m := m) (k := k) tuple f leftLinear sample
  observed := hadLRDecodedTuple (F := F) (m := m) (k := k) leftLinear
  candidateValue := fun candidate =>
    hadLRGlobalCandidateTuple (F := F) (m := m) (k := k) tuple candidate.1
  listError := 3 * δ + C * δInside
  listSizeBudget := 2 / δ ^ (3 : ℕ)
  outsideListBound := by
    refine (eventProb_mono ?_).trans
      (eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le
        (F := F) (m := m) (k := k) (ι := ι)
        tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget)
    intro sample hsample
    rcases hsample with ⟨⟨hsatisfied, hread⟩, hmiss⟩
    exact ⟨hsatisfied, hread, by
      intro candidate
      change hadLRDecodedTuple (F := F) (m := m) (k := k) leftLinear sample ≠
        hadLRGlobalCandidateTuple
          (F := F) (m := m) (k := k) tuple (candidate : HadAmbient F m →ₗ[F] F) sample
      exact hmiss candidate⟩
  card_bound := by
    rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
        (F := F) hδ_pos hδ_le_one hfield_power with
      ⟨hfield_delta, _hcard_delta, _hsqrt_delta⟩
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
          2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta
    rw [Fintype.card_subtype]
    simpa [heavyLinearCandidates] using hheavy

end ConcreteReadCertificate

end HadLintest

end

end PCP.DHK
