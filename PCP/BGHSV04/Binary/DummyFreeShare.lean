import PCP.BGHSV04.Binary.WeightedQuery

/-!
# Dummy-free input/proof shares of a mixed local view

The §8.3 weighting of `PCP.BGHSV04.Binary.WeightedQuery` and
`PCP.BGHSV04.Binary.ExactWeightedQuery` repeats every base query in two blocks, an
`inputRepeat`-long input block and a `proofRepeat`-long proof block, and fills the block that does
not match the position's own oracle with an unconstrained *dummy* read.  Writing
`A := inputRepeat/(inputRepeat + proofRepeat)` for the repeat share and
`B := |I|/(|I| + |P|)` for the base-slot share of the input oracle, the constrained input mass of
the resulting local view is `A · B` and the constrained proof mass is `(1 - A) · (1 - B)`: a
product of two separately bounded quantities.  Since `A·B ≥ 1 - x` forces both `A ≥ 1 - x` and
`B ≥ 1 - x`, one gets `(1-A)(1-B) ≤ x²`. This is
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`
(`PCP.BGHSV04.Bundle.PCPP.RepObstruction`), and it is why the dummy-padded weighting cannot reach
Theorem 3.1's expected robustness `(1 - γ/3)² δ`.

The paper's Remark 7.3 weighting has no dummies: it repeats only each oracle's own queries, so
the two shares sum to `1`.  This file proves the corresponding dummy-free bounds for a mixed
verifier `V` whose local view has no repeat blocks at all:

* the input share is `|I| / queryCount` and the proof share is `|P| / queryCount`, and
  `|I| + |P| = queryCount`;
* the weighting is done at the level of base slots, by the `rep` parameter of
  `PCP.BGHSV04.Bundle.PCPP.RepInputShare` (which repeats input slots among themselves), so no
  extra repeat layer is needed.

The two per-oracle relative distances are not redefined here: `weightedInputRelativeDistance`
and `weightedProofRelativeDistance` do not depend on `(inputRepeat, proofRepeat)` (numerator and
denominator both scale by the same repeat count), so this file uses them at
`inputRepeat = proofRepeat = 1`. There `weightedInputCarrier` and `weightedProofCarrier` (the
active positions of each oracle) are the base positions querying that oracle, and the case
analysis of §8.2/§8.3 applies unchanged. The main results are
`binaryLocalDistToAccept_ge_proofShare`, `binaryLocalDistToAccept_ge_inputShare` and
`binaryLocalDistToAccept_ge_of_separate_shares`.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier

noncomputable section

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]

/-- At `inputRepeat = proofRepeat = 1` a position of `weightedProofCarrier` has copy index
`1`. -/
theorem weightedProofCarrier_one_copy
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) {p : Fin queryCount × Fin (1 + 1)}
    (hp : (match V.query x R p.1 with
      | Sum.inl _ => False
      | Sum.inr _ => 1 ≤ p.2.1)) :
    p.2.1 = 1 := by
  have hlt := p.2.isLt
  cases hq : V.query x R p.1 with
  | inl k => rw [hq] at hp; exact absurd hp not_false
  | inr i =>
      rw [hq] at hp
      omega

/-- At `inputRepeat = proofRepeat = 1` a position of `weightedInputCarrier` has copy index `0`,
and its base position is an input query. -/
theorem weightedInputCarrier_one_copy
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) {p : Fin queryCount × Fin (1 + 1)}
    (hp : (match V.query x R p.1 with
      | Sum.inl _ => p.2.1 < 1
      | Sum.inr _ => False)) :
    p.2.1 = 0 ∧ ∃ k : Fin K, V.query x R p.1 = Sum.inl k := by
  cases hq : V.query x R p.1 with
  | inl k =>
      rw [hq] at hp
      exact ⟨by omega, ⟨k, rfl⟩⟩
  | inr i => rw [hq] at hp; exact absurd hp not_false

/-- At `inputRepeat = proofRepeat = 1`, the mismatched proof positions number at most the
Hamming distance of the base views. -/
theorem card_weightedProofMismatchSet_one_le_hammingDistance
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) :
    (weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R u v).card ≤
      RobustLTC.hammingDistance u v := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_filter.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp''.2.2⟩
  · intro p hp q hq hpq
    have hpc := weightedProofCarrier_one_copy V x R (Finset.mem_filter.mp hp).2
    have hqc := weightedProofCarrier_one_copy V x R (Finset.mem_filter.mp hq).2
    refine Prod.ext hpq ?_
    exact Fin.ext (by omega)

/-- At `inputRepeat = proofRepeat = 1`, the mismatched input positions number at most the
mismatched input base positions. -/
theorem card_weightedInputMismatchSet_one_le_filter
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) :
    (weightedInputMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R u v).card ≤
      ((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
        (∃ k : Fin K, V.query x R j = Sum.inl k) ∧ u j ≠ v j)).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_filter.mp hp'.1
    have hin := weightedInputCarrier_one_copy V x R hp'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hin.2, hp''.2.2⟩⟩
  · intro p hp q hq hpq
    have hpc := (weightedInputCarrier_one_copy V x R (Finset.mem_filter.mp hp).2).1
    have hqc := (weightedInputCarrier_one_copy V x R (Finset.mem_filter.mp hq).2).1
    refine Prod.ext hpq ?_
    exact Fin.ext (by omega)

/-- **The dummy-free proof share.**  If the proof-oracle relative distance from `u` to every
accepting base view is at least `proofLower`, then the local distance of `u` to acceptance is at
least `(|P| / queryCount) · proofLower`, with `|P|` the number of proof queries (rather than the
product share `(1 - A)(1 - B)` of the dummy-padded weighting). -/
theorem localDistToAccept_ge_proofShare
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQ : 0 < queryCount) (x : X) (R : Rand)
    (u : Fin queryCount → MixedQueryAnswer a) {proofLower : ℝ}
    (hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hbase : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      proofLower ≤ weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1)
        V x R u c) :
    ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) * proofLower ≤
      MixedQueryPCPVerifier.localDistToAccept V x u R := by
  classical
  obtain ⟨c, hc, hmin⟩ := RobustLTC.Proximity.exists_closest_word
    (C := {w | V.acceptLocal x R w ∧ V.queryCompatible x R w}) (r := u) hC
  have hcc : V.acceptLocal x R c ∧ V.queryCompatible x R c := hc
  have hlow := hbase c hcc.1 hcc.2
  have hQr : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hPr : (0 : ℝ) < ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1)
      V x R).card : ℝ) := by exact_mod_cast hP
  have hmis : ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1)
      V x R u c).card : ℝ) ≤ (RobustLTC.hammingDistance u c : ℝ) := by
    exact_mod_cast card_weightedProofMismatchSet_one_le_hammingDistance V x R u c
  have hshareNonneg : (0 : ℝ) ≤
      ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) := by positivity
  have hstep : ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) * proofLower ≤
      ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R u c).card : ℝ) /
        (queryCount : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlow hshareNonneg
    calc
      ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
          (queryCount : ℝ) * proofLower ≤
          ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
            (queryCount : ℝ) *
            weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) V x R u c := h1
      _ = ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1)
            V x R u c).card : ℝ) / (queryCount : ℝ) := by
          unfold weightedProofRelativeDistance
          field_simp
  have hrel : ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1)
      V x R u c).card : ℝ) / (queryCount : ℝ) ≤ RobustLTC.relativeDistance u c := by
    unfold RobustLTC.relativeDistance
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right hmis hQr.le
  unfold MixedQueryPCPVerifier.localDistToAccept
  rw [hmin]
  exact hstep.trans hrel

/-- **The dummy-free proof share, in the binary alphabet**: the binary analogue of
`localDistToAccept_ge_proofShare`. -/
theorem binaryLocalDistToAccept_ge_proofShare
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand) {proofLower : ℝ}
    (hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hbase : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      proofLower ≤ weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1)
        V x R (binaryDecodedLocalViewNearest V hA x z R) c) :
    spielmanRobustFactor a *
        (((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
          (queryCount : ℝ) * proofLower) ≤
      binaryLocalDistToAccept V hA x z R := by
  refine le_trans ?_ (binaryLocalDistToAccept_ge_factor_mul_mixed V hA hQ x z R)
  exact mul_le_mul_of_nonneg_left
    (localDistToAccept_ge_proofShare V hQ x R _ hP hC hbase)
    spielmanRobustFactor_nonneg

/-- **The dummy-free input share, in the binary alphabet.**

The input case loses no `spielmanRobustFactor`: a mismatched input slot forces its whole binary
block to change (`binaryLocalDistToAccept_ge_of_inputMismatch`). -/
theorem binaryLocalDistToAccept_ge_inputShare
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand) {inputLower : ℝ}
    (hI : 0 < (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card)
    (hD : Set.Nonempty {w | V.acceptLocal x R w ∧ V.queryCompatible x R w})
    (hbase : ∀ d, V.acceptLocal x R d → V.queryCompatible x R d →
      inputLower ≤ weightedInputRelativeDistance (inputRepeat := 1) (proofRepeat := 1)
        V x R (binaryDecodedLocalViewNearest V hA x z R) d) :
    ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) * inputLower ≤
      binaryLocalDistToAccept V hA x z R := by
  classical
  refine binaryLocalDistToAccept_ge_of_inputMismatch V hA hQ x z R hD ?_
  intro d hacc hcompat
  have hlow := hbase d hacc hcompat
  have hQr : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hIr : (0 : ℝ) < ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1)
      V x R).card : ℝ) := by exact_mod_cast hI
  have hshareNonneg : (0 : ℝ) ≤
      ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) := by positivity
  have hmis : ((weightedInputMismatchSet (inputRepeat := 1) (proofRepeat := 1)
      V x R (binaryDecodedLocalViewNearest V hA x z R) d).card : ℝ) ≤
      (((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
        (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
          binaryDecodedLocalViewNearest V hA x z R j ≠ d j)).card : ℝ) := by
    exact_mod_cast card_weightedInputMismatchSet_one_le_filter V x R _ d
  calc
    ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
        (queryCount : ℝ) * inputLower ≤
        ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
          (queryCount : ℝ) *
          weightedInputRelativeDistance (inputRepeat := 1) (proofRepeat := 1)
            V x R (binaryDecodedLocalViewNearest V hA x z R) d :=
      mul_le_mul_of_nonneg_left hlow hshareNonneg
    _ = ((weightedInputMismatchSet (inputRepeat := 1) (proofRepeat := 1)
          V x R (binaryDecodedLocalViewNearest V hA x z R) d).card : ℝ) /
          (queryCount : ℝ) := by
        unfold weightedInputRelativeDistance
        field_simp
    _ ≤ (((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
          (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
            binaryDecodedLocalViewNearest V hA x z R j ≠ d j)).card : ℝ) /
          (queryCount : ℝ) := div_le_div_of_nonneg_right hmis hQr.le

/-! ### The split-constant transfer, without dummies

`exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions`
(`PCP.BGHSV04.Binary.ExactWeightedDistance`) is the §8.3 transfer for the dummy-padded local
view: its two contributions are measured against `weightedQueryCount queryCount inputRepeat
proofRepeat` positions, of which `|I|·proofRepeat + |P|·inputRepeat` are dummies.  The two
definitions below measure the same two mismatch masses against the `queryCount` positions of the
unrepeated local view, so they add up to the full relative distance. -/

/-- The proof-oracle mass of the unrepeated local view: the fraction of all `queryCount`
queried positions that are proof queries on which `u` and `v` differ. -/
def baseProofContribution
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R u v).card : ℝ) /
    (queryCount : ℝ)

/-- The input-oracle mass of the unrepeated local view: the fraction of all `queryCount`
queried positions that are input queries on which `u` and `v` differ. -/
def baseInputContribution
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  ((weightedInputMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R u v).card : ℝ) /
    (queryCount : ℝ)

theorem baseProofContribution_eq_share_mul_relativeDistance
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a)
    (hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card) :
    baseProofContribution V x R u v =
      ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
          (queryCount : ℝ) *
        weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) V x R u v := by
  have hPr : ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hP
  unfold baseProofContribution weightedProofRelativeDistance
  field_simp

theorem baseInputContribution_eq_share_mul_relativeDistance
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a)
    (hI : 0 < (weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card) :
    baseInputContribution V x R u v =
      ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) /
          (queryCount : ℝ) *
        weightedInputRelativeDistance (inputRepeat := 1) (proofRepeat := 1) V x R u v := by
  have hIr : ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1) V x R).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hI
  unfold baseInputContribution weightedInputRelativeDistance
  field_simp

/-- The proof mass transfers to the binary relative distance with the ECC factor. -/
theorem baseProofContribution_le_relativeDistance
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c' : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc' : binaryAcceptLocal V hA x R c') :
    spielmanRobustFactor a *
        baseProofContribution V x R (binaryDecodedLocalViewNearest V hA x z R)
          (fun j => binaryMixedAnswer V hA x R c' j) ≤
      RobustLTC.relativeDistance ((binaryProofQueryVerifier V hA).localView x z R) c' := by
  have hQr : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hmis : ((weightedProofMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R
      (binaryDecodedLocalViewNearest V hA x z R)
      (fun j => binaryMixedAnswer V hA x R c' j)).card : ℝ) ≤
      (RobustLTC.hammingDistance (binaryDecodedLocalViewNearest V hA x z R)
        (fun j => binaryMixedAnswer V hA x R c' j) : ℝ) := by
    exact_mod_cast card_weightedProofMismatchSet_one_le_hammingDistance V x R _ _
  have hstep : baseProofContribution V x R (binaryDecodedLocalViewNearest V hA x z R)
        (fun j => binaryMixedAnswer V hA x R c' j) ≤
      RobustLTC.relativeDistance (binaryDecodedLocalViewNearest V hA x z R)
        (fun j => binaryMixedAnswer V hA x R c' j) := by
    unfold baseProofContribution RobustLTC.relativeDistance
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right hmis hQr.le
  exact le_trans (mul_le_mul_of_nonneg_left hstep spielmanRobustFactor_nonneg)
    (binaryLocalRelativeDistance_ge_factor_mul_mixed V hA hQ x z R c' hc')

/-- The input mass transfers to the binary relative distance with **no** ECC factor: a mismatched
input slot forces its whole binary block to change. -/
theorem baseInputContribution_le_relativeDistance
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    (c' : Fin (binaryQueryCount a queryCount) → Fin 2)
    (hc' : binaryAcceptLocal V hA x R c') :
    baseInputContribution V x R (binaryDecodedLocalViewNearest V hA x z R)
        (fun j => binaryMixedAnswer V hA x R c' j) ≤
      RobustLTC.relativeDistance ((binaryProofQueryVerifier V hA).localView x z R) c' := by
  classical
  have hQr : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hQ
  have hmis : ((weightedInputMismatchSet (inputRepeat := 1) (proofRepeat := 1) V x R
      (binaryDecodedLocalViewNearest V hA x z R)
      (fun j => binaryMixedAnswer V hA x R c' j)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
        (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
          binaryDecodedLocalViewNearest V hA x z R j ≠
            binaryMixedAnswer V hA x R c' j)).card : ℝ) := by
    exact_mod_cast card_weightedInputMismatchSet_one_le_filter V x R _ _
  refine le_trans ?_ (binaryLocalRelativeDistance_ge_inputMismatchCount V hA hQ x z R c' hc'
    ((Finset.univ : Finset (Fin queryCount)).filter (fun j =>
      (∃ k : Fin K, V.query x R j = Sum.inl k) ∧
        binaryDecodedLocalViewNearest V hA x z R j ≠ binaryMixedAnswer V hA x R c' j))
    (fun j hj => by simpa using (Finset.mem_filter.mp hj).2))
  unfold baseInputContribution
  exact div_le_div_of_nonneg_right hmis hQr.le

/-- **The dummy-free split-constant transfer.**  If every accepting base view is at proof mass
at least `proofLower` or at input mass at least `inputLower` from the decoded view, then the binary
local distance to acceptance is at least `min (spielmanRobustFactor a * proofLower) inputLower`:
the proof case pays the ECC factor, the input case does not. This is the counterpart of
`exactWeightedBinaryLocalDistToAccept_ge_of_separate_contributions` in which the two oracle
masses are complementary rather than a product of two separately bounded shares. -/
theorem binaryLocalDistToAccept_ge_of_separate_shares
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X)
    (z : Fin (K + binaryProofLength a proofLen) → Fin 2) (R : Rand)
    {proofLower inputLower : ℝ}
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c})
    (hbranch : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      proofLower ≤ baseProofContribution V x R
          (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R) c ∨
        inputLower ≤ baseInputContribution V x R
          (V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R) c) :
    min (spielmanRobustFactor a * proofLower) inputLower ≤
      binaryLocalDistToAccept V hA x z R := by
  classical
  have hCbin : Set.Nonempty {c | binaryAcceptLocal V hA x R c} :=
    binaryAcceptLocal_nonempty_of_mixed_nonempty V hA x R hC
  unfold binaryLocalDistToAccept
  refine le_distanceToCode_of_forall hCbin ?_
  intro c' hc'
  have hc'' : binaryAcceptLocal V hA x R c' := hc'
  have hbaseAcc : V.acceptLocal x R (fun j => binaryMixedAnswer V hA x R c' j) := hc''.1
  have hbaseCompat : V.queryCompatible x R (fun j => binaryMixedAnswer V hA x R c' j) :=
    MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible V hA x R c'
  have hview : V.localView x (binaryExtractInput z) (binaryDecodedProofNearest z) R =
      binaryDecodedLocalViewNearest V hA x z R :=
    (binaryDecodedLocalViewNearest_eq_localView_extracted V hA x z R).symm
  rcases hbranch _ hbaseAcc hbaseCompat with hp | hi
  · refine le_trans (min_le_left _ _) ?_
    rw [hview] at hp
    exact le_trans (mul_le_mul_of_nonneg_left hp spielmanRobustFactor_nonneg)
      (baseProofContribution_le_relativeDistance V hA hQ x z R c' hc'')
  · refine le_trans (min_le_right _ _) ?_
    rw [hview] at hi
    exact le_trans hi (baseInputContribution_le_relativeDistance V hA hQ x z R c' hc'')

end

end
end PCP.BGHSV04
