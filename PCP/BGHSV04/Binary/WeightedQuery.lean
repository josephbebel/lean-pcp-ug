import PCP.BGHSV04.Binary.ECC

/-!
# Weighting input and proof queries by repetition

Section 8.3 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (BGHSV04) gives the input and
proof portions of a PCP of proximity different weights by repeating each query in two fixed
blocks: `inputRepeat` copies followed by `proofRepeat` copies. A repeated position is constrained
only in the block belonging to the oracle queried by the original position; the other block is
free. This file defines the weighted verifier `weightedMixedQueryVerifier` (before the binary
alphabet transformation), shows that it accepts exactly when the original verifier does, and
relates the weighted relative distance of local views to the input and proof distances.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier

noncomputable section

/-- The number of queries of the weighted verifier: each of the `queryCount` original queries is
repeated `inputRepeat + proofRepeat` times. -/
abbrev weightedQueryCount (queryCount inputRepeat proofRepeat : ℕ) : ℕ :=
  queryCount * (inputRepeat + proofRepeat)

/-- The weighted query map: position `q`, read as a pair `(j, s)` of an original query index and a
copy index, queries the same oracle position as original query `j`. -/
def weightedQuery
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (q : Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :
    MixedQueryTarget K proofLen :=
  V.query x R (finProdFinEquiv.symm q).1

/-- The first copy of the input block (copy index `0`). -/
def weightedInputCopy (inputRepeat proofRepeat : ℕ) (hInput : 0 < inputRepeat) :
    Fin (inputRepeat + proofRepeat) :=
  ⟨0, by omega⟩

/-- The first copy of the proof block (copy index `inputRepeat`). -/
def weightedProofCopy (inputRepeat proofRepeat : ℕ)
    (_hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) :
    Fin (inputRepeat + proofRepeat) :=
  ⟨inputRepeat, by omega⟩

/-- The local view of the original verifier read off a weighted view `w`: an input query is read
from its first input-block copy, a proof query from its first proof-block copy. -/
def weightedBaseView
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) :
    Fin queryCount → MixedQueryAnswer a :=
  fun j =>
    match V.query x R j with
    | Sum.inl _ =>
        w (finProdFinEquiv (j, weightedInputCopy inputRepeat proofRepeat hInput))
    | Sum.inr _ =>
        w (finProdFinEquiv (j, weightedProofCopy inputRepeat proofRepeat hInput hProof))

/-- A weighted view is compatible with the weighted queries when every position answers with an
input bit at an input query and with a proof symbol at a proof query. -/
def weightedQueryCompatible
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  ∀ q, match weightedQuery V x R q with
    | Sum.inl _ => ∃ b, w q = Sum.inl b
    | Sum.inr _ => ∃ π, w q = Sum.inr π

/-- Every active copy of an original query agrees with the base view: for an input query, the copies
in the input block (`s < inputRepeat`); for a proof query, the copies in the proof block. Copies
outside the active block are unconstrained. -/
def weightedActiveAgreement
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  ∀ (j : Fin queryCount) (s : Fin (inputRepeat + proofRepeat)),
    match V.query x R j with
    | Sum.inl _ =>
        s.1 < inputRepeat →
          w (finProdFinEquiv (j, s)) = weightedBaseView V hInput hProof x R w j
    | Sum.inr _ =>
        inputRepeat ≤ s.1 →
          w (finProdFinEquiv (j, s)) = weightedBaseView V hInput hProof x R w j

/-- The local decision of the weighted verifier: the original verifier accepts the base view, the
view is query-compatible, and all active copies agree with the base view. -/
def weightedAcceptLocal
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a) : Prop :=
  V.acceptLocal x R (weightedBaseView V hInput hProof x R w) ∧
    weightedQueryCompatible V x R w ∧
    weightedActiveAgreement V hInput hProof x R w

/-- The weighted verifier of Section 8.3: the same randomness, the weighted query map
`weightedQuery`, and the local decision `weightedAcceptLocal`. -/
def weightedMixedQueryVerifier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat) :
    MixedQueryPCPVerifier X K proofLen a
      (weightedQueryCount queryCount inputRepeat proofRepeat) Rand where
  query := weightedQuery V
  acceptLocal := weightedAcceptLocal V hInput hProof

/-- Lift an original local view to a weighted one by copying each answer to all of its
`inputRepeat + proofRepeat` positions. -/
def weightedLiftView
    {queryCount inputRepeat proofRepeat a : ℕ}
    (c : Fin queryCount → MixedQueryAnswer a) :
    Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a :=
  fun q => c (finProdFinEquiv.symm q).1

/-- The active positions `(j, s)` (copy `s` in the block of the oracle queried by `j`) at which the
original views `u` and `v` differ. -/
noncomputable def weightedMismatchSet
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) := by
  classical
  exact Finset.univ.filter (fun js =>
    (match V.query x R js.1 with
    | Sum.inl _ => js.2.1 < inputRepeat
    | Sum.inr _ => inputRepeat ≤ js.2.1) ∧ u js.1 ≠ v js.1)

/-- The weighted relative distance of two original views: the number of active mismatched positions
divided by the total weighted query count. -/
noncomputable def weightedRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  ((weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).card : ℝ) /
    (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ)

/-- The active mismatched positions belonging to input queries. -/
noncomputable def weightedInputMismatchSet
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) := by
  classical
  exact (weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).filter (fun js =>
      match V.query x R js.1 with
      | Sum.inl _ => js.2.1 < inputRepeat
      | Sum.inr _ => False)

/-- The active mismatched positions belonging to proof queries. -/
noncomputable def weightedProofMismatchSet
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) := by
  classical
  exact (weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).filter (fun js =>
      match V.query x R js.1 with
      | Sum.inl _ => False
      | Sum.inr _ => inputRepeat ≤ js.2.1)

/-- The active positions belonging to input queries: pairs `(j, s)` with `j` an input query and
`s < inputRepeat`. -/
noncomputable def weightedInputCarrier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) := by
  classical
  exact Finset.univ.filter (fun js =>
    match V.query x R js.1 with
    | Sum.inl _ => js.2.1 < inputRepeat
    | Sum.inr _ => False)

/-- The active positions belonging to proof queries: pairs `(j, s)` with `j` a proof query and
`inputRepeat ≤ s`. -/
noncomputable def weightedProofCarrier
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) := by
  classical
  exact Finset.univ.filter (fun js =>
    match V.query x R js.1 with
    | Sum.inl _ => False
    | Sum.inr _ => inputRepeat ≤ js.2.1)

theorem weightedInputMismatchSet_eq_carrier_filter
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) :
    weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R).filter
        (fun js => u js.1 ≠ v js.1) := by
  classical
  ext js
  cases hq : V.query x R js.1
  · simp [weightedInputMismatchSet, weightedMismatchSet, weightedInputCarrier, hq]
    intro hs _
    exact hs
  · simp [weightedInputMismatchSet, weightedMismatchSet, weightedInputCarrier, hq]

theorem weightedProofMismatchSet_eq_carrier_filter
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a) :
    weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R).filter
        (fun js => u js.1 ≠ v js.1) := by
  classical
  ext js
  cases hq : V.query x R js.1
  · simp [weightedProofMismatchSet, weightedMismatchSet, weightedProofCarrier, hq]
  · simp [weightedProofMismatchSet, weightedMismatchSet, weightedProofCarrier, hq]
    intro hs _
    exact hs

/-- The relative distance of `u` and `v` on the input part: input mismatches over the size of the
input carrier. -/
noncomputable def weightedInputRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  (weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).card /
    (weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R).card

/-- The relative distance of `u` and `v` on the proof part: proof mismatches over the size of the
proof carrier. -/
noncomputable def weightedProofRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).card /
    (weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R).card

/-- The input mismatches normalized by the total weighted query count. -/
noncomputable def weightedInputContribution
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  (weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).card / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ)

/-- The proof mismatches normalized by the total weighted query count. -/
noncomputable def weightedProofContribution
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) : ℝ :=
  (weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
    V x R u v).card / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ)

theorem weightedInputContribution_le_weightedRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v ≤
      weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  classical
  unfold weightedInputContribution weightedRelativeDistance weightedInputMismatchSet
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · positivity

theorem weightedProofContribution_le_weightedRelativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v ≤
      weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  classical
  unfold weightedProofContribution weightedRelativeDistance weightedProofMismatchSet
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · positivity

theorem weightedRelativeDistance_ge_min_of_contributions
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a)
    {proofLower inputLower : ℝ}
    (hbranch : proofLower ≤ weightedProofContribution
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u v ∨
      inputLower ≤ weightedInputContribution
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u v) :
    min proofLower inputLower ≤
      weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  rcases hbranch with hproof | hinput
  · exact (min_le_left _ _).trans
      (hproof.trans (weightedProofContribution_le_weightedRelativeDistance V x R u v))
  · exact (min_le_right _ _).trans
      (hinput.trans (weightedInputContribution_le_weightedRelativeDistance V x R u v))

theorem weightedRelativeDistance_eq_add_contributions
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u v +
        weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u v := by
  classical
  let S : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) :=
    weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u v
  let Q : (Fin queryCount × Fin (inputRepeat + proofRepeat)) → Prop :=
    fun js => match V.query x R js.1 with
      | Sum.inl _ => True
      | Sum.inr _ => False
  have hinput :
      weightedInputMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u v = S.filter Q := by
    ext js
    cases hq : V.query x R js.1
    · simp [weightedInputMismatchSet, S, Q, weightedMismatchSet, hq]
      intro hs _
      exact hs
    · simp [weightedInputMismatchSet, S, Q, weightedMismatchSet, hq]
  have hproof :
      weightedProofMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R u v = S.filter (fun js => ¬ Q js) := by
    ext js
    cases hq : V.query x R js.1
    · simp [weightedProofMismatchSet, S, Q, weightedMismatchSet, hq]
    · simp [weightedProofMismatchSet, S, Q, weightedMismatchSet, hq]
      intro hs _
      exact hs
  have hpart :
      (S.filter Q).card + (S.filter (fun js => ¬ Q js)).card = S.card := by
    exact Finset.card_filter_add_card_filter_not (s := S) Q
  unfold weightedRelativeDistance weightedInputContribution weightedProofContribution
  rw [hinput, hproof]
  rw [← add_div]
  congr 1
  exact_mod_cast hpart.symm

theorem weightedInputContribution_eq_weight_mul_relativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a)
    (hI : 0 < (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card) :
    weightedInputContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
      weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  classical
  unfold weightedInputContribution weightedInputRelativeDistance
  rw [weightedInputMismatchSet_eq_carrier_filter]
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have hT : (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hprod)
  have hIr : ((weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hI)
  field_simp [hT, hIr]

theorem weightedProofContribution_eq_weight_mul_relativeDistance
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a)
    (hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card) :
    weightedProofContribution (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
        (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
      weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v := by
  classical
  unfold weightedProofContribution weightedProofRelativeDistance
  rw [weightedProofMismatchSet_eq_carrier_filter]
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have hT : (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hprod)
  have hPr : ((weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hP)
  field_simp [hT, hPr]

/-- The weighted relative distance is the sum of the input and proof relative distances, weighted
by the sizes of the input and proof carriers divided by the weighted query count. -/
theorem weightedRelativeDistance_eq_weighted_oracle_distances
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u v : Fin queryCount → MixedQueryAnswer a)
    (hI : 0 < (weightedInputCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card)
    (hP : 0 < (weightedProofCarrier (inputRepeat := inputRepeat)
      (proofRepeat := proofRepeat) V x R).card) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u v =
      ((weightedInputCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          weightedInputRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u v +
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          V x R).card : ℝ) /
          (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) *
          weightedProofRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            V x R u v := by
  rw [weightedRelativeDistance_eq_add_contributions]
  rw [weightedInputContribution_eq_weight_mul_relativeDistance V hQuery hInput hProof x R u v hI,
    weightedProofContribution_eq_weight_mul_relativeDistance V hQuery hInput hProof x R u v hP]

theorem weightedMixedQueryVerifier_localView_at
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (j : Fin queryCount) (s : Fin (inputRepeat + proofRepeat)) :
    (weightedMixedQueryVerifier V hInput hProof).localView x y π R
        (finProdFinEquiv (j, s)) = V.localView x y π R j := by
  simp [weightedMixedQueryVerifier, weightedQuery,
    MixedQueryPCPVerifier.localView]

theorem weightedLiftView_baseView_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (c : Fin queryCount → MixedQueryAnswer a) :
    weightedBaseView V hInput hProof x R (weightedLiftView c) = c := by
  funext j
  cases hq : V.query x R j <;>
    simp [weightedBaseView, weightedLiftView, hq]

theorem weightedBaseView_localView_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    weightedBaseView V hInput hProof x R
        ((weightedMixedQueryVerifier V hInput hProof).localView x y π R) =
      V.localView x y π R := by
  funext j
  cases hq : V.query x R j with
  | inl k =>
      simp [weightedBaseView, weightedMixedQueryVerifier, weightedQuery,
        MixedQueryPCPVerifier.localView, hq, weightedInputCopy]
  | inr i =>
      simp [weightedBaseView, weightedMixedQueryVerifier, weightedQuery,
        MixedQueryPCPVerifier.localView, hq, weightedProofCopy]

theorem weightedMixedQueryVerifier_localView_activeAgreement
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    weightedActiveAgreement V hInput hProof x R
      ((weightedMixedQueryVerifier V hInput hProof).localView x y π R) := by
  intro j s
  cases hq : V.query x R j with
  | inl k =>
      intro hs
      simp [weightedMixedQueryVerifier, weightedQuery, weightedBaseView,
        MixedQueryPCPVerifier.localView, hq]
  | inr i =>
      intro hs
      simp [weightedMixedQueryVerifier, weightedQuery, weightedBaseView,
        MixedQueryPCPVerifier.localView, hq]

theorem weightedQueryCompatible_base
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a)
    (hw : weightedQueryCompatible V x R w) :
    V.queryCompatible x R (weightedBaseView V hInput hProof x R w) := by
  intro j
  cases hq : V.query x R j with
  | inl k =>
      have hcopy := hw (finProdFinEquiv
        (j, weightedInputCopy inputRepeat proofRepeat hInput))
      simpa [weightedQuery, weightedBaseView, hq] using hcopy
  | inr i =>
      have hcopy := hw (finProdFinEquiv
        (j, weightedProofCopy inputRepeat proofRepeat hInput hProof))
      simpa [weightedQuery, weightedBaseView, hq] using hcopy

/-- If `w` agrees with its base view on all active copies, the weighted relative distance from `u`
to that base view is at most the relative distance from the lift of `u` to `w`. -/
theorem weightedRelativeDistance_le
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (u : Fin queryCount → MixedQueryAnswer a)
    (w : Fin (weightedQueryCount queryCount inputRepeat proofRepeat) →
      MixedQueryAnswer a)
    (hw : weightedActiveAgreement V hInput hProof x R w) :
    weightedRelativeDistance (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        V x R u
        (weightedBaseView V hInput hProof x R w) ≤
      RobustLTC.relativeDistance (weightedLiftView u) w := by
  let S : Finset (Fin queryCount × Fin (inputRepeat + proofRepeat)) :=
    weightedMismatchSet (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      V x R u (weightedBaseView V hInput hProof x R w)
  let T : Finset (Fin (weightedQueryCount queryCount inputRepeat proofRepeat)) :=
    Finset.univ.filter (fun q => weightedLiftView u q ≠ w q)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn finProdFinEquiv
    · intro js hjs
      have hne : weightedLiftView u (finProdFinEquiv js) ≠
          w (finProdFinEquiv js) := by
        have hjs' :
            (match V.query x R js.1 with
            | Sum.inl _ => js.2.1 < inputRepeat
            | Sum.inr _ => inputRepeat ≤ js.2.1) ∧
              u js.1 ≠ weightedBaseView V hInput hProof x R w js.1 := by
          simpa [S, weightedMismatchSet] using hjs
        rcases hjs' with ⟨hactive, huv⟩
        cases hq : V.query x R js.1 with
        | inl k =>
            have hpos : js.2.1 < inputRepeat := by
              simpa [hq] using hactive
            have hwj := hw js.1 js.2
            simp only [hq] at hwj
            have hcand : w (finProdFinEquiv (js.1, js.2)) =
                weightedBaseView V hInput hProof x R w js.1 := by
              exact hwj hpos
            intro heq
            apply huv
            calc
              u js.1 = weightedLiftView u (finProdFinEquiv (js.1, js.2)) := by
                simp [weightedLiftView]
              _ = w (finProdFinEquiv (js.1, js.2)) := heq
              _ = weightedBaseView V hInput hProof x R w js.1 := hcand
        | inr i =>
            have hpos : inputRepeat ≤ js.2.1 := by
              simpa [hq] using hactive
            have hwj := hw js.1 js.2
            simp only [hq] at hwj
            have hcand : w (finProdFinEquiv (js.1, js.2)) =
                weightedBaseView V hInput hProof x R w js.1 := by
              exact hwj hpos
            intro heq
            apply huv
            calc
              u js.1 = weightedLiftView u (finProdFinEquiv (js.1, js.2)) := by
                simp [weightedLiftView]
              _ = w (finProdFinEquiv (js.1, js.2)) := heq
              _ = weightedBaseView V hInput hProof x R w js.1 := hcand
      simpa [T] using hne
    · intro p hp q hq heq
      exact finProdFinEquiv.injective heq
  have hS : weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u
        (weightedBaseView V hInput hProof x R w) =
      (S.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    rfl
  have hT : RobustLTC.relativeDistance (weightedLiftView u) w =
      (T.card : ℝ) / (weightedQueryCount queryCount inputRepeat proofRepeat : ℝ) := by
    simp [RobustLTC.relativeDistance, RobustLTC.hammingDistance, T,
      weightedQueryCount]
  rw [hS, hT]
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hprod : 0 < queryCount * (inputRepeat + proofRepeat) :=
    Nat.mul_pos hQuery hsum
  have hden : (0 : ℝ) < weightedQueryCount queryCount inputRepeat proofRepeat := by
    exact_mod_cast hprod
  apply (div_le_div_iff_of_pos_right hden).2
  exact_mod_cast hcard

/-- A lower bound `rho` on the weighted relative distance from `u` to every accepting,
query-compatible original view gives the same lower bound on the distance from the lift of `u` to
the set of views accepted by the weighted verifier, provided some original view is accepting and
query-compatible. -/
theorem weightedDistanceToAccept_ge_of_base
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand)
    (u : Fin queryCount → MixedQueryAnswer a) (rho : ℝ)
    (hbase : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c}) :
    rho ≤ RobustLTC.distanceToCode
      {w | weightedAcceptLocal V hInput hProof x R w} (weightedLiftView u) := by
  have hweightedC : Set.Nonempty
      {w | weightedAcceptLocal V hInput hProof x R w} := by
    obtain ⟨c, hc⟩ := hC
    change V.acceptLocal x R c ∧ V.queryCompatible x R c at hc
    refine ⟨weightedLiftView c, ?_⟩
    change weightedAcceptLocal V hInput hProof x R (weightedLiftView c)
    unfold weightedAcceptLocal
    rw [weightedLiftView_baseView_eq V hInput hProof x R c]
    refine ⟨hc.1, ?_, ?_⟩
    · intro q
      let j := (finProdFinEquiv.symm q).1
      cases hq : V.query x R j with
      | inl k =>
          have hq' : V.query x R (finProdFinEquiv.symm q).1 = Sum.inl k := by
            simpa [j] using hq
          have hcompat := hc.2 j
          simp only [hq] at hcompat
          obtain ⟨b, hb⟩ := hcompat
          simp only [weightedQuery]
          rw [hq']
          refine ⟨b, ?_⟩
          simpa [weightedQuery, weightedLiftView, j] using hb
      | inr i =>
          have hq' : V.query x R (finProdFinEquiv.symm q).1 = Sum.inr i := by
            simpa [j] using hq
          have hcompat := hc.2 j
          simp only [hq] at hcompat
          obtain ⟨π, hπ⟩ := hcompat
          simp only [weightedQuery]
          rw [hq']
          refine ⟨π, ?_⟩
          simpa [weightedQuery, weightedLiftView, j] using hπ
    · intro j s
      cases hq : V.query x R j with
      | inl k =>
          intro hs
          simp [weightedBaseView, weightedLiftView, hq]
      | inr i =>
          intro hs
          simp [weightedBaseView, weightedLiftView, hq]
  obtain ⟨w, hwC, hmin⟩ := RobustLTC.Proximity.exists_closest_word
    (C := {w | weightedAcceptLocal V hInput hProof x R w})
    (r := weightedLiftView u) hweightedC
  have hwBase : V.acceptLocal x R
        (weightedBaseView V hInput hProof x R w) := hwC.1
  have hwCompat : V.queryCompatible x R
        (weightedBaseView V hInput hProof x R w) :=
    weightedQueryCompatible_base V hInput hProof x R w hwC.2.1
  calc
    rho ≤ weightedRelativeDistance (inputRepeat := inputRepeat)
        (proofRepeat := proofRepeat) V x R u
        (weightedBaseView V hInput hProof x R w) := hbase _ hwBase hwCompat
    _ ≤ RobustLTC.relativeDistance (weightedLiftView u) w :=
      weightedRelativeDistance_le V hQuery hInput hProof x R u w hwC.2.2
    _ = RobustLTC.distanceToCode
        {w | weightedAcceptLocal V hInput hProof x R w} (weightedLiftView u) :=
      hmin.symm

/-- If every accepting, query-compatible original view has proof contribution at least
`proofLower` or input contribution at least `inputLower`, then the lift of `u` is at distance at
least `min proofLower inputLower` from the views accepted by the weighted verifier (again provided
some original view is accepting and query-compatible). -/
theorem weightedDistanceToAccept_ge_of_separate_contributions
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hQuery : 0 < queryCount) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (R : Rand) (u : Fin queryCount → MixedQueryAnswer a)
    {proofLower inputLower : ℝ}
    (hbranch : ∀ c, V.acceptLocal x R c → V.queryCompatible x R c →
      proofLower ≤ weightedProofContribution
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c ∨
        inputLower ≤ weightedInputContribution
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) V x R u c)
    (hC : Set.Nonempty {c | V.acceptLocal x R c ∧ V.queryCompatible x R c}) :
    min proofLower inputLower ≤ RobustLTC.distanceToCode
      {w | weightedAcceptLocal V hInput hProof x R w} (weightedLiftView u) := by
  apply weightedDistanceToAccept_ge_of_base V hQuery hInput hProof x R u
      (rho := min proofLower inputLower) (hC := hC)
  intro c hacc hcompat
  exact weightedRelativeDistance_ge_min_of_contributions V x R u c
    (hbranch c hacc hcompat)

/-- The weighted verifier accepts on randomness `R` exactly when the original verifier does. -/
theorem weightedMixedQueryVerifier_accepts_iff
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (weightedMixedQueryVerifier V hInput hProof).accepts x y π R ↔
      V.accepts x y π R := by
  constructor
  · intro h
    change weightedAcceptLocal V hInput hProof x R
      ((weightedMixedQueryVerifier V hInput hProof).localView x y π R) at h
    change V.acceptLocal x R (V.localView x y π R)
    rw [← weightedBaseView_localView_eq V hInput hProof x y π R]
    exact h.1
  · intro h
    change weightedAcceptLocal V hInput hProof x R
      ((weightedMixedQueryVerifier V hInput hProof).localView x y π R)
    refine ⟨?_, ?_, ?_⟩
    · rw [weightedBaseView_localView_eq V hInput hProof x y π R]
      exact h
    · exact MixedQueryPCPVerifier.localView_queryCompatible
        (weightedMixedQueryVerifier V hInput hProof) x y π R
    · exact weightedMixedQueryVerifier_localView_activeAgreement
        V hInput hProof x y π R

/-- The weighted verifier has the same acceptance probability as the original verifier. -/
theorem weightedMixedQueryVerifier_acceptanceProb_eq
    {X Rand : Type*} {K proofLen a queryCount inputRepeat proofRepeat : ℕ}
    [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) :
    (weightedMixedQueryVerifier V hInput hProof).acceptanceProb x y π =
      V.acceptanceProb x y π := by
  unfold MixedQueryPCPVerifier.acceptanceProb
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext R
  by_cases hR : (weightedMixedQueryVerifier V hInput hProof).accepts x y π R
  · have hR' : V.accepts x y π R :=
      (weightedMixedQueryVerifier_accepts_iff V hInput hProof x y π R).mp hR
    simp [hR, hR']
  · have hR' : ¬ V.accepts x y π R := by
      intro h'
      exact hR ((weightedMixedQueryVerifier_accepts_iff V hInput hProof x y π R).mpr h')
    simp [hR, hR']

end

end
end PCP.BGHSV04
