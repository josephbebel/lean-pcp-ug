import PCP.BGHSV05.Spec.BinaryECC
import PCP.BGHSV05.MainConstruct.BundleEncoding
import PCP.GoldreichSudan.Basic
import PCP.BGHSV04.Binary.SpielmanFactor

/-!
# Proof-symbol relabeling for the Main Construct

The proof symbols of the Main Construct verifier are numbered by the `Fintype.equivFin`
enumeration of the bundle alphabet.  The efficient decision circuit instead reads the explicit
basis-coordinate labeling of `PCP.BGHSV05.MainConstruct.BundleEncoding`.  This file shows how to
change the labels.

* Relabeling the proof symbols of a PCPP verifier by a bijection preserves acceptance, soundness
  and local distance to acceptance exactly (`relabelProofPCPPVerifier_robustSoundness`), and the
  same holds for mixed verifiers, whose input answers are bits and proof answers are `a`-bit
  words (`relabelMixedPCPPVerifier_robustSoundness`).
* A binary PCPP whose query verifier is the raw-plus-Spielman encoding of a mixed verifier gives
  back a mixed PCPP with the same robustness (`mixedPCPPVerifier_of_binary_robustSoundness`).
* Combining the two with a fresh Spielman encoding, `binaryPCPPVerifier_reencodedProofSymbols`
  re-encodes a binary PCPP over the new labels at the cost of one Spielman robustness factor
  (`binaryPCPPVerifier_reencodedProofSymbols_robustSoundness`), and preserves nonempty local
  accepting sets.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.RobustLTC
open PCP
open PCP.BGHSV04

/-- Apply a possibly different alphabet equivalence at every coordinate of a finite word. -/
noncomputable def coordinatewiseWordEquiv
    {I A B : Type*} (E : I → A ≃ B) :
    Word I A ≃ Word I B :=
  Equiv.piCongrRight E

theorem hammingDistance_coordinatewiseWordEquiv
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (E : I → A ≃ B) (x y : Word I A) :
    hammingDistance (coordinatewiseWordEquiv E x)
        (coordinatewiseWordEquiv E y) =
      hammingDistance x y := by
  simp only [hammingDistance]
  congr 1
  ext i
  simp [coordinatewiseWordEquiv]

theorem relativeDistance_coordinatewiseWordEquiv
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (E : I → A ≃ B) (x y : Word I A) :
    relativeDistance (coordinatewiseWordEquiv E x)
        (coordinatewiseWordEquiv E y) =
      relativeDistance x y := by
  simp [relativeDistance, hammingDistance_coordinatewiseWordEquiv]

/-- On a nonempty finite code, the minimum in `distanceToCode` is attained. -/
theorem exists_relativeDistance_eq_distanceToCode
    {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A]
    {C : Set (Word I A)} (hC : C.Nonempty) (r : Word I A) :
    ∃ c ∈ C, relativeDistance r c = distanceToCode C r := by
  classical
  unfold distanceToCode
  dsimp
  have hcandidates :
      ((Finset.univ : Finset (Word I A)).filter (fun c => c ∈ C)).Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨c, by simp [hc]⟩
  split
  · next h =>
      obtain ⟨c, hc, heq⟩ :=
        Finset.exists_mem_eq_inf' h (fun c => relativeDistance r c)
      exact ⟨c, (Finset.mem_filter.mp hc).2, heq.symm⟩
  · next h => exact (h hcandidates).elim

/-- Coordinatewise alphabet equivalences preserve distance to a finite accepting code exactly. -/
theorem distanceToCode_coordinatewiseWordEquiv
    {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (E : I → A ≃ B) (C : Set (Word I B)) (r : Word I A) :
    distanceToCode {w | coordinatewiseWordEquiv E w ∈ C} r =
      distanceToCode C (coordinatewiseWordEquiv E r) := by
  classical
  by_cases hC : C.Nonempty
  · have hpre :
        Set.Nonempty {w : Word I A | coordinatewiseWordEquiv E w ∈ C} := by
      obtain ⟨c, hc⟩ := hC
      exact ⟨(coordinatewiseWordEquiv E).symm c, by simpa⟩
    apply le_antisymm
    · obtain ⟨c, hc, hdist⟩ :=
        exists_relativeDistance_eq_distanceToCode hC
          (coordinatewiseWordEquiv E r)
      calc
        distanceToCode {w | coordinatewiseWordEquiv E w ∈ C} r
            ≤ relativeDistance r ((coordinatewiseWordEquiv E).symm c) :=
          distanceToCode_le (by simpa using hc)
        _ = relativeDistance (coordinatewiseWordEquiv E r) c := by
          rw [← relativeDistance_coordinatewiseWordEquiv E]
          simp
        _ = distanceToCode C (coordinatewiseWordEquiv E r) := hdist
    · obtain ⟨c, hc, hdist⟩ :=
        exists_relativeDistance_eq_distanceToCode hpre r
      calc
        distanceToCode C (coordinatewiseWordEquiv E r)
            ≤ relativeDistance (coordinatewiseWordEquiv E r)
                (coordinatewiseWordEquiv E c) :=
          distanceToCode_le hc
        _ = relativeDistance r c :=
          relativeDistance_coordinatewiseWordEquiv E r c
        _ = distanceToCode {w | coordinatewiseWordEquiv E w ∈ C} r := hdist
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
    subst C
    simp [distanceToCode]

/-- Use the identity labeling on the implicit input and `e` on proof symbols. -/
def combinedProofSymbolEquiv
    (K proofLen : ℕ) {answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (pos : Fin (K + proofLen)) :
    Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits) :=
  if pos.val < K then Equiv.refl _ else e

@[simp]
theorem combinedProofSymbolEquiv_castAdd
    (K proofLen : ℕ) {answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (k : Fin K) :
    combinedProofSymbolEquiv K proofLen e (Fin.castAdd proofLen k) =
      Equiv.refl _ := by
  simp [combinedProofSymbolEquiv]

@[simp]
theorem combinedProofSymbolEquiv_natAdd
    (K proofLen : ℕ) {answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (j : Fin proofLen) :
    combinedProofSymbolEquiv K proofLen e (Fin.natAdd K j) = e := by
  simp [combinedProofSymbolEquiv]

/-- Relabel a combined implicit-input/proof oracle, changing only its proof coordinates. -/
noncomputable def relabelCombinedProof
    (K proofLen : ℕ) {answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (proof : QueryProof (K + proofLen) answerBits) :
    QueryProof (K + proofLen) answerBits :=
  coordinatewiseWordEquiv (combinedProofSymbolEquiv K proofLen e) proof

/-- Relabel every symbol of a proof table by `e`. -/
noncomputable def relabelProof
    {proofLen answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (proof : QueryProof proofLen answerBits) :
    QueryProof proofLen answerBits :=
  fun j => e (proof j)

theorem relabelCombinedProof_combineProof
    (K proofLen : ℕ) {answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (y : ImplicitInput K answerBits)
    (proof : QueryProof proofLen answerBits) :
    relabelCombinedProof K proofLen e (combineProof y proof) =
      combineProof y (relabelProof e proof) := by
  funext pos
  refine Fin.addCases ?_ ?_ pos
  · intro k
    simp [relabelCombinedProof, coordinatewiseWordEquiv, combineProof]
  · intro j
    simp [relabelCombinedProof, coordinatewiseWordEquiv, combineProof, relabelProof]

theorem relabelProof_symm_apply
    {proofLen answerBits : ℕ}
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (proof : QueryProof proofLen answerBits) :
    relabelProof e (relabelProof e.symm proof) = proof := by
  funext j
  simp [relabelProof]

/-- The symbol equivalence seen at a particular queried local coordinate. -/
def localProofSymbolEquiv
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (R : Rand) (i : Fin queryCount) :
    Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits) :=
  combinedProofSymbolEquiv K proofLen e (V.query x R i)

/-- A query verifier with unchanged queries and structured proof-symbol labels. -/
noncomputable def relabelProofQueryVerifier
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits)) :
    QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand where
  query := V.query
  acceptLocal x R answers :=
    V.acceptLocal x R
      (coordinatewiseWordEquiv (localProofSymbolEquiv V e x R) answers)
  validProof x proof := V.validProof x (relabelCombinedProof K proofLen e proof)

theorem relabelProofQueryVerifier_localView
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand) :
    coordinatewiseWordEquiv (localProofSymbolEquiv V e x R)
        ((relabelProofQueryVerifier V e).localView x proof R) =
      V.localView x (relabelCombinedProof K proofLen e proof) R := by
  rfl

theorem relabelProofQueryVerifier_accepts
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand) :
    (relabelProofQueryVerifier V e).accepts x proof R ↔
      V.accepts x (relabelCombinedProof K proofLen e proof) R := by
  rfl

theorem relabelProofQueryVerifier_acceptanceProb
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (proof : QueryProof (K + proofLen) answerBits) :
    (relabelProofQueryVerifier V e).acceptanceProb x proof =
      V.acceptanceProb x (relabelCombinedProof K proofLen e proof) := by
  rfl

theorem relabelProofQueryVerifier_localDistance
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand) :
    distanceToCode
        {w | (relabelProofQueryVerifier V e).acceptLocal x R w}
        ((relabelProofQueryVerifier V e).localView x proof R) =
      distanceToCode
        {w | V.acceptLocal x R w}
        (V.localView x (relabelCombinedProof K proofLen e proof) R) := by
  change distanceToCode
      {w | coordinatewiseWordEquiv (localProofSymbolEquiv V e x R) w ∈
        {w | V.acceptLocal x R w}}
      ((relabelProofQueryVerifier V e).localView x proof R) =
    distanceToCode {w | V.acceptLocal x R w}
      (V.localView x (relabelCombinedProof K proofLen e proof) R)
  rw [distanceToCode_coordinatewiseWordEquiv]
  exact congrArg (distanceToCode {w | V.acceptLocal x R w})
    (relabelProofQueryVerifier_localView V e x proof R)

/-- Relabel only the proof alphabet of a PCPP verifier, preserving all of its parameters. -/
noncomputable def relabelProofPCPPVerifier
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    {L : PairLanguage X K answerBits} {delta soundness : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L delta soundness)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits)) :
    PCPPVerifier X K proofLen answerBits queryCount Rand L delta soundness where
  toQueryVerifier := relabelProofQueryVerifier V.toQueryVerifier e
  completeness := by
    intro x y hxy
    obtain ⟨proof, hproof⟩ := V.completeness x y hxy
    refine ⟨relabelProof e.symm proof, ?_⟩
    intro R
    rw [relabelProofQueryVerifier_accepts]
    rw [relabelCombinedProof_combineProof]
    simpa [relabelProof_symm_apply] using hproof R
  soundness := by
    intro x y hfar proof
    rw [relabelProofQueryVerifier_acceptanceProb]
    rw [relabelCombinedProof_combineProof]
    exact V.soundness x y hfar (relabelProof e proof)

theorem relabelProofPCPPVerifier_localDistToAccept
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    {L : PairLanguage X K answerBits} {delta soundness : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L delta soundness)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (x : X) (y : ImplicitInput K answerBits)
    (proof : QueryProof proofLen answerBits) (R : Rand) :
    (relabelProofPCPPVerifier V e).localDistToAccept x
        (combineProof y proof) R =
      V.localDistToAccept x (combineProof y (relabelProof e proof)) R := by
  unfold PCPPVerifier.localDistToAccept
  change distanceToCode
      {w | (relabelProofQueryVerifier V.toQueryVerifier e).acceptLocal x R w}
      ((relabelProofQueryVerifier V.toQueryVerifier e).localView x
        (combineProof y proof) R) =
    distanceToCode {w | V.toQueryVerifier.acceptLocal x R w}
      (V.toQueryVerifier.localView x
        (combineProof y (relabelProof e proof)) R)
  rw [relabelProofQueryVerifier_localDistance]
  rw [relabelCombinedProof_combineProof]

theorem relabelProofPCPPVerifier_robustSoundness
    {X Rand : Type*} [Fintype Rand]
    {K proofLen answerBits queryCount : ℕ}
    {L : PairLanguage X K answerBits} {delta soundness rho : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L delta soundness)
    (e : Fin (2 ^ answerBits) ≃ Fin (2 ^ answerBits))
    (hrobust : V.RobustSoundness rho) :
    (relabelProofPCPPVerifier V e).RobustSoundness rho := by
  intro x y hfar proof
  simpa only [relabelProofPCPPVerifier_localDistToAccept] using
    hrobust x y hfar (relabelProof e proof)

/-! ## Recovering mixed robustness from valid augmented binary words -/

/-- Expanding every mixed answer to its raw-plus-Spielman block is nonexpansive for relative
Hamming distance.  A changed mixed symbol can change at most one complete normalized block. -/
theorem binaryLiftMixedView_relativeDistance_le
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount) (x : X) (R : Rand)
    (u v : Fin queryCount → MixedQueryAnswer a) :
    relativeDistance (binaryLiftMixedView V x R u)
        (binaryLiftMixedView V x R v) ≤
      relativeDistance u v := by
  classical
  have hBlockLength : 0 < a + eccBlockLength a :=
    Nat.lt_of_lt_of_le hA (Nat.le_add_right a (eccBlockLength a))
  change relativeDistance
      (show Fin (queryCount * (a + eccBlockLength a)) → Fin 2 from
        binaryLiftMixedView V x R u)
      (show Fin (queryCount * (a + eccBlockLength a)) → Fin 2 from
        binaryLiftMixedView V x R v) ≤ relativeDistance u v
  rw [relativeDistance_finProdFinEquiv_eq_avg_block hQ hBlockLength]
  have hblock : ∀ j : Fin queryCount,
      relativeDistance
          (fun s : Fin (a + eccBlockLength a) =>
            binaryLiftMixedView V x R u (finProdFinEquiv (j, s)))
          (fun s : Fin (a + eccBlockLength a) =>
            binaryLiftMixedView V x R v (finProdFinEquiv (j, s))) ≤
        if u j ≠ v j then 1 else 0 := by
    intro j
    by_cases huv : u j = v j
    · have heq :
          (fun s : Fin (a + eccBlockLength a) =>
              binaryLiftMixedView V x R u (finProdFinEquiv (j, s))) =
            (fun s : Fin (a + eccBlockLength a) =>
              binaryLiftMixedView V x R v (finProdFinEquiv (j, s))) := by
          funext s
          simp [binaryLiftMixedView, huv]
      rw [heq]
      simp [huv, relativeDistance, hammingDistance]
    · simpa [huv] using
        (PCP.BGHSV04.relativeDistance_le_one
          (fun s : Fin (a + eccBlockLength a) =>
            binaryLiftMixedView V x R u (finProdFinEquiv (j, s)))
          (fun s : Fin (a + eccBlockLength a) =>
            binaryLiftMixedView V x R v (finProdFinEquiv (j, s))))
  have hsum :
      (∑ j : Fin queryCount, if u j ≠ v j then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Fin queryCount)).filter
          (fun j => u j ≠ v j)).card : ℝ) := by
    simpa using
      (Finset.sum_boole (R := ℝ) (fun j : Fin queryCount => u j ≠ v j)
        (Finset.univ : Finset (Fin queryCount)))
  calc
    1 / (queryCount : ℝ) * ∑ j : Fin queryCount,
          relativeDistance
            (fun s : Fin (a + eccBlockLength a) =>
              binaryLiftMixedView V x R u (finProdFinEquiv (j, s)))
            (fun s : Fin (a + eccBlockLength a) =>
              binaryLiftMixedView V x R v (finProdFinEquiv (j, s)))
        ≤ 1 / (queryCount : ℝ) * ∑ j : Fin queryCount,
            if u j ≠ v j then 1 else 0 := by
      gcongr with j
      exact hblock j
    _ = relativeDistance u v := by
      rw [hsum]
      simp [relativeDistance, hammingDistance, div_eq_mul_inv]
      ring

/-- The local view of an augmented binary oracle is exactly the blockwise lift of the
corresponding mixed local view. -/
theorem binaryExpandedLocalView_eq_binaryLiftMixedView
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    binaryExpandedLocalView V x y π R =
      binaryLiftMixedView V x R (V.localView x y π R) := by
  funext p
  cases hq : V.query x R (finProdFinEquiv.symm p).1 with
  | inl k =>
      simp [binaryExpandedLocalView, binaryLiftMixedView, binaryAugmentedOracle,
        binaryQueryPosition, MixedQueryPCPVerifier.localView, hq]
  | inr i =>
      apply Function.LeftInverse.injective eccBoolToFinTwo_finTwoToBool
      generalize hs : (finProdFinEquiv.symm p).2 = s
      induction s using Fin.addCases with
      | left bit =>
          simp [binaryExpandedLocalView, binaryLiftMixedView, binaryAugmentedOracle,
            binaryQueryPosition, MixedQueryPCPVerifier.localView, hq, hs,
            augmentedBinaryProof_originalBit]
      | right bit =>
          simp [binaryExpandedLocalView, binaryLiftMixedView, binaryAugmentedOracle,
            binaryQueryPosition, MixedQueryPCPVerifier.localView, hq, hs,
            augmentedBinaryProof_encodedBit]

/-- On an augmented valid-ECC oracle, binary local distance is at most the mixed-symbol local
distance.  When no mixed view is accepting, no binary view is either, and both sides are the
distance to the empty code. -/
theorem binaryLocalDistToAccept_augmented_le_mixed
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    binaryLocalDistToAccept V hA x (binaryAugmentedOracle y π) R ≤
      V.localDistToAccept x (V.localView x y π R) R := by
  classical
  by_cases hD : Set.Nonempty
      {w | V.acceptLocal x R w ∧ V.queryCompatible x R w}
  · obtain ⟨d, hd, hclosest⟩ :=
      PCP.RobustLTC.Proximity.exists_closest_word
        (C := {w | V.acceptLocal x R w ∧ V.queryCompatible x R w})
        (r := V.localView x y π R) hD
    unfold binaryLocalDistToAccept
    calc
      distanceToCode {w | binaryAcceptLocal V hA x R w}
            ((binaryProofQueryVerifier V hA).localView x
              (binaryAugmentedOracle y π) R)
          ≤ relativeDistance
              ((binaryProofQueryVerifier V hA).localView x
                (binaryAugmentedOracle y π) R)
              (binaryLiftMixedView V x R d) :=
        distanceToCode_le
          (binaryAcceptLocal_liftMixedView V hA x R d hd.2 hd.1)
      _ = relativeDistance
            (binaryLiftMixedView V x R (V.localView x y π R))
            (binaryLiftMixedView V x R d) := by
        rw [binaryProofQueryVerifier_localView_augmented]
        rw [binaryExpandedLocalView_eq_binaryLiftMixedView]
      _ ≤ relativeDistance (V.localView x y π R) d :=
        binaryLiftMixedView_relativeDistance_le V hA hQ x R _ _
      _ = V.localDistToAccept x (V.localView x y π R) R := by
        rw [← hclosest]
        rfl
  · have hC : ¬ Set.Nonempty {c | binaryAcceptLocal V hA x R c} := by
      intro hC
      obtain ⟨c, hc⟩ := hC
      apply hD
      exact ⟨fun j => binaryMixedAnswer V hA x R c j, hc.1,
        MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible V hA x R c⟩
    have hDempty :
        {w | V.acceptLocal x R w ∧ V.queryCompatible x R w} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hD
    have hCempty : {c | binaryAcceptLocal V hA x R c} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hC
    unfold binaryLocalDistToAccept MixedQueryPCPVerifier.localDistToAccept
    rw [hCempty, hDempty]
    simp [distanceToCode]

/-- A robust lower bound that holds for every valid augmented binary word holds for the
underlying mixed verifier. -/
theorem MixedPCPPVerifier.robustSoundness_of_binaryAugmented
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (hbinary : ∀ x y,
      (∀ y', L x y' → delta ≤ relativeDistance y y') →
      ∀ π, rho ≤ Probability.avg (fun R =>
        binaryLocalDistToAccept V.toQueryVerifier hA x
          (binaryAugmentedOracle y π) R)) :
    V.RobustSoundness rho := by
  intro x y hfar π
  calc
    rho ≤ Probability.avg (fun R =>
          binaryLocalDistToAccept V.toQueryVerifier hA x
            (binaryAugmentedOracle y π) R) :=
      hbinary x y hfar π
    _ ≤ Probability.avg (fun R =>
          V.toQueryVerifier.localDistToAccept x
            (V.toQueryVerifier.localView x y π R) R) := by
      unfold Probability.avg
      gcongr with R
      exact binaryLocalDistToAccept_augmented_le_mixed
        V.toQueryVerifier hA hQ x y π R

/-! ## Recovering the mixed PCPP from its binary encoding -/

/-- Reconstruct a mixed PCPP from a binary PCPP whose query verifier is definitionally the
raw-plus-Spielman encoding of that mixed verifier.  Completeness extracts the raw proof bits,
soundness augments an arbitrary mixed proof, and neither direction changes the proximity or
soundness parameter. -/
noncomputable def mixedPCPPVerifier_of_binary
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA) :
    MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness where
  toQueryVerifier := Vmixed
  completeness := by
    intro x y hxy
    let yFin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y i)
    have hxyFin : L x (fun i => eccFinTwoToBool (yFin i)) := by
      simpa [yFin] using hxy
    obtain ⟨piBinary, hpiBinary⟩ := Vbinary.completeness x yFin hxyFin
    let z : Fin (K + binaryProofLength a proofLen) → Fin 2 :=
      combineProof yFin piBinary
    refine ⟨binaryExtractProof z, ?_⟩
    intro R
    have hacceptBinary :
        (binaryProofQueryVerifier Vmixed hA).accepts x z R := by
      rw [← hquery]
      exact hpiBinary R
    have hacceptMixed :=
      binaryProofQueryVerifier_accepts_implies_extracted
        Vmixed hA x z R hacceptBinary
    have hinput : binaryExtractInput z = y := by
      funext i
      simp [z, yFin, binaryExtractInput, combineProof]
    rw [hinput] at hacceptMixed
    exact hacceptMixed
  soundness := by
    intro x y hfar pi
    let yFin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y i)
    let piBinary : Fin (binaryProofLength a proofLen) → Fin 2 :=
      augmentedBinaryProof a proofLen pi
    have hfarFin : ∀ y', L x (fun i => eccFinTwoToBool (y' i)) →
        delta ≤ relativeDistance yFin y' := by
      intro y' hy'
      have hdist := hfar (fun i => eccFinTwoToBool (y' i)) hy'
      calc
        delta ≤ relativeDistance y (fun i => eccFinTwoToBool (y' i)) := hdist
        _ = relativeDistance y' yFin := by
          rw [PCP.RobustLTC.relativeDistance_comm]
          simpa [yFin] using eccRelativeDistance_eq y' y
        _ = relativeDistance yFin y' :=
          PCP.RobustLTC.relativeDistance_comm _ _
    have hs := Vbinary.soundness x yFin hfarFin piBinary
    change Probability.eventProb (fun R => Vmixed.accepts x y pi R) ≤ soundness
    calc
      Probability.eventProb (fun R => Vmixed.accepts x y pi R) =
          Probability.eventProb (fun R =>
            (binaryProofQueryVerifier Vmixed hA).accepts x
              (binaryAugmentedOracle y pi) R) := by
        congr 1
        funext R
        apply propext
        exact (binaryProofQueryVerifier_accepts_augmented_iff
          Vmixed hA x y pi R).symm
      _ = Vbinary.toQueryVerifier.acceptanceProb x
          (combineProof yFin piBinary) := by
        rw [hquery]
        rfl
      _ ≤ soundness := hs

/-- The mixed PCPP reconstructed from a robust binary encoding has the same robustness `rho`,
because the binary bound is applied only to valid augmented words. -/
theorem mixedPCPPVerifier_of_binary_robustSoundness
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA)
    (hrobust : Vbinary.RobustSoundness rho) :
    (mixedPCPPVerifier_of_binary Vmixed hA Vbinary hquery).RobustSoundness rho := by
  apply MixedPCPPVerifier.robustSoundness_of_binaryAugmented
    (mixedPCPPVerifier_of_binary Vmixed hA Vbinary hquery) hA hQ
  intro x y hfar pi
  have hfarFin : ∀ y', L x (fun i => eccFinTwoToBool (y' i)) →
      delta ≤ relativeDistance (fun i => eccBoolToFinTwo (y i)) y' := by
    intro y' hy'
    have hdist := hfar (fun i => eccFinTwoToBool (y' i)) hy'
    calc
      delta ≤ relativeDistance y (fun i => eccFinTwoToBool (y' i)) := hdist
      _ = relativeDistance y' (fun i => eccBoolToFinTwo (y i)) := by
        rw [PCP.RobustLTC.relativeDistance_comm]
        simpa using eccRelativeDistance_eq y' y
      _ = relativeDistance (fun i => eccBoolToFinTwo (y i)) y' :=
        PCP.RobustLTC.relativeDistance_comm _ _
  have hb := hrobust x (fun i => eccBoolToFinTwo (y i)) hfarFin
    (augmentedBinaryProof a proofLen pi)
  simpa [PCPPVerifier.localDistToAccept, binaryLocalDistToAccept, hquery,
    binaryProofQueryVerifier, binaryAugmentedOracle, combineProof,
    mixedPCPPVerifier_of_binary] using hb

/-! ## Exact mixed-answer relabeling and fresh binary encoding -/

/-- Relabel a proof answer while leaving an input answer unchanged. -/
def mixedProofAnswerEquiv {a : ℕ}
    (e : (Fin a → Bool) ≃ (Fin a → Bool)) :
    MixedQueryAnswer a ≃ MixedQueryAnswer a :=
  Equiv.sumCongr (Equiv.refl Bool) e

/-- Relabel every mixed proof symbol by `e`. -/
noncomputable def relabelMixedProof
    {proofLen a : ℕ} (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (π : Fin proofLen → Fin a → Bool) :
    Fin proofLen → Fin a → Bool :=
  fun i => e (π i)

theorem relabelMixedProof_symm_apply
    {proofLen a : ℕ} (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (π : Fin proofLen → Fin a → Bool) :
    relabelMixedProof e (relabelMixedProof e.symm π) = π := by
  funext i
  simp [relabelMixedProof]

/-- Relabel only proof answers of a mixed verifier.  Its query map is unchanged. -/
noncomputable def relabelMixedQueryVerifier
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool)) :
    MixedQueryPCPVerifier X K proofLen a queryCount Rand where
  query := V.query
  acceptLocal x R answers :=
    V.acceptLocal x R
      (coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv e) answers)

theorem relabelMixedQueryVerifier_localView
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv e)
        ((relabelMixedQueryVerifier V e).localView x y π R) =
      V.localView x y (relabelMixedProof e π) R := by
  funext j
  cases hq : V.query x R j <;>
    simp [relabelMixedQueryVerifier, coordinatewiseWordEquiv,
      mixedProofAnswerEquiv, MixedQueryPCPVerifier.localView, relabelMixedProof, hq]

theorem relabelMixedQueryVerifier_queryCompatible
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (x : X) (R : Rand) (view : Fin queryCount → MixedQueryAnswer a) :
    (relabelMixedQueryVerifier V e).queryCompatible x R view ↔
      V.queryCompatible x R
        (coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv e) view) := by
  constructor <;> intro h j <;> specialize h j <;>
    cases hq : V.query x R j <;>
    cases hv : view j <;>
    simp [relabelMixedQueryVerifier, coordinatewiseWordEquiv,
      mixedProofAnswerEquiv, hq, hv] at h ⊢

theorem relabelMixedQueryVerifier_accepts
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (relabelMixedQueryVerifier V e).accepts x y π R ↔
      V.accepts x y (relabelMixedProof e π) R := by
  change V.acceptLocal x R
      (coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv e)
        ((relabelMixedQueryVerifier V e).localView x y π R)) ↔
    V.acceptLocal x R (V.localView x y (relabelMixedProof e π) R)
  rw [relabelMixedQueryVerifier_localView]

theorem relabelMixedQueryVerifier_acceptanceProb
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) :
    (relabelMixedQueryVerifier V e).acceptanceProb x y π =
      V.acceptanceProb x y (relabelMixedProof e π) := by
  unfold MixedQueryPCPVerifier.acceptanceProb
  congr 1
  funext R
  apply propext
  exact relabelMixedQueryVerifier_accepts V e x y π R

theorem relabelMixedQueryVerifier_localDistToAccept
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (relabelMixedQueryVerifier V e).localDistToAccept x
        ((relabelMixedQueryVerifier V e).localView x y π R) R =
      V.localDistToAccept x
        (V.localView x y (relabelMixedProof e π) R) R := by
  unfold MixedQueryPCPVerifier.localDistToAccept
  have hset :
      {w | (relabelMixedQueryVerifier V e).acceptLocal x R w ∧
        (relabelMixedQueryVerifier V e).queryCompatible x R w} =
      {w | coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv e) w ∈
        {w | V.acceptLocal x R w ∧ V.queryCompatible x R w}} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [relabelMixedQueryVerifier_queryCompatible]
    rfl
  rw [hset, distanceToCode_coordinatewiseWordEquiv,
    relabelMixedQueryVerifier_localView]

/-- Relabel the proof alphabet of a mixed PCPP verifier without changing any parameter. -/
noncomputable def relabelMixedPCPPVerifier
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    {L : BinaryPairLanguage X K} {delta soundness : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness)
    (e : (Fin a → Bool) ≃ (Fin a → Bool)) :
    MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness where
  toQueryVerifier := relabelMixedQueryVerifier V.toQueryVerifier e
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    refine ⟨relabelMixedProof e.symm π, ?_⟩
    intro R
    rw [relabelMixedQueryVerifier_accepts, relabelMixedProof_symm_apply]
    exact hπ R
  soundness := by
    intro x y hfar π
    rw [relabelMixedQueryVerifier_acceptanceProb]
    exact V.soundness x y hfar (relabelMixedProof e π)

theorem relabelMixedPCPPVerifier_robustSoundness
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness)
    (e : (Fin a → Bool) ≃ (Fin a → Bool))
    (hrobust : V.RobustSoundness rho) :
    (relabelMixedPCPPVerifier V e).RobustSoundness rho := by
  intro x y hfar π
  change rho ≤ Probability.avg (fun R =>
    (relabelMixedQueryVerifier V.toQueryVerifier e).localDistToAccept x
      ((relabelMixedQueryVerifier V.toQueryVerifier e).localView x y π R) R)
  simpa only [relabelMixedQueryVerifier_localDistToAccept] using
    hrobust x y hfar (relabelMixedProof e π)

/-- Convert a permutation of `Fin (2^a)` symbols to the corresponding permutation of their
little-endian `a`-bit words. -/
noncomputable def bitVectorRelabelEquiv (a : ℕ)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a)) :
    (Fin a → Bool) ≃ (Fin a → Bool) :=
  (bitsFinPowEquiv a).trans (e.trans (bitsFinPowEquiv a).symm)

@[simp]
theorem bitsFinPowEquiv_bitVectorRelabelEquiv
    (a : ℕ) (e : Fin (2 ^ a) ≃ Fin (2 ^ a)) (bits : Fin a → Bool) :
    bitsFinPowEquiv a (bitVectorRelabelEquiv a e bits) =
      e (bitsFinPowEquiv a bits) := by
  simp [bitVectorRelabelEquiv]

/-- Relabeling the proof part of a lifted mixed verifier agrees exactly with relabeling the
underlying proof-symbol verifier.  The compatibility conjunct is essential: it excludes the two
wrong-tag mixed answers before their decoded symbols are compared. -/
theorem relabelMixedQueryVerifier_symbolQueryLift
    {X Rand : Type*} [Fintype Rand]
    {K proofLen a queryCount : ℕ}
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a)) :
    relabelMixedQueryVerifier (symbolQueryLift V hbits) (bitVectorRelabelEquiv a e) =
      symbolQueryLift (relabelProofQueryVerifier V e) hbits := by
  unfold relabelMixedQueryVerifier symbolQueryLift relabelProofQueryVerifier
  rw [MixedQueryPCPVerifier.mk.injEq]
  constructor
  · rfl
  · funext x R answers
    apply propext
    let answerRelabel :
        (Fin queryCount → MixedQueryAnswer a) →
          Fin queryCount → MixedQueryAnswer a :=
      fun word => coordinatewiseWordEquiv
        (fun _ => mixedProofAnswerEquiv (bitVectorRelabelEquiv a e)) word
    have hcompat_iff :
        (∀ j, mixedAnswerCompatible (symbolQueryTarget (V.query x R j))
          (answerRelabel answers j)) ↔
        (∀ j, mixedAnswerCompatible (symbolQueryTarget (V.query x R j))
          (answers j)) := by
      constructor
      · intro h j
        specialize h j
        generalize hq : V.query x R j = q at h ⊢
        induction q using Fin.addCases with
        | left k =>
            cases ha : answers j <;>
              simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
                symbolQueryTarget, mixedAnswerCompatible, ha] at h ⊢
        | right k =>
            cases ha : answers j <;>
              simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
                symbolQueryTarget, mixedAnswerCompatible, ha] at h ⊢
      · intro h j
        specialize h j
        generalize hq : V.query x R j = q at h ⊢
        induction q using Fin.addCases with
        | left k =>
            cases ha : answers j <;>
              simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
                symbolQueryTarget, mixedAnswerCompatible, ha] at h ⊢
        | right k =>
            cases ha : answers j <;>
              simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
                symbolQueryTarget, mixedAnswerCompatible, ha] at h ⊢
    have hsymbols
        (hcompat : ∀ j, mixedAnswerCompatible
          (symbolQueryTarget (V.query x R j)) (answers j)) :
        (fun j => mixedSymbolAnswer hbits (answerRelabel answers j)) =
          coordinatewiseWordEquiv (localProofSymbolEquiv V e x R)
            (fun j => mixedSymbolAnswer hbits (answers j)) := by
      funext j
      specialize hcompat j
      generalize hq : V.query x R j = q at hcompat ⊢
      induction q using Fin.addCases with
      | left k =>
          cases ha : answers j <;>
            simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
              mixedSymbolAnswer, symbolQueryTarget, mixedAnswerCompatible,
              localProofSymbolEquiv, hq, ha] at hcompat ⊢
      | right k =>
          cases ha : answers j with
          | inl b =>
              simp [symbolQueryTarget, mixedAnswerCompatible, ha] at hcompat
          | inr bits =>
              simp [answerRelabel, coordinatewiseWordEquiv, mixedProofAnswerEquiv,
                mixedSymbolAnswer, localProofSymbolEquiv, hq, ha]
              change bitsFinPowEquiv a (bitVectorRelabelEquiv a e bits) =
                e (bitsFinPowEquiv a bits)
              exact bitsFinPowEquiv_bitVectorRelabelEquiv a e bits
    constructor
    · rintro ⟨hcompat, haccept⟩
      have hcompat' := hcompat_iff.mp hcompat
      constructor
      · exact hcompat'
      · change V.acceptLocal x R
          (coordinatewiseWordEquiv (localProofSymbolEquiv V e x R)
            (fun j => mixedSymbolAnswer hbits (answers j)))
        rw [← hsymbols hcompat']
        exact haccept
    · rintro ⟨hcompat, haccept⟩
      constructor
      · exact hcompat_iff.mpr hcompat
      · change V.acceptLocal x R
          (fun j => mixedSymbolAnswer hbits (answerRelabel answers j))
        rw [hsymbols hcompat]
        exact haccept

/-- The binary PCPP obtained by Spielman-encoding a mixed verifier with robustness `rho` has
robustness `spielmanRobustFactor a * rho`: the paper's loss of one Spielman factor. -/
theorem binaryPCPPVerifier_of_mixed_robustSoundness
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L delta soundness)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (hrobust : V.RobustSoundness rho) :
    (binaryPCPPVerifier_of_mixed V hA).RobustSoundness
      (spielmanRobustFactor a * rho) := by
  intro x y hfar π
  let z : Fin (K + binaryProofLength a proofLen) → Fin 2 := combineProof y π
  have hfarBool :
      ∀ y' : Fin K → Bool, L x y' →
        delta ≤ relativeDistance (binaryExtractInput z) y' := by
    intro y' hy'
    let y'Fin : Fin K → Fin 2 := fun i => eccBoolToFinTwo (y' i)
    have hy'Encoded : L x (fun i => eccFinTwoToBool (y'Fin i)) := by
      simpa [y'Fin] using hy'
    have hdist := hfar y'Fin hy'Encoded
    have hz : binaryExtractInput z = fun i => eccFinTwoToBool (y i) := by
      funext i
      simp [z, binaryExtractInput, combineProof]
    calc
      delta ≤ relativeDistance y y'Fin := hdist
      _ = relativeDistance (fun i => eccFinTwoToBool (y i)) y' := by
        symm
        exact eccRelativeDistance_eq y y'
      _ = relativeDistance (binaryExtractInput z) y' := by
        rw [hz]
  have hbinary := V.binary_robustSoundness hA hQ hrobust x z hfarBool
  simpa [binaryPCPPVerifier_of_mixed, PCPPVerifier.localDistToAccept,
    binaryLocalDistToAccept, binaryProofQueryVerifier, z] using hbinary

/-! ## End-to-end structured re-encoding of a concrete binary PCPP -/

/-- Replace the proof-symbol enumeration used by a concrete binary PCPP.  The given binary verifier
is first restricted to augmented mixed proofs, the mixed symbols are relabeled exactly, and the
structured raw bits receive a fresh Spielman encoding. -/
noncomputable def binaryPCPPVerifier_reencodedProofSymbols
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a)) :
    PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness :=
  binaryPCPPVerifier_of_mixed
    (relabelMixedPCPPVerifier
      (mixedPCPPVerifier_of_binary Vmixed hA Vbinary hquery)
      (bitVectorRelabelEquiv a e)) hA

/-- The freshly encoded verifier built from a lifted symbol verifier has exactly the structured
proof-symbol query verifier. -/
theorem binaryPCPPVerifier_reencodedProofSymbols_symbolQueryLift_toQueryVerifier
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness : ℝ}
    (Vsymbol : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a)
    (hA : 0 < a)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier =
      binaryProofQueryVerifier (symbolQueryLift Vsymbol hbits) hA)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a)) :
    (binaryPCPPVerifier_reencodedProofSymbols
      (symbolQueryLift Vsymbol hbits) hA Vbinary hquery e).toQueryVerifier =
      binaryProofQueryVerifier
        (symbolQueryLift (relabelProofQueryVerifier Vsymbol e) hbits) hA := by
  change binaryProofQueryVerifier
      (relabelMixedQueryVerifier (symbolQueryLift Vsymbol hbits)
        (bitVectorRelabelEquiv a e)) hA =
    binaryProofQueryVerifier
      (symbolQueryLift (relabelProofQueryVerifier Vsymbol e) hbits) hA
  rw [relabelMixedQueryVerifier_symbolQueryLift]

/-- Re-encoding the proof symbols of a binary PCPP with robustness `rho` gives robustness
`spielmanRobustFactor a * rho`: one fresh Spielman robustness factor. -/
theorem binaryPCPPVerifier_reencodedProofSymbols_robustSoundness
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a))
    (hrobust : Vbinary.RobustSoundness rho) :
    (binaryPCPPVerifier_reencodedProofSymbols
      Vmixed hA Vbinary hquery e).RobustSoundness
        (spielmanRobustFactor a * rho) := by
  have hmixed := mixedPCPPVerifier_of_binary_robustSoundness
    Vmixed hA hQ Vbinary hquery hrobust
  have hrelabel := relabelMixedPCPPVerifier_robustSoundness
    (mixedPCPPVerifier_of_binary Vmixed hA Vbinary hquery)
    (bitVectorRelabelEquiv a e) hmixed
  exact binaryPCPPVerifier_of_mixed_robustSoundness
    (relabelMixedPCPPVerifier
      (mixedPCPPVerifier_of_binary Vmixed hA Vbinary hquery)
      (bitVectorRelabelEquiv a e)) hA hQ hrelabel

/-- Re-encoding the proof symbols of a binary PCPP with robustness `rho ≥ 0` gives robustness
`spielmanRobustFactorLowerBound * rho`, with a constant that does not depend on the symbol
width `a`. -/
theorem binaryPCPPVerifier_reencodedProofSymbols_uniformRobustSoundness
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness rho : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a) (hQ : 0 < queryCount)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a))
    (hrho : 0 ≤ rho)
    (hrobust : Vbinary.RobustSoundness rho) :
    (binaryPCPPVerifier_reencodedProofSymbols
      Vmixed hA Vbinary hquery e).RobustSoundness
        (spielmanRobustFactorLowerBound * rho) := by
  have hactual :=
    binaryPCPPVerifier_reencodedProofSymbols_robustSoundness
      Vmixed hA hQ Vbinary hquery e hrobust
  intro x y hfar proof
  exact le_trans
    (mul_le_mul_of_nonneg_right
      (spielmanRobustFactorLowerBound_le hA) hrho)
    (hactual x y hfar proof)

/-- Structured proof-symbol re-encoding preserves nonemptiness of every local accepting set.
An accepting binary view decodes to a compatible mixed view; the proof-symbol equivalence transports
that view, and fresh Spielman encoding supplies an accepting binary view for the structured
alphabet. -/
theorem binaryPCPPVerifier_reencodedProofSymbols_acceptLocal_nonempty
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    {L : BinaryPairLanguage X K} {delta soundness : ℝ}
    (Vmixed : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hA : 0 < a)
    (Vbinary : PCPPVerifier X K (binaryProofLength a proofLen) 1
      (binaryQueryCount a queryCount) Rand
      (fun x y => L x (fun i => eccFinTwoToBool (y i))) delta soundness)
    (hquery : Vbinary.toQueryVerifier = binaryProofQueryVerifier Vmixed hA)
    (e : Fin (2 ^ a) ≃ Fin (2 ^ a))
    (hlocal : ∀ (x : X) (R : Rand), Set.Nonempty
      {w : Fin (binaryQueryCount a queryCount) → Fin (2 ^ 1) |
        Vbinary.toQueryVerifier.acceptLocal x R w}) :
    ∀ (x : X) (R : Rand), Set.Nonempty
      {w : Fin (binaryQueryCount a queryCount) → Fin (2 ^ 1) |
        (binaryPCPPVerifier_reencodedProofSymbols
          Vmixed hA Vbinary hquery e).toQueryVerifier.acceptLocal x R w} := by
  intro x R
  obtain ⟨answers, hanswers⟩ := hlocal x R
  have hbinary : binaryAcceptLocal Vmixed hA x R answers := by
    change (binaryProofQueryVerifier Vmixed hA).acceptLocal x R answers
    rw [← hquery]
    exact hanswers
  let view : Fin queryCount → MixedQueryAnswer a :=
    fun j => binaryMixedAnswer Vmixed hA x R answers j
  let ebits : (Fin a → Bool) ≃ (Fin a → Bool) := bitVectorRelabelEquiv a e
  let view' : Fin queryCount → MixedQueryAnswer a :=
    coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv ebits.symm) view
  have hroundtrip :
      coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv ebits) view' = view := by
    funext j
    simp [view', coordinatewiseWordEquiv, mixedProofAnswerEquiv]
  have hviewAccept : Vmixed.acceptLocal x R view := hbinary.1
  have hviewCompatible : Vmixed.queryCompatible x R view :=
    MixedQueryPCPVerifier.binaryMixedAnswer_queryCompatible Vmixed hA x R answers
  have hrelabelAccept :
      (relabelMixedQueryVerifier Vmixed ebits).acceptLocal x R view' := by
    change Vmixed.acceptLocal x R
      (coordinatewiseWordEquiv (fun _ => mixedProofAnswerEquiv ebits) view')
    rw [hroundtrip]
    exact hviewAccept
  have hrelabelCompatible :
      (relabelMixedQueryVerifier Vmixed ebits).queryCompatible x R view' := by
    rw [relabelMixedQueryVerifier_queryCompatible]
    rw [hroundtrip]
    exact hviewCompatible
  have hmixed : Set.Nonempty
      {v : Fin queryCount → MixedQueryAnswer a |
        (relabelMixedQueryVerifier Vmixed ebits).acceptLocal x R v ∧
          (relabelMixedQueryVerifier Vmixed ebits).queryCompatible x R v} :=
    ⟨view', hrelabelAccept, hrelabelCompatible⟩
  have hnew := binaryAcceptLocal_nonempty_of_mixed_nonempty
    (relabelMixedQueryVerifier Vmixed ebits) hA x R hmixed
  change Set.Nonempty
    {w : Fin (binaryQueryCount a queryCount) → Fin (2 ^ 1) |
      binaryAcceptLocal (relabelMixedQueryVerifier Vmixed ebits) hA x R w}
  exact hnew

end

end
end PCP.BGHSV05
