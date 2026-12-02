import PCP.BGHSV04.General.TiledWindow.PhysicalArm
import PCP.BGHSV04.Binary.DummyFreeShare

/-!
# The proof-oracle alternatives for the tiled dummy-free verifier

This file bounds the average binary local distance to acceptance of the tiled dummy-free verifier
below by `spielmanRobustFactor bundleBits / M` times the physical mass, the scaled average
distance of the decoded proof from the binary test's accepting code. The four proof-oracle
alternatives of Lemma 8.8 are lower bounds on this mass. Compare:

* `bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMassTiled` (tiled,
  with the dummy-padded §8.3 weighting): the proof share is `wP · (Cr/M)`, the product of the outer
  weighting's proof share `wP ≤ γ/24` with the base share, and that product forces `δ = O(γ²ε)`
  (`PCP.BGHSV04.General.Window.QuadraticDelta`, `tiledPhysicalArm_ge_of_density`);
* `bundledPhysicalGeneral_windowBase_binaryLocalDistance_avg_ge_of_physicalMass` (dummy-free, with
  repeated input queries): the slot count depends on the line, so the bound needs a window `W`, a
  good event, and a deviation loss `badProb · Cr`.

Here neither cost arises. The proof share is `Cr / M` with `M = (7|F| + h) + w` the exact tiled
slot count (`bundledPhysicalGeneralFullQuerySlotTiled_card`), so the coefficient is `1 / M`, with no
`wP` and no worst case `1 / W`. The per-string coefficient is an equality, so no good event and no
masked average (`avg_masked_ge_of_bounded`) is needed.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 30000000 in
/-- **The tiled dummy-free physical mass bound.**  If `physicalMass` is at most
`|bundledPhysicalGeneralQuerySlot F h|` times the average distance of the decoded local view from
the binary test's accepting code, then
`spielmanRobustFactor bundleBits · (1 / M) · physicalMass` is at most the average binary local
distance to acceptance of the tiled verifier, where `M = bundledPhysicalGeneralFullQueryCountTiled
w F h`. There is no outer weighting share `proofRepeat/(inputRepeat + proofRepeat)` and no window
`W`, because the slot count is exact. -/
theorem bundledPhysicalGeneral_windowBaseTiled_binaryLocalDistance_avg_ge_of_physicalMass (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q =>
              (Fin.append
                (fun i => boolSymbol hbits (binaryExtractInput z i))
                (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
              (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))) :
    spielmanRobustFactor bundleBits *
        (1 / ((bundledPhysicalGeneralFullQueryCountTiled w F h : ℕ) : ℝ)) * physicalMass ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R) := by
  classical
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hgeneral : Nonempty (GeneralTestRandom F Y l n h pivot) := by
    let algebraic : AlgebraicTestRandom F Y l n h pivot :=
      { lowLine := Classical.choice hline
        edgeFiber := fun _ => 0
        zeroLine := Classical.choice hzero
        identityFiber := fun _ => 0 }
    let zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) := ⟨fun _ => 0, by simp⟩
    exact ⟨(algebraic, zeroBase)⟩
  let : Nonempty (GeneralTestRandom F Y l n h pivot) := hgeneral
  set M := bundledPhysicalGeneralFullQueryCountTiled w F h with hM
  set Vsym := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVsym
  set proofCard : ℝ :=
    ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ)
    with hproofCardDef
  let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let branchMass : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
        (fun q => proofDecoded (Fin.natAdd K
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hQR : (0 : ℝ) < (factorialQueryCount M : ℝ) := by exact_mod_cast hQ
  have hNcard : Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) = M :=
    bundledPhysicalGeneralFullQuerySlotTiled_card w F h
  have hMposNat : 0 < M := by
    rw [← hNcard]
    exact bundledPhysicalGeneralFullQuerySlotTiled_card_pos w F h
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposNat
  have hproofCard : (0 : ℝ) < proofCard := by
    rw [hproofCardDef]
    have : 0 < Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast this
  have hbranchNonneg (R : GeneralTestRandom F Y l n h pivot) : 0 ≤ branchMass R := by
    dsimp [branchMass]
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hcards := fun R => bundledPhysicalGeneral_weightedCarrier_cardsTiled w
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard : ∀ R : GeneralTestRandom F Y l n h pivot,
      (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card =
        factorialQueryRepeat M (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    intro R
    simpa [hVsym, hM] using (hcards R).1
  have hrepeat :
      Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
          factorialQueryRepeat M (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) =
        factorialQueryCount M := by
    simpa [hM] using bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h
  have htpos : 0 < factorialQueryRepeat M
      (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) := by
    refine Nat.pos_of_mul_pos_left (a := Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h))
      ?_
    rw [hrepeat]; exact hQ
  -- the dummy-free proof share, pointwise
  let ratioTerm : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
      (factorialQueryCount M : ℝ) * (branchMass R / proofCard)
  have hpoint : ∀ R, spielmanRobustFactor bundleBits * ratioTerm R ≤
      binaryLocalDistToAccept Vsym hA () z R := by
    intro R
    have hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card := by
      rw [hPcard R]
      refine Nat.mul_pos htpos ?_
      have := Fintype.card_pos (α := F)
      omega
    have hCr : Set.Nonempty {c | Vsym.acceptLocal () R c ∧ Vsym.queryCompatible () R c} := by
      rcases bundledPhysicalGeneralSymbolAcceptingCodeTiled_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) w basis hh4 hl hK inputPoint hcard hbits shiftHeight
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint R with ⟨c, hc, hcompat⟩
      exact ⟨c, hc, hcompat⟩
    have hbase : ∀ c, Vsym.acceptLocal () R c → Vsym.queryCompatible () R c →
        branchMass R / proofCard ≤
          weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) Vsym () R
            (binaryDecodedLocalViewNearest Vsym hA () z R) c := by
      intro c hacc hcompat
      have hc : c ∈ exactWeightedAcceptingBaseCandidates Vsym () R := by
        simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hacc, hcompat⟩
      have hfixed := bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistanceTiled
        w (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits Nat.one_pos
        shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint z c R (by simpa [hVsym] using hc)
        (branchMass R) (by
          dsimp [branchMass, proofDecoded]
          exact le_rfl)
      rw [binaryDecodedLocalViewNearest_eq_localView_extracted Vsym hA () z R]
      refine (div_le_iff₀ hproofCard).2 ?_
      have hfixed' : branchMass R ≤ proofCard *
          weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) Vsym () R
            (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
        simpa [hVsym, hproofCardDef] using hfixed
      exact hfixed'.trans (le_of_eq (mul_comm _ _))
    exact binaryLocalDistToAccept_ge_proofShare Vsym hA hQ () z R hP hCr hbase
  -- the coefficient is exactly `1 / M`, since the tiled slot count is exact
  have hcoef : ∀ R : GeneralTestRandom F Y l n h pivot,
      ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
          (factorialQueryCount M : ℝ) * (1 / proofCard) = 1 / (M : ℝ) := by
    intro R
    have hNReal : (0 : ℝ) < (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) : ℝ) := by
      rw [hNcard]; exact hMpos
    have htReal : (0 : ℝ) < (factorialQueryRepeat M
        (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) : ℝ) := by
      exact_mod_cast htpos
    have hrepeatReal :
        (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) : ℝ) *
          (factorialQueryRepeat M
            (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) : ℝ) =
          (factorialQueryCount M : ℝ) := by
      exact_mod_cast hrepeat
    rw [hNcard] at htReal
    rw [hPcard R, hproofCardDef, ← hrepeatReal, hNcard]
    push_cast
    field_simp
  have hratio : ∀ R, (1 / (M : ℝ)) * branchMass R = ratioTerm R := by
    intro R
    dsimp [ratioTerm]
    rw [← hcoef R]
    ring
  have hmassAvg : physicalMass ≤ Probability.avg branchMass := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                  constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => proofDecoded (Fin.natAdd K
                  (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
        simpa [proofDecoded] using hphysicalMass
      _ = Probability.avg branchMass := by rw [Probability.avg_mul_left]
  calc
    spielmanRobustFactor bundleBits * (1 / (M : ℝ)) * physicalMass =
        spielmanRobustFactor bundleBits * ((1 / (M : ℝ)) * physicalMass) := by ring
    _ ≤ spielmanRobustFactor bundleBits * ((1 / (M : ℝ)) * Probability.avg branchMass) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmassAvg (by positivity)) spielmanRobustFactor_nonneg
    _ = spielmanRobustFactor bundleBits * Probability.avg (fun R => (1 / (M : ℝ)) * branchMass R) :=
      congrArg _ (Probability.avg_mul_left (1 / (M : ℝ)) branchMass).symm
    _ = spielmanRobustFactor bundleBits * Probability.avg ratioTerm :=
      congrArg _ (congrArg Probability.avg (funext fun R => hratio R))
    _ = Probability.avg (fun R => spielmanRobustFactor bundleBits * ratioTerm R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept Vsym hA () z R) := Probability.avg_le_avg hpoint

end

end
end PCP.BGHSV04
