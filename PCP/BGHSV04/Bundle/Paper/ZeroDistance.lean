import PCP.BGHSV04.Bundle.Paper.IdentityDistance
import PCP.BGHSV04.Robustness.TailDistance

/-!
# Zero-propagation distance and bundled proof distance

This file bounds the distance of the zero-propagation field view from the accepted
zero-propagation views by the relative distance between bundled proof views. The
interpolation-node queries enter as a query multiplicity: node `k` reads the same position as the
side-`1` line query at `t = nodes k`, and the zero-propagation query index contains both.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- Let `u` be a bundled proof view whose symbols decode to the bundles `uBundle`, and let `c` be
a view accepted by the one-dimensional bundled algebraic test. Then `|Q|` times the distance of
the zero-propagation field view read from `uBundle` to the accepted zero-propagation views is at
most `3 * N * relativeDistance u c`, where `Q` is the zero-propagation query index and `N` the
number of bundled proof positions. -/
theorem paperBundledOneDimensional_zeroDistance_le_relativeDistance
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h answerBits : ℕ} {pivot : Y → Fin 1}
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (direction : Y → (Fin 1 → F))
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hnodes : Function.Injective nodes)
    (uBundle : paperBundledOneDimensionalSlot (F := F) →
      paperBundleAlphabet F l 1)
    (u c : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (hu : ∀ p, paperBundleDecode (A := paperBundleAlphabet F l 1) (u p) = some (uBundle p))
    (hc : paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r c) :
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
      distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q : zeroPropagationQueryIndex F h =>
            uBundle
              (paperBundledOneDimensionalSlotOfPoint
                (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                  (Sum.inr (Sum.inr (Sum.inl q)))))
              (paperBundledAlgebraicSlot nextLayer r
                (Sum.inr (Sum.inr (Sum.inl q))))) ≤
      3 * (Fintype.card (paperBundledOneDimensionalSlot (F := F)) : ℝ) *
        relativeDistance u c := by
  classical
  let : Nonempty (zeroPropagationQueryIndex F h) :=
    ⟨Sum.inl ((0 : Fin 2), 0)⟩
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  let Slot := paperBundledOneDimensionalSlot (F := F)
  let E := zeroPropagationQueryIndex F h
  let slotOf : E → Slot := fun q =>
    paperBundledOneDimensionalSlotOfPoint
      (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inl q))))
  let fieldZero : E → F := fun q =>
    uBundle (slotOf q)
      (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inr (Sum.inl q))))
  obtain ⟨candidateField, hcRead, hcAccept⟩ := hc
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r candidateField at hcAccept
  let candidateZero : E → F := fun q => candidateField (Sum.inr (Sum.inr (Sum.inl q)))
  have hcZero : algebraicZeroPropagationAccepts constraintDegree nodes candidateZero := by
    simpa [candidateZero, algebraicZeroPropagationAccepts] using hcAccept.2.2.2.1
  have hcandidateDecode (q : E) :
      ∃ z : paperBundleAlphabet F l 1,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z := by
    cases hdecode : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) with
    | none =>
        have hread := hcRead (Sum.inr (Sum.inr (Sum.inl q)))
        simp [paperBundledOneDimensionalAlgebraicFieldView, slotOf, hdecode] at hread
    | some z => exact ⟨z, rfl⟩
  have hcandidateComponent (q : E) (z : paperBundleAlphabet F l 1)
      (hz : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z) :
      z (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inr (Sum.inl q)))) =
        candidateZero q := by
    have hread := hcRead (Sum.inr (Sum.inr (Sum.inl q)))
    simpa [paperBundledOneDimensionalAlgebraicFieldView, slotOf, candidateZero, hz] using hread
  have hMismatch (q : E) (hq : fieldZero q ≠ candidateZero q) :
      u (slotOf q) ≠ c (slotOf q) := by
    intro hsymbols
    obtain ⟨z, hz⟩ := hcandidateDecode q
    have hbundles : uBundle (slotOf q) = z := by
      apply Option.some.inj
      calc
        some (uBundle (slotOf q)) =
            paperBundleDecode (A := paperBundleAlphabet F l 1) (u (slotOf q)) :=
          (hu (slotOf q)).symm
        _ = paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) := by
          rw [hsymbols]
        _ = some z := hz
    apply hq
    dsimp [fieldZero, candidateZero]
    rw [hbundles]
    exact hcandidateComponent q z hz
  let MField : Finset E := Finset.univ.filter (fun q => fieldZero q ≠ candidateZero q)
  let MProof : Finset Slot := Finset.univ.filter (fun p => u p ≠ c p)
  let tag : E → Fin 3 := fun q =>
    match q with
    | Sum.inl ⟨side, _⟩ => ⟨side.1, by omega⟩
    | Sum.inr _ => 2
  have haxis : Function.Injective
      (fun t : F => axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 t) := by
    intro t₁ t₂ hpoint
    have hj : r.zeroLine.1 = (0 : Fin 1) := Fin.eq_zero _
    have ht := congrArg (fun x : Fin 1 → F => x 0) hpoint
    simpa [axisLinePoint, Function.update, hj] using ht
  have hpair_inj : Function.Injective (fun q : E => (slotOf q, tag q)) := by
    intro q₁ q₂ hq
    have hslot : slotOf q₁ = slotOf q₂ := congrArg Prod.fst hq
    have htag : tag q₁ = tag q₂ := congrArg Prod.snd hq
    rcases q₁ with ⟨side₁, t₁⟩ | k₁
    · rcases q₂ with ⟨side₂, t₂⟩ | k₂
      · have hside : side₁ = side₂ := by
          apply Fin.ext
          simpa [tag] using congrArg Fin.val htag
        have hcode :
            Fintype.equivFin (Fin 1 → F)
                (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                  (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side₁, t₁)))))) =
              Fintype.equivFin (Fin 1 → F)
                (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                  (Sum.inr (Sum.inr (Sum.inl (Sum.inl (side₂, t₂)))))) := by
          simpa [slotOf, paperBundledOneDimensionalSlotOfPoint_coe] using
            congrArg Subtype.val hslot
        have hpoint := (Fintype.equivFin (Fin 1 → F)).injective hcode
        have ht : t₁ = t₂ := by
          apply haxis
          simpa [paperBundledAlgebraicPoint] using hpoint
        simp [hside, ht]
      · have htag' := congrArg Fin.val htag
        simp [tag] at htag'
        omega
    · rcases q₂ with ⟨side₂, t₂⟩ | k₂
      · have htag' := congrArg Fin.val htag
        simp [tag] at htag'
        omega
      · have hcode :
            Fintype.equivFin (Fin 1 → F)
                (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                  (Sum.inr (Sum.inr (Sum.inl (Sum.inr k₁))))) =
              Fintype.equivFin (Fin 1 → F)
                (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                  (Sum.inr (Sum.inr (Sum.inl (Sum.inr k₂))))) := by
          simpa [slotOf, paperBundledOneDimensionalSlotOfPoint_coe] using
            congrArg Subtype.val hslot
        have hpoint := (Fintype.equivFin (Fin 1 → F)).injective hcode
        have hk : k₁ = k₂ := by
          apply hnodes
          apply haxis
          simpa [paperBundledAlgebraicPoint] using hpoint
        simp [hk]
  have hMFieldToMProof : MField.card ≤ MProof.card * 3 := by
    have hmem (q : {q : E // q ∈ MField}) : slotOf q.1 ∈ MProof := by
      simp only [MProof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hMismatch q.1 (Finset.mem_filter.mp q.2).2
    let eM : {q : E // q ∈ MField} →
        {p : Slot // p ∈ MProof} × Fin 3 := fun q =>
      ⟨⟨slotOf q.1, hmem q⟩, tag q.1⟩
    have heM : Function.Injective eM := by
      intro q₁ q₂ hq
      apply Subtype.ext
      apply hpair_inj
      have hslot : slotOf q₁.1 = slotOf q₂.1 := by
        simpa [eM] using congrArg (fun x => x.1.1) hq
      have htag : tag q₁.1 = tag q₂.1 := by
        simpa [eM] using congrArg Prod.snd hq
      exact Prod.ext hslot htag
    have hcard := Fintype.card_le_of_injective eM heM
    simpa [MField, MProof, Fintype.card_subtype, Fintype.card_prod] using hcard
  have hfieldDistance :
      distanceToCode
          {view : E → F | algebraicZeroPropagationAccepts constraintDegree nodes view}
            fieldZero ≤
        relativeDistance fieldZero candidateZero :=
    distanceToCode_le hcZero
  have hfieldRelative :
      relativeDistance fieldZero candidateZero =
        (MField.card : ℝ) / (Fintype.card E : ℝ) := by
    simp [relativeDistance, hammingDistance, MField]
  have hproofRelative : relativeDistance u c =
      (MProof.card : ℝ) / (Fintype.card Slot : ℝ) := by
    simp [relativeDistance, hammingDistance, MProof, Slot]
  have hEpos : (0 : ℝ) < Fintype.card E := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card E)
  have hSlotPos : (0 : ℝ) < Fintype.card Slot := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Slot)
  have hfieldMismatch :
      (Fintype.card E : ℝ) *
          distanceToCode
            {view : E → F | algebraicZeroPropagationAccepts constraintDegree nodes view}
              fieldZero ≤
        (MField.card : ℝ) := by
    calc
      _ ≤ (Fintype.card E : ℝ) * relativeDistance fieldZero candidateZero := by
        exact mul_le_mul_of_nonneg_left hfieldDistance (by positivity)
      _ = (MField.card : ℝ) := by
        rw [hfieldRelative]
        field_simp [ne_of_gt hEpos]
  have hcount : (MField.card : ℝ) ≤ 3 * (MProof.card : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using hMFieldToMProof)
  have hmain :
      (Fintype.card E : ℝ) *
          distanceToCode
            {view : E → F | algebraicZeroPropagationAccepts constraintDegree nodes view}
              fieldZero ≤
        3 * (Fintype.card Slot : ℝ) * relativeDistance u c := by
    calc
      _ ≤ (MField.card : ℝ) := hfieldMismatch
      _ ≤ 3 * (MProof.card : ℝ) := hcount
      _ = 3 * (Fintype.card Slot : ℝ) * relativeDistance u c := by
        rw [hproofRelative]
        field_simp [ne_of_gt hSlotPos]
  simpa [E, Slot, fieldZero, slotOf] using hmain

end

end
end PCP.BGHSV04
