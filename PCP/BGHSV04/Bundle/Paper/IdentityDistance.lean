import PCP.BGHSV04.Bundle.Paper.ExactWeighted
import PCP.BGHSV04.Common.Identity.Alternative

/-!
# Identity-test distance for the Equation-(5) bundled carrier

This file bounds the distance of the identity-test field values from identity-test acceptance by
the relative distance between bundled proofs, in dimension one. An accepted bundled view `c`
yields, after reading back field values, an accepted identity word; a view `u` whose symbols all
decode can disagree with it only at bundle positions that differ between `u` and `c`. The
`(layer, bit)` multiplicity of each position is counted explicitly.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- In dimension one, let `u` be a view of the bundled proof whose symbols decode to `uBundle`, and
let `c` be accepted by the algebraic test. Then the distance of the identity-test field view of
`uBundle` from identity-test acceptance is at most `relativeDistance u c`. -/
theorem paperBundledOneDimensional_identityDistance_le_relativeDistance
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
    (hl : 0 < l)
    (uBundle : paperBundledOneDimensionalSlot (F := F) →
      paperBundleAlphabet F l 1)
    (u c : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (hu : ∀ p, paperBundleDecode (A := paperBundleAlphabet F l 1) (u p) = some (uBundle p))
    (hc : paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r c) :
    distanceToCode
        {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
        (fun q : identityQuerySlot F l =>
          uBundle
            (paperBundledOneDimensionalSlotOfPoint
              (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                (Sum.inr (Sum.inr (Sum.inr q)))))
            (paperBundledAlgebraicSlot nextLayer r
              (Sum.inr (Sum.inr (Sum.inr q))))) ≤
      relativeDistance u c := by
  classical
  let : Nonempty (identityQuerySlot F l) :=
    ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  let Slot := paperBundledOneDimensionalSlot (F := F)
  let I := identityQuerySlot F l
  let slotOf : I → Slot := fun q =>
    paperBundledOneDimensionalSlotOfPoint
      (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inr q))))
  let fieldIdentity : I → F := fun q =>
    uBundle (slotOf q)
      (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inr (Sum.inr q))))
  obtain ⟨candidateField, hcRead, hcAccept⟩ := hc
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r candidateField at hcAccept
  let candidateIdentity : I → F := fun q =>
    candidateField (Sum.inr (Sum.inr (Sum.inr q)))
  have hcIdentity : algebraicIdentityAccepts candidateIdentity := by
    simpa [candidateIdentity, algebraicIdentityAccepts] using hcAccept.2.2.2.2
  have hcandidateDecode (q : I) :
      ∃ z : paperBundleAlphabet F l 1,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z := by
    cases hdecode : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) with
    | none =>
        have hread := hcRead (Sum.inr (Sum.inr (Sum.inr q)))
        simp [paperBundledOneDimensionalAlgebraicFieldView, slotOf, hdecode] at hread
    | some z => exact ⟨z, rfl⟩
  have hcandidateComponent (q : I) (z : paperBundleAlphabet F l 1)
      (hz : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z) :
      z (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inr (Sum.inr q)))) =
        candidateField (Sum.inr (Sum.inr (Sum.inr q))) := by
    have hread := hcRead (Sum.inr (Sum.inr (Sum.inr q)))
    simpa [paperBundledOneDimensionalAlgebraicFieldView, slotOf, hz] using hread
  have hMismatch (q : I) (hq : fieldIdentity q ≠ candidateIdentity q) :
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
    dsimp [fieldIdentity, candidateIdentity]
    rw [hbundles]
    exact hcandidateComponent q z hz
  let MField : Finset I := Finset.univ.filter (fun q => fieldIdentity q ≠ candidateIdentity q)
  let MProof : Finset Slot := Finset.univ.filter (fun p => u p ≠ c p)
  have hpair_inj : Function.Injective (fun q : I =>
      (slotOf q, (q.1, q.2.1))) := by
    intro q₁ q₂ hq
    have hslot : slotOf q₁ = slotOf q₂ := congrArg Prod.fst hq
    have hpair : (q₁.1, q₁.2.1) = (q₂.1, q₂.2.1) := congrArg Prod.snd hq
    have hcode :
        Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inr q₁)))) =
          Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inr q₂)))) := by
      simpa [slotOf, paperBundledOneDimensionalSlotOfPoint_coe] using
        congrArg Subtype.val hslot
    have hpoint := (Fintype.equivFin (Fin 1 → F)).injective hcode
    have ht : q₁.2.2 = q₂.2.2 := by
      have ht' := congrArg (fun x : Fin 1 → F => x 0) hpoint
      have hlast (t : F) :
          lastCoordinateFiberPoint r.identityFiber t (0 : Fin 1) = t := by
        change Fin.lastCases t r.identityFiber (0 : Fin 1) = t
        rw [show (0 : Fin 1) = Fin.last 0 by rfl]
        exact Fin.lastCases_last
      simpa [paperBundledAlgebraicPoint, hlast] using ht'
    rcases q₁ with ⟨i₁, b₁, t₁⟩
    rcases q₂ with ⟨i₂, b₂, t₂⟩
    simp_all only [Prod.mk.injEq]
  have hMFieldToMProof : MField.card ≤
      MProof.card * Fintype.card (Fin l × Fin 2) := by
    have hmem (q : {q : I // q ∈ MField}) : slotOf q.1 ∈ MProof := by
      simp only [MProof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hMismatch q.1 (Finset.mem_filter.mp q.2).2
    let eM : {q : I // q ∈ MField} →
        {p : Slot // p ∈ MProof} × (Fin l × Fin 2) := fun q =>
      ⟨⟨slotOf q.1, hmem q⟩, (q.1.1, q.1.2.1)⟩
    have heM : Function.Injective eM := by
      intro q₁ q₂ hq
      apply Subtype.ext
      apply hpair_inj
      have hslot : slotOf q₁.1 = slotOf q₂.1 := congrArg (fun x => x.1.1) hq
      have hpair : (q₁.1.1, q₁.1.2.1) = (q₂.1.1, q₂.1.2.1) :=
        congrArg Prod.snd hq
      exact Prod.ext hslot hpair
    have hcard := Fintype.card_le_of_injective eM heM
    simpa [MField, MProof, Fintype.card_subtype, Fintype.card_prod] using hcard
  have hfieldDistance :
      distanceToCode
          {view : I → F | algebraicIdentityAccepts view} fieldIdentity ≤
        relativeDistance fieldIdentity candidateIdentity :=
    distanceToCode_le hcIdentity
  have hfieldRelative :
      relativeDistance fieldIdentity candidateIdentity =
        (MField.card : ℝ) / (Fintype.card I : ℝ) := by
    simp [relativeDistance, hammingDistance, MField]
  have hproofRelative :
      relativeDistance u c = (MProof.card : ℝ) / (Fintype.card Slot : ℝ) := by
    simp [relativeDistance, hammingDistance, MProof, Slot]
  have hIcard : (Fintype.card I : ℝ) =
      (Fintype.card (Fin l × Fin 2) : ℝ) * (Fintype.card Slot : ℝ) := by
    simp only [I, Slot, Fintype.card_prod, Fintype.card_fin,
      paperBundledOneDimensionalSlot_fintype_card_eq]
    norm_num [Nat.cast_mul] ; ring
  have hIpos : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hSlotPos : (0 : ℝ) < Fintype.card Slot := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Slot)
  have hfieldMismatch :
      (Fintype.card I : ℝ) *
          distanceToCode
            {view : I → F | algebraicIdentityAccepts view} fieldIdentity ≤
        (MField.card : ℝ) := by
    calc
      _ ≤ (Fintype.card I : ℝ) * relativeDistance fieldIdentity candidateIdentity := by
        exact mul_le_mul_of_nonneg_left hfieldDistance (by positivity)
      _ = (MField.card : ℝ) := by
        rw [hfieldRelative]
        field_simp [ne_of_gt hIpos]
  have hcount : (MField.card : ℝ) ≤
      (Fintype.card (Fin l × Fin 2) : ℝ) * (MProof.card : ℝ) := by
    have hcountNat := hMFieldToMProof
    exact_mod_cast (by simpa [Nat.mul_comm] using hcountNat)
  have hmain :
      (Fintype.card I : ℝ) *
          distanceToCode
            {view : I → F | algebraicIdentityAccepts view} fieldIdentity ≤
        (Fintype.card I : ℝ) * relativeDistance u c := by
    calc
      _ ≤ (MField.card : ℝ) := hfieldMismatch
      _ ≤ (Fintype.card (Fin l × Fin 2) : ℝ) * (MProof.card : ℝ) := hcount
      _ = (Fintype.card I : ℝ) * relativeDistance u c := by
        rw [hproofRelative, hIcard]
        field_simp [ne_of_gt hSlotPos]
  have hresult :
      distanceToCode
          {view : I → F | algebraicIdentityAccepts view} fieldIdentity ≤
        relativeDistance u c :=
    le_of_mul_le_mul_left hmain hIpos
  simpa [I, Slot, fieldIdentity, slotOf] using hresult

/-- The single-component form of
`paperBundledOneDimensional_identityDistance_le_relativeDistance`: for a fixed identity component
`(i, b)`, the distance of its values `t ↦ uBundle(…)` from the zero function is at most
`relativeDistance u c`. -/
theorem paperBundledOneDimensional_identityComponentDistance_le_relativeDistance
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
    (i : Fin l) (b : Fin 2)
    (uBundle : paperBundledOneDimensionalSlot (F := F) →
      paperBundleAlphabet F l 1)
    (u c : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (hu : ∀ p, paperBundleDecode (A := paperBundleAlphabet F l 1) (u p) = some (uBundle p))
    (hc : paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r c) :
    distanceToCode
        ({fun _ : F => 0} : Set (F → F))
        (fun t : F =>
          uBundle
            (paperBundledOneDimensionalSlotOfPoint
              (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                (Sum.inr (Sum.inr (Sum.inr (i, b, t))))))
            (paperBundledAlgebraicSlot nextLayer r
              (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) ≤
      relativeDistance u c := by
  classical
  let Slot := paperBundledOneDimensionalSlot (F := F)
  let : Nonempty Slot :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  let I := identityQuerySlot F l
  let qOf : F → I := fun t => (i, b, t)
  let slotOf : F → Slot := fun t =>
    paperBundledOneDimensionalSlotOfPoint
      (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
        (Sum.inr (Sum.inr (Sum.inr (qOf t)))))
  let fieldIdentity : F → F := fun t =>
    uBundle (slotOf t)
      (paperBundledAlgebraicSlot nextLayer r
        (Sum.inr (Sum.inr (Sum.inr (qOf t)))))
  obtain ⟨candidateField, hcRead, hcAccept⟩ := hc
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r candidateField at hcAccept
  let candidateIdentity : I → F := fun q =>
    candidateField (Sum.inr (Sum.inr (Sum.inr q)))
  let candidateComponent : F → F := fun t => candidateIdentity (qOf t)
  have hcIdentity : algebraicIdentityAccepts candidateIdentity := by
    simpa [candidateIdentity, algebraicIdentityAccepts] using hcAccept.2.2.2.2
  have hcComponent (t : F) : candidateComponent t = 0 := by
    have h := hcIdentity i t
    fin_cases b
    · exact h.1
    · exact h.2
  have hcandidateDecode (t : F) :
      ∃ z : paperBundleAlphabet F l 1,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf t)) = some z := by
    cases hdecode : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf t)) with
    | none =>
        have hread := hcRead (Sum.inr (Sum.inr (Sum.inr (qOf t))))
        simp [paperBundledOneDimensionalAlgebraicFieldView, slotOf, qOf, hdecode] at hread
    | some z => exact ⟨z, rfl⟩
  have hcandidateComponent (t : F) (z : paperBundleAlphabet F l 1)
      (hz : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf t)) = some z) :
      z (paperBundledAlgebraicSlot nextLayer r
        (Sum.inr (Sum.inr (Sum.inr (qOf t))))) =
        candidateField (Sum.inr (Sum.inr (Sum.inr (qOf t)))) := by
    have hread := hcRead (Sum.inr (Sum.inr (Sum.inr (qOf t))))
    simpa [paperBundledOneDimensionalAlgebraicFieldView, slotOf, qOf, hz] using hread
  have hMismatch (t : F) (ht : fieldIdentity t ≠ candidateComponent t) :
      u (slotOf t) ≠ c (slotOf t) := by
    intro hsymbols
    obtain ⟨z, hz⟩ := hcandidateDecode t
    have hbundles : uBundle (slotOf t) = z := by
      apply Option.some.inj
      calc
        some (uBundle (slotOf t)) =
            paperBundleDecode (A := paperBundleAlphabet F l 1) (u (slotOf t)) :=
          (hu (slotOf t)).symm
        _ = paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf t)) := by
          rw [hsymbols]
        _ = some z := hz
    apply ht
    dsimp [fieldIdentity, candidateComponent, candidateIdentity]
    rw [hbundles]
    exact hcandidateComponent t z hz
  have hslot_inj : Function.Injective slotOf := by
    intro t₁ t₂ hslot
    have hcode :
        Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inr (qOf t₁))))) =
          Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inr (Sum.inr (qOf t₂))))) := by
      simpa [slotOf, paperBundledOneDimensionalSlotOfPoint_coe] using
        congrArg Subtype.val hslot
    have hpoint := (Fintype.equivFin (Fin 1 → F)).injective hcode
    have ht' := congrArg (fun x : Fin 1 → F => x 0) hpoint
    have hlast (t : F) :
        lastCoordinateFiberPoint r.identityFiber t (0 : Fin 1) = t := by
      change Fin.lastCases t r.identityFiber (0 : Fin 1) = t
      rw [show (0 : Fin 1) = Fin.last 0 by rfl]
      exact Fin.lastCases_last
    simpa [qOf, paperBundledAlgebraicPoint, hlast] using ht'
  let MField : Finset F := Finset.univ.filter
    (fun t => fieldIdentity t ≠ candidateComponent t)
  let MProof : Finset Slot := Finset.univ.filter (fun p => u p ≠ c p)
  have hMFieldToMProof : MField.card ≤ MProof.card := by
    have hmem (t : {t : F // t ∈ MField}) : slotOf t.1 ∈ MProof := by
      simp only [MProof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hMismatch t.1 (Finset.mem_filter.mp t.2).2
    let eM : {t : F // t ∈ MField} → {p : Slot // p ∈ MProof} := fun t =>
      ⟨slotOf t.1, hmem t⟩
    have heM : Function.Injective eM := by
      intro t₁ t₂ h
      apply Subtype.ext
      apply hslot_inj
      exact congrArg (fun x : {p : Slot // p ∈ MProof} => x.1) h
    have hcard := Fintype.card_le_of_injective eM heM
    simpa [MField, MProof, Fintype.card_subtype] using hcard
  have hcComponentMem : candidateComponent ∈ ({fun _ : F => 0} : Set (F → F)) := by
    rw [Set.mem_singleton_iff]
    funext t
    exact hcComponent t
  have hfieldDistance :
      distanceToCode ({fun _ : F => 0} : Set (F → F)) fieldIdentity ≤
        relativeDistance fieldIdentity candidateComponent :=
    distanceToCode_le hcComponentMem
  have hfieldRelative :
      relativeDistance fieldIdentity candidateComponent =
        (MField.card : ℝ) / (Fintype.card F : ℝ) := by
    simp [relativeDistance, hammingDistance, MField]
  have hproofRelative :
      relativeDistance u c = (MProof.card : ℝ) / (Fintype.card Slot : ℝ) := by
    simp [relativeDistance, hammingDistance, MProof, Slot]
  have hFcard : (Fintype.card Slot : ℝ) = Fintype.card F := by
    simp [Slot, paperBundledOneDimensionalSlot_fintype_card_eq]
  have hFpos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hSlotPos : (0 : ℝ) < Fintype.card Slot := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Slot)
  have hfieldMismatch :
      (Fintype.card F : ℝ) *
          distanceToCode ({fun _ : F => 0} : Set (F → F)) fieldIdentity ≤
        (MField.card : ℝ) := by
    calc
      _ ≤ (Fintype.card F : ℝ) * relativeDistance fieldIdentity candidateComponent := by
        exact mul_le_mul_of_nonneg_left hfieldDistance (by positivity)
      _ = (MField.card : ℝ) := by
        rw [hfieldRelative]
        field_simp [ne_of_gt hFpos]
  have hcount : (MField.card : ℝ) ≤ (MProof.card : ℝ) := by
    exact_mod_cast hMFieldToMProof
  have hmain :
      (Fintype.card F : ℝ) *
          distanceToCode ({fun _ : F => 0} : Set (F → F)) fieldIdentity ≤
        (Fintype.card F : ℝ) * relativeDistance u c := by
    calc
      _ ≤ (MField.card : ℝ) := hfieldMismatch
      _ ≤ (MProof.card : ℝ) := hcount
      _ = (Fintype.card F : ℝ) * relativeDistance u c := by
        rw [hproofRelative]
        rw [← hFcard]
        field_simp [ne_of_gt hSlotPos]
  have hresult :
      distanceToCode ({fun _ : F => 0} : Set (F → F)) fieldIdentity ≤
        relativeDistance u c :=
    le_of_mul_le_mul_left hmain hFpos
  simpa [Slot, fieldIdentity, slotOf, qOf] using hresult

end

end
end PCP.BGHSV04
