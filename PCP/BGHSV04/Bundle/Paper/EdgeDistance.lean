import PCP.BGHSV04.Bundle.Paper.IdentityDistance
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Structured.NeighborAffine

/-!
# Edge-test distance for the Equation-(5) bundled carrier

This file bounds the distance of the edge-test field values from edge-test acceptance by the
relative distance between bundled proofs, in dimension one. Each edge query reads its value from
the bundle at its point. For a fixed layer and edge coordinate the point is injective in the
parameter, so a mismatched proof position accounts for at most `5 l` mismatched edge queries,
which is exactly the ratio of the number of edge queries to the number of positions.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- In dimension one, let `u` be a view of the bundled proof whose symbols decode to `uBundle`, and
let `c` be accepted by the algebraic test. If each edge point is injective in its parameter, the
distance of the edge-test field view of `uBundle` from edge-test acceptance is at most
`relativeDistance u c`. -/
theorem paperBundledOneDimensional_edgeDistance_le_relativeDistance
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
    (hpoint_inj : ∀ i : Fin l, ∀ k : Fin 5,
      Function.Injective (fun t : F =>
        paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
          (Sum.inr (Sum.inl (i, k, t)))))
    (uBundle : paperBundledOneDimensionalSlot (F := F) →
      paperBundleAlphabet F l 1)
    (u c : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (hu : ∀ p, paperBundleDecode (A := paperBundleAlphabet F l 1) (u p) = some (uBundle p))
    (hc : paperBundledOneDimensionalAlgebraicAccepts assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r c) :
    distanceToCode
        {view : edgeQuerySlot F l → F | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
        (fun q : edgeQuerySlot F l =>
          uBundle
            (paperBundledOneDimensionalSlotOfPoint
              (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
                (Sum.inr (Sum.inl q))))
            (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inl q)))) ≤
      relativeDistance u c := by
  classical
  let : Nonempty (edgeQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (paperBundledOneDimensionalSlot (F := F)) :=
    ⟨paperBundledOneDimensionalSlotOfParameter (0 : F)⟩
  let Slot := paperBundledOneDimensionalSlot (F := F)
  let E := edgeQuerySlot F l
  let slotOf : E → Slot := fun q =>
    paperBundledOneDimensionalSlotOfPoint
      (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
        (Sum.inr (Sum.inl q)))
  let fieldEdge : E → F := fun q =>
    uBundle (slotOf q) (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inl q)))
  obtain ⟨candidateField, hcRead, hcAccept⟩ := hc
  change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r candidateField at hcAccept
  let candidateEdge : E → F := fun q => candidateField (Sum.inr (Sum.inl q))
  have hcEdge : algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r candidateEdge := by
    simpa [candidateEdge, algebraicEdgeAccepts] using hcAccept.2.2.1
  have hcandidateDecode (q : E) :
      ∃ z : paperBundleAlphabet F l 1,
        paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z := by
    cases hdecode : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) with
    | none =>
        have hread := hcRead (Sum.inr (Sum.inl q))
        simp [paperBundledOneDimensionalAlgebraicFieldView, slotOf, hdecode] at hread
    | some z => exact ⟨z, rfl⟩
  have hcandidateComponent (q : E) (z : paperBundleAlphabet F l 1)
      (hz : paperBundleDecode (A := paperBundleAlphabet F l 1) (c (slotOf q)) = some z) :
      z (paperBundledAlgebraicSlot nextLayer r (Sum.inr (Sum.inl q))) = candidateEdge q := by
    have hread := hcRead (Sum.inr (Sum.inl q))
    simpa [paperBundledOneDimensionalAlgebraicFieldView, slotOf, candidateEdge, hz] using hread
  have hMismatch (q : E) (hq : fieldEdge q ≠ candidateEdge q) :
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
    dsimp [fieldEdge, candidateEdge]
    rw [hbundles]
    exact hcandidateComponent q z hz
  let MField : Finset E := Finset.univ.filter (fun q => fieldEdge q ≠ candidateEdge q)
  let MProof : Finset Slot := Finset.univ.filter (fun p => u p ≠ c p)
  have hpair_inj : Function.Injective (fun q : E =>
      (slotOf q, (q.1, q.2.1))) := by
    intro q₁ q₂ hq
    have hslot : slotOf q₁ = slotOf q₂ := congrArg Prod.fst hq
    have hpair : (q₁.1, q₁.2.1) = (q₂.1, q₂.2.1) := congrArg Prod.snd hq
    have hcode :
        Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inl q₁))) =
          Fintype.equivFin (Fin 1 → F)
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
              (Sum.inr (Sum.inl q₂))) := by
      simpa [slotOf, paperBundledOneDimensionalSlotOfPoint_coe] using
        congrArg Subtype.val hslot
    have hpoint := (Fintype.equivFin (Fin 1 → F)).injective hcode
    have hi : q₁.1 = q₂.1 := congrArg (fun x : Fin l × Fin 5 => x.1) hpair
    have hk : q₁.2.1 = q₂.2.1 := congrArg (fun x : Fin l × Fin 5 => x.2) hpair
    have ht : q₁.2.2 = q₂.2.2 := by
      apply hpoint_inj q₁.1 q₁.2.1
      calc
        paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
            (Sum.inr (Sum.inl q₁)) =
          paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
            (Sum.inr (Sum.inl q₂)) := hpoint
        _ = paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r
            (Sum.inr (Sum.inl (q₁.1, q₁.2.1, q₂.2.2))) := by rw [hi, hk]
    exact Prod.ext hi (Prod.ext hk ht)
  have hMFieldToMProof : MField.card ≤
      MProof.card * Fintype.card (Fin l × Fin 5) := by
    have hmem (q : {q : E // q ∈ MField}) : slotOf q.1 ∈ MProof := by
      simp only [MProof, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hMismatch q.1 (Finset.mem_filter.mp q.2).2
    let eM : {q : E // q ∈ MField} →
        {p : Slot // p ∈ MProof} × (Fin l × Fin 5) := fun q =>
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
          {view : E → F | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} fieldEdge ≤
        relativeDistance fieldEdge candidateEdge :=
    distanceToCode_le hcEdge
  have hfieldRelative :
      relativeDistance fieldEdge candidateEdge =
        (MField.card : ℝ) / (Fintype.card E : ℝ) := by
    simp [relativeDistance, hammingDistance, MField]
  have hproofRelative :
      relativeDistance u c = (MProof.card : ℝ) / (Fintype.card Slot : ℝ) := by
    simp [relativeDistance, hammingDistance, MProof, Slot]
  have hEcard : (Fintype.card E : ℝ) =
      (Fintype.card (Fin l × Fin 5) : ℝ) * (Fintype.card Slot : ℝ) := by
    simp only [E, Fintype.card_prod, Fintype.card_fin,
      Slot, paperBundledOneDimensionalSlot_fintype_card_eq]
    norm_num [Nat.cast_mul] ; ring
  have hEpos : (0 : ℝ) < Fintype.card E := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card E)
  have hSlotPos : (0 : ℝ) < Fintype.card Slot := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Slot)
  have hfieldMismatch :
      (Fintype.card E : ℝ) *
          distanceToCode
            {view : E → F | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} fieldEdge ≤
        (MField.card : ℝ) := by
    calc
      _ ≤ (Fintype.card E : ℝ) * relativeDistance fieldEdge candidateEdge := by
        exact mul_le_mul_of_nonneg_left hfieldDistance (by positivity)
      _ = (MField.card : ℝ) := by
        rw [hfieldRelative]
        field_simp [ne_of_gt hEpos]
  have hcount : (MField.card : ℝ) ≤
      (Fintype.card (Fin l × Fin 5) : ℝ) * (MProof.card : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using hMFieldToMProof)
  have hmain :
      (Fintype.card E : ℝ) *
          distanceToCode
            {view : E → F | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} fieldEdge ≤
        (Fintype.card E : ℝ) * relativeDistance u c := by
    calc
      _ ≤ (MField.card : ℝ) := hfieldMismatch
      _ ≤ (Fintype.card (Fin l × Fin 5) : ℝ) * (MProof.card : ℝ) := hcount
      _ = (Fintype.card E : ℝ) * relativeDistance u c := by
        rw [hproofRelative, hEcard]
        field_simp [ne_of_gt hSlotPos]
  have hresult :
      distanceToCode
          {view : E → F | algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view} fieldEdge ≤
        relativeDistance u c :=
    le_of_mul_le_mul_left hmain hEpos
  simpa [E, Slot, fieldEdge, slotOf] using hresult

/-- For the structured layer data, each edge point of the algebraic test is injective in its
parameter, as `paperBundledOneDimensional_edgeDistance_le_relativeDistance` requires. -/
theorem paperBundledOneDimensional_commonEdgePoint_injective
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f h l : ℕ} {pivot : Y → Fin 1}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f)
    (hh : 0 < h)
    (direction : Y → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 (Fintype.card (Fin h → ZMod 2)) pivot)
    (i : Fin l) (k : Fin 5) :
    Function.Injective (fun t : F =>
      paperBundledAlgebraicPoint direction (structuredHNodes basis hhf)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hh j.1 x)
        r (Sum.inr (Sum.inl (i, k, t)))) := by
  have hlast (t : F) :
      lastCoordinateFiberPoint r.edgeFiber t (0 : Fin 1) = t := by
    change Fin.lastCases t r.edgeFiber (0 : Fin 1) = t
    rw [show (0 : Fin 1) = Fin.last 0 by rfl]
    exact Fin.lastCases_last
  intro t₁ t₂ hpoint
  fin_cases k
  · simpa [paperBundledAlgebraicPoint, hlast] using
      congrArg (fun x : Fin 1 → F => x 0) hpoint
  · simpa [paperBundledAlgebraicPoint, hlast] using
      congrArg (fun x : Fin 1 → F => x 0) hpoint
  · simpa [paperBundledAlgebraicPoint, hlast] using
      congrArg (fun x : Fin 1 → F => x 0) hpoint
  · simpa [paperBundledAlgebraicPoint, hlast] using
      congrArg (fun x : Fin 1 → F => x 0) hpoint
  · have hgamma :
        structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hh i.1
            (lastCoordinateFiberPoint r.edgeFiber t₁) =
          structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hh i.1
            (lastCoordinateFiberPoint r.edgeFiber t₂) := by
      simpa [paperBundledAlgebraicPoint] using hpoint
    have hx := (structuredNeighborOneAt_bijective basis hhf (Nat.succ_pos 0) hh i.1).1 hgamma
    have ht := congrArg (fun x : Fin 1 → F => x 0) hx
    simpa [hlast] using ht

end

end
end PCP.BGHSV04
