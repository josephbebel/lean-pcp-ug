import PCP.BGHSV04.Bundle.Physical.FullCarrier
import PCP.BGHSV04.Verifier.CarrierAssembly

/-!
# Projection of a physical bundled view to the compact carrier

On the current physical carrier, a single bundle can serve several logical
algebraic queries. Its field view and the designated proximity coordinates
give an accepting compact view whenever the physical view accepts.
-/

namespace PCP.BGHSV04

open PCP.MRLowDegree

noncomputable section

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
  [Algebra (ZMod 2) F]
variable {f K l h bundleBits answerBits : ℕ}

/-- Decode the assignment coordinate of each proximity bundle and keep the
input bit. The defaults give a total map on local views. -/
def bundledPhysicalProximityToCompactView
    (hl : 0 < l) (hcardF : Fintype.card F ≤ 2 ^ answerBits)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot) (assignmentPoint : Fin K → (Fin 1 → F))
    (view : proximityQuerySlot direction pivot line assignmentPoint → Fin (2 ^ bundleBits)) :
    proximityQuerySlot direction pivot line assignmentPoint → Fin (2 ^ answerBits)
  | Sum.inl t =>
      let bundle := fieldSymbolDecode (F := bundledProofAlphabet F l 1) (view (Sum.inl t))
      fieldSymbolEncode hcardF ((bundle.map fun w => w (assignmentSlot ⟨0, hl⟩)).getD 0)
  | Sum.inr i => binarySymbolEncode hbits (if (view (Sum.inr i)).val = 0 then 0 else 1)

theorem bundledPhysicalProximityAccepts_to_compact
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f) (hl : 0 < l)
    (hcardF : Fintype.card F ≤ 2 ^ answerBits)
    (hbitsPhysical : 2 ≤ 2 ^ bundleBits) (hbits : 2 ≤ 2 ^ answerBits) (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot) (assignmentPoint : Fin K → (Fin 1 → F))
    (view : proximityQuerySlot direction pivot line assignmentPoint → Fin (2 ^ bundleBits))
    (haccept : bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbitsPhysical
      degreeBound direction pivot line view) :
    structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound direction pivot line
      (bundledPhysicalProximityToCompactView hl hcardF hbits direction pivot line
        assignmentPoint view) := by
  obtain ⟨p, hp, hline, hinput⟩ := haccept
  refine ⟨p, hp, ?_, ?_⟩
  · intro t
    obtain ⟨bundle, hdecode, hslot⟩ := hline t
    simp [bundledPhysicalProximityToCompactView, hdecode, hslot, fieldSymbolDecode_encode]
  · intro i t hi
    obtain ⟨b, hb, hread⟩ := hinput i t hi
    refine ⟨b, hb, ?_⟩
    simp only [bundledPhysicalProximityToCompactView, hread, binarySymbolEncode, Fin.val_castLE]
    have hbit : (if b.val = 0 then (0 : Fin 2) else 1) = b := by
      apply Fin.ext
      by_cases hb₀ : b.val = 0
      · simp [hb₀]
      · have hb₁ : b.val = 1 := by omega
        simp [hb₁]
    rw [hbit]

/-- A physical accepting view induces an accepting compact view by using
its decoded bundles and re-encoding the proximity answers. -/
theorem bundledPhysicalShortAccepts_to_compact
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f) (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hcardF : Fintype.card F ≤ 2 ^ answerBits)
    (hbitsPhysical : 2 ≤ 2 ^ bundleBits) (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) (direction : Y → (Fin 1 → F)) (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l) (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r → Fin (2 ^ bundleBits))
    (haccept : bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbitsPhysical
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view) :
    ∃ bundleView : bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l 1,
      (∀ q, fieldSymbolDecode (view (Sum.inl q)) = some (bundleView q)) ∧
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r
        (Sum.elim
          (fun q => fieldSymbolEncode hcardF
            (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r bundleView q))
          (bundledPhysicalProximityToCompactView hl hcardF hbits direction pivot r.lowLine
            assignmentPoint (fun q => view (Sum.inr q)))) := by
  obtain ⟨⟨bundleView, hdecode, hfield, _⟩, hprox⟩ := haccept
  refine ⟨bundleView, hdecode, ?_, ?_⟩
  · exact algebraicTestBinaryAccepts_of_fieldView pivot assignmentDegree constraintDegree
      nodes edgeRule₀ edgeRule₁ r hcardF _ hfield
  · exact bundledPhysicalProximityAccepts_to_compact basis hh4 hl hcardF hbitsPhysical
      hbits degreeBound direction pivot r.lowLine assignmentPoint (fun q => view (Sum.inr q)) hprox

end

end PCP.BGHSV04
