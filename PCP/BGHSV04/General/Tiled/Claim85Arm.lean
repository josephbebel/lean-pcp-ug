import PCP.BGHSV04.General.Tiled.Carrier
import PCP.BGHSV04.Bundle.PCPP.WeightedRep

/-!
# The Claim 8.5 input case on the tiled carrier

In the repeated verifier, the Claim 8.5 input-repair distance passes from the line's own input slot
`I₀` to the repeated positions `Fin rep × I₀` by `relativeDistance_repeat_eq`, an equality: all
`rep` copies of a location carry the same answer, so the multiplicities are exactly uniform.

At a fixed width `w` the multiplicities cannot be exactly uniform on every line, and
`relativeDistance_proximityInputWidth_ge` bounds the loss by `γ/6`, the same slack with which the
§8.3 input share `1 - γ/6` (`generalWindowInputWidth_inputShare`) is stated.

The Claim 8.5 category split `bundledPhysicalShort_localClaim85CategorySplitRep` is stated for an
arbitrary input position type `I`, so it applies at `I := proximityInputSlotTiled w` directly.  This
file combines the two: `bundledPhysicalGeneral_localClaim85CategorySplitTiled` is the split on the
tiled carrier, with the repair hypothesis stated on the untiled slot and the conclusion losing
`γ/6`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open Classical

noncomputable section

/-- The §8.3 width `generalWindowInputWidth C γ` is positive when `C > 0` and `γ > 0`. -/
theorem generalWindowInputWidth_pos {C : ℕ} {γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) :
    0 < generalWindowInputWidth C γ := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hW : 6 * (C : ℝ) / γ ≤ (generalWindowInputWidth C γ : ℝ) := generalWindowInputWidth_ge
  have : (0 : ℝ) < (generalWindowInputWidth C γ : ℝ) := lt_of_lt_of_le (by positivity) hW
  exact_mod_cast this

/-- **The Claim 8.5 input-repair bound at a fixed width.**  If the words `word` and `corrected`
disagree on at least a `τ` fraction of the line's input slot, and the slot has at most `C`
elements, then they disagree on at least a `τ - γ/6` fraction of the
`generalWindowInputWidth C γ` tiled positions.  The analogue of `relativeDistance_repeat_eq`,
which is exact; the tiling loses `γ/6`. -/
theorem claim85InputRepair_tiled_ge
    {C : ℕ} {γ : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [DecidableEq (proximityInputSlot direction pivot line inputPoint)]
    [Nonempty (proximityInputSlot direction pivot line inputPoint)]
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hslotC : Fintype.card (proximityInputSlot direction pivot line inputPoint) ≤ C)
    {τ : ℝ} (word corrected : proximityInputSlot direction pivot line inputPoint → Fin 2)
    (hrepair : τ ≤ ((Finset.univ.filter fun i => word i ≠ corrected i).card : ℝ) /
      Fintype.card (proximityInputSlot direction pivot line inputPoint)) :
    τ - γ / 6 ≤
      ((Finset.univ.filter fun i : proximityInputSlotTiled (generalWindowInputWidth C γ) =>
          word (proximityInputTiling _ i) ≠ corrected (proximityInputTiling _ i)).card : ℝ) /
        Fintype.card (proximityInputSlotTiled (generalWindowInputWidth C γ)) := by
  have htile := relativeDistance_proximityInputWidth_ge (C := C) (γ := γ)
    (direction := direction) (pivot := pivot) (line := line) (assignmentPoint := inputPoint)
    hγ0 hC hγ1 hslotC word corrected
  simp only [relativeDistance, hammingDistance] at htile
  linarith

/-- **The Claim 8.5 category split on the tiled carrier.**

For source and candidate local views on the tiled carrier (algebraic slots `A`, the line `F`, and
the tiled input positions) whose line and input slots decode as in `hsource`, `hcandidate`,
`hsourceInput`, `hcandidateInput`, and which satisfy the repair hypothesis `hrepair`, either the
input-tagged positions where they differ make up at least a
`τ - γ/6` fraction of the input positions, or the proof-tagged positions where they differ make up
at least a `|F|/(|A| + |F|) · 1/2` fraction of the proof positions.

`bundledPhysicalShort_localClaim85CategorySplitRep` is stated for an arbitrary input position type,
so the only new step is the input case: the repair hypothesis is stated on the line's own input
slot, and `claim85InputRepair_tiled_ge` transfers it to the tiled positions at a loss of `γ/6`.
The proof case is unchanged. -/
theorem bundledPhysicalGeneral_localClaim85CategorySplitTiled
    {C : ℕ} {γ : ℝ}
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Fintype A]
    {K l n bundleBits : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [DecidableEq (proximityInputSlot direction pivot line inputPoint)]
    [Nonempty (proximityInputSlot direction pivot line inputPoint)]
    (hl : 0 < l) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hslotC : Fintype.card (proximityInputSlot direction pivot line inputPoint) ≤ C)
    (source candidate :
      A ⊕ (F ⊕ proximityInputSlotTiled (generalWindowInputWidth C γ)) → Fin (2 ^ bundleBits))
    (encode : Fin 2 → Fin (2 ^ bundleBits)) (hencode : Function.Injective encode)
    (actual : F → F) (p p₀ : Polynomial F)
    (word corrected : proximityInputSlot direction pivot line inputPoint → Fin 2)
    (τ : ℝ)
    (hsource : ∀ t : F, ∃ bundle : bundledProofAlphabet F l (n + 1),
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
          (source (Sum.inr (Sum.inl t))) = some bundle ∧
        bundle (assignmentSlot ⟨0, hl⟩) = actual t)
    (hcandidate : ∀ t : F, ∃ bundle : bundledProofAlphabet F l (n + 1),
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
          (candidate (Sum.inr (Sum.inl t))) = some bundle ∧
        bundle (assignmentSlot ⟨0, hl⟩) = p.eval t)
    (hsourceInput : ∀ i : proximityInputSlotTiled (generalWindowInputWidth C γ),
      source (Sum.inr (Sum.inr i)) = encode (word (proximityInputTiling _ i)))
    (hcandidateInput : p = p₀ →
      ∀ i : proximityInputSlotTiled (generalWindowInputWidth C γ),
        candidate (Sum.inr (Sum.inr i)) = encode (corrected (proximityInputTiling _ i)))
    (hrepair :
      (p = p₀ → τ ≤ ((Finset.univ.filter fun i => word i ≠ corrected i).card : ℝ) /
        Fintype.card (proximityInputSlot direction pivot line inputPoint)) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤ relativeDistance actual fun t : F => p.eval t)) :
    (τ - γ / 6 ≤
        ((Finset.univ.filter fun s : A ⊕ (F ⊕
            proximityInputSlotTiled (generalWindowInputWidth C γ)) =>
          localInputTag s ∧ source s ≠ candidate s).card : ℝ) /
          (Finset.univ.filter fun s : A ⊕ (F ⊕
            proximityInputSlotTiled (generalWindowInputWidth C γ)) => localInputTag s).card) ∨
      ((Fintype.card F : ℝ) / (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter fun s : A ⊕ (F ⊕
            proximityInputSlotTiled (generalWindowInputWidth C γ)) =>
          localProofTag s ∧ source s ≠ candidate s).card : ℝ) /
          (Finset.univ.filter fun s : A ⊕ (F ⊕
            proximityInputSlotTiled (generalWindowInputWidth C γ)) => localProofTag s).card) := by
  classical
  refine bundledPhysicalShort_localClaim85CategorySplitRep (m := n + 1) hl
    source candidate encode hencode actual p p₀
    (fun i => word (proximityInputTiling _ i))
    (fun i => corrected (proximityInputTiling _ i)) (τ - γ / 6)
    hsource hcandidate hsourceInput hcandidateInput ?_ ⟨?_, hrepair.2⟩
  · simpa using generalWindowInputWidth_pos hC hγ0
  · intro hp
    exact claim85InputRepair_tiled_ge hγ0 hγ1 hC hslotC word corrected (hrepair.1 hp)

end

end
end PCP.BGHSV04
