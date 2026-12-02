import PCP.BGHSV04.General.Tiled.Claim85Arm

/-!
# The Claim-8.5 category split at an arbitrary tiling width

`PCP.BGHSV04.General.Tiled.Claim85Arm` proves the tiled form of the Claim-8.5 split
(Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, §8) at the §8.3 width
`generalWindowInputWidth C γ`, where the tiling's imbalance is at most `γ/6`. This file states it
for an arbitrary width `w` and an arbitrary bound `loss` on the imbalance `|I₀|/w`. The §8.3
instance follows from `generalWindowInputWidth_slot_ratio_le`. The general form is needed because
the width used in the final parameter choice is `⌈6C/η⌉` at `η = γ·δ/2`, not `⌈6C/γ⌉`
(see `PCP.BGHSV04.General.TiledWindow.InputBudget`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open Classical

noncomputable section

/-- **The Claim-8.5 input-repair bound at an arbitrary width.**  If two words on the line's input
slot `I₀` differ on at least a `τ` fraction of it, `|I₀| ≤ w` and `|I₀|/w ≤ loss`, then their
pullbacks along the tiling by `w` positions differ on at least a `τ - loss` fraction of the
positions. The general-width form of `claim85InputRepair_tiled_ge`. -/
theorem claim85InputRepair_tile_ge
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [DecidableEq (proximityInputSlot direction pivot line inputPoint)]
    [Nonempty (proximityInputSlot direction pivot line inputPoint)]
    {w : ℕ} {loss τ : ℝ}
    (hw : Fintype.card (proximityInputSlot direction pivot line inputPoint) ≤ w)
    (hloss : (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) / (w : ℝ) ≤
      loss)
    (word corrected : proximityInputSlot direction pivot line inputPoint → Fin 2)
    (hrepair : τ ≤ ((Finset.univ.filter fun i => word i ≠ corrected i).card : ℝ) /
      Fintype.card (proximityInputSlot direction pivot line inputPoint)) :
    τ - loss ≤
      ((Finset.univ.filter fun i : proximityInputSlotTiled w =>
          word (proximityInputTiling _ i) ≠ corrected (proximityInputTiling _ i)).card : ℝ) /
        Fintype.card (proximityInputSlotTiled w) := by
  have htile := relativeDistance_finResidueTile_ge
    (S := proximityInputSlot direction pivot line inputPoint) (A := Fin 2) hw word corrected
  simp only [relativeDistance, hammingDistance] at htile
  exact le_trans (by linarith) htile

set_option maxHeartbeats 800000 in
/-- **The Claim-8.5 category split with fixed-width input queries, at an arbitrary width.**
Under the hypotheses of `bundledPhysicalShort_localClaim85CategorySplitRep`, with the input query
slot `Fin w` tiled over the line's input slot `I₀` and the repair hypothesis stated on `I₀`, the
candidate differs from the source either on at least a `τ - loss` fraction of the input queries,
or on at least a `|F|/(|A| + |F|) · 1/2` fraction of the proof queries. Here `|I₀| ≤ w` and
`|I₀|/w ≤ loss`. The general-width form of
`bundledPhysicalGeneral_localClaim85CategorySplitTiled`. -/
theorem bundledPhysicalGeneral_localClaim85CategorySplitTile
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Fintype A]
    {K l n bundleBits : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [DecidableEq (proximityInputSlot direction pivot line inputPoint)]
    [Nonempty (proximityInputSlot direction pivot line inputPoint)]
    {w : ℕ} {loss : ℝ}
    (hl : 0 < l) (hwpos : 0 < w)
    (hw : Fintype.card (proximityInputSlot direction pivot line inputPoint) ≤ w)
    (hloss : (Fintype.card (proximityInputSlot direction pivot line inputPoint) : ℝ) / (w : ℝ) ≤
      loss)
    (source candidate : A ⊕ (F ⊕ proximityInputSlotTiled w) → Fin (2 ^ bundleBits))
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
    (hsourceInput : ∀ i : proximityInputSlotTiled w,
      source (Sum.inr (Sum.inr i)) = encode (word (proximityInputTiling _ i)))
    (hcandidateInput : p = p₀ →
      ∀ i : proximityInputSlotTiled w,
        candidate (Sum.inr (Sum.inr i)) = encode (corrected (proximityInputTiling _ i)))
    (hrepair :
      (p = p₀ → τ ≤ ((Finset.univ.filter fun i => word i ≠ corrected i).card : ℝ) /
        Fintype.card (proximityInputSlot direction pivot line inputPoint)) ∧
      (p ≠ p₀ → (1 / 2 : ℝ) ≤ relativeDistance actual fun t : F => p.eval t)) :
    (τ - loss ≤
        ((Finset.univ.filter fun s : A ⊕ (F ⊕ proximityInputSlotTiled w) =>
          localInputTag s ∧ source s ≠ candidate s).card : ℝ) /
          (Finset.univ.filter fun s : A ⊕ (F ⊕ proximityInputSlotTiled w) =>
            localInputTag s).card) ∨
      ((Fintype.card F : ℝ) / (Fintype.card A + Fintype.card F : ℕ) * (1 / 2 : ℝ) ≤
        ((Finset.univ.filter fun s : A ⊕ (F ⊕ proximityInputSlotTiled w) =>
          localProofTag s ∧ source s ≠ candidate s).card : ℝ) /
          (Finset.univ.filter fun s : A ⊕ (F ⊕ proximityInputSlotTiled w) =>
            localProofTag s).card) := by
  classical
  refine bundledPhysicalShort_localClaim85CategorySplitRep (m := n + 1) hl
    source candidate encode hencode actual p p₀
    (fun i => word (proximityInputTiling _ i))
    (fun i => corrected (proximityInputTiling _ i)) (τ - loss)
    hsource hcandidate hsourceInput hcandidateInput ?_ ⟨?_, hrepair.2⟩
  · simpa [proximityInputSlotTiled] using hwpos
  · intro hp
    exact claim85InputRepair_tile_ge hw hloss word corrected (hrepair.1 hp)

end

end
end PCP.BGHSV04
