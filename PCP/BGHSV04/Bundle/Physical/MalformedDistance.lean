import PCP.BGHSV04.Bundle.Physical.MixedDistance
import PCP.RobustLTC.CBound

/-!
# Malformed symbols in the physical bundled verifier

The soundness analysis of §8.3 first separates a proof containing an undecodable bundled symbol
from the case where every symbol decodes.  This file proves the corresponding fixed-query bound:
if a physical query reads a malformed ambient point, every accepted binary local word differs from
the local view at that query.  The proof position is a whole bundled symbol; no component/point
carrier is introduced.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC

noncomputable section

/-- If the proof symbol read by physical query `q` does not decode, then the local view at `r` has
distance at least `1 / |Q|` from the (nonempty) local accepting code of
`bundledPhysicalAlgebraicVerifier`. -/
theorem bundledPhysicalMalformed_localDistance_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hQ : 0 < bundledPhysicalAlgebraicQueryCount F h)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
    (q : bundledPhysicalAlgebraicQuerySlot F h)
    (hbad : fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
      (proof (bundledProofPosition
        (bundledPhysicalAlgebraicPoint direction pivot nodes r q))) = none)
    (hC : ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
      (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).acceptLocal () r w}).Nonempty) :
    (1 : ℝ) / bundledPhysicalAlgebraicQueryCount F h ≤
      distanceToCode
        {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () r w}
        ((bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).localView () proof r) := by
  let V := bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
    constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let : Nonempty (Fin (bundledPhysicalAlgebraicQueryCount F h)) :=
    ⟨⟨0, hQ⟩⟩
  have hnot : V.localView () proof r ∉
      {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
        V.acceptLocal () r w} := by
    intro hmem
    dsimp [V, bundledPhysicalAlgebraicVerifier,
      PCP.QueryPCPVerifier.localView] at hmem
    change bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q' : bundledPhysicalAlgebraicQuerySlot F h => proof
        (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r
          ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm
            ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)) q')))) at hmem
    have hinv :
        (fun q' : bundledPhysicalAlgebraicQuerySlot F h => proof
          (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r
            ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm
              ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)) q')))) =
        (fun q' : bundledPhysicalAlgebraicQuerySlot F h => proof
          (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r q')) := by
      funext q'
      rw [(Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm_apply_apply]
    rw [hinv] at hmem
    rcases hmem with ⟨bundleView, hdecode, _⟩
    have hqdecode := hdecode q
    have hbad' : fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (proof (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r q)) =
        none := by
      simpa [bundledPhysicalAlgebraicQueryPosition] using hbad
    rw [hbad'] at hqdecode
    cases hqdecode
  have hbound := CBound.distanceToCode_ge_inv_card_of_not_mem
    (C := {w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
      V.acceptLocal () r w})
    (r := V.localView () proof r) hC hnot
  simpa [V] using hbound

end

end
end PCP.BGHSV04
