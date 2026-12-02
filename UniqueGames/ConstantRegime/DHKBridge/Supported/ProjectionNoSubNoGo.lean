import UniqueGames.ConstantRegime.DHKBridge.Supported.NoSubProjectionGame

/-!
# No-go: the no-subsampling additive `hAccept` is false (note §I)

`projectionGameNoSub` only checks equality of the two endpoint long-code values at the fixed
canonical query — it does *not* include the DHK QF (multiplication / initial-verifier) checks that
`supportedFullAccept` bounds.  These are different events, and the additive seam

  `eventProb fullAcceptNoSub ≤ eventProb explained + 4δ`

is **false**.  Concretely (note §I.1): *any constant labeling satisfies every no-sub projection
edge*, so `eventProb fullAcceptNoSub = 1`; while in a NO instance the good-candidate explained set is
empty (note §I.3, via `validVector_retract_of_validVectorF`), so `eventProb explained = 0`, and
`1 ≤ 0 + 4δ` fails for `4δ < 1` (note §I.2).

These guard theorems document why `projectionGameNoSub` cannot be the final projection component; the
honest route is the normalized τP bound of `NormalizedProjectionRoute.lean` on the *sampled*
projection game.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open Probability

noncomputable section

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- **Theorem I.1 (core).** Every constant labeling satisfies every no-subsampling projection edge
(the permutation is the identity and both endpoints read the same constant). -/
theorem fullAcceptNoSub_const
    (c : NativeMixedGrassmannLabel) (e : AffineProjectionQuotientEdge G r) :
    fullAcceptNoSub (G := G) (r := r) (fun _ => c) e := by
  show (projectionGameNoSub (G := G) (r := r)).sat (fun _ => c) ⟨e⟩
  simp [Games.Unique.UG.sat, projectionGameNoSub]

/-- **Theorem I.1.** Hence the no-subsampling accept event has probability `1` for a constant
labeling. -/
theorem eventProb_fullAcceptNoSub_const
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (c : NativeMixedGrassmannLabel) :
    eventProb (fullAcceptNoSub (G := G) (r := r) (fun _ => c)) = 1 := by
  have heq : (fullAcceptNoSub (G := G) (r := r) (fun _ => c))
      = (fun _ : AffineProjectionQuotientEdge G r => True) := by
    funext e; exact eq_true (fullAcceptNoSub_const c e)
  rw [heq, eventProb_const True]
  simp [propIndicator]

/--
**Theorem I.2 (no-go).** When the explained set is empty (`eventProb explained = 0`), the additive
no-subsampling `hAccept` inequality is false for the constant labeling whenever `4δ < 1`.  This is
why `projectionGameNoSub`'s additive seam cannot be discharged. -/
theorem nosub_hAccept_false
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {δ : ℝ} (hδ : 4 * δ < 1) (c : NativeMixedGrassmannLabel) :
    ¬ (eventProb (fullAcceptNoSub (G := G) (r := r) (fun _ => c))
        ≤ eventProb (fun _ : AffineProjectionQuotientEdge G r => False) + 4 * δ) := by
  rw [eventProb_fullAcceptNoSub_const, eventProb_false]
  linarith

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
