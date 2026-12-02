import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentGamesF2
import UniqueGames.ConstantRegime.DHKBridge.Supported.NoSubProjection

/-!
# No-subsampling projection component game (note §6, path A)

The concrete `projectionGame` is a subsampled long-code test (averaging over `srcRaw`/`noise`), so
its value only admits the τP-form bound.  To realize the supported route's additive `1 − (3/4)·wP`
target, this file defines a **no-subsampling** projection component `projectionGameNoSub`:

* its edge type is the bare uniform quotient-edge sampler `ProjectionEdge (AffineProjectionQuotientEdge G r)`,
* it reads the long-code labels at the left/right observation patches of the quotient edge at the
  fixed canonical query `zeroCanonQuery`, with the identity permutation, and
* its weight is `uniformEdgeWeight` on the base quotient edge.

The keystone payoff is `projectionGameNoSub_val_eq_eventProb_fullAccept`:

  `projectionGameNoSub.val ℓ = eventProb (fullAcceptNoSub ℓ)`,

over the bare base quotient-edge sampler — exactly the engine's `hProj` as an **equality** (no τP).
Because the native combiner `nativeMixedGrassmannChosenUG` is generic over its three component games
(needing only `tot = 1`), `projectionGameNoSub` drops in with `projectionGameNoSub_tot_coe_eq_one`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace AffineProjectionQuotientEdge

open PCP.DHK
open UniqueGames.ConstantRegime.SupportedNoSubProjection Probability

noncomputable section

local instance instFactNatPrimeTwo_noSubProjectionGame : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_noSubProjectionGame : NeZero 2 :=
  ⟨by decide⟩

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- No-subsampling projection component game: bare uniform quotient edges, fixed canonical query,
identity permutation. -/
def projectionGameNoSub :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (ProjectionEdge (AffineProjectionQuotientEdge G r)) where
  src e :=
    (nativeLeftPatchVertex (G := G) (r := r) (projectionLeftObservationPatch e.edge),
      SmallQuery.zeroCanonQuery)
  tgt e :=
    (nativeRightPatchVertex (G := G) (r := r) (projectionRightObservationPatch e.edge),
      SmallQuery.zeroCanonQuery)
  π _ := Equiv.refl _
  w e := uniformEdgeWeight e.edge

/-- The base-edge acceptance predicate read off the no-subsampling projection game. -/
def fullAcceptNoSub
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    AffineProjectionQuotientEdge G r → Prop :=
  fun base => (projectionGameNoSub (G := G) (r := r)).sat ℓ ⟨base⟩

/-- `card (ProjectionEdge base) = card base`. -/
theorem card_projectionEdge_eq :
    Fintype.card (ProjectionEdge (AffineProjectionQuotientEdge G r))
      = Fintype.card (AffineProjectionQuotientEdge G r) :=
  Fintype.card_congr (ProjectionEdge.equiv _)

/-- Each no-sub projection weight equals the uniform constant `(card (ProjectionEdge base))⁻¹`. -/
theorem projectionGameNoSub_w_coe (e : ProjectionEdge (AffineProjectionQuotientEdge G r)) :
    ((projectionGameNoSub (G := G) (r := r)).w e : ℝ)
      = (Fintype.card (ProjectionEdge (AffineProjectionQuotientEdge G r)) : ℝ)⁻¹ := by
  show (uniformEdgeWeight e.edge : ℝ)
      = (Fintype.card (ProjectionEdge (AffineProjectionQuotientEdge G r)) : ℝ)⁻¹
  rw [card_projectionEdge_eq]
  rfl

/-- The no-sub projection game has total weight `1`. -/
theorem projectionGameNoSub_tot_coe_eq_one
    [Nonempty (AffineProjectionQuotientEdge G r)] :
    ((projectionGameNoSub (G := G) (r := r)).tot : ℝ) = 1 := by
  have : Nonempty (ProjectionEdge (AffineProjectionQuotientEdge G r)) :=
    ⟨⟨Classical.arbitrary _⟩⟩
  exact tot_coe_eq_one_of_uniform (projectionGameNoSub (G := G) (r := r))
    rfl (projectionGameNoSub_w_coe (G := G) (r := r))

/--
**Path-A keystone for the concrete game.** The no-subsampling projection game's value equals the
uniform base-edge event probability of its acceptance predicate — the engine's `hProj` as an exact
equality. -/
theorem projectionGameNoSub_val_eq_eventProb_fullAccept
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    (projectionGameNoSub (G := G) (r := r)).val ℓ
      = eventProb (fullAcceptNoSub (G := G) (r := r) ℓ) := by
  have : Nonempty (ProjectionEdge (AffineProjectionQuotientEdge G r)) :=
    ⟨⟨Classical.arbitrary _⟩⟩
  rw [val_eq_eventProb_of_uniform (projectionGameNoSub (G := G) (r := r))
      rfl (projectionGameNoSub_w_coe (G := G) (r := r)) ℓ]
  -- transport `eventProb` from the `ProjectionEdge` wrapper to the bare base edges
  have h :=
    eventProb_equiv (ProjectionEdge.equiv (AffineProjectionQuotientEdge G r)).symm
      (fun e : ProjectionEdge (AffineProjectionQuotientEdge G r) =>
        (projectionGameNoSub (G := G) (r := r)).sat ℓ e)
  exact h.symm

end

end AffineProjectionQuotientEdge
end UniqueGames.ConstantRegime
