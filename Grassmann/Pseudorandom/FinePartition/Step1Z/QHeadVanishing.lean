import Grassmann.Pseudorandom.FinePartition.Step1Z.A7Absorption
import Grassmann.Pseudorandom.Eq30.FourthRange.A7Delta0Coordinates
import Grassmann.Pseudorandom.Basis26.Private.DeltaTailReadout

/-!
# A `q`-free coefficient vector has no matched `Q` head

This file belongs to Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). A matched `Q` head is a basis-(26) coordinate
indexed by a vector of the matched `q` basis (`S.a7QHeadIndex`).

The module `Grassmann.Pseudorandom.FinePartition.Step1Z.A7Absorption` proves the paper's
seventh line after Step 1, `A₇ = {z_k + σ(p, u)}`, in the form
`coreQProj (Φ_Z (a7AmbientLift z)) = 0`. This file turns that statement about the core block
into the coordinate statement used in equation (30): a form-(18) coefficient vector whose
core-`q` readout vanishes has zero basis-(26) coordinate at every matched `Q` head
target, `Δ₀'`, `Δ₀''`, `Δ₁`, `Δtail`, `Ω₁`, `Ω₂` alike.

There are two cases, both reduced to
`FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate`,
which reads a matched `Q` coordinate as `H.qBasis.repr (coreQProj A U x)`:

* the non-`Δ₀` heads, where the simultaneous A₇ refinement (the Step 2 change of the
  `p_{Δ₀}` basis, repeated on the `q_{Δ₀}` copy so that `pᵢ + qᵢ` stays in `M₃`) is a pure
  index renaming (`fullA7SimultaneousCoordinateEquiv_apply_nonDeltaQ`);
* the `Δ₀` heads, where the refinement changes basis in the `q_{Δ₀}`
  block through `S.qDelta0CoordinateEquiv`. That map is a linear equivalence
  applied to the raw `Δ₀` `q`-block, which is zero here, so its output is zero
  (`FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero`).
  The `Δ₀` `q` lemmas of `Grassmann.Pseudorandom.Basis26.SecondRow.A7QSplit` are stated
  only for `Finsupp.single`s and for the pure `q`-image, neither of which covers a
  general `fullA7CoordinateEquiv` output.

Combining the two gives `Basis26.FourthRow.a7AmbientLift_step1Z_qHeadTarget_eq_zero`:
after Step 1's `z` clause the whole `A₇` block has zero `Q`-head coordinates.
This is the `Ψ₇b` `Q`-head vanishing used in
`Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing`, stated in the ambient
coordinates used by the paper.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

variable (A) in
/-- **A `q`-free coefficient vector has no matched `Q` head coordinate.**

Both cases of matched `Q` head read `H.qBasis.repr (coreQProj A U x)`, so the
whole `Q` head block of the basis-(26) readout is a linear function of the
core-`q` projection alone. This is the coordinate form of "the row carries no
`q`". -/
theorem FinePartition.SevenBlockData.qHeadTarget_eq_zero_of_coreQProj_eq_zero
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hx : NormalForm.BlockCount.coreQProj A U x = 0)
    (head : S.a7QHeadIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H x)
      (S.a7QHeadTargetIndex H head) = 0 := by
  rcases head with delta0 | nonDelta
  · refine S.fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero H _ ?_ delta0
    intro k
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv, LinearEquiv.trans_apply,
      S.a7MatchedCoordinateEquiv_apply_rest]
    change S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H x
        (S.fullA2FineMatchedQIndex H
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl k))))) = 0
    rw [S.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate, hx, map_zero,
      Finsupp.zero_apply]
  · rw [S.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaQ,
      FinePartition.SevenBlockData.fullA7CoordinateEquiv, LinearEquiv.trans_apply,
      S.a7MatchedCoordinateEquiv_apply_rest]
    change S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H x
        (S.fullA2FineMatchedQIndex H
          ((FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1
            H.deltaTail H.omega1 H.omega2).symm (Sum.inr nonDelta))) = 0
    rw [S.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate, hx, map_zero,
      Finsupp.zero_apply]

variable (A) in
/-- **TR18-006 §5.5 Step 1, the `Ψ₇` `Q`-head vanishing.**

After Step 1's `z`-pivot absorption the whole `A₇` block (both the `Ψ₇a`
range vectors and the `Ψ₇b` kernel vectors) has zero basis-(26) coordinate at
every matched `Q` head target. This is the paper's `A₇ = {z_k + σ(p, u)}` read
in coordinates, and it is the `Ψ₇b` `Q`-head fact that equation (30) uses as
`Basis26.Source.a7Kernel_qHeadTarget_eq_zero`; that statement is false for a generic
`A` in the ambient coordinates before Step 1, and holds by construction here. -/
theorem Basis26.FourthRow.a7AmbientLift_step1Z_qHeadTarget_eq_zero
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : S.z7Submodule) (head : S.a7QHeadIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection S H)
            (Basis26.FourthRow.a7AmbientLift A S H z)))
      (S.a7QHeadTargetIndex H head) = 0 :=
  S.qHeadTarget_eq_zero_of_coreQProj_eq_zero A hnormal hUsup H _
    (Basis26.FourthRow.coreQProj_step1ZAmbientShear_a7AmbientLift A S H z) head

end

end Grassmann.Pseudorandom
