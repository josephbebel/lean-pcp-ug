import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA7Coordinates
import Grassmann.Pseudorandom.Basis26.StaticLive

/-!
# The common-`v` axis is static in the simultaneous Step-2 coordinates

In the static/live decomposition of the simultaneous basis (26) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006, §5.5 and §7),
the common intersection coordinates `v` of the first row (the variables shared by `M₁` and `M₂`)
are static coordinates, held fixed in §7, so a common-`v` coordinate vector has zero component on
every live coordinate (the variables of the `K_s` Fourier expansion). "Simultaneous" means that
the change of matched basis of `p_{Δ₀}` made in Step 2 of §5.5 (to split
`A₇ = {z_k + σ(p,u) | k ∈ Ψ₇}` into `A₇a`, `A₇b`) is applied to `q_{Δ₀}` as well.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The common-`v` coordinate is a static coordinate of the simultaneous basis (26), so its
coordinate vector has zero component on every live coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_v_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inr c) = 0 := by
  let vFin := Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl v
  let staticV : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr vFin)))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) =
        Sum.inl staticV := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp

end Grassmann.Pseudorandom
