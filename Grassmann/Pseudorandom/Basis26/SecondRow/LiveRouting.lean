import Grassmann.Pseudorandom.Basis26.SecondRow.QLive
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Axis

/-!
# Live coordinates of the second row of basis (26)

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*), §5.5 and §7. After the A₇ change (Step 2 of §5.5: the graph shear along the map
`z_{Ψ₇} → p_{Δ₀}`, repeated simultaneously on `q_{Δ₀}`), every `q`-head coordinate (a matched `q`
coordinate on `Δ₀'`, `Δ₀''`, `Δ₁`, `Δ_{[2:m]}`, `Ω₁` or `Ω₂`) and every `z` coordinate of the second
row `M₂` is either a static coordinate or lands in one of the seven blocks of
`K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`, the variables of `λ₂` in (29) (three `q`
blocks, four `z` blocks). Consequently a vector supported on these coordinates has zero *live*
coefficient (coefficient on a `K_s` variable) outside the image of `eq29ClearedK2Target`.
These are the finite coordinate computations behind the range description of the second row.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every `z` coordinate after the A₇ change is sent either to a static coordinate or to one of
the four `z` blocks of `K₂`. -/
theorem Basis26.Source.zTarget_static_or_K2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition) :
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition z))) =
        Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
          source.sharedA2.n5 source.a7Rank source.a7ComplementCount
          source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition z))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k) := by
  rcases z with (((z1 | z3) | z5) | (z0 | z7b))
  · exact Or.inr ⟨eq29ClearedK2_Z1 z1, rfl⟩
  · exact Or.inr ⟨eq29ClearedK2_Z3 z3, rfl⟩
  · exact Or.inr ⟨eq29ClearedK2_Z5 z5, rfl⟩
  · exact Or.inr ⟨eq29ClearedK2_Z0 z0, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- Every `q`-head coordinate after the A₇ change is sent either to a static coordinate or to
one of the three `q` blocks of `K₂`. -/
theorem Basis26.Source.qTarget_static_or_K2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition) :
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition q))) =
        Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
          source.sharedA2.n5 source.a7Rank source.a7ComplementCount
          source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7QHeadTargetIndex source.finePartition q))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k) := by
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition q)) =
        source.simultaneousOriginalQIndex A (Sum.inl q) := by
    rcases q with delta0 | nonDelta <;> rfl
  rw [hindex]
  exact source.simultaneousStaticLiveEquiv_apply_q_source_case A (Sum.inl q)

/-- A vector supported on the `z` coordinates after the A₇ change has zero live coefficient away
from the four `z` blocks of `K₂`. -/
theorem Basis26.Source.zCoordinates_zero_off_K2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition →₀ F2)
    (c : source.simultaneousLiveIndex)
    (hc : ∀ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
        source.sharedA2.n5 source.a7Rank source.a7ComplementCount
        source.delta1Count,
      eq29ClearedK2Target
        (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
        (phi6 := source.sharedA2.n6) k ≠ c) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition j))) z)
        (Sum.inr c) = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j a z hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [ih, add_zero]
      rcases source.zTarget_static_or_K2 A j with ⟨stat, hstat⟩ | ⟨k, hk⟩
      · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hstat]
        simp
      · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hk]
        simp [hc k]

/-- A vector supported on the `q`-head coordinates after the A₇ change has zero live coefficient
away from the three `q` blocks of `K₂`. -/
theorem Basis26.Source.qCoordinates_zero_off_K2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (c : source.simultaneousLiveIndex)
    (hc : ∀ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
        source.sharedA2.n5 source.a7Rank source.a7ComplementCount
        source.delta1Count,
      eq29ClearedK2Target
        (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
        (phi6 := source.sharedA2.n6) k ≠ c) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inr c) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [ih, add_zero]
      rcases source.qTarget_static_or_K2 A j with ⟨stat, hstat⟩ | ⟨k, hk⟩
      · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hstat]
        simp
      · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hk]
        simp [hc k]

end Grassmann.Pseudorandom
