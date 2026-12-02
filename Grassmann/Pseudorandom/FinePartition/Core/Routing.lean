import Grassmann.Pseudorandom.FinePartition.DeltaOmegaRouting

/-!
# Assigning the indices of the reduced cores to the blocks of equation (26)

Index-level assignment of the §5.2 reduced cores of Khot–Minzer–Safra (ECCC TR18-006) to the
named blocks of equation (26). The mixed `(p+q)` summand of each core goes to a coarse `Δ ⊕ Ω`
split obtained from the §5.4 product presentation, the pure-left `u` summand of the third core
to `Γ ⊕ Γ̄`, the pure-right summand to the block `w` shared by both cores, and the intersection
`A ⊓ B` summand of the second core to `v`. The theorems assert only that block sizes and index
equivalences of this shape exist; the assignment described is the one their proofs construct.
The fine refinement of `Δ ⊕ Ω` is the subject of
`FinePartition.DeltaOmegaRouting` and `FinePartition.Wiring.GeneralFineDeltaOmegaRouting`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Fourier.NormalForm

noncomputable section

universe u

/--
The §5.2 pure-left split `u → Γ ⊕ Γ̄` at the quotient ambient space (Lemma 5.4 of the paper,
block A₁₂), taken against the subspace `N = ⊥`: there are `gamma`, `gammaBar` and an equivalence
between the basis index of the pure-left coordinates and `Fin gamma ⊕ Fin gammaBar`.

Lemma 5.4 splits the pure-left `u` block into the A₁₂ pivots `u_Γ` (whose completion
`u_i + σ(v,w)` is a new row-space generator) and the remaining `u_{Γ̄} = u ∩ Span(v,w)`, already
contained in `Span(v,w)` (the A₁₃ kernel).

Here the pure-left coordinate lives in `quotientByInfThirdPairCoordinates`, whose ambient space
`quotientByInfPairAmbient` is built over `A.map (A⊓B).mkQ` and `B.map (A⊓B).mkQ`, so `v = A⊓B`
is quotiented out. Hence `Span(v,w) = Span(w)` here, and `w = productPureRight` lies in the right
coordinate axis while `u = productPureLeft` lies in the left axis; the two axes are disjoint
(`disjoint_quotientByInfFirstImage_second`). So `u ∩ Span(v,w) = u ∩ Span(w) = ⊥`, which is why
the split is taken against `N = ⊥` (via `FourCorrelation.Lemma54.exists_pureLeftGammaSplit`).

A nonzero `Γ̄` appears only in the form-(18) ambient space before the quotient, where `v` is
still present; that split is made at the level of basis (26) with the same
`pureLeftGammaSplitEquiv` construction and the subspace `N` coming from `v,w`. -/
theorem FinePartition.exists_pureLeftGammaSplit
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A B C : Submodule K E) :
    ∃ gamma gammaBar : ℕ,
      Nonempty
        (Module.Basis.ofVectorSpaceIndex K
            (productPureLeftCoord (quotientByInfThirdPairCoordinates
              (NormalForm.FirstThree.firstInteractiveCore A B C)
              (NormalForm.FirstThree.secondInteractiveCore A B C) C)) ≃
          (Fin gamma ⊕ Fin gammaBar)) := by
  obtain ⟨gamma, gammaBar, _, _, hsplit⟩ :=
    FourCorrelation.Lemma54.exists_pureLeftGammaSplit
      (W := productPureLeftCoord (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.secondInteractiveCore A B C) C))
      (N := ⊥)
  exact ⟨gamma, gammaBar, hsplit⟩

/--
§5.2 assignment for the third reduced core (the paper's `M₃` core `p+q, u`): there are block
sizes `δ, ω, gamma, gammaBar, w` and an equivalence of `NormalForm.FirstThree.ThirdCoreForm18Index
A B C` with `(Fin δ ⊕ Fin ω) ⊕ ((Fin gamma ⊕ Fin gammaBar) ⊕ Fin w)`. The statement asserts only
this existence; the equivalence constructed in the proof sends

* the mixed `(p+q)` part to the coarse `Δ ⊕ Ω` (the §5.4 split);
* the pure-left `u` part to `Γ ⊕ Γ̄`, by `FinePartition.exists_pureLeftGammaSplit`;
* the pure-right part to the block `w` (`productPureRightCoord`), the same `w` that the second
  core (`M₂`) carries. -/
theorem FinePartition.exists_thirdCoreRouting
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A B C : Submodule K E) :
    ∃ (δ ω gamma gammaBar w : ℕ),
      Nonempty
        (NormalForm.FirstThree.ThirdCoreForm18Index A B C ≃
          ((Fin δ ⊕ Fin ω) ⊕ ((Fin gamma ⊕ Fin gammaBar) ⊕ Fin w))) := by
  classical
  set Acore := NormalForm.FirstThree.firstInteractiveCore A B C with hAcore
  set Bcore := NormalForm.FirstThree.secondInteractiveCore A B C with hBcore
  set M := ThreeRowNormalForm.mixedComplement Acore Bcore C with hM
  have hdis :
      Disjoint M (LinearMap.range (LinearMap.inr K
        (↑(quotientByInfFirstImage Acore Bcore))
          (↑(quotientByInfSecondImage Acore Bcore)))) :=
    (ThreeRowNormalForm.mixedComplement_spec Acore Bcore C).2.2.2.2
  -- Mixed `(p+q)` summand → coarse `Δ ⊕ Ω` via the §5.4 product presentation.
  have e : (productFstRange M) ≃ₗ[K] ↑M := (productFstRangeEquiv M hdis).symm
  obtain ⟨δ, ω, ⟨split⟩⟩ :=
    NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation
      (M := ↥(productFstRange M)) (W' := M) e
  have hmix :
      Module.Basis.ofVectorSpaceIndex K (productFstRange M) ≃ (Fin δ ⊕ Fin ω) :=
    (Fintype.equivFinOfCardEq
      (by rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K (productFstRange M))])).trans
      split
  -- Pure-left `u` index → `Γ ⊕ Γ̄` by the Lemma 5.4 A₁₂ split.
  obtain ⟨gamma, gammaBar, ⟨uSplit⟩⟩ :=
    FinePartition.exists_pureLeftGammaSplit A B C
  refine ⟨δ, ω, gamma, gammaBar,
    Fintype.card
      (Module.Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates Acore Bcore C))),
    ⟨?_⟩⟩
  -- `ThirdCore = mixed ⊕ (pureLeft ⊕ pureRight)`; send pureLeft → `Γ ⊕ Γ̄`
  -- (the A₁₂ split) and pureRight → the shared `w`.
  refine (Equiv.sumCongr hmix
    (Equiv.sumCongr uSplit (Fintype.equivFin _)))

/--
§5.2 assignment for the second reduced core (the paper's `M₂` core `v, q, w`): there are block
sizes `v, δ, ω, w` and an equivalence of `NormalForm.FirstThree.SecondCoreForm18Index A B C`
with `Fin v ⊕ ((Fin δ ⊕ Fin ω) ⊕ Fin w)`. The statement asserts only this existence; the
equivalence constructed in the proof sends the intersection `A ⊓ B` part to `v`, the mixed `q`
part to the coarse `Δ ⊕ Ω` (the §5.4 split of the same mixed complement as for the third core),
and the pure-right part to the `w` block (the paper's `M₂` row
carries `w` where `M₃` carries `u_Γ̄`).
-/
theorem FinePartition.exists_secondCoreRouting
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A B C : Submodule K E) :
    ∃ (v δ ω w : ℕ),
      Nonempty
        (NormalForm.FirstThree.SecondCoreForm18Index A B C ≃
          (Fin v ⊕ ((Fin δ ⊕ Fin ω) ⊕ Fin w))) := by
  classical
  set Acore := NormalForm.FirstThree.firstInteractiveCore A B C with hAcore
  set Bcore := NormalForm.FirstThree.secondInteractiveCore A B C with hBcore
  set M := ThreeRowNormalForm.mixedComplement Acore Bcore C with hM
  have hdis :
      Disjoint M (LinearMap.range (LinearMap.inr K
        (↑(quotientByInfFirstImage Acore Bcore))
          (↑(quotientByInfSecondImage Acore Bcore)))) :=
    (ThreeRowNormalForm.mixedComplement_spec Acore Bcore C).2.2.2.2
  have e : (productFstRange M) ≃ₗ[K] ↑M := (productFstRangeEquiv M hdis).symm
  obtain ⟨δ, ω, ⟨split⟩⟩ :=
    NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation
      (M := ↥(productFstRange M)) (W' := M) e
  have hmix :
      Module.Basis.ofVectorSpaceIndex K (productFstRange M) ≃ (Fin δ ⊕ Fin ω) :=
    (Fintype.equivFinOfCardEq
      (by rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K (productFstRange M))])).trans
      split
  refine ⟨Fintype.card (Module.Basis.ofVectorSpaceIndex K ↥(Acore ⊓ Bcore)), δ, ω,
    Fintype.card
      (Module.Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates Acore Bcore C))),
    ⟨?_⟩⟩
  -- `SecondCore = (Acore ⊓ Bcore) ⊕ (mixed ⊕ pureRight)`.
  refine (Equiv.sumCongr (Fintype.equivFin _)
    (Equiv.sumCongr hmix (Fintype.equivFin _)))

/--
§5.2 assignments for both reduced cores with one shared mixed `Δ ⊕ Ω` split: there are
`δ, ω, gamma, gammaBar, v, w` such that the third core index is equivalent to
`(Fin δ ⊕ Fin ω) ⊕ ((Fin gamma ⊕ Fin gammaBar) ⊕ Fin w)` and the second core index to
`Fin v ⊕ ((Fin δ ⊕ Fin ω) ⊕ Fin w)`, with the same `δ, ω, w` in both.

In the equivalences constructed in the proof, both cores send their common mixed `(p+q)` complement through one §5.4 `Δ ⊕ Ω` split, so the
named blocks `Δ₀'/.../Ω₂` agree across the two rows (equations (26) and (29)):

* the third core sends pure-left `u` to `Γ ⊕ Γ̄` (a split of `productPureLeftCoord`) and
  pure-right to the shared block `w`;
* the second core sends the intersection `A ⊓ B` to `v` and the same pure-right summand to the
  same block `w`.

The fine refinement of `(δ, ω)` into the six named Δ/Ω blocks is described by
`FinePartition.DeltaOmegaRouting` and `FinePartition.Wiring.GeneralFineDeltaOmegaRouting`.
-/
theorem FinePartition.exists_coreRoutings
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A B C : Submodule K E) :
    ∃ (δ ω gamma gammaBar v w : ℕ),
      Nonempty
          (NormalForm.FirstThree.ThirdCoreForm18Index A B C ≃
            ((Fin δ ⊕ Fin ω) ⊕ ((Fin gamma ⊕ Fin gammaBar) ⊕ Fin w))) ∧
        Nonempty
          (NormalForm.FirstThree.SecondCoreForm18Index A B C ≃
            (Fin v ⊕ ((Fin δ ⊕ Fin ω) ⊕ Fin w))) := by
  classical
  set Acore := NormalForm.FirstThree.firstInteractiveCore A B C with hAcore
  set Bcore := NormalForm.FirstThree.secondInteractiveCore A B C with hBcore
  set M := ThreeRowNormalForm.mixedComplement Acore Bcore C with hM
  have hdis :
      Disjoint M (LinearMap.range (LinearMap.inr K
        (↑(quotientByInfFirstImage Acore Bcore))
          (↑(quotientByInfSecondImage Acore Bcore)))) :=
    (ThreeRowNormalForm.mixedComplement_spec Acore Bcore C).2.2.2.2
  have e : (productFstRange M) ≃ₗ[K] ↑M := (productFstRangeEquiv M hdis).symm
  obtain ⟨δ, ω, ⟨split⟩⟩ :=
    NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation
      (M := ↥(productFstRange M)) (W' := M) e
  -- The mixed `Δ ⊕ Ω` relabelling shared by both cores.
  have hmix :
      Module.Basis.ofVectorSpaceIndex K (productFstRange M) ≃ (Fin δ ⊕ Fin ω) :=
    (Fintype.equivFinOfCardEq
      (by rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K (productFstRange M))])).trans
      split
  -- The pure-left A₁₂ split `u ≃ Γ ⊕ Γ̄`, the same split used by
  -- `exists_thirdCoreRouting`.
  obtain ⟨gamma, gammaBar, ⟨uSplit⟩⟩ :=
    FinePartition.exists_pureLeftGammaSplit A B C
  -- `gamma/gammaBar :=` the A₁₂ split, `w := |pureRight|` shared by both rows,
  -- `v := |A ⊓ B|`.
  refine ⟨δ, ω, gamma, gammaBar,
    Fintype.card (Module.Basis.ofVectorSpaceIndex K ↥(Acore ⊓ Bcore)),
    Fintype.card
      (Module.Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates Acore Bcore C))),
    ⟨?_⟩, ⟨?_⟩⟩
  · -- `ThirdCore = mixed ⊕ ((pureLeft → Γ ⊕ Γ̄) ⊕ (pureRight → shared w))`.
    exact (Equiv.sumCongr hmix
      (Equiv.sumCongr uSplit (Fintype.equivFin _)))
  · -- `SecondCore = (Acore ⊓ Bcore = v) ⊕ (mixed ⊕ (pureRight → shared w))`.
    exact (Equiv.sumCongr (Fintype.equivFin _)
      (Equiv.sumCongr hmix (Fintype.equivFin _)))

end

end Grassmann.Pseudorandom
