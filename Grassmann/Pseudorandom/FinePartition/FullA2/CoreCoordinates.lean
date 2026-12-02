import Grassmann.Pseudorandom.FinePartition.FullA2.Coordinates

/-!
# Core coordinates in the full Lemma A.2 split

The coordinate equivalence `FullA2Coordinates.fullVariableCoreThreeWayEquiv` splits the
form-(18) variables of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), into the core coordinates `v, p, u, q, w` and the three
blocks `a`, `y`, `z` on which Lemma A.2 of Appendix A acts (§5.3). This file shows that it sends
a vector supported on the core coordinates to itself, with zero component on all three
`a`, `y`, `z` blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- A vector supported on the form-(18) core coordinates is sent by
`fullVariableCoreThreeWayEquiv` to itself in the core component and to zero in the
`a, y, z` component. -/
theorem FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply_coreCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core)) x) =
      (x, 0) := by
  have hCore : Function.Injective
      (fun core : NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A =>
        (Sum.inr (Sum.inl core) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)) := by
    intro a b h
    simpa using h
  change
    (let splitFull := Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core)) x)
     let splitCoreTail := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitFull.2
     let splitTail := Finsupp.sumFinsuppLEquivProdFinsupp F2 splitCoreTail.2
     (splitCoreTail.1, ((splitFull.1, splitTail.1), splitTail.2))) = _
  simp only [Prod.mk.injEq]
  constructor
  · ext j
    simp [Finsupp.mapDomain_apply_of_injective hCore]
  · apply Prod.ext
    · apply Prod.ext
      · ext j
        simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨core, h⟩
        simp at h
      · ext j
        simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
          Finsupp.snd_sumFinsuppLEquivProdFinsupp]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨core, h⟩
        simp at h
    · ext j
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨core, h⟩
      simp at h

end Grassmann.Pseudorandom
