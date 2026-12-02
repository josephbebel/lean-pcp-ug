import Grassmann.Pseudorandom.Basis26.AmbientIndexTransport
import Grassmann.Pseudorandom.Basis26.BlockTransport

/-!
# Reducing support for basis (26) on form-(18) indices to a containment of index sets

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

Taking `form18Basis := migratedForm18Basis` (basis (26) reindexed by the form-(18) variable
names) requires, for each row block,

```text
∀ x, ↑x.support ⊆ M_jBlock → ↑(Φ x).support ⊆ e '' M_jBlock      (j = 0,1,2)
```

with `Φ := fullBasis26SimultaneousOriginalCoordinateEquiv` and `e := form18ToBasis26Index`.

`Grassmann.Pseudorandom.Basis26.BlockTransport` proves the linear-algebra half of this for an
arbitrary block: all five factors of `Φ` preserve the block families, so

```text
↑x.support ⊆ b  →  ↑(Φ x).support ⊆ basis26SimultaneousBlockTransport b.
```

What remains is a statement about sets of indices, with no `Finsupp`, no basis and no geometry:

```text
σ '' (basis26SimultaneousBlockTransport b) ⊆ e '' b        (σ := simultaneousStaticLiveEquiv)
```

for `b = M1Block, M2Block, M3Block`. This file performs that reduction
(`migratedForm18Basis_repr_support_subset`): it takes the set containment as a hypothesis and
proves the basis-level support statement. The containments themselves are proved in the modules
under `Grassmann.Pseudorandom.Basis26.Slot`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The image `basis26SimultaneousBlockTransport b` of a set `b` of form-(18) indices under the
block transport of `Φ`, for the source data of a `Basis26.NormalForm`. -/
def Basis26.NormalForm.blockTransport (data : Basis26.NormalForm A)
    (b : Set data.form18BasisIndex) :
    Set (((data.source.sharedA2.fullA7SimultaneousCoefficientIndex
            data.source.finePartition ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))) :=
  data.source.sharedA2.basis26SimultaneousBlockTransport A
    data.source.finePartition b

/-- A form-(18) coefficient vector supported on `b` is sent by `Φ` to a vector supported on
`data.blockTransport b` (the five-factor law, for the data of the structure). -/
theorem Basis26.NormalForm.supportTransport_blockTransport
    (data : Basis26.NormalForm A) :
    Basis26.SupportTransport
      (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
        A data.hnormal data.hUsup data.source.finePartition)
      data.blockTransport :=
  data.source.sharedA2.supportTransport_fullBasis26SimultaneousOriginalCoordinateEquiv
    A data.hnormal data.hUsup data.source.finePartition

/-- Basis (26) reads a form-(18)-block-supported vector inside the transported
block, in the static/live naming. -/
theorem Basis26.NormalForm.basis26_repr_support_subset
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (b : Set data.form18BasisIndex)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ b) :
    ↑(data.basis26.repr y).support ⊆
      (data.source.simultaneousStaticLiveEquiv A) '' data.blockTransport b := by
  have hrepr :
      data.basis26.repr y =
        Finsupp.domLCongr (R := F2) (M := F2)
            (data.source.simultaneousStaticLiveEquiv A)
          (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
            A data.hnormal data.hUsup data.source.finePartition
            ((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
              y)) := rfl
  rw [hrepr]
  exact Basis26.supportTransport_domLCongr _ _ _
    (data.supportTransport_blockTransport _ b hy)

/-- The reduction: if the index sets satisfy

```text
σ '' (data.blockTransport b) ⊆ e '' b
```

(hypothesis `hT`), then `migratedForm18Basis` reads every `b`-supported form-(18) vector back
inside `b`. At `b = M1Block / M2Block / M3Block` this gives the counterparts of
`Basis26.firstCoeff_support_subset` and its `M₂`/`M₃` analogues for `migratedForm18Basis`. -/
theorem Basis26.NormalForm.migratedForm18Basis_repr_support_subset
    (data : Basis26.NormalForm A)
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (b : Set data.form18BasisIndex)
    (hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        y).support ⊆ b)
    (hT :
      (data.source.simultaneousStaticLiveEquiv A) '' data.blockTransport b ⊆
        data.form18ToBasis26Index '' b) :
    ↑(data.migratedForm18Basis.repr y).support ⊆ b := by
  classical
  intro j hj
  rw [Finset.mem_coe, Finsupp.mem_support_iff,
    Basis26.NormalForm.migratedForm18Basis_repr_apply] at hj
  have hmem :
      data.form18ToBasis26Index j ∈
        (data.source.simultaneousStaticLiveEquiv A) '' data.blockTransport b :=
    data.basis26_repr_support_subset y b hy
      (by simpa [Finsupp.mem_support_iff] using hj)
  obtain ⟨j', hj'b, hj'eq⟩ := hT hmem
  rwa [data.form18ToBasis26Index.injective hj'eq] at hj'b

end Grassmann.Pseudorandom
