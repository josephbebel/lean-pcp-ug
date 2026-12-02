import Grassmann.Pseudorandom.Basis26.Genuine.LiveReadout
import Grassmann.Pseudorandom.Basis26.FirstRow.Display

/-!
# Form-(18) versus basis-(26) live readout of `M₁`'s first row

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A). The *live* coordinates are the `K_s` variables of the §7 split, on
which the factors `λ_s` are Fourier-expanded; the *static* ones are the rest.

`Grassmann.Pseudorandom.Basis26.Genuine.LiveReadout` defines the basis-(26) live readouts
`m1GenuineLiveCoeffMap` / `m1GenuineK1SourceMap`; the form-(18) ones are `m1LiveCoeffMap` /
`m1K1SourceMap`. This file states their relationship under
`hb : data.form18Basis = NormalForm.ambientBasis …`:

* `m1K1SourceMap_apply`: the form-(18) readout is the form-(18) coordinate representation
  evaluated at a permuted index `blockSplitEquiv.symm (Sum.inr ·)`;
* `m1GenuineLiveCoeffMap_apply` / `m1GenuineK1SourceMap_apply`: the basis-(26) readout is the
  form-(18) representation transformed by the linear coordinate change
  `basis26CoordinateChange` and then evaluated at the corresponding basis-(26) index.

`basis26CoordinateChange` is `fullBasis26SimultaneousOriginalCoordinateEquiv` (the coordinate
change of Lemma A.2, Lemma A.3 and the `A₇` split of §5.5 Step 2, in particular
`a7PHeadCoordinateEquiv` on the axis `CoreP` of the matched `p` variables) followed by the
semantic static/live reindex. It is an invertible `≃ₗ[F2]` that is not a permutation of
coordinates, so the two readouts agree only if that coordinate change is the index permutation
`blockSplitEquiv`, which is false in general (`Basis26.Source.privateK1Basis_eq_pAxisVector`
exhibits a basis-(26) `K1` atom as a nontrivial `a7PHeadCoordinateEquiv.symm` combination of
form-(18) `p`-axis vectors). Replacing the form-(18) maps by the basis-(26) ones therefore
changes the maps, not just their names.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The form-(18)-to-basis-(26) coordinate change on the ambient representation: the Lemma A.2,
Lemma A.3 and `A₇` coefficient change followed by the semantic static/live reindex. This is the
composite appearing in `Basis26.Source.basis26StaticLiveOriginalAmbientBasis_repr`. -/
noncomputable def Basis26.NormalForm.basis26CoordinateChange
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.form18BasisIndex →₀ F2) ≃ₗ[F2]
      (data.source.simultaneousSplitIndex A →₀ F2) :=
  (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
      A data.hnormal data.hUsup data.source.finePartition).trans
    (data.source.simultaneousStaticLiveCoordinateEquiv A)

/-- The form-(18) `K1` readout `m1K1SourceMap` is a permuted coordinate of the form-(18)
representation (a definitional restatement, for comparison with the basis-(26) statement
below). -/
theorem Basis26.NormalForm.m1K1SourceMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (T : Fin i → F2)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    data.m1K1SourceMap T k =
      data.reprCoeffMap 0 T
        (data.blockSplitEquiv.symm (Sum.inr
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) k))) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype
    A data.U
  rfl

/-- The basis-(26) live readout is the form-(18) representation composed with the coordinate
change `basis26CoordinateChange`: it reads a coordinate of the transformed representation, not a
permuted form-(18) coordinate. -/
theorem Basis26.NormalForm.m1GenuineLiveCoeffMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis =
      NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup)
    (T : Fin i → F2) (c : data.source.simultaneousLiveIndex) :
    data.m1GenuineLiveCoeffMap T c =
      data.basis26CoordinateChange (data.reprCoeffMap 0 T) (Sum.inr c) := by
  classical
  have hrepr :
      data.reprCoeffMap 0 T =
        (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
          (data.HN.coeffMap 0 T) := by
    rw [Basis26.NormalForm.reprCoeffMap, LinearMap.comp_apply, hb]
    rfl
  rw [Basis26.NormalForm.basis26CoordinateChange, hrepr]
  show (data.source.basis26LiveCoordinateMap A data.hnormal data.hUsup)
      (data.HN.coeffMap 0 T) c = _
  rw [Basis26.Source.basis26LiveCoordinateMap]
  show (data.source.basis26StaticLiveOriginalAmbientBasis
      A data.hnormal data.hUsup).repr (data.HN.coeffMap 0 T) (Sum.inr c) = _
  rw [Basis26.Source.basis26StaticLiveOriginalAmbientBasis_repr
    A data.hnormal data.hUsup]
  rfl

/-- The `K1` specialization of `m1GenuineLiveCoeffMap_apply`. -/
theorem Basis26.NormalForm.m1GenuineK1SourceMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb : data.form18Basis =
      NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup)
    (T : Fin i → F2)
    (k : Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) :
    data.m1GenuineK1SourceMap T k =
      data.basis26CoordinateChange (data.reprCoeffMap 0 T)
        (Sum.inr (eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
          (sigma4 := data.source.sharedA2.n4) k)) := by
  classical
  rw [Basis26.NormalForm.m1GenuineK1SourceMap, LinearMap.comp_apply,
    LinearMap.funLeft_apply]
  exact data.m1GenuineLiveCoeffMap_apply hb T _

end Grassmann.Pseudorandom
