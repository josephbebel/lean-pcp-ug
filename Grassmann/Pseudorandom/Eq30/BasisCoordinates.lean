import Grassmann.Pseudorandom.Basis26.NormalForm
import Grassmann.Pseudorandom.Basis26.AmbientIndexTransport
import Grassmann.Pseudorandom.Theorem215.CommonAmbientCorrelation

/-!
# The four rows of equation (25) in basis (26)

Part of the proof of Theorem 2.15 in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). Section 5 produces a basis (26)
of the sum of the four rowspaces, indexed by `simultaneousStaticIndex ⊕ simultaneousLiveIndex`.
The live coordinates are the variables of the `K` parts of the split before equation (27), on
which the restrictions `λ_s` are Fourier-expanded; the static coordinates are the others (the
`J` parts, held fixed). As in the paper's "row `s`", a *row* here is one of the four matrices
`M₁, …, M₄` (`data.HN.normalForm.C s` for `s : Fin 4`, so `s = 0` is `M₁`), not a row vector.

This file expresses the four normal-form rows in basis (26) (`paperRows`), reads off their live
coordinates (`paperRows_live_apply`), and proves that the four-wise correlation (25) is unchanged
by this change of basis (`MainTheorem.Eq30.commonAmbientCorrelation_eq_paperRows`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The number of vectors in basis (26); it equals the dimension of the sum of the four
rowspaces. -/
def Basis26.NormalForm.paperDimension
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : ℕ :=
  Fintype.card (data.source.simultaneousSplitIndex A)

/-- The coordinate isomorphism sending a vector of the sum of the four rowspaces to its
coefficients in basis (26), with the static/live index renumbered by `Fin`. -/
noncomputable def Basis26.NormalForm.paperCoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ≃ₗ[F2]
      (Fin data.paperDimension → F2) :=
  ((data.basis26Basis hnormal).repr.trans
    (Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A))).trans
    (LinearEquiv.funCongrLeft F2 F2
      (Fintype.equivFin (data.source.simultaneousSplitIndex A)).symm)

/-- A matrix `C` with values in the ambient `F₂^d` (such as one of the rows `M_s`), with its
values expressed in the coordinates of basis (26). -/
noncomputable def Basis26.NormalForm.paperRow
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
    FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
  FullRowRankMap.codomainLinEquivAction (data.paperCoordinateEquiv hnormal) C

/-- Transporting a row to paper coordinates maps its rowspace by the same
coordinate equivalence. -/
theorem Basis26.NormalForm.paperRow_rowSpace
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
    (data.paperRow hnormal C).rowSpace =
      C.rowSpace.map (data.paperCoordinateEquiv hnormal).toLinearMap := by
  unfold Basis26.NormalForm.paperRow
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) c, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩

/-- The four normal-form rows expressed in basis (26), with the basis index renumbered by
`Fin` as `commonAmbientCorrelation` requires. -/
noncomputable def Basis26.NormalForm.paperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
  fun s => data.paperRow hnormal (data.HN.normalForm.C s)

/-- The renumbering `Fin paperDimension ≃ static ⊕ live` used by `paperRows`, sending each
coordinate back to its static or live index in basis (26). -/
def Basis26.NormalForm.paperSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Fin data.paperDimension ≃
      data.source.simultaneousStaticIndex A ⊕ data.source.simultaneousLiveIndex :=
  (Fintype.equivFin (data.source.simultaneousSplitIndex A)).symm

/-- The live coordinates of a row expressed in the renumbered coordinates of basis (26). -/
def Basis26.NormalForm.paperLiveMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    (Fin idx.1 → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2) :=
  (LinearMap.funLeft F2 F2
    (fun live => data.paperSplit.symm (Sum.inr live))).comp
      ((C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))

/-- The live coordinates of a row, read from its basis-(26) representation directly, without
the `Fin` renumbering. -/
noncomputable def Basis26.NormalForm.physicalLiveMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
    (Fin idx.1 → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2) :=
  (data.source.basis26LiveCoordinateMap A hnormal data.hUsup).comp
    ((C : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin idx.1 → F2) →ₗ[F2]
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))

/-- At the position of a static or live index `coord`, the renumbered coordinates
`paperCoordinateEquiv z` hold the basis-(26) coefficient `(basis26Basis hnormal).repr z coord`.

This describes the static and the live coordinates at once; it is used where both are transported
together, in `Grassmann.Pseudorandom.Eq30.Final.PrivateReadout` and
`Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`. -/
theorem Basis26.NormalForm.paperCoordinateEquiv_apply_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (z : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (coord : data.source.simultaneousSplitIndex A) :
    data.paperCoordinateEquiv hnormal z
        ((data.paperSplit).symm coord) =
      (data.basis26Basis hnormal).repr z coord := by
  change
    (LinearEquiv.funCongrLeft F2 F2
      (Fintype.equivFin (data.source.simultaneousSplitIndex A)).symm)
        ((Finsupp.linearEquivFunOnFinite F2 F2
          (data.source.simultaneousSplitIndex A))
            ((data.basis26Basis hnormal).repr z))
        ((Fintype.equivFin (data.source.simultaneousSplitIndex A))
          coord) =
      (data.basis26Basis hnormal).repr z coord
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [Equiv.symm_apply_apply, Finsupp.linearEquivFunOnFinite_apply]

/-- Under `hb`, which says that `form18Basis` is basis (26) indexed by the named variables of
form (18), each coordinate of a row of `paperRows` is the `form18Basis` coefficient of the row's
coefficient map at the corresponding form-(18) index `form18ToBasis26Index.symm coord`.

The coordinate change here is the index transport `form18ToBasis26Index`, not
`fullBasis26SimultaneousOriginalCoordinateEquiv`, which applies to the ambient representation.
-/
theorem Basis26.NormalForm.paperRows_apply_eq_form18Transform
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (s : Fin 4) (frequency : Fin idx.1 → F2)
    (coord : data.source.simultaneousSplitIndex A) :
    MainTheorem.Boundary.commonAmbientCoeffMap (data.paperRows hnormal) s
        frequency (data.paperSplit.symm coord) =
      data.form18Basis.repr (data.HN.coeffMap s frequency)
        (data.form18ToBasis26Index.symm coord) := by
  change data.paperCoordinateEquiv hnormal (data.HN.coeffMap s frequency)
      (data.paperSplit.symm coord) = _
  rw [data.paperCoordinateEquiv_apply_split hnormal, hb,
    data.migratedForm18Basis_repr_apply, Equiv.apply_symm_apply]
  rfl

/-- `physicalLiveMap` evaluates the basis-(26) representation of the row at the live coordinate
`Sum.inr live`. -/
theorem Basis26.NormalForm.physicalLiveMap_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (x : Fin idx.1 → F2) (live : data.source.simultaneousLiveIndex) :
    data.physicalLiveMap hnormal C x live =
      (data.basis26Basis hnormal).repr
        ((C : (Fin idx.1 → F2) →ₗ[F2]
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) x) (Sum.inr live) := by
  unfold Basis26.NormalForm.physicalLiveMap
    Basis26.Source.basis26LiveCoordinateMap
  simp only [LinearMap.comp_apply, Finsupp.lcomapDomain_apply]
  rfl

/-- The live coordinates of a row transported by `paperRow` agree with those read directly from
basis (26) (`physicalLiveMap`). -/
theorem Basis26.NormalForm.paperLiveMap_paperRow_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (x : Fin idx.1 → F2) (live : data.source.simultaneousLiveIndex) :
    data.paperLiveMap (data.paperRow hnormal C) x live =
      data.physicalLiveMap hnormal C x live := by
  unfold Basis26.NormalForm.paperLiveMap
    Basis26.NormalForm.paperRow
  simp only [FullRowRankMap.coe_codomainLinEquivAction, LinearMap.comp_apply]
  rw [LinearMap.funLeft_apply]
  exact (data.paperCoordinateEquiv_apply_split hnormal
    ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) x)
      (Sum.inr live)).trans
    (data.physicalLiveMap_apply hnormal C x live).symm

/-- The live coordinates of the `s`-th row of `paperRows` are given by
`basis26LiveCoordinateMap` applied to the row's coefficient map. -/
theorem Basis26.NormalForm.paperRows_live_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) (x : Fin idx.1 → F2)
    (live : data.source.simultaneousLiveIndex) :
    MainTheorem.Boundary.commonAmbientCoeffMap (data.paperRows hnormal) s x
          ((data.paperSplit).symm (Sum.inr live)) =
      data.source.basis26LiveCoordinateMap A hnormal data.hUsup
        (data.HN.coeffMap s x) live := by
  change data.paperLiveMap
      (data.paperRow hnormal (data.HN.normalForm.C s)) x live =
    data.physicalLiveMap hnormal (data.HN.normalForm.C s) x live
  exact data.paperLiveMap_paperRow_apply hnormal
    (data.HN.normalForm.C s) x live

/-- The four-wise correlation (25), `commonAmbientCorrelation`, of `F` along the four normal-form
rows `data.HN.normalForm.C` in the ambient `F₂^d`. -/
noncomputable def MainTheorem.Eq30.normalFormCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  MainTheorem.Boundary.commonAmbientCorrelation
    (d := FullRowRankMap.fourRowSpaceDim A) F idx data.HN.normalForm.C

/-- The four-wise correlation (25) after expressing every row in basis (26). -/
noncomputable def MainTheorem.Eq30.basis26Correlation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) : ℝ :=
  MainTheorem.Boundary.commonAmbientCorrelation
    (d := data.paperDimension) F idx (data.paperRows hnormal)

/-- A simultaneous linear change of ambient coordinates preserves the
four-factor common-ambient correlation. -/
theorem MainTheorem.Eq30.commonAmbientCorrelation_eq_codomainLinEquivAction
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (E : (Fin d → F2) ≃ₗ[F2] (Fin d' → F2)) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      MainTheorem.Boundary.commonAmbientCorrelation F idx
        (fun s => FullRowRankMap.codomainLinEquivAction E (C s)) := by
  unfold MainTheorem.Boundary.commonAmbientCorrelation
    CommonAmbient.Factor.commonAmbientFactor
  rw [← avg_tupleLinEquivAction E
    (fun y : HVertex (Fin d) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y))]
  apply Probability.avg_eq_of_const
  intro y
  apply Finset.prod_congr rfl
  intro s _
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]

/-- The common-ambient four-correlation is unchanged when all four rows are
expressed in the simultaneous paper basis (26). -/
theorem MainTheorem.Eq30.commonAmbientCorrelation_eq_paperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.normalFormCorrelation
        (l := l) (idx := idx) (A := A) (V := V) data F =
      MainTheorem.Eq30.basis26Correlation
        (l := l) (idx := idx) (A := A) (V := V) data hnormal F := by
  unfold MainTheorem.Eq30.normalFormCorrelation MainTheorem.Eq30.basis26Correlation
  exact MainTheorem.Eq30.commonAmbientCorrelation_eq_codomainLinEquivAction
    F idx data.HN.normalForm.C (data.paperCoordinateEquiv hnormal)

end Grassmann.Pseudorandom
