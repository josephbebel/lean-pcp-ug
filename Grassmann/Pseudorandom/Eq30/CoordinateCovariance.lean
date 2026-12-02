import Grassmann.Pseudorandom.Eq30.BasisCoordinates
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperStaticLive
import Grassmann.Pseudorandom.Theorem215.TermOneD1.CommonAmbientSplitRowFactor

/-!
# Change of coordinates between form (18) and basis (26)

Part of the proof of Theorem 2.15 in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). Form (18) is the §5.2
presentation `rowspan(M₁) = Span(v,p,u,y)`, `rowspan(M₂) = Span(v,q,w,z)`,
`rowspan(M₃) = Span(a, p₁+q₁, …, pₙ+qₙ, u, w)`, and `form18Basis` is the ambient basis indexed by
these named variables. The coefficients in `form18Basis` and those in basis (26) are two
coordinate systems on the sum of the four rowspaces. This file defines the change of
coordinates between them (`form18ToPaperCoordinateEquiv`, `form18ToBasis26CoordinateEquiv`),
shows that it carries the form-(18) rows (the matrices `M_s` in form-(18) coordinates) to the
rows `paperRows` in basis (26), and deduces that Fourier coefficients and the row factors of
(25) correspond under it (`MainTheorem.Eq30.paperRowFourierCoeff_eq_form18`,
`MainTheorem.Eq30.paperSplitRowFactor_eq_form18Factor`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The coordinate isomorphism sending a vector of the ambient `F₂^d` to its `form18Basis`
coefficients, with the form-(18) index renumbered by `Fin` via `termOneReprAmbientEquiv`. -/
noncomputable def Basis26.NormalForm.form18FinCoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ≃ₗ[F2]
      (Fin (Fintype.card data.form18BasisIndex) → F2) :=
  (data.form18Basis.repr.trans
    (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex)).trans
    (LinearEquiv.funCongrLeft F2 F2 (termOneReprAmbientEquiv data).symm)

/-- The change of coordinates from renumbered form-(18) coefficients to renumbered basis-(26)
coefficients: `form18FinCoordinateEquiv.symm` followed by `paperCoordinateEquiv`. -/
noncomputable def Basis26.NormalForm.form18ToPaperCoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin (Fintype.card data.form18BasisIndex) → F2) ≃ₗ[F2]
      (Fin data.paperDimension → F2) :=
  (data.form18FinCoordinateEquiv).symm.trans
    (data.paperCoordinateEquiv hnormal)

/-- The change of coordinates from renumbered form-(18) coefficients to basis-(26) coefficients
indexed by the static/live split. -/
noncomputable def Basis26.NormalForm.form18ToBasis26CoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin (Fintype.card data.form18BasisIndex) → F2) ≃ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  (data.form18ToPaperCoordinateEquiv hnormal).trans
    (LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm)

/-- A renumbered form-(18) coefficient vector, relabelled to the static/live index of
basis (26) through `form18ToBasis26Index`.

When `form18Basis = migratedForm18Basis`, that is, when `form18Basis` is basis (26) indexed by
the named variables of form (18), this relabelling is the change of coordinates
`form18ToBasis26CoordinateEquiv` (`form18ToBasis26CoordinateEquiv_apply`). -/
noncomputable def Basis26.NormalForm.basis26CoordinatesOfForm18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (coeff : Fin (Fintype.card data.form18BasisIndex) → F2) :
    data.source.simultaneousSplitIndex A → F2 :=
  fun coord =>
    coeff (termOneReprAmbientEquiv data (data.form18ToBasis26Index.symm coord))

/-- Under `hb : form18Basis = migratedForm18Basis`, the change of coordinates
`form18ToBasis26CoordinateEquiv` is the relabelling `basis26CoordinatesOfForm18`. -/
theorem Basis26.NormalForm.form18ToBasis26CoordinateEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (coeff : Fin (Fintype.card data.form18BasisIndex) → F2)
    (coord : data.source.simultaneousSplitIndex A) :
    data.form18ToBasis26CoordinateEquiv hnormal coeff coord =
      data.basis26CoordinatesOfForm18 coeff coord := by
  change
    data.form18ToPaperCoordinateEquiv hnormal coeff
        (data.paperSplit.symm coord) = _
  change
    data.paperCoordinateEquiv hnormal
        (data.form18FinCoordinateEquiv.symm coeff)
        (data.paperSplit.symm coord) = _
  have hpaper :
      data.paperCoordinateEquiv hnormal
          (data.form18FinCoordinateEquiv.symm coeff)
          (data.paperSplit.symm coord) =
        (data.basis26Basis hnormal).repr
          (data.form18FinCoordinateEquiv.symm coeff) coord := by
    change
      (LinearEquiv.funCongrLeft F2 F2
        (Fintype.equivFin (data.source.simultaneousSplitIndex A)).symm)
          ((Finsupp.linearEquivFunOnFinite F2 F2
            (data.source.simultaneousSplitIndex A))
              ((data.basis26Basis hnormal).repr
                (data.form18FinCoordinateEquiv.symm coeff)))
          ((Fintype.equivFin (data.source.simultaneousSplitIndex A)) coord) = _
    rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rw [Equiv.symm_apply_apply, Finsupp.linearEquivFunOnFinite_apply]
  calc
    data.paperCoordinateEquiv hnormal
        (data.form18FinCoordinateEquiv.symm coeff)
        (data.paperSplit.symm coord) =
      (data.basis26Basis hnormal).repr
        (data.form18FinCoordinateEquiv.symm coeff) coord := hpaper
    _ = _ := by
      -- Under `hb`, the basis-(26) coefficient at `coord` is the `form18Basis` coefficient at
      -- `form18ToBasis26Index.symm coord`, and `form18Basis.repr x` is `coeff` relabelled by
      -- `termOneReprAmbientEquiv`.
      have hcoeff :
          data.form18Basis.repr (data.form18FinCoordinateEquiv.symm coeff) =
            (Finsupp.linearEquivFunOnFinite F2 F2
              data.form18BasisIndex).symm
                (fun basisCoord =>
                  coeff (termOneReprAmbientEquiv data basisCoord)) := by
        apply (Finsupp.linearEquivFunOnFinite F2 F2
          data.form18BasisIndex).injective
        change
          (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex)
              (data.form18Basis.repr
                (data.form18FinCoordinateEquiv.symm coeff)) =
            fun basisCoord => coeff (termOneReprAmbientEquiv data basisCoord)
        unfold Basis26.NormalForm.form18FinCoordinateEquiv
        simp
        rfl
      have hstep :
          (data.basis26Basis hnormal).repr
              (data.form18FinCoordinateEquiv.symm coeff) coord =
            data.form18Basis.repr (data.form18FinCoordinateEquiv.symm coeff)
              (data.form18ToBasis26Index.symm coord) := by
        rw [hb, data.migratedForm18Basis_repr_apply, Equiv.apply_symm_apply]
        rfl
      rw [hstep, hcoeff]
      unfold Basis26.NormalForm.basis26CoordinatesOfForm18
      simp

/-- The dual action of `form18ToBasis26CoordinateEquiv` on a frequency is the dual action of
`form18ToPaperCoordinateEquiv` read at the renumbered position `paperSplit.symm coord` of each
static/live index `coord`. -/
theorem Basis26.NormalForm.dualFrequencyAction_form18ToBasis26
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin (Fintype.card data.form18BasisIndex) → V) :
    dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap frequency =
      fun coord =>
        dualFrequencyAction
          (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap frequency
          (data.paperSplit.symm coord) := by
  classical
  change dualFrequencyAction
      ((LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm).toLinearMap.comp
        (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap) frequency = _
  rw [← dualFrequencyAction_comp]
  funext coord
  unfold dualFrequencyAction
  rw [Finset.sum_eq_single (data.paperSplit.symm coord)]
  · change
      ((Pi.single (data.paperSplit.symm coord) (1 : F2) :
          Fin data.paperDimension → F2) (data.paperSplit.symm coord)) • _ = _
    rw [Pi.single_eq_same, one_smul]
  · intro other _ hne
    change
      ((Pi.single other (1 : F2) : Fin data.paperDimension → F2)
          (data.paperSplit.symm coord)) • _ = 0
    rw [Pi.single_eq_of_ne (Ne.symm hne), zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- `termOneCreprFin data s`, the `s`-th row in renumbered form-(18) coordinates, is the
normal-form row `data.HN.normalForm.C s` transported by `form18FinCoordinateEquiv`. -/
theorem Basis26.NormalForm.termOneCreprFin_eq_form18FinAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (s : Fin 4) :
    termOneCreprFin data s =
      FullRowRankMap.codomainLinEquivAction data.form18FinCoordinateEquiv
        (data.HN.normalForm.C s) := by
  rw [Basis26.NormalForm.form18FinCoordinateEquiv]
  rw [FullRowRankMap.codomainLinEquivAction_trans]
  rw [FullRowRankMap.codomainLinEquivAction_funCongrLeft]
  rfl

/-- Each row of `paperRows` is the corresponding row of `termOneCreprFin` transported by the
change of coordinates `form18ToPaperCoordinateEquiv`. -/
theorem Basis26.NormalForm.paperRows_eq_form18ToPaperAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) :
    data.paperRows hnormal s =
      FullRowRankMap.codomainLinEquivAction
        (data.form18ToPaperCoordinateEquiv hnormal) (termOneCreprFin data s) := by
  rw [data.termOneCreprFin_eq_form18FinAction]
  rw [← FullRowRankMap.codomainLinEquivAction_trans]
  unfold Basis26.NormalForm.form18ToPaperCoordinateEquiv
  change
    FullRowRankMap.codomainLinEquivAction (data.paperCoordinateEquiv hnormal)
        (data.HN.normalForm.C s) =
      FullRowRankMap.codomainLinEquivAction
        (data.form18FinCoordinateEquiv.trans
          (data.form18FinCoordinateEquiv.symm.trans
            (data.paperCoordinateEquiv hnormal)))
        (data.HN.normalForm.C s)
  apply congrArg (fun equiv =>
    FullRowRankMap.codomainLinEquivAction equiv (data.HN.normalForm.C s))
  ext x
  simp

/-- The Fourier coefficient of a row factor of (25) in basis-(26) coordinates, at the frequency
transported by the dual of `form18ToPaperCoordinateEquiv`, equals the Fourier coefficient of the
corresponding form-(18) row factor at the original frequency. The identity holds for every
frequency, before any restriction to the live coordinates as in Lemma 7.2. -/
theorem MainTheorem.Eq30.paperRowFourierCoeff_eq_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (frequency : Fin (Fintype.card data.form18BasisIndex) → V) :
    fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (data.paperRows hnormal) s)
        (dualFrequencyAction
          (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap frequency) =
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        frequency := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun paperVertex : HVertex (Fin data.paperDimension) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx
            (data.paperRows hnormal) s paperVertex *
          hCharacter B
            (dualFrequencyAction
              (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap frequency)
            paperVertex) =
      Probability.avg (fun paperVertex : HVertex (Fin data.paperDimension) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) s
            (tupleLinearMapAction
              (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap
              paperVertex) *
          hCharacter B frequency
            (tupleLinearMapAction
              (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap
              paperVertex)) := by
        apply Probability.avg_eq_of_const
        intro paperVertex
        rw [← hCharacter_tupleLinearMapAction]
        unfold CommonAmbient.Factor.commonAmbientFactor
        rw [data.paperRows_eq_form18ToPaperAction]
        rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]
    _ = Probability.avg
        (fun form18Vertex :
            HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) s form18Vertex *
            hCharacter B frequency form18Vertex) := by
        exact avg_tupleLinEquivAction
          (data.form18ToPaperCoordinateEquiv hnormal)
          (fun form18Vertex =>
            CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) s form18Vertex *
              hCharacter B frequency form18Vertex)

/-- The form-(18) vertex corresponding to a basis-(26) vertex given by its static part `static`
and live part `live`: assemble them through `paperSplit` and apply the tuple action of
`form18ToPaperCoordinateEquiv`. -/
noncomputable def MainTheorem.Eq30.form18VertexOfPaperAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  tupleLinearMapAction (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap
    (fun coord => Sum.elim static live (data.paperSplit coord))

/-- The row factor `paperSplitRowFactor` of (25) in basis-(26) coordinates, at static part
`static` and live part `live`, equals the form-(18) row factor
`termOneD1CommonAmbientSplitRowFactor` at the corresponding vertex
`form18VertexOfPaperAssignment`, split by `termOneReprSplit`. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_eq_form18Factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperSplitRowFactor data F (data.paperRows hnormal) s
        static live =
      termOneD1CommonAmbientSplitRowFactor data F s
        (fun coord =>
          MainTheorem.Eq30.form18VertexOfPaperAssignment data hnormal static live
            ((termOneReprSplit data).symm (Sum.inl coord)))
        (fun coord =>
          MainTheorem.Eq30.form18VertexOfPaperAssignment data hnormal static live
            ((termOneReprSplit data).symm (Sum.inr coord))) := by
  unfold MainTheorem.Eq30.paperSplitRowFactor
    termOneD1CommonAmbientSplitRowFactor
  unfold CommonAmbient.Factor.commonAmbientFactor
  rw [data.paperRows_eq_form18ToPaperAction]
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]
  apply congrArg (theorem213ZoomLevelTable F idx)
  apply congrArg (tupleLinearMapAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s))
  funext coord
  unfold MainTheorem.Eq30.form18VertexOfPaperAssignment
  generalize hsplit : termOneReprSplit data coord = split
  rcases split with staticCoord | liveCoord
  · have hcoord :
        coord = (termOneReprSplit data).symm (Sum.inl staticCoord) := by
      apply (termOneReprSplit data).injective
      rw [hsplit, (termOneReprSplit data).apply_symm_apply]
    rw [hcoord]
    rfl
  · have hcoord :
        coord = (termOneReprSplit data).symm (Sum.inr liveCoord) := by
      apply (termOneReprSplit data).injective
      rw [hsplit, (termOneReprSplit data).apply_symm_apply]
    rw [hcoord]
    rfl

end Grassmann.Pseudorandom
