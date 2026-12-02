import Grassmann.Pseudorandom.Eq30.CoordinateCovariance
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource
import Grassmann.Pseudorandom.Fourier.FixedStaticRestriction

/-!
# Fixed-static Fourier coefficients in form-(18) coordinates

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). Form-(18) coordinates are those of
the ambient basis indexed by the variables `v, p, q, u, w, y, z, a` of (18); basis (26) is split
into *live* coordinates (the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`) and
*static* ones (the rest). Through the change of coordinates `form18ToBasis26CoordinateEquiv`, the
Fourier coefficients of a row factor in basis-(26) coordinates are those of the form-(18) row factor
(`MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18`). Consequently a fixed-static Fourier
coefficient is a character-weighted sum of form-(18) Fourier coefficients over all static
frequencies (`MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_form18FiberSum`), the form in which the
masses of Lemma 7.2 are stated.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The `s`-th row factor of `paperRows` as a function on the whole static/live index of
basis (26). -/
noncomputable def MainTheorem.Eq30.paperSemanticRowFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (assignment : HVertex (data.source.simultaneousSplitIndex A) V) : ℝ :=
  MainTheorem.Eq30.paperSplitRowFactor data F (data.paperRows hnormal) s
    (fun static => assignment (Sum.inl static))
    (fun live => assignment (Sum.inr live))

/-- `form18VertexOfPaperAssignment static live` is the tuple action of
`form18ToBasis26CoordinateEquiv` on the vertex `Sum.elim static live`. -/
theorem MainTheorem.Eq30.form18VertexOfPaperAssignment_eq_semanticAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.form18VertexOfPaperAssignment data hnormal static live =
      tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim static live) := by
  classical
  unfold MainTheorem.Eq30.form18VertexOfPaperAssignment
    Basis26.NormalForm.form18ToBasis26CoordinateEquiv
  change
    tupleLinearMapAction
        (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap
        (fun coord => Sum.elim static live (data.paperSplit coord)) =
      tupleLinearMapAction
        ((LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm).toLinearMap.comp
          (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap)
        (Sum.elim static live)
  rw [← tupleLinearMapAction_comp]
  apply congrArg
    (tupleLinearMapAction
      (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap)
  funext paperCoord
  unfold tupleLinearMapAction
  have hsingle :
      (LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm)
          (Pi.single paperCoord (1 : F2)) =
        Pi.single (data.paperSplit paperCoord) (1 : F2) := by
    ext coord
    by_cases hcoord : coord = data.paperSplit paperCoord
    · subst coord
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    · have hpaper : data.paperSplit.symm coord ≠ paperCoord := by
        intro heq
        apply hcoord
        rw [← heq, data.paperSplit.apply_symm_apply]
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        hcoord, hpaper]
  have hsingle' :
      (LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm).toLinearMap
          (Pi.single paperCoord (1 : F2)) =
        Pi.single (data.paperSplit paperCoord) (1 : F2) := hsingle
  rw [hsingle', frequencyCombination_single]

/-- The `s`-th row factor in basis-(26) coordinates equals the form-(18) row factor evaluated at
the vertex transported by the tuple action of `form18ToBasis26CoordinateEquiv`. -/
theorem MainTheorem.Eq30.paperSemanticRowFactor_eq_form18Action
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (assignment : HVertex (data.source.simultaneousSplitIndex A) V) :
    MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s assignment =
      CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) s
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          assignment) := by
  have hassignment :
      Sum.elim (fun static => assignment (Sum.inl static))
          (fun live => assignment (Sum.inr live)) = assignment := by
    funext coord
    cases coord <;> rfl
  unfold MainTheorem.Eq30.paperSemanticRowFactor
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_form18Factor]
  rw [MainTheorem.Eq30.form18VertexOfPaperAssignment_eq_semanticAction]
  rw [hassignment]
  unfold termOneD1CommonAmbientSplitRowFactor
    CommonAmbient.Factor.commonAmbientFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  apply congrArg (tupleLinearMapAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s))
  funext coord
  generalize hsplit : termOneReprSplit data coord = split
  rcases split with staticCoord | liveCoord
  · have hcoord : coord = (termOneReprSplit data).symm (Sum.inl staticCoord) := by
      apply (termOneReprSplit data).injective
      rw [hsplit, (termOneReprSplit data).apply_symm_apply]
    rw [hcoord]
    rfl
  · have hcoord : coord = (termOneReprSplit data).symm (Sum.inr liveCoord) := by
      apply (termOneReprSplit data).injective
      rw [hsplit, (termOneReprSplit data).apply_symm_apply]
    rw [hcoord]
    rfl

/-- The Fourier coefficient of `paperSemanticRowFactor` at the dual image of a form-(18) frequency
under `form18ToBasis26CoordinateEquiv` equals the Fourier coefficient of the form-(18) row factor
at that frequency. -/
theorem MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (frequency : HVertex (Fin (Fintype.card data.form18BasisIndex)) V) :
    fourierCoeff B
        (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s)
        (dualFrequencyAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          frequency) =
      fourierCoeff B
        (CommonAmbient.Factor.commonAmbientFactor F idx
          (termOneCreprFin data) s)
        frequency := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun assignment :
        HVertex (data.source.simultaneousSplitIndex A) V =>
      MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s assignment *
        hCharacter B
          (dualFrequencyAction
            (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
            frequency)
          assignment) =
      Probability.avg (fun assignment :
          HVertex (data.source.simultaneousSplitIndex A) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) s
            (tupleLinearMapAction
              (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
              assignment) *
          hCharacter B frequency
            (tupleLinearMapAction
              (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
              assignment)) := by
        apply Probability.avg_eq_of_const
        intro assignment
        rw [MainTheorem.Eq30.paperSemanticRowFactor_eq_form18Action]
        rw [← hCharacter_tupleLinearMapAction]
    _ = Probability.avg (fun form18Vertex :
          HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
        CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) s form18Vertex *
          hCharacter B frequency form18Vertex) := by
        exact avg_tupleLinEquivAction
          (data.form18ToBasis26CoordinateEquiv hnormal)
          (fun form18Vertex =>
            CommonAmbient.Factor.commonAmbientFactor F idx
                (termOneCreprFin data) s form18Vertex *
              hCharacter B frequency form18Vertex)

/-- For an orthogonal pairing `B`, the fixed-static Fourier coefficient of the `s`-th row of
`paperRows` at `liveFrequency` is the sum, over static frequencies `staticFrequency`, of the
form-(18) Fourier coefficient at `Sum.elim staticFrequency liveFrequency` transported back by
`form18ToBasis26CoordinateEquiv`, times the character of `staticFrequency` at `static`. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_form18FiberSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) s static liveFrequency =
      ∑ staticFrequency : data.source.simultaneousStaticIndex A → V,
        fourierCoeff B
            (CommonAmbient.Factor.commonAmbientFactor F idx
              (termOneCreprFin data) s)
            (dualFrequencyAction
              (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
              (Sum.elim staticFrequency liveFrequency)) *
          hCharacter B staticFrequency static := by
  classical
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  have hinverse (frequency : data.source.simultaneousSplitIndex A → V) :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (dualFrequencyAction coordinateEquiv.symm.toLinearMap frequency) =
        frequency := by
    rw [dualFrequencyAction_comp]
    have hcomp :
        coordinateEquiv.toLinearMap.comp coordinateEquiv.symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      ext assignment coord
      simp [coordinateEquiv]
    rw [hcomp, dualFrequencyAction_id]
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff
  change
    fourierCoeff B
        (fun live =>
          MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s
            (Sum.elim static live))
        liveFrequency = _
  rw [fourierCoeff_restrict_fixedStatic_sum B hB
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s)
    static liveFrequency]
  apply Finset.sum_congr rfl
  intro staticFrequency _
  apply congrArg (fun coefficient : ℝ =>
    coefficient * hCharacter B staticFrequency static)
  rw [← MainTheorem.Eq30.paperSemanticRowFourierCoeff_eq_form18
    data hnormal B F s
    (dualFrequencyAction coordinateEquiv.symm.toLinearMap
      (Sum.elim staticFrequency liveFrequency))]
  rw [hinverse]

/-- The static and live parts of the dual image of a frequency under the `s`-th row of
`paperRows` form the dual image, under `form18ToBasis26CoordinateEquiv`, of its dual image under
the form-(18) row `termOneCreprFin data s`. -/
theorem Basis26.NormalForm.paperSourceFrequency_eq_form18Action
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) (sourceFrequency : Fin idx.1 → V) :
    Sum.elim
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) s sourceFrequency)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) s sourceFrequency) =
      dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (dualFrequencyAction
          ((termOneCreprFin data s :
            FullRowRankMap
              (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2))
          sourceFrequency) := by
  classical
  rw [data.dualFrequencyAction_form18ToBasis26]
  rw [dualFrequencyAction_comp]
  have hmap :
      (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap.comp
          ((termOneCreprFin data s :
            FullRowRankMap
              (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2)) =
        MainTheorem.Boundary.commonAmbientCoeffMap
          (data.paperRows hnormal) s := by
    unfold MainTheorem.Boundary.commonAmbientCoeffMap
    rw [data.paperRows_eq_form18ToPaperAction]
    rfl
  rw [hmap]
  funext coord
  rcases coord with static | live
  · rfl
  · change
      dualFrequencyAction
          (data.paperLiveMap (data.paperRows hnormal s)) sourceFrequency live =
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (data.paperRows hnormal) s) sourceFrequency
          (data.paperSplit.symm (Sum.inr live))
    rw [data.dualFrequencyAction_paperLiveMap]
    rfl

/-- Transporting the static and live parts of a row frequency back by
`form18ToBasis26CoordinateEquiv` gives its dual image under the form-(18) row
`termOneCreprFin data s`. -/
theorem MainTheorem.Eq30.form18FiberFrequency_of_paperSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) (sourceFrequency : Fin idx.1 → V) :
    dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
        (Sum.elim
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) s sourceFrequency)
          (MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) s sourceFrequency)) =
      dualFrequencyAction
        ((termOneCreprFin data s :
          FullRowRankMap
            (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
          (Fin idx.1 → F2) →ₗ[F2]
            (Fin (Fintype.card data.form18BasisIndex) → F2))
        sourceFrequency := by
  rw [data.paperSourceFrequency_eq_form18Action hnormal s sourceFrequency,
    dualFrequencyAction_comp]
  have hcomp :
      (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap.comp
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap =
        (LinearMap.id :
          (Fin (Fintype.card data.form18BasisIndex) → F2) →ₗ[F2]
            (Fin (Fintype.card data.form18BasisIndex) → F2)) := by
    apply LinearMap.ext
    intro frequency
    exact (data.form18ToBasis26CoordinateEquiv hnormal).symm_apply_apply frequency
  rw [hcomp, dualFrequencyAction_id]

end Grassmann.Pseudorandom
