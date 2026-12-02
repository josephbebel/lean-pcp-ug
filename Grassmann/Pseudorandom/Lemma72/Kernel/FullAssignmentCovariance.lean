import Grassmann.Pseudorandom.Lemma72.Kernel.PairCharacterCovariance

/-!
# Coordinate change between basis (26) and form (18) on full assignments

This file belongs to the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). An assignment of vectors to the
coordinates of basis (26) (the "semantic" coordinates) and an assignment to the coordinates of
form (18) (the "raw" coordinates) describe the same point; on both sides the coordinates are split
into a static block and a live block (`simultaneousStaticIndex`/`simultaneousLiveIndex` and
`termOneD1StaticIndex`/`termOneD1LiveIndex`): the live coordinates are the §7 variables
`K₁, …, K₄` on which the restrictions are Fourier-expanded, the static ones are held fixed. The
coordinate change acts on assignments ("primal") and, by its dual, on frequencies. The file builds
the resulting equivalences of assignments and of frequencies (`semanticRawSplitAssignmentEquiv`,
`semanticRawSplitFrequencyEquiv`), proves that characters and the squared partial-Fourier row
integrand transport along them, and that uniform averages are preserved
(`avg_semanticSplit_eq_avg_rawSplit`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The primal tuple-coordinate action preserves addition of complete
assignments. -/
theorem tupleLinearMapAction_add
    {κ ι V : Type*} [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (first second : ι → V) :
    tupleLinearMapAction A (first + second) =
      tupleLinearMapAction A first + tupleLinearMapAction A second := by
  ext coordinate
  simp [tupleLinearMapAction, frequencyCombination,
    Fintype.linearCombination_apply, Finset.sum_add_distrib, smul_add]

/-- Reindexing a complete tuple by a static/live sum equivalence factors its
character into the corresponding static and live characters. -/
theorem hCharacter_comp_sumEquiv
    {I S L V : Type*} [Fintype I] [Fintype S] [Fintype L]
    [AddCommGroup V] [Module F2 V]
    (e : I ≃ S ⊕ L) (B : Pairing V)
    (staticFrequency : S → V) (liveFrequency : L → V)
    (assignment : I → V) :
    hCharacter B
        (fun i => Sum.elim staticFrequency liveFrequency (e i))
        assignment =
      hCharacter B staticFrequency
          (fun coordinate => assignment (e.symm (Sum.inl coordinate))) *
        hCharacter B liveFrequency
          (fun coordinate => assignment (e.symm (Sum.inr coordinate))) := by
  classical
  unfold hCharacter
  calc
    (∏ i, walsh B
        (Sum.elim staticFrequency liveFrequency (e i))
        (assignment i)) =
      ∏ i, walsh B
        (Sum.elim staticFrequency liveFrequency (e i))
        (assignment (e.symm (e i))) := by simp
    _ = ∏ coordinate, walsh B
        (Sum.elim staticFrequency liveFrequency coordinate)
        (assignment (e.symm coordinate)) := by
      simpa using Equiv.prod_comp e
        (fun coordinate => walsh B
          (Sum.elim staticFrequency liveFrequency coordinate)
          (assignment (e.symm coordinate)))
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp

/-- A relabeling of coefficient coordinates acts on tuple assignments by the
same relabeling. -/
theorem tupleLinearMapAction_funCongrLeft_eq_arrowCongr
    {ι τ : Type*} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [AddCommMonoid V] [Module F2 V]
    (e : ι ≃ τ) (x : HVertex ι V) :
    tupleLinearMapAction
        ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap :
          (τ → F2) →ₗ[F2] (ι → F2)) x =
      (Equiv.arrowCongr e (Equiv.refl V)) x := by
  ext t
  unfold tupleLinearMapAction
  have hcoeff :
      ((LinearEquiv.funCongrLeft F2 F2 e).toLinearMap
          (Pi.single t (1 : F2))) =
        Pi.single (e.symm t) (1 : F2) := by
    ext i
    by_cases h : e i = t
    · have hi : i = e.symm t := by
        rw [← h]
        simp
      simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, hi]
    · have hi : i ≠ e.symm t := by
        intro hi
        apply h
        rw [hi]
        simp
      simp [LinearEquiv.funCongrLeft, LinearMap.funLeft, h, hi]
  rw [hcoeff]
  simp [frequencyCombination]

/-- The equivalence assembling semantic static and live assignments into one assignment on the
basis-(26) coordinates. -/
def MainTheorem.Eq30.semanticSplitAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A) :
    (HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) ≃
      HVertex (data.source.simultaneousSplitIndex A) V :=
  (Equiv.sumPiEquivProdPi
    (fun _ : data.source.simultaneousSplitIndex A => V)).symm

/-- Semantic static/live assembly is pointwise `Sum.elim`. -/
theorem MainTheorem.Eq30.semanticSplitAssignmentEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (assignment : HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticSplitAssignmentEquiv data assignment =
      Sum.elim assignment.1 assignment.2 := by
  rfl

/-- Split a full finite form-(18) assignment into its static and live
coordinate blocks. -/
def MainTheorem.Eq30.rawSplitAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V ≃
      (HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V) :=
  (Equiv.piCongrLeft
      (fun _ : Sum (termOneD1StaticIndex data)
        (termOneD1LiveIndex data) => V)
      (termOneReprSplit data)).trans
    (Equiv.sumPiEquivProdPi
      (fun _ : Sum (termOneD1StaticIndex data)
        (termOneD1LiveIndex data) => V))

/-- Evaluation of the raw static/live split on a complete form-(18)
assignment. -/
theorem MainTheorem.Eq30.rawSplitAssignmentEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (assignment : HVertex (Fin (Fintype.card data.form18BasisIndex)) V) :
    MainTheorem.Eq30.rawSplitAssignmentEquiv data assignment =
      ((fun coord => assignment
          ((termOneReprSplit data).symm (Sum.inl coord))),
        fun coord => assignment
          ((termOneReprSplit data).symm (Sum.inr coord))) := by
  apply Prod.ext <;> funext coord <;>
    simp [MainTheorem.Eq30.rawSplitAssignmentEquiv,
      Equiv.piCongrLeft_apply]

/-- Splitting the sum of two complete raw assignments gives the sums of
their respective raw static and live blocks. -/
theorem MainTheorem.Eq30.rawSplitAssignmentEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (first second : HVertex (Fin (Fintype.card data.form18BasisIndex)) V) :
    MainTheorem.Eq30.rawSplitAssignmentEquiv data (first + second) =
      ((MainTheorem.Eq30.rawSplitAssignmentEquiv data first).1 +
          (MainTheorem.Eq30.rawSplitAssignmentEquiv data second).1,
        (MainTheorem.Eq30.rawSplitAssignmentEquiv data first).2 +
          (MainTheorem.Eq30.rawSplitAssignmentEquiv data second).2) := by
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]
  rfl

/-- A character assembled from raw static/live frequencies factors across
the raw static/live split of a complete assignment. -/
theorem MainTheorem.Eq30.hCharacter_rawSplitFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V)
    (staticFrequency : termOneD1StaticIndex data → V)
    (liveFrequency : termOneD1LiveIndex data → V)
    (assignment : HVertex (Fin (Fintype.card data.form18BasisIndex)) V) :
    hCharacter B
        (MainTheorem.Eq30.rawSplitFrequency
          data staticFrequency liveFrequency)
        assignment =
      hCharacter B staticFrequency
          (MainTheorem.Eq30.rawSplitAssignmentEquiv data assignment).1 *
        hCharacter B liveFrequency
          (MainTheorem.Eq30.rawSplitAssignmentEquiv data assignment).2 := by
  unfold MainTheorem.Eq30.rawSplitFrequency
  rw [hCharacter_comp_sumEquiv]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]

/-- Assemble semantic static/live assignments and transport them to an assignment on the full
form-(18) coordinates. -/
noncomputable def MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) ≃
      HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  (MainTheorem.Eq30.semanticSplitAssignmentEquiv data).trans
    (tupleLinEquivActionEquiv
      (V := V) (data.form18ToBasis26CoordinateEquiv hnormal))

/-- Evaluation of the full semantic-to-raw primal coordinate transport. -/
theorem MainTheorem.Eq30.semanticToRawFullAssignmentEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (assignment : HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
        data hnormal assignment =
      tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim assignment.1 assignment.2) := by
  unfold MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
  rw [Equiv.trans_apply]
  rw [MainTheorem.Eq30.semanticSplitAssignmentEquiv_apply]
  rw [tupleLinEquivActionEquiv_apply]

/-- The equivalence from semantic (basis-(26)) static/live assignments to raw form-(18)
static/live assignments: assembly, the primal coordinate change, and the raw static/live
split. -/
noncomputable def MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) ≃
      (HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V) :=
  (MainTheorem.Eq30.semanticToRawFullAssignmentEquiv data hnormal).trans
    (MainTheorem.Eq30.rawSplitAssignmentEquiv data)

/-- Evaluation of the semantic/raw assignment change as assembly, primal
coordinate transport, and raw static/live splitting. -/
theorem MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (assignment : HVertex (data.source.simultaneousStaticIndex A) V ×
      HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal assignment =
      MainTheorem.Eq30.rawSplitAssignmentEquiv data
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim assignment.1 assignment.2)) := by
  change MainTheorem.Eq30.rawSplitAssignmentEquiv data
      (MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
        data hnormal assignment) = _
  rw [MainTheorem.Eq30.semanticToRawFullAssignmentEquiv_apply]

/-- A paper split-row evaluation is exactly the corresponding form-(18)
split-row evaluation after the full primal assignment transport. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperSplitRowFactor
          data F (data.paperRows hnormal) s static live =
      termOneD1CommonAmbientSplitRowFactor data F s
        (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (static, live)).1
        (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (static, live)).2 := by
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_form18Factor]
  rw [MainTheorem.Eq30.form18VertexOfPaperAssignment_eq_semanticAction]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]

/-- Reassembling raw static/live blocks recovers the complete finite
form-(18) assignment coordinate by coordinate. -/
theorem MainTheorem.Eq30.rawSplitAssignment_reassemble
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (assignment : HVertex (Fin (Fintype.card data.form18BasisIndex)) V)
    (coordinate : Fin (Fintype.card data.form18BasisIndex)) :
    let raw :=
      MainTheorem.Eq30.rawSplitAssignmentEquiv data assignment
    Sum.elim raw.1 raw.2 (termOneReprSplit data coordinate) =
      assignment coordinate := by
  have hreassemble :=
    (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm_apply_apply assignment
  exact congrFun hreassemble coordinate

/-- Transport a complete semantic frequency to the raw form-(18) coordinates. -/
@[irreducible] noncomputable def MainTheorem.Eq30.semanticToRawFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : data.source.simultaneousSplitIndex A → V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  dualFrequencyAction
    (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap frequency

/-- The dual of the form-(18)-to-basis-(26) coordinate equivalence. -/
noncomputable def MainTheorem.Eq30.dualCoordinateFrequencyEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (data.source.simultaneousSplitIndex A → V) ≃
      (Fin (Fintype.card data.form18BasisIndex) → V) :=
  { toFun := MainTheorem.Eq30.semanticToRawFrequency data hnormal
    invFun := dualFrequencyAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
    left_inv := by
      intro frequency
      unfold MainTheorem.Eq30.semanticToRawFrequency
      rw [dualFrequencyAction_comp]
      have hcomp :
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap.comp
              (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap =
            (LinearMap.id :
              (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
                (data.source.simultaneousSplitIndex A → F2)) := by
        apply LinearMap.ext
        intro value
        exact (data.form18ToBasis26CoordinateEquiv hnormal).apply_symm_apply value
      rw [hcomp, dualFrequencyAction_id]
    right_inv := by
      intro frequency
      unfold MainTheorem.Eq30.semanticToRawFrequency
      rw [dualFrequencyAction_comp]
      have hcomp :
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap.comp
              (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap =
            (LinearMap.id :
              (Fin (Fintype.card data.form18BasisIndex) → F2) →ₗ[F2]
                (Fin (Fintype.card data.form18BasisIndex) → F2)) := by
        apply LinearMap.ext
        intro value
        exact (data.form18ToBasis26CoordinateEquiv hnormal).symm_apply_apply value
      rw [hcomp, dualFrequencyAction_id] }

/-- The forward map of the dual coordinate equivalence is the transported
frequency action. -/
theorem MainTheorem.Eq30.dualCoordinateFrequencyEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : data.source.simultaneousSplitIndex A → V) :
    (MainTheorem.Eq30.dualCoordinateFrequencyEquiv data hnormal) frequency =
      MainTheorem.Eq30.semanticToRawFrequency data hnormal frequency := by
  rfl

/-- Transporting a semantic frequency to raw form-(18) coordinates and back
recovers the original semantic frequency. -/
theorem MainTheorem.Eq30.dualFrequencyAction_semanticToRawFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : data.source.simultaneousSplitIndex A → V) :
    dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal frequency) =
      frequency := by
  change
    (MainTheorem.Eq30.dualCoordinateFrequencyEquiv data hnormal).symm
        ((MainTheorem.Eq30.dualCoordinateFrequencyEquiv data hnormal)
          frequency) =
      frequency
  rw [Equiv.symm_apply_apply]

/-- **Additivity of the semantic-to-raw frequency transport.** `semanticToRawFrequency`
is `dualFrequencyAction` of a fixed linear map, so it is additive in the semantic frequency.
It is used to prove `semanticRawSplitFrequencyEquiv_add`. -/
theorem MainTheorem.Eq30.semanticToRawFrequency_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency1 frequency2 : data.source.simultaneousSplitIndex A → V) :
    MainTheorem.Eq30.semanticToRawFrequency data hnormal
        (fun coord => frequency1 coord + frequency2 coord) =
      fun coord =>
        MainTheorem.Eq30.semanticToRawFrequency data hnormal frequency1 coord +
          MainTheorem.Eq30.semanticToRawFrequency data hnormal frequency2 coord := by
  unfold MainTheorem.Eq30.semanticToRawFrequency
  exact dualFrequencyAction_add
    (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
    frequency1 frequency2

/-- The complete raw form-(18) assignment obtained from two semantic
assignments with a shared static block.  The static coordinates cancel in
characteristic two before the primal coordinate change is applied. -/
@[irreducible] noncomputable def
    MainTheorem.Eq30.semanticRawFullPairAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstLive secondLive : data.source.simultaneousLiveIndex → V) :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  tupleLinearMapAction
    (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
    (Sum.elim
      (0 : data.source.simultaneousStaticIndex A → V)
      (firstLive + secondLive))

/-- For two semantic assignments with the same static block, the static
coordinates cancel in characteristic two.  Character covariance then
transports the remaining live-pair character to their complete raw form-(18)
pair assignment. -/
theorem MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency firstLive secondLive :
      data.source.simultaneousLiveIndex → V) :
    hCharacter B liveFrequency (firstLive + secondLive) =
      hCharacter B
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            liveFrequency))
        (MainTheorem.Eq30.semanticRawFullPairAssignment
          data hnormal firstLive secondLive) := by
  classical
  calc
    hCharacter B liveFrequency (firstLive + secondLive) =
        hCharacter B
          (Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            liveFrequency)
          (Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            (firstLive + secondLive)) := by
      unfold hCharacter
      rw [Fintype.prod_sum_type]
      simp only [walsh, Pi.add_apply, map_add, Fintype.prod_sum_type, Sum.elim_inl,
        Pi.zero_apply, map_zero, f2Sign_zero, Finset.prod_const_one, Sum.elim_inr, one_mul]
    _ = hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim
              (0 : data.source.simultaneousStaticIndex A → V)
              liveFrequency))
          (tupleLinearMapAction
            (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
            (Sum.elim
              (0 : data.source.simultaneousStaticIndex A → V)
              (firstLive + secondLive))) := by
      rw [hCharacter_tupleLinearMapAction]
      rw [MainTheorem.Eq30.dualFrequencyAction_semanticToRawFrequency]
    _ = _ := by
      rw [MainTheorem.Eq30.semanticRawFullPairAssignment]

/-- Reassemble the coordinatewise sums of two transported raw static/live
splits into one complete form-(18) assignment. -/
@[irreducible] noncomputable def
    MainTheorem.Eq30.semanticRawSplitPairReassembly
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : data.source.simultaneousStaticIndex A → V)
    (firstLive secondLive : data.source.simultaneousLiveIndex → V) :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
      data hnormal (static, firstLive) +
    MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
      data hnormal (static, secondLive)

/-- Proposition that the transported live-pair assignment agrees
coordinatewise with its raw static/live reassembly. -/
@[irreducible] def MainTheorem.Eq30.SemanticRawFullPairReassembles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : data.source.simultaneousStaticIndex A → V)
    (firstLive secondLive : data.source.simultaneousLiveIndex → V) : Prop :=
  ∀ coordinate : Fin (Fintype.card data.form18BasisIndex),
    MainTheorem.Eq30.semanticRawFullPairAssignment
        data hnormal firstLive secondLive coordinate =
      MainTheorem.Eq30.semanticRawSplitPairReassembly
        data hnormal static firstLive secondLive coordinate

/-- The raw live-pair assignment is the coordinatewise reassembly of the
sums of the two transported raw static/live blocks. -/
theorem MainTheorem.Eq30.semanticRawFullPairAssignment_eq_reassembledSplitPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : data.source.simultaneousStaticIndex A → V)
    (firstLive secondLive : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.SemanticRawFullPairReassembles
      data hnormal static firstLive secondLive := by
  unfold MainTheorem.Eq30.SemanticRawFullPairReassembles
  intro coordinate
  let firstFull :=
    MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
      data hnormal (static, firstLive)
  let secondFull :=
    MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
      data hnormal (static, secondLive)
  have hpair :
      MainTheorem.Eq30.semanticRawFullPairAssignment
          data hnormal firstLive secondLive =
        firstFull + secondFull := by
    rw [MainTheorem.Eq30.semanticRawFullPairAssignment]
    unfold firstFull secondFull
    rw [MainTheorem.Eq30.semanticToRawFullAssignmentEquiv_apply]
    rw [MainTheorem.Eq30.semanticToRawFullAssignmentEquiv_apply]
    rw [← tupleLinearMapAction_add]
    congr 1
    funext coordinate
    cases coordinate <;> simp [add_self_eq_zero_of_f2]
  rw [congrFun hpair coordinate]
  rw [MainTheorem.Eq30.semanticRawSplitPairReassembly]

/-- The complete raw live-pair assignment is the sum of the two full raw
assignment transports, independently of their shared semantic static block. -/
theorem MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : data.source.simultaneousStaticIndex A → V)
    (firstLive secondLive : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.semanticRawFullPairAssignment
        data hnormal firstLive secondLive =
      MainTheorem.Eq30.semanticRawSplitPairReassembly
        data hnormal static firstLive secondLive := by
  funext coordinate
  have h :=
    MainTheorem.Eq30.semanticRawFullPairAssignment_eq_reassembledSplitPair
      data hnormal static firstLive secondLive
  unfold MainTheorem.Eq30.SemanticRawFullPairReassembles at h
  exact h coordinate

/-- A complete squared partial-Fourier row integrand transports to raw
form-(18) coordinates as two row evaluations paired with their summed raw
assignment character. -/
theorem MainTheorem.Eq30.paperSplitRowPairIntegrand_eq_rawPairIntegrand
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency firstLive secondLive :
      HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperSplitRowFactor
          data F (data.paperRows hnormal) s static firstLive *
        MainTheorem.Eq30.paperSplitRowFactor
          data F (data.paperRows hnormal) s static secondLive *
      hCharacter B liveFrequency (firstLive + secondLive) =
    termOneD1CommonAmbientSplitRowFactor data F s
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, firstLive)).1
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, firstLive)).2 *
        termOneD1CommonAmbientSplitRowFactor data F s
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, secondLive)).1
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, secondLive)).2 *
      hCharacter B
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            liveFrequency))
        (MainTheorem.Eq30.semanticRawSplitPairReassembly
          data hnormal static firstLive secondLive) := by
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment]
  rw [MainTheorem.Eq30.paperSplitRowFactor_eq_rawSplitAssignment]
  rw [MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter]
  rw [MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
    data hnormal static]

/-- The dual coordinate change sends a semantic static/live frequency pair
to its raw form-(18) static/live frequency pair. -/
noncomputable def MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ((data.source.simultaneousStaticIndex A → V) ×
      (data.source.simultaneousLiveIndex → V)) ≃
      ((termOneD1StaticIndex data → V) ×
        (termOneD1LiveIndex data → V)) := by
  exact
    (Equiv.sumPiEquivProdPi
      (fun _ : data.source.simultaneousSplitIndex A => V)).symm |>.trans
      (MainTheorem.Eq30.dualCoordinateFrequencyEquiv data hnormal) |>.trans
      (MainTheorem.Eq30.rawFrequencySplitEquiv data)

/-- The raw static/live blocks obtained by transporting one semantic
static/live frequency pair. -/
noncomputable def MainTheorem.Eq30.splitSemanticToRawFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency :
      (data.source.simultaneousStaticIndex A → V) ×
        (data.source.simultaneousLiveIndex → V)) :
    (termOneD1StaticIndex data → V) ×
      (termOneD1LiveIndex data → V) :=
  (MainTheorem.Eq30.rawFrequencySplitEquiv data)
    (MainTheorem.Eq30.semanticToRawFrequency data hnormal
      (Sum.elim frequency.1 frequency.2))

/-- Reassembling the split output of the dual coordinate change recovers the
transported form-(18) frequency. -/
theorem MainTheorem.Eq30.semanticToRawFrequency_eq_rawSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency :
      (data.source.simultaneousStaticIndex A → V) ×
        (data.source.simultaneousLiveIndex → V)) :
    MainTheorem.Eq30.semanticToRawFrequency data hnormal
        (Sum.elim frequency.1 frequency.2) =
      MainTheorem.Eq30.rawSplitFrequency data
        (MainTheorem.Eq30.splitSemanticToRawFrequency
          data hnormal frequency).1
        (MainTheorem.Eq30.splitSemanticToRawFrequency
          data hnormal frequency).2 := by
  unfold MainTheorem.Eq30.splitSemanticToRawFrequency
    MainTheorem.Eq30.rawSplitFrequency
  change MainTheorem.Eq30.semanticToRawFrequency data hnormal
      (Sum.elim frequency.1 frequency.2) =
    (MainTheorem.Eq30.rawFrequencySplitEquiv data).symm
      ((MainTheorem.Eq30.rawFrequencySplitEquiv data)
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim frequency.1 frequency.2)))
  rw [Equiv.symm_apply_apply]

/-- The transported semantic live-pair character factors into raw static and
live difference characters on the same two raw split assignments used by the
row evaluations. -/
theorem MainTheorem.Eq30.rawPairCharacter_eq_static_mul_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (static : data.source.simultaneousStaticIndex A → V)
    (liveFrequency firstLive secondLive :
      data.source.simultaneousLiveIndex → V) :
    let rawFrequency :=
      MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
        ((0 : data.source.simultaneousStaticIndex A → V), liveFrequency)
    let firstRaw :=
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, firstLive)
    let secondRaw :=
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, secondLive)
    hCharacter B
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            liveFrequency))
        (MainTheorem.Eq30.semanticRawSplitPairReassembly
          data hnormal static firstLive secondLive) =
      hCharacter B rawFrequency.1 (firstRaw.1 + secondRaw.1) *
        hCharacter B rawFrequency.2 (firstRaw.2 + secondRaw.2) := by
  dsimp only
  rw [MainTheorem.Eq30.semanticToRawFrequency_eq_rawSplit
    data hnormal
      ((0 : data.source.simultaneousStaticIndex A → V), liveFrequency)]
  rw [MainTheorem.Eq30.hCharacter_rawSplitFrequency]
  rw [MainTheorem.Eq30.semanticRawSplitPairReassembly]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_add]
  rfl

/-- The inverse sum-function equivalence assembles a static/live pair by
case-splitting on the semantic coordinate. -/
theorem MainTheorem.Eq30.semanticSplitAssembly_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (frequency :
      (data.source.simultaneousStaticIndex A → V) ×
        (data.source.simultaneousLiveIndex → V)) :
    (Equiv.sumPiEquivProdPi
        (fun _ : data.source.simultaneousSplitIndex A => V)).symm frequency =
      Sum.elim frequency.1 frequency.2 := by
  funext coordinate
  cases coordinate <;> rfl

/-- The named split dual transport is the forward map of the semantic/raw
split-frequency equivalence. -/
theorem MainTheorem.Eq30.splitSemanticToRawFrequency_eq_equiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency :
      (data.source.simultaneousStaticIndex A → V) ×
        (data.source.simultaneousLiveIndex → V)) :
    MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal frequency =
      (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal) frequency := by
  unfold MainTheorem.Eq30.splitSemanticToRawFrequency
  simp only [MainTheorem.Eq30.semanticRawSplitFrequencyEquiv,
    Equiv.trans_apply]
  rw [MainTheorem.Eq30.semanticSplitAssembly_apply data frequency]
  rw [MainTheorem.Eq30.dualCoordinateFrequencyEquiv_apply]

/-- **Additivity of `semanticRawSplitFrequencyEquiv`.** The dual coordinate
change from a semantic static/live frequency pair to its raw form-(18)
static/live pair is additive. It is the composite of `Sum.elim`, `semanticToRawFrequency` and
`rawFrequencySplitEquiv`, each additive (`semanticToRawFrequency_add`,
`rawFrequencySplitEquiv_add`). -/
theorem MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (p q :
      (data.source.simultaneousStaticIndex A → V) ×
        (data.source.simultaneousLiveIndex → V)) :
    MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal
        (fun i => p.1 i + q.1 i, fun i => p.2 i + q.2 i) =
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal p).1 +
          (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal q).1,
        (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal p).2 +
          (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal q).2) := by
  rw [← MainTheorem.Eq30.splitSemanticToRawFrequency_eq_equiv,
    ← MainTheorem.Eq30.splitSemanticToRawFrequency_eq_equiv,
    ← MainTheorem.Eq30.splitSemanticToRawFrequency_eq_equiv]
  unfold MainTheorem.Eq30.splitSemanticToRawFrequency
  have hsum :
      Sum.elim (fun i => p.1 i + q.1 i) (fun i => p.2 i + q.2 i) =
        fun coord =>
          Sum.elim p.1 p.2 coord + Sum.elim q.1 q.2 coord := by
    funext coord
    cases coord <;> rfl
  rw [hsum, MainTheorem.Eq30.semanticToRawFrequency_add,
    MainTheorem.Eq30.rawFrequencySplitEquiv_add]

/-- **Additivity of `semanticRawSplitFrequencyEquiv.symm`.** For raw form-(18) static/live
frequency pairs `p q`, the inverse coordinate change sends `p + q` to the sum of the images of
`p` and `q`; this follows from `semanticRawSplitFrequencyEquiv_add`. -/
theorem MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_symm_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (p q :
      (termOneD1StaticIndex data → V) × (termOneD1LiveIndex data → V)) :
    (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal).symm
        (fun i => p.1 i + q.1 i, fun i => p.2 i + q.2 i) =
      (((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal).symm p).1 +
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal).symm q).1,
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal).symm p).2 +
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal).symm q).2) := by
  set E := MainTheorem.Eq30.semanticRawSplitFrequencyEquiv (V := V) data hnormal with hE
  set u := E.symm p with hu
  set v := E.symm q with hv
  have hEu : E u = p := E.apply_symm_apply p
  have hEv : E v = q := E.apply_symm_apply q
  have hadd := MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_add data hnormal u v
  rw [hEu, hEv] at hadd
  rw [Equiv.symm_apply_eq]
  exact hadd.symm

/-- Averaging a weight over uniform semantic static/live assignments, composed with
`semanticRawSplitAssignmentEquiv`, equals the iterated uniform average over form-(18) static and
live assignments. -/
theorem MainTheorem.Eq30.avg_semanticSplit_eq_avg_rawSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (weight :
      HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V → ℝ) :
    Probability.avg (fun static : HVertex
        (data.source.simultaneousStaticIndex A) V =>
      Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
        weight
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, live)))) =
      Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
        Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
          weight (static, live))) := by
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  exact avg_comp_equiv
    (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal) weight

end Grassmann.Pseudorandom
