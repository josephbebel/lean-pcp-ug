import Grassmann.Pseudorandom.Lemma72.Kernel.FullAssignmentCovariance

/-!
# Lemma 7.2 raw frequency fibers

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), frequencies are
written either in basis-(26) coordinates (*semantic*) or in form-(18) coordinates (*raw*), each
split into a static block (the coordinates held fixed) and a live block (the variables that §7
Fourier-expands). Fixing a semantic live frequency identifies semantic static frequencies with
the fiber `SemanticStaticFrequencyFiber` of raw static/live frequency pairs over it. The file
proves the basic properties of this identification: its inverse, an anchor-shift identity over
`F₂`, and the agreement of the semantic static character with the raw character on the fiber.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For an equivalence `e : S × L ≃ R × K` and a fixed `live : L`, the map `s ↦ e (s, live)`
identifies `S` with the fiber `{raw // (e.symm raw).2 = live}`. -/
noncomputable def fixedSecondFiberEquiv
    {S L R K : Type*} (e : S × L ≃ R × K) (live : L) :
    S ≃ { raw : R × K // (e.symm raw).2 = live } :=
  { toFun := fun static => ⟨e (static, live), by simp⟩
    invFun := fun raw => (e.symm raw).1
    left_inv := by
      intro static
      simp
    right_inv := by
      intro raw
      apply Subtype.ext
      apply e.symm.injective
      rw [e.symm_apply_apply]
      apply Prod.ext
      · rfl
      · exact raw.2.symm }

/-- For a fixed semantic live frequency, semantic static frequencies correspond to the raw
form-(18) frequency pairs lying over that live frequency. -/
noncomputable def MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    (data.source.simultaneousStaticIndex A → V) ≃
      { raw :
          (termOneD1StaticIndex data → V) ×
            (termOneD1LiveIndex data → V) //
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm raw).2 = liveFrequency } :=
  fixedSecondFiberEquiv
    (MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal)
    liveFrequency

/-- Raw form-(18) frequency pairs whose semantic live component (under the inverse of
`semanticRawSplitFrequencyEquiv`) is the prescribed `liveFrequency`. -/
abbrev MainTheorem.Eq30.SemanticStaticFrequencyFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :=
  { raw :
      (termOneD1StaticIndex data → V) ×
        (termOneD1LiveIndex data → V) //
    ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
      data hnormal).symm raw).2 = liveFrequency }

/-- The inverse of `semanticStaticFrequencyFiberEquiv` is the semantic static component of the
inverse of `semanticRawSplitFrequencyEquiv`. -/
@[simp] theorem MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv_symm_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (raw : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal liveFrequency) :
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal liveFrequency).symm raw =
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm raw).1 := by
  rfl

/-- The fixed-live raw frequency fiber is finite because it is equivalent to
the semantic static-frequency space. -/
noncomputable instance MainTheorem.Eq30.fintypeSemanticStaticFrequencyFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    Fintype (MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal liveFrequency) :=
  Fintype.ofEquiv
    (data.source.simultaneousStaticIndex A → V)
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal liveFrequency)

/-- Anchor-shift identity on a fixed-live fiber. For a fixed semantic live frequency and semantic
static frequencies `anchor`, `d`, the fiber images satisfy
`fiber(anchor) + fiber(anchor + d) = fiber(0) + fiber(d)`; both sides are the image of `(d, 0)`.
The proof uses additivity (`semanticRawSplitFrequencyEquiv_add`) and `x + x = 0` over `F₂`. -/
theorem MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv_apply_add_anchor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (anchor d : data.source.simultaneousStaticIndex A → V) :
    (↑(MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal liveFrequency anchor) +
        ↑(MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal liveFrequency (fun i => anchor i + d i)) :
      (termOneD1StaticIndex data → V) × (termOneD1LiveIndex data → V)) =
    (↑(MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal liveFrequency (0 : data.source.simultaneousStaticIndex A → V)) +
        ↑(MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal liveFrequency d) :
      (termOneD1StaticIndex data → V) × (termOneD1LiveIndex data → V)) := by
  classical
  have hval : ∀ x : data.source.simultaneousStaticIndex A → V,
      (↑(MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal liveFrequency x) :
        (termOneD1StaticIndex data → V) × (termOneD1LiveIndex data → V)) =
        MainTheorem.Eq30.semanticRawSplitFrequencyEquiv data hnormal (x, liveFrequency) :=
    fun x => rfl
  rw [hval, hval, hval, hval]
  have hL := MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_add data hnormal
    (anchor, liveFrequency) ((fun i => anchor i + d i), liveFrequency)
  have hR := MainTheorem.Eq30.semanticRawSplitFrequencyEquiv_add data hnormal
    ((0 : data.source.simultaneousStaticIndex A → V), liveFrequency) (d, liveFrequency)
  have hargEq :
      ((fun i => anchor i + (fun i => anchor i + d i) i : _ → V),
          (fun i => liveFrequency i + liveFrequency i : _ → V)) =
      ((fun i => (0 : data.source.simultaneousStaticIndex A → V) i + d i),
        (fun i => liveFrequency i + liveFrequency i)) := by
    apply Prod.ext
    · funext i
      have h1 := add_self_eq_zero_of_f2 (anchor i)
      have hcomm : anchor i + (anchor i + d i) = anchor i + anchor i + d i := by abel
      simp only [hcomm, h1, zero_add, Pi.zero_apply]
    · rfl
  rw [hargEq] at hL
  exact hL.symm.trans hR

/-- A raw frequency in the fixed-live fiber is recovered by
transporting its semantic static component together with the live frequency. -/
theorem MainTheorem.Eq30.semanticToRawFrequency_on_fiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (raw : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal liveFrequency) :
    MainTheorem.Eq30.semanticToRawFrequency data hnormal
        (Sum.elim
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
            data hnormal).symm raw).1
          liveFrequency) =
      MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2 := by
  have hfrequency :
      Sum.elim
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
            data hnormal).symm raw).1
          liveFrequency =
        Sum.elim
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
            data hnormal).symm raw).1
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
            data hnormal).symm raw).2 := by
    funext coordinate
    cases coordinate with
    | inl staticCoordinate => rfl
    | inr liveCoordinate => exact congrFun raw.2.symm liveCoordinate
  rw [hfrequency]
  rw [MainTheorem.Eq30.semanticToRawFrequency_eq_rawSplit]
  rw [MainTheorem.Eq30.splitSemanticToRawFrequency_eq_equiv]
  exact congrArg
    (fun frequency =>
      MainTheorem.Eq30.rawSplitFrequency data frequency.1 frequency.2)
    ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
      data hnormal).apply_symm_apply raw.1)

/-- The dual action of the inverse coordinate change on a fixed-live semantic frequency is the
assembled raw form-(18) frequency of the corresponding fiber element. -/
theorem MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (raw : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal liveFrequency) :
    dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
        (Sum.elim
          ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
            data hnormal).symm raw).1
          liveFrequency) =
      MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2 := by
  have h := MainTheorem.Eq30.semanticToRawFrequency_on_fiber
    data hnormal liveFrequency raw
  unfold MainTheorem.Eq30.semanticToRawFrequency at h
  exact h

/-- On a fixed semantic live frequency fiber, the character of a semantic static frequency at a
semantic static assignment equals the character of the corresponding full raw form-(18) frequency
at the primal coordinate transform of that assignment (with zero semantic live assignment, so the
live frequency contributes nothing). -/
theorem MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (raw : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal liveFrequency)
    (staticAssignment : data.source.simultaneousStaticIndex A → V) :
    hCharacter B
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm raw).1
        staticAssignment =
      hCharacter B
        (MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2)
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim staticAssignment 0)) := by
  let semanticFrequency :=
    Sum.elim
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm raw).1
      liveFrequency
  let rawAssignment :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim staticAssignment 0)
  have hsemanticAssignment :
      tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          rawAssignment =
        Sum.elim staticAssignment 0 := by
    unfold rawAssignment
    rw [tupleLinearMapAction_comp]
    have hcomp :
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap.comp
            (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap =
          (LinearMap.id :
            (data.source.simultaneousSplitIndex A → F2) →ₗ[F2]
              (data.source.simultaneousSplitIndex A → F2)) := by
      apply LinearMap.ext
      intro value
      exact (data.form18ToBasis26CoordinateEquiv hnormal).apply_symm_apply value
    rw [hcomp, tupleLinearMapAction_id]
  calc
    hCharacter B
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm raw).1
        staticAssignment =
      hCharacter B semanticFrequency (Sum.elim staticAssignment 0) := by
        unfold semanticFrequency
        rw [hCharacter_sumElim]
        simp
    _ = hCharacter B semanticFrequency
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          rawAssignment) := by
        rw [hsemanticAssignment]
    _ = hCharacter B
        (dualFrequencyAction
          (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
          semanticFrequency)
        rawAssignment := hCharacter_tupleLinearMapAction B _ _ _
    _ = hCharacter B
        (MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2)
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim staticAssignment 0)) := by
        unfold semanticFrequency rawAssignment
        rw [MainTheorem.Eq30.dualFrequencyAction_on_semanticStaticFiber
          data hnormal liveFrequency raw]

end Grassmann.Pseudorandom
