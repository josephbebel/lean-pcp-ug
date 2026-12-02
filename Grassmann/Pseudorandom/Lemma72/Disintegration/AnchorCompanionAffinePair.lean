import Grassmann.Pseudorandom.Lemma72.Disintegration.RawSplitFiberFreeLive

/-!
# Anchor/companion raw-split fibers and the affine pair character

Identities for the coefficient squares in the proof of Lemma 7.2 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), which bounds
`Term₁` of equation (30), the term pairing `M₁` with `M₃`. As in
`Grassmann.Pseudorandom.Lemma72.Disintegration.AdaptedPrefixRawSplitFiber`, an assignment is
*semantic* when written in basis-(26) coordinates and *raw* when written in form-(18)
coordinates, and each is split into a *static* block (held fixed) and a *live* block (the `K`
variables that are Fourier-expanded). A point of the
raw fiber `FixedSemanticStaticRawSplitFiber` over a fixed semantic static assignment is called the
*anchor*; its *companion* for a semantic live difference `d` is the fiber point whose semantic live
component is that of the anchor plus `d` (built with `fixedSemanticStaticRawSplitEquiv`).

The file shows that the anchor cancels from the sum of anchor and companion, leaving the raw image
of `d`; that the raw static character of `d` factors over the affine prefix/tail-kernel
representatives of anchor and companion; that these characters recombine to the original semantic
character; and it performs the anchor/difference change of variables in the four-fold Lemma 7.2
average.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The semantic live components of an anchor and of its companion for `difference` add up to
`difference`. -/
theorem MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion_liveSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static)
    (difference : HVertex data.source.simultaneousLiveIndex V) :
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal).symm anchor.1).2 +
        ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal).symm
          (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
            data hnormal static
            ((MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal static).symm anchor + difference)).1).2 =
      difference := by
  let e := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal static
  change e.symm anchor + e.symm (e (e.symm anchor + difference)) = difference
  rw [e.symm_apply_apply]
  rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- The companion of a raw anchor is the anchor plus the raw split image of the semantic live
difference, in both the raw static and the raw live component. -/
theorem MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static)
    (difference : HVertex data.source.simultaneousLiveIndex V) :
    (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
        data hnormal static
        ((MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
            data hnormal static).symm anchor + difference)).1 =
      anchor.1 +
        MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal difference := by
  let e := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal static
  have hanchor :
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal (static, e.symm anchor) = anchor.1 := by
    exact congrArg Subtype.val (e.apply_symm_apply anchor)
  change MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, e.symm anchor + difference) = _
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_anchor_add_difference
    data hnormal]
  rw [hanchor]
  rfl

/-- In a coefficient square, the raw anchor cancels from the sum of the anchor and its companion:
the sum is the raw image of the semantic live difference. -/
theorem MainTheorem.Eq30.rawAnchor_add_companion_eq_rawDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static)
    (difference : HVertex data.source.simultaneousLiveIndex V) :
    (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm anchor.1 +
        (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
          (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
            data hnormal static
            ((MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal static).symm anchor + difference)).1 =
      (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
        (MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal difference) := by
  let rawSplit :
      HVertex (Fin (Fintype.card data.form18BasisIndex)) V ≃
        (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) :=
    MainTheorem.Eq30.rawSplitAssignmentEquiv data
  apply rawSplit.injective
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_add]
  rw [rawSplit.apply_symm_apply, rawSplit.apply_symm_apply,
    rawSplit.apply_symm_apply]
  rw [MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion
    data hnormal]
  apply Prod.ext
  · dsimp only [Prod.fst_add]
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  · dsimp only [Prod.snd_add]
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- The raw static part of a semantic live difference is the sum of the two
affine prefix/tail-kernel representatives of an anchor and its companion. This is the static
character decomposition used before the affine conditional Parseval step
(`sum_affineTupleSubmoduleFourierCoeff_sq_eq_card_ratio_mul_avg_sq`) in TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.semanticLiveRawSplitAssignment_static_eq_affinePair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static)
    (difference : HVertex data.source.simultaneousLiveIndex V) :
    let e := termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
    let translation := MainTheorem.Eq30.semanticLiveRawSplitAssignment
      data hnormal difference
    let companion := anchor.1 + translation
    translation.1 =
      (e.symm (termOneD1StaticPrefixTailValues data anchor.1.1, 0) +
          ((e anchor.1.1).2 : HVertex (termOneD1StaticIndex data) V)) +
        (e.symm (termOneD1StaticPrefixTailValues data companion.1, 0) +
          ((e companion.1).2 : HVertex (termOneD1StaticIndex data) V)) := by
  dsimp only
  let e := termOneD1StaticPrefixTailKernelEquiv
    (V := V) data hb
  have hprojection (rawStatic : HVertex (termOneD1StaticIndex data) V) :
      e.symm (termOneD1StaticPrefixTailValues data rawStatic, 0) +
          ((e rawStatic).2 : HVertex (termOneD1StaticIndex data) V) =
        rawStatic := by
    rw [← termOneD1StaticPrefixTailKernelEquiv_fst
      data hb rawStatic]
    rw [← termOneD1StaticPrefixTailKernelEquiv_symm_eq_base_add
      data hb]
    exact e.symm_apply_apply rawStatic
  rw [hprojection, hprojection]
  dsimp only [Prod.fst_add]
  rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- The raw static character of a semantic live difference factors over the
two affine static representatives of an anchor and its companion. -/
theorem MainTheorem.Eq30.semanticLiveRawStaticCharacter_eq_affinePair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (frequency : HVertex (termOneD1StaticIndex data) V)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (anchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static)
    (difference : HVertex data.source.simultaneousLiveIndex V) :
    let e := termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
    let translation := MainTheorem.Eq30.semanticLiveRawSplitAssignment
      data hnormal difference
    let companion := anchor.1 + translation
    hCharacter B frequency translation.1 =
      hCharacter B frequency
          (e.symm (termOneD1StaticPrefixTailValues data anchor.1.1, 0) +
            ((e anchor.1.1).2 : HVertex (termOneD1StaticIndex data) V)) *
        hCharacter B frequency
          (e.symm (termOneD1StaticPrefixTailValues data companion.1, 0) +
            ((e companion.1).2 : HVertex (termOneD1StaticIndex data) V)) := by
  dsimp only
  rw [MainTheorem.Eq30.semanticLiveRawSplitAssignment_static_eq_affinePair
    data hnormal hb static anchor difference]
  let e := termOneD1StaticPrefixTailKernelEquiv
    (V := V) data hb
  let translation := MainTheorem.Eq30.semanticLiveRawSplitAssignment
    data hnormal difference
  let companion := anchor.1 + translation
  let first : HVertex (termOneD1StaticIndex data) V :=
    e.symm (termOneD1StaticPrefixTailValues data anchor.1.1, 0) +
      ((e anchor.1.1).2 : HVertex (termOneD1StaticIndex data) V)
  let second : HVertex (termOneD1StaticIndex data) V :=
    e.symm (termOneD1StaticPrefixTailValues data companion.1, 0) +
      ((e companion.1).2 : HVertex (termOneD1StaticIndex data) V)
  change hCharacter B frequency (fun i => first i + second i) =
    hCharacter B frequency first * hCharacter B frequency second
  exact hCharacter_add_right B frequency first second

/-- The raw-static character of a two-copy semantic square factors over the
two affine static representatives conditioned on the same semantic static
assignment. -/
theorem MainTheorem.Eq30.semanticLiveRawStaticCharacter_eq_affineAssignmentPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (frequency : HVertex (termOneD1StaticIndex data) V)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (first second : HVertex data.source.simultaneousLiveIndex V) :
    let e := termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
    let firstRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, first)
    let secondRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, second)
    hCharacter B frequency
        (MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal (first + second)).1 =
      hCharacter B frequency
          (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
            ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V)) *
        hCharacter B frequency
          (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
            ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V)) := by
  dsimp only
  rw [termOneD1StaticPrefixTail_affineRepresentative_eq data hb]
  rw [termOneD1StaticPrefixTail_affineRepresentative_eq data hb]
  rw [← hCharacter_add_right]
  apply congrArg (hCharacter B frequency)
  have hlive :
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal (first + second) =
        MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal first +
          MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal second := by
    unfold MainTheorem.Eq30.semanticLiveRawSplitAssignment
    simp_rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
    let firstRaw :=
      tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim 0 first)
    let secondRaw :=
      tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim 0 second)
    have hfull :
        tupleLinearMapAction
            (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
            (Sum.elim 0 (first + second)) =
          firstRaw + secondRaw := by
      unfold firstRaw secondRaw
      rw [← tupleLinearMapAction_add]
      apply congrArg
      funext coordinate
      cases coordinate <;> simp
    rw [hfull, MainTheorem.Eq30.rawSplitAssignmentEquiv_add]
    rfl
  rw [hlive]
  simp only [Prod.fst_add]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_static_add_live
    data hnormal static first]
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_static_add_live
    data hnormal static second]
  dsimp only [Prod.fst_add]
  funext coordinate
  simp only [Pi.add_apply]
  calc
    _ =
        (MainTheorem.Eq30.semanticStaticRawSplitAssignment
              data hnormal static).1 coordinate +
            (MainTheorem.Eq30.semanticStaticRawSplitAssignment
              data hnormal static).1 coordinate +
          ((MainTheorem.Eq30.semanticLiveRawSplitAssignment
                data hnormal first).1 coordinate +
            (MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal second).1 coordinate) := by
      rw [add_self_eq_zero_of_f2, zero_add]
    _ = _ := by abel

/-- The two-copy affine kernel integrand, with its raw static character
distributed to the two copies. This is the square used before the affine conditional Parseval
step in TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneD1AffineStaticKernelPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (frequency : HVertex (termOneD1StaticIndex data) V)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (first second : HVertex data.source.simultaneousLiveIndex V)
    (liveWeight : ℝ) :
    let e := termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
    let firstRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, first)
    let secondRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, second)
    termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
              ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            firstRaw.2 *
          termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
              ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            secondRaw.2 *
        (hCharacter B frequency
            (MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal (first + second)).1 * liveWeight) =
      (termOneD1CommonAmbientSplitRowFactor data F s
              (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
                ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
              firstRaw.2 *
            hCharacter B frequency
              (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
                ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))) *
          (termOneD1CommonAmbientSplitRowFactor data F s
              (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
                ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
              secondRaw.2 *
            hCharacter B frequency
              (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
                ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))) *
        liveWeight := by
  dsimp only
  rw [MainTheorem.Eq30.semanticLiveRawStaticCharacter_eq_affineAssignmentPair
    data hnormal hb B frequency static first second]
  ring

/-- The two raw static characters and the raw live character in one
two-copy row square recombine to the original signed semantic character.
This is the step immediately before the sum over the eleven frequency blocks
`W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29) in TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneD1AffinePairCharacters_eq_semanticDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (liveFrequency : HVertex data.source.simultaneousLiveIndex V)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (first second : HVertex data.source.simultaneousLiveIndex V) :
    let e := termOneD1StaticPrefixTailKernelEquiv
      (V := V) data hb
    let rawFrequency := MainTheorem.Eq30.splitSemanticToRawFrequency
      data hnormal
        ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
          liveFrequency)
    let firstRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, first)
    let secondRaw := MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, second)
    (termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
              ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            firstRaw.2 *
          hCharacter B rawFrequency.1
            (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
              ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))) *
        (termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
              ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            secondRaw.2 *
          hCharacter B rawFrequency.1
            (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
              ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))) *
      hCharacter B rawFrequency.2
        (MainTheorem.Eq30.semanticLiveRawSplitAssignment
          data hnormal (first + second)).2 =
      termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data firstRaw.1, 0) +
              ((e firstRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            firstRaw.2 *
        termOneD1CommonAmbientSplitRowFactor data F s
            (e.symm (termOneD1StaticPrefixTailValues data secondRaw.1, 0) +
              ((e secondRaw.1).2 : HVertex (termOneD1StaticIndex data) V))
            secondRaw.2 *
          hCharacter B liveFrequency (first + second) := by
  dsimp only
  rw [← MainTheorem.Eq30.termOneD1AffineStaticKernelPairCharacter
    data hnormal hb B F s]
  rw [← MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawSplit
    data hnormal B]

/-- Apply the anchor/difference change of variables simultaneously to the `M₁`
and `M₃` coefficient squares, preserving the alternating `M₁/M₃/M₁/M₃` order of
the Lemma 7.2 aggregate. -/
theorem MainTheorem.Eq30.avg_four_rawSplitFibers_eq_anchorDifferences
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (weight :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic →
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic →
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic →
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic → ℝ) :
    Probability.avg (fun first₁ =>
      Probability.avg (fun third₁ =>
        Probability.avg (fun first₂ =>
          Probability.avg (fun third₂ =>
            weight first₁ third₁ first₂ third₂)))) =
      Probability.avg (fun firstAnchor =>
        Probability.avg (fun thirdAnchor =>
          Probability.avg (fun firstDifference :
              HVertex data.source.simultaneousLiveIndex V =>
            Probability.avg (fun thirdDifference :
                HVertex data.source.simultaneousLiveIndex V =>
              let firstEquiv :=
                MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                  data hnormal firstStatic
              let thirdEquiv :=
                MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                  data hnormal thirdStatic
              weight firstAnchor thirdAnchor
                (firstEquiv
                  (firstEquiv.symm firstAnchor + firstDifference))
                (thirdEquiv
                  (thirdEquiv.symm thirdAnchor + thirdDifference)))))) := by
  let firstEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal firstStatic
  let thirdEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal thirdStatic
  let : Nonempty (MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal firstStatic) := ⟨firstEquiv 0⟩
  let : Nonempty (MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal thirdStatic) := ⟨thirdEquiv 0⟩
  calc
    _ = Probability.avg (fun first₁ =>
        Probability.avg (fun first₂ =>
          Probability.avg (fun third₁ =>
            Probability.avg (fun third₂ =>
              weight first₁ third₁ first₂ third₂)))) := by
      apply Probability.avg_eq_of_const
      intro first₁
      rw [Probability.avg_avg_comm]
    _ = Probability.avg (fun firstAnchor =>
        Probability.avg (fun firstDifference :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun third₁ =>
            Probability.avg (fun third₂ =>
              weight firstAnchor third₁
                (firstEquiv
                  (firstEquiv.symm firstAnchor + firstDifference))
                third₂)))) := by
      exact
        MainTheorem.Eq30.avg_pair_fixedSemanticStaticRawSplitFiber_eq_anchorDifference
          data hnormal firstStatic
            (fun first₁ first₂ =>
              Probability.avg (fun third₁ =>
                Probability.avg (fun third₂ =>
                  weight first₁ third₁ first₂ third₂)))
    _ = Probability.avg (fun firstAnchor =>
        Probability.avg (fun firstDifference :
            HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun thirdAnchor =>
            Probability.avg (fun thirdDifference :
                HVertex data.source.simultaneousLiveIndex V =>
              weight firstAnchor thirdAnchor
                (firstEquiv
                  (firstEquiv.symm firstAnchor + firstDifference))
                (thirdEquiv
                  (thirdEquiv.symm thirdAnchor + thirdDifference)))))) := by
      apply Probability.avg_eq_of_const
      intro firstAnchor
      apply Probability.avg_eq_of_const
      intro firstDifference
      exact
        MainTheorem.Eq30.avg_pair_fixedSemanticStaticRawSplitFiber_eq_anchorDifference
          data hnormal thirdStatic
            (fun third₁ third₂ =>
              weight firstAnchor third₁
                (firstEquiv
                  (firstEquiv.symm firstAnchor + firstDifference)) third₂)
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro firstAnchor
      rw [Probability.avg_avg_comm]

/-- Reindex the two `M₁` and two `M₃` semantic live averages simultaneously onto
their raw fibers over fixed semantic static assignments, keeping the paper's alternating
`M₁/M₃/M₁/M₃` order. -/
theorem MainTheorem.Eq30.avg_four_fixedSemanticStatic_eq_rawSplitFibers
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (weight :
      HVertex data.source.simultaneousLiveIndex V →
        HVertex data.source.simultaneousLiveIndex V →
          HVertex data.source.simultaneousLiveIndex V →
            HVertex data.source.simultaneousLiveIndex V → ℝ) :
    Probability.avg (fun first₁ =>
      Probability.avg (fun third₁ =>
        Probability.avg (fun first₂ =>
          Probability.avg (fun third₂ =>
            weight first₁ third₁ first₂ third₂)))) =
      Probability.avg (fun first₁ :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun third₁ :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          Probability.avg (fun first₂ :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal firstStatic =>
            Probability.avg (fun third₂ :
                MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                  data hnormal thirdStatic =>
              weight
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm first₁.1).2
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm third₁.1).2
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm first₂.1).2
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal).symm third₂.1).2)))) := by
  rw [MainTheorem.Eq30.avg_fixedSemanticStatic_eq_rawSplitFiber
    data hnormal firstStatic]
  apply congrArg Probability.avg
  funext first₁
  rw [MainTheorem.Eq30.avg_fixedSemanticStatic_eq_rawSplitFiber
    data hnormal thirdStatic]
  apply congrArg Probability.avg
  funext third₁
  rw [MainTheorem.Eq30.avg_fixedSemanticStatic_eq_rawSplitFiber
    data hnormal firstStatic]
  apply congrArg Probability.avg
  funext first₂
  rw [MainTheorem.Eq30.avg_fixedSemanticStatic_eq_rawSplitFiber
    data hnormal thirdStatic]


end Grassmann.Pseudorandom
