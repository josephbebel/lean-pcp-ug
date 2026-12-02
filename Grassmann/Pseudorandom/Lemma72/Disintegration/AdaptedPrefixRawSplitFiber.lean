import Grassmann.Pseudorandom.Lemma72.Disintegration.SemanticRawSplitAssignment

/-!
# Adapted prefixes and raw-split fibers

Averaging identities for the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation
(30), the term pairing `M₁` with `M₃`.

An assignment of vectors of `V` to the coordinates of the basis (26) is called *semantic*; the
same assignment written in the coordinates of the form-(18) basis is called *raw*. Both coordinate
sets are split into a *static* block (the coordinates held fixed in Section 7: `g, r, v`,
`Δtail, Ω₁, Ω₂`, `Γ, Γ̄, w, Ψ₇b`) and a *live* block (the variables of `K₁, …, K₄`, which are
Fourier-expanded), and
`MainTheorem.Eq30.semanticRawSplitAssignmentEquiv` is the coordinate change between the split
semantic and raw assignments. The *adapted prefix* (`termOneD1StaticPrefixLinear`) is a linear
readout of the raw static block.

The file proves:
* how the adapted prefix behaves on two raw images of one semantic static assignment;
* that the normalized sum of prefix characters is the projector onto pairs with a common adapted
  prefix (`FullSharedPrefixPair`), in both directions;
* the fiber `FixedSemanticStaticRawSplitFiber` of raw assignments over a fixed semantic static
  assignment, its parametrization by semantic live assignments, and its cardinality;
* that averages over such fibers equal free averages against normalized fiber indicators, for one
  point and for the four points of the Lemma 7.2 average.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Fix a semantic static assignment and two semantic live assignments `first`, `second`. The
adapted prefixes of their raw images add up to `MainTheorem.Eq30.paperAdaptedPrefix` of
`first + second`. In particular two raw images of the same semantic static assignment have
different adapted prefixes in general. -/
theorem MainTheorem.Eq30.sameSemanticStatic_rawPrefix_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (first second :
      HVertex data.source.simultaneousLiveIndex V) :
    let firstRaw :=
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, first)
    let secondRaw :=
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal (static, second)
    termOneD1StaticPrefixLinear data hb firstRaw.1 +
        termOneD1StaticPrefixLinear data hb secondRaw.1 =
      MainTheorem.Eq30.paperAdaptedPrefix
        data hnormal 0 (first + second) := by
  dsimp only
  rw [
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_static_add_live
      data hnormal static first,
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_static_add_live
      data hnormal static second
  ]
  simp only [Prod.fst_add, map_add]
  rw [
    MainTheorem.Eq30.termOneD1StaticPrefixLinear_semanticLiveTranslation
      data hnormal hb first,
    MainTheorem.Eq30.termOneD1StaticPrefixLinear_semanticLiveTranslation
      data hnormal hb second,
    MainTheorem.Eq30.paperAdaptedPrefix_add_live
      data hnormal 0 first second
  ]
  -- The adapted prefix of the common semantic static assignment appears twice and cancels
  -- over `F₂`.
  let base :=
    termOneD1StaticPrefixLinear data hb
      (MainTheorem.Eq30.semanticStaticRawSplitAssignment
        data hnormal static).1
  let firstShift :=
    MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 first
  let secondShift :=
    MainTheorem.Eq30.paperAdaptedPrefix data hnormal 0 second
  change
    (base + firstShift) + (base + secondShift) =
      firstShift + secondShift
  calc
    _ = (base + base) + (firstShift + secondShift) := by
      abel
    _ = firstShift + secondShift := by
      rw [add_self_eq_zero_of_f2, zero_add]

/-- A cardinality-normalized finite indicator is the uniform projector onto
its supporting subtype. -/
theorem avg_mul_card_indicator_eq_avg_subtype
    {X P : Type*} [Fintype X] [Fintype P] [Nonempty P]
    (pred : X → Prop) [DecidablePred pred]
    [Fintype {x : X // pred x}] [Nonempty {x : X // pred x}]
    (hcard : (Fintype.card X : ℝ) =
      Fintype.card {x : X // pred x} * Fintype.card P)
    (weight : X → ℝ) :
    Probability.avg (fun x => weight x *
      ((Fintype.card P : ℝ) * if pred x then 1 else 0)) =
      Probability.avg (fun x : {x : X // pred x} => weight x) := by
  classical
  have hsum :
      (∑ x : X, if pred x then weight x else 0) =
        ∑ x : {x : X // pred x}, weight x := by
    calc
      _ = ∑ x ∈ Finset.univ.filter pred, weight x := by
        rw [Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_subtype
        intro x
        simp
  have hscaled :
      (∑ x : X, weight x *
        ((Fintype.card P : ℝ) * if pred x then 1 else 0)) =
        (∑ x : {x : X // pred x}, weight x) * Fintype.card P := by
    calc
      _ = ∑ x : X,
          (if pred x then weight x else 0) * Fintype.card P := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> ring
      _ = _ := by
        rw [← Finset.sum_mul]
        rw [hsum]
  have hP : (Fintype.card P : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsubtype : (Fintype.card {x : X // pred x} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Probability.avg
  rw [hscaled, hcard]
  field_simp

/-- The normalized pulled-back prefix-character sum is the exact projector
onto pairs of raw static assignments with a common adapted prefix.  This is
the finite Fourier form of the `FullSharedPrefixPair` conditioning used in
TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.avg_mul_sum_staticPrefixCharacters_eq_sharedPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight : HVertex (termOneD1StaticIndex data) V →
      HVertex (termOneD1StaticIndex data) V → ℝ) :
    Probability.avg (fun pair : HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1StaticIndex data) V =>
      weight pair.1 pair.2 *
        ∑ frequency : HVertex (Fin (termOneD1PrefixLength data)) V,
          hCharacter B
              (termOneD1StaticPrefixFrequency data hb frequency)
              pair.1 *
            hCharacter B
              (termOneD1StaticPrefixFrequency data hb frequency)
              pair.2) =
      Probability.avg (fun pair : FullSharedPrefixPair
          (termOneD1StaticPrefixTailKernelEquiv
            (V := V) data hb) =>
        weight pair.1.1 pair.1.2) := by
  classical
  let e := termOneD1StaticPrefixTailKernelEquiv
    (V := V) data hb
  let hasSharedPrefix := fun pair :
      HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1StaticIndex data) V =>
    (e pair.1).1.1 = (e pair.2).1.1
  simp_rw [sum_termOneD1StaticPrefixFrequency_characters_eq_sharedPrefix data hb B hB]
  simp_rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
  change Probability.avg (fun pair => weight pair.1 pair.2 *
      ((Fintype.card
        (HVertex (Fin (termOneD1PrefixLength data)) V) : ℝ) *
        if hasSharedPrefix pair then 1 else 0)) = _
  let : Nonempty {pair :
      HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1StaticIndex data) V //
      hasSharedPrefix pair} := ⟨⟨(0, 0), by simp [hasSharedPrefix, e]⟩⟩
  apply avg_mul_card_indicator_eq_avg_subtype
    (P := HVertex (Fin (termOneD1PrefixLength data)) V)
    hasSharedPrefix
  exact card_termOneD1StaticPair_eq_sharedPrefix_mul_prefix (V := V) data hb

/-- A three-fold average sharing its first coordinate equals a free pair
average weighted by a card-normalized diagonal indicator: fixing a shared `s : S` and averaging
two independent `L`-valued variables is the same as averaging over two free
`S × L` points and restricting to the diagonal in the `S`-coordinate. This is the finite
averaging identity behind the `FullSharedPrefixPair` conditioning. -/
theorem avg_avg_avg_eq_avg_avg_mul_card_diagIndicator
    {S L : Type*} [Fintype S] [Fintype L] [Nonempty S] [Nonempty L]
    [DecidableEq S] (G : (S × L) → (S × L) → ℝ) :
    Probability.avg (fun s : S =>
        Probability.avg (fun u : L => Probability.avg (fun u' : L => G (s, u) (s, u')))) =
      Probability.avg (fun x : S × L => Probability.avg (fun y : S × L =>
        (Fintype.card S : ℝ) * (if x.1 = y.1 then 1 else 0) * G x y)) := by
  classical
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hL : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (∑ x : S × L, ∑ y : S × L,
        (Fintype.card S : ℝ) * (if x.1 = y.1 then 1 else 0) * G x y) =
      (Fintype.card S : ℝ) * ∑ s : S, ∑ u : L, ∑ u' : L, G (s, u) (s, u') := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have step : ∀ c : S,
        (∑ d : L, (Fintype.card S : ℝ) * (if a = c then 1 else 0) * G (a, b) (c, d)) =
          if a = c then (Fintype.card S : ℝ) * ∑ d : L, G (a, b) (c, d) else 0 := by
      intro c
      split_ifs with h
      · rw [← Finset.mul_sum, mul_one]
      · simp
    simp_rw [step]
    rw [Finset.sum_ite_eq Finset.univ a
      (fun c => (Fintype.card S : ℝ) * ∑ d : L, G (a, b) (c, d))]
    simp
  simp only [Probability.avg, Fintype.card_prod]
  simp only [← Finset.sum_div]
  rw [key]
  push_cast
  field_simp

/-- An average over `FullSharedPrefixPair` (pairs of raw static assignments with a common adapted
prefix) equals the free average over two raw static assignments, weighted by the sum of prefix
characters that detects the common prefix. This is
`avg_mul_sum_staticPrefixCharacters_eq_sharedPair` read from right to left. -/
theorem MainTheorem.Eq30.avg_fullSharedPrefixPair_eq_avg_avg_mul_sum_staticPrefixCharacters
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight : HVertex (termOneD1StaticIndex data) V →
      HVertex (termOneD1StaticIndex data) V → ℝ) :
    Probability.avg (fun pair : FullSharedPrefixPair
        (termOneD1StaticPrefixTailKernelEquiv
          (V := V) data hb) =>
      weight pair.1.1 pair.1.2) =
      Probability.avg (fun pair : HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1StaticIndex data) V =>
        weight pair.1 pair.2 *
          ∑ frequency : HVertex (Fin (termOneD1PrefixLength data)) V,
            hCharacter B
                (termOneD1StaticPrefixFrequency data hb frequency)
                pair.1 *
              hCharacter B
                (termOneD1StaticPrefixFrequency data hb frequency)
                pair.2) :=
  (MainTheorem.Eq30.avg_mul_sum_staticPrefixCharacters_eq_sharedPair
    data hb B hB weight).symm

/-- The fiber of raw static/live assignments whose semantic static component (under the inverse of
`semanticRawSplitAssignmentEquiv`) is the fixed assignment `static`. -/
abbrev MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :=
  { value :
      HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V //
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm value).1 = static }

/-- For a fixed semantic static assignment, the coordinate change
`semanticRawSplitAssignmentEquiv` identifies semantic live assignments with the raw
static/live fiber over it. The raw static component varies with the live
assignment; the fiber condition is on the semantic static component. -/
noncomputable def MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    HVertex data.source.simultaneousLiveIndex V ≃
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal static where
  toFun live := by
    refine ⟨MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, live), ?_⟩
    rw [(MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm_apply_apply]
  invFun raw :=
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm raw).2
  left_inv live := by
    exact congrArg Prod.snd
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm_apply_apply (static, live))
  right_inv raw := by
    apply Subtype.ext
    let restored :=
      (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm raw.1
    calc
      MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal
          (static, restored.2) =
          MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal restored := by
        apply congrArg
        exact Prod.ext raw.property.symm rfl
      _ = raw :=
        (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal).apply_symm_apply raw.1

/-- The inverse of `fixedSemanticStaticRawSplitEquiv` is the semantic live component of the raw
point, independently of the fixed semantic static assignment. -/
theorem MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv_symm_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (raw : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static) :
    (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
        data hnormal static).symm raw =
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm raw.1).2 :=
  rfl

/-- An average over semantic live assignments at a fixed semantic static assignment equals the
average over the corresponding raw fiber; the integrand may read both the semantic live value and
its raw image. -/
theorem MainTheorem.Eq30.avg_fixedSemanticStatic_eq_rawSplitFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (weight : HVertex data.source.simultaneousLiveIndex V → ℝ) :
    Probability.avg weight =
      Probability.avg (fun raw :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal static =>
        weight
          ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal).symm raw.1).2) := by
  let e :=
    MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv data hnormal static
  let fiberWeight :=
    fun raw :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal static =>
      weight
        ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal).symm raw.1).2
  have h := avg_comp_equiv e fiberWeight
  change Probability.avg (fun live => fiberWeight (e live)) =
    Probability.avg fiberWeight at h
  simpa [e, fiberWeight,
    MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv] using h

/-- Cardinality of the raw fiber: the number of raw static/live assignments equals the size of
the fiber over a fixed semantic static assignment times the number of semantic static
assignments. -/
theorem MainTheorem.Eq30.card_termOneD1StaticLive_eq_fixedSemanticStaticRawSplitFiber_mul_semanticStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    (Fintype.card
        (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) : ℝ) =
      (Fintype.card
          (MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal static) : ℝ) *
        Fintype.card (HVertex (data.source.simultaneousStaticIndex A) V) := by
  have h1 : Fintype.card
      (HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V) =
      Fintype.card
        (HVertex (data.source.simultaneousStaticIndex A) V ×
          HVertex data.source.simultaneousLiveIndex V) :=
    (Fintype.card_congr
      (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal)).symm
  rw [h1, Fintype.card_prod]
  have h2 : Fintype.card (HVertex data.source.simultaneousLiveIndex V) =
      Fintype.card
        (MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal static) :=
    Fintype.card_congr
      (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv data hnormal static)
  rw [h2]
  push_cast
  ring

/-- An average over the raw fiber over a fixed semantic static assignment, of a weight that only
reads the raw pair, equals the free raw-pair average of that weight against a
card-normalized indicator of the fiber condition. This is
`avg_mul_card_indicator_eq_avg_subtype` together with the cardinality identity above; it frees
the anchor and companion points of the Lemma 7.2 average from their fibers. -/
theorem MainTheorem.Eq30.avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (weight : HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1LiveIndex data) V → ℝ) :
    Probability.avg (fun a : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal static =>
        weight a.1) =
      Probability.avg (fun x : HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V =>
        weight x *
          ((Fintype.card (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
            (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                data hnormal).symm x).1 = static then 1 else 0))) := by
  classical
  have : Nonempty (HVertex (data.source.simultaneousStaticIndex A) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex data.source.simultaneousLiveIndex V) := ⟨fun _ => 0⟩
  have : Nonempty (MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal static) :=
    Nonempty.map (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv data hnormal static)
      ‹Nonempty (HVertex data.source.simultaneousLiveIndex V)›
  symm
  exact avg_mul_card_indicator_eq_avg_subtype
    (P := HVertex (data.source.simultaneousStaticIndex A) V)
    (fun x => ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm x).1 = static)
    (MainTheorem.Eq30.card_termOneD1StaticLive_eq_fixedSemanticStaticRawSplitFiber_mul_semanticStatic
      data hnormal static)
    weight

/-- Four-point version: a quadruple nested average over two pairs of raw fibers (one pair over
`firstStatic`, one pair over `thirdStatic`) equals the quadruple average over four free raw
static/live pairs, weighted by the same kernel `G` times four card-normalized fiber indicators
(one per point). It follows by applying
`avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator` at each of the four points. In
Lemma 7.2 this matches the source side of the average, where the anchor and companion points lie
in fibers, with the target side, where they range freely. -/
theorem MainTheorem.Eq30.avg_avg_avg_avg_fixedSemanticStaticRawSplitFiber_eq_avg_avg_avg_avg_free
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
    (G :
      (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V) →
        (HVertex (termOneD1StaticIndex data) V ×
            HVertex (termOneD1LiveIndex data) V) →
          (HVertex (termOneD1StaticIndex data) V ×
              HVertex (termOneD1LiveIndex data) V) →
            (HVertex (termOneD1StaticIndex data) V ×
                HVertex (termOneD1LiveIndex data) V) → ℝ) :
    Probability.avg (fun firstAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal firstStatic =>
      Probability.avg (fun thirdAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal thirdStatic =>
        Probability.avg (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            G firstAnchor.1 thirdAnchor.1
              firstCompanion.1 thirdCompanion.1)))) =
      Probability.avg (fun firstAnchor :
          HVertex (termOneD1StaticIndex data) V ×
            HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun thirdAnchor :
            HVertex (termOneD1StaticIndex data) V ×
              HVertex (termOneD1LiveIndex data) V =>
          Probability.avg (fun firstCompanion :
              HVertex (termOneD1StaticIndex data) V ×
                HVertex (termOneD1LiveIndex data) V =>
            Probability.avg (fun thirdCompanion :
                HVertex (termOneD1StaticIndex data) V ×
                  HVertex (termOneD1LiveIndex data) V =>
              G firstAnchor thirdAnchor firstCompanion thirdCompanion *
                ((Fintype.card
                    (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
                  (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm firstAnchor).1 = firstStatic then
                    1 else 0)) *
                ((Fintype.card
                    (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
                  (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm thirdAnchor).1 = thirdStatic then
                    1 else 0)) *
                ((Fintype.card
                    (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
                  (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm firstCompanion).1 = firstStatic then
                    1 else 0)) *
                ((Fintype.card
                    (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
                  (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm thirdCompanion).1 = thirdStatic then
                    1 else 0)))))) := by
  classical
  let X := HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1LiveIndex data) V
  let cardInd : X → HVertex (data.source.simultaneousStaticIndex A) V → ℝ :=
    fun x s => (Fintype.card (HVertex (data.source.simultaneousStaticIndex A) V) : ℝ) *
      (if ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal).symm x).1 = s then 1 else 0)
  let weightC : X → X → X → ℝ := fun firstAnchor thirdAnchor firstCompanion =>
    Probability.avg (fun thirdCompanion :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal thirdStatic =>
      G firstAnchor thirdAnchor firstCompanion thirdCompanion.1)
  let weightB : X → X → ℝ := fun firstAnchor thirdAnchor =>
    Probability.avg (fun firstCompanion :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal firstStatic =>
      weightC firstAnchor thirdAnchor firstCompanion.1)
  let weightA : X → ℝ := fun firstAnchor =>
    Probability.avg (fun thirdAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber data hnormal thirdStatic =>
      weightB firstAnchor thirdAnchor.1)
  have hLHS :
      (Probability.avg (fun firstAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun thirdAnchor :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          Probability.avg (fun firstCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal firstStatic =>
            Probability.avg (fun thirdCompanion :
                MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                  data hnormal thirdStatic =>
              G firstAnchor.1 thirdAnchor.1
                firstCompanion.1 thirdCompanion.1))))) =
      Probability.avg (fun firstAnchor :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic => weightA firstAnchor.1) := rfl
  rw [hLHS,
    MainTheorem.Eq30.avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator
      data hnormal firstStatic weightA]
  have weightA_eq : ∀ firstAnchor : X, weightA firstAnchor =
      Probability.avg (fun thirdAnchor : X =>
        weightB firstAnchor thirdAnchor * cardInd thirdAnchor thirdStatic) :=
    fun firstAnchor =>
      MainTheorem.Eq30.avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator
        data hnormal thirdStatic (weightB firstAnchor)
  simp only [weightA_eq]
  have weightB_eq : ∀ firstAnchor thirdAnchor : X, weightB firstAnchor thirdAnchor =
      Probability.avg (fun firstCompanion : X =>
        weightC firstAnchor thirdAnchor firstCompanion *
          cardInd firstCompanion firstStatic) :=
    fun firstAnchor thirdAnchor =>
      MainTheorem.Eq30.avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator
        data hnormal firstStatic (weightC firstAnchor thirdAnchor)
  simp only [weightB_eq]
  have weightC_eq : ∀ firstAnchor thirdAnchor firstCompanion : X,
      weightC firstAnchor thirdAnchor firstCompanion =
      Probability.avg (fun thirdCompanion : X =>
        G firstAnchor thirdAnchor firstCompanion thirdCompanion *
          cardInd thirdCompanion thirdStatic) :=
    fun firstAnchor thirdAnchor firstCompanion =>
      MainTheorem.Eq30.avg_fixedSemanticStaticRawSplitFiber_eq_avg_mul_card_indicator
        data hnormal thirdStatic (G firstAnchor thirdAnchor firstCompanion)
  simp only [weightC_eq]
  apply Probability.avg_eq_of_const
  intro firstAnchor
  rw [← avg_mul_right]
  apply Probability.avg_eq_of_const
  intro thirdAnchor
  rw [mul_assoc, ← avg_mul_right]
  apply Probability.avg_eq_of_const
  intro firstCompanion
  rw [mul_assoc, ← avg_mul_right]
  apply Probability.avg_eq_of_const
  intro thirdCompanion
  ring


end Grassmann.Pseudorandom
