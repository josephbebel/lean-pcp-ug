import PCP.BGHSV05.ConstraintCircuit.VertexClassCosets

/-!
# The combined vertex-class index for `UniColorConstraint.bundledConstraint`

This file is part of the circuit-size analysis of the algebraic CSP built from a generalized de
Bruijn graph coloring (Section 6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*). It partitions the vertices of the de Bruijn graph into
`O(t^2)` classes, each a coset of a coordinate subspace, on which the local constraint is constant,
and assembles the resulting small circuit for the bundled constraint polynomial.

`bundledConstraint_circuit_exists` (in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) gives a
polynomial-size circuit for `UniColorConstraint.bundledConstraint`, *conditional* on a
`classOf : V → Fin k` that partitions the whole vertex set `V` into `k` classes, each a literal
`binarySpanFinset` coset image under `vertexEmbed` (`hClassImg`), on which the local rule is
constant (via a chosen representative `rep : Fin k → V`, `hLocalWeight`).

`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets` proves the ingredients this needs, per family, in
the seven-family taxonomy (`generic`, `nodeSpecial`, `family1`, `family2Node`, `family2Residual`,
`family3Root`, `family3Other`). This file supplies one combined index type, unifying the seven
families' own index sets into a single `Fintype`, and the two maps `classOf : V → CombinedIdx` /
`rep : CombinedIdx → V` witnessing that every vertex lies in exactly one combined class, on a
literal coset.

## Why the index is finer than the families

Three of the seven families' `_eq_bitFix` identities are **not** single cosets on their own:
`family2ResidualClassOf`, `family3RootClassOf _ _ 2 _`, and `family3OtherClassOf` each fix some
bit-positions *plus* a range condition (`decide (bitField _ lo n = 0) = b`) that is a single coset
only on the `true` (all-zero, `allZeroRange_class_eq_bitFix`) branch; on the `false` branch it is a
disjoint union of `O(n)` leftmost-bit cosets (`leftmostBit_class_eq_bitFix`, one per position
`r < n`). `family3RootClassOf _ _ 3 _` is a disjoint union of exactly *two* cosets
(`family3RootClassOf_three_eq_union`/`_disjoint`), unconditionally. Every one of these finer pieces
needs its own slot in the combined index, or `hClassImg` (equality to *one* coset) is false for the
coarser slot. This is why `Family2ResIdx`/`Family3RootIdx`/`Family3OtherIdx` below are not the
shapes `Bool × Bool`/`Fin 4 × Bool`/`{L // isFamily3OtherLayer t L} × Bool × Bool` one might
expect: they carry an extra `Unit ⊕ Fin (t - 1)`-shaped (or, for `family3Root`'s `r = 3`, `Bool`)
piece recording which of the sub-branch's cosets a vertex is in.

Also, at `Family2`'s own layer, `nodeClassOf`'s `(b1, b2, b3) = (false, true, false)` pattern is
*not* atomic either: `nodeClassOf_T2_eq_union_family2Residual` shows it is the union of the two
`family2ResidualClassOf` classes. `Family2NodeIdx` excludes that pattern (a 14-of-16 subtype), and
the excluded slice is covered by `Family2ResIdx` instead.

Finally, the generic layer `lastLayer t` contains the two graph-predecessors of `headVertex`, and
its two `genericClassOf` classes are split further (`HeadPredIdx`; see the section "The
`lastLayer` head-predecessor split").
-/

namespace PCP.BGHSV05
section
namespace BundledPartition

open scoped Classical

noncomputable section

variable (t : ℕ)

/-- The layer of `headVertex`'s two graph-predecessors: `(t+3)^2 - 1`, the last layer before
wraparound back to layer `0`. -/
def lastLayer (t : ℕ) : Fin ((t + 3) ^ 2) :=
  ⟨(t + 3) ^ 2 - 1, by
    have h : 0 < (t + 3) ^ 2 := by positivity
    omega⟩

/-! ## Part 1: the combined index type -/

/-- Generic layers, two classes each (`genericClassOf`), **excluding `lastLayer`**: `lastLayer` is
itself generic (`isGenericLayer_lastLayer`), but `headVertex`'s two graph-predecessors sit inside
its two `genericClassOf` classes, and the local rule (which reads `codeFor` at a vertex's
successors) differs at each of them from the rest of its class (see the `lastLayer`
head-predecessor split below), so `lastLayer` is indexed by `HeadPredIdx` instead. -/
abbrev GenericIdx : Type :=
  {L : Fin ((t + 3) ^ 2) // isGenericLayer t L ∧ L ≠ lastLayer t} × Bool

/-- Node-special layers (`2 ≤ i ≤ t`), sixteen classes each (`nodeClassOf`). -/
abbrev NodeSpecialIdx : Type :=
  {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} × (Bool × Bool × Bool × Bool)

/-- `Family1` layers, two classes each (`genericClassOf`, same shape as the generic family). -/
abbrev Family1Idx : Type := {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool

/-- `Family2`'s own (single) layer, fourteen of the sixteen `nodeClassOf` bit-patterns — excluding
`(b1, b2, b3) = (false, true, false)`, which is covered by `Family2ResIdx` instead (see the module
docstring). -/
abbrev Family2NodeIdx : Type :=
  {p : Bool × Bool × Bool × Bool // ¬ (p.2.1 = false ∧ p.2.2.1 = true ∧ p.2.2.2 = false)}

/-- `Family2`'s own (single) layer, the residual classes covering the excluded pattern
(`family2ResidualClassOf`). `bK = true` (`Sum.inl ()`) is the single all-zero coset; `bK = false`
splits into `t - 1` leftmost-bit cosets, one per `r : Fin (t - 1)` (`Sum.inr r`). -/
abbrev Family2ResIdx : Type := Bool × (Unit ⊕ Fin (t - 1))

/-- **The split of the `family3RootClassOf _ 0 true` coset**, with the same `Unit ⊕ Fin _` shape as
`HeadPredIdx`. The coset `family3RootClassOf t (theFamily3RootLayer t) 0 true` fixes bit `0` to
`true` and bits `t + 1, t + 2` to `false` (`family3RootClassOf_zero_eq_bitFix`) and is free on the
remaining `t` bits `1, …, t`. `Sum.inl ()` is the single point of that coset agreeing with
`headTarget t` on all `t` free bits; `Sum.inr r` is the `r`-th leftmost-disagreement-with-
`headTarget` coset over those `t` free bits. Only `bFlip = true` is split. `headVertex` itself does
not lie in this coset (its bit `0` is clear, `bitAt_headTarget`); it is alone in the
`family3RootCond t 1` slot (`classOf_eq_family3RootOne_iff`). -/
abbrev HeadIdx (t : ℕ) : Type := Unit ⊕ Fin t

/-- `Family3Root`'s own (single) layer (`family3RootClassOf`), finely split so every slot is a
single coset:
* `r = 0` (`Unit ⊕ HeadIdx t`: `Sum.inl ()` is `bFlip = false`, a plain coset
  (`family3RootClassOf_zero_eq_bitFix`); `Sum.inr` is `bFlip = true`, further split by `HeadIdx t`
  into a singleton and `t` leftmost-disagreement cosets, see `HeadIdx`'s docstring),
* `r = 1, bFlip = false` (`Unit`; `bFlip = true` is empty, `family3RootClassOf_one_true_eq_empty`,
  and is omitted from the index),
* `r = 2, bFlip = true` (`Unit`, a plain coset, `family3RootClassOf_two_true_eq_bitFix`),
* `r = 2, bFlip = false` (`Fin (t - 1)`, a leftmost-bit split exactly like `Family2ResIdx`'s
  `bK = false` branch, `family3RootClassOf_two_false_eq_bitFix` + `leftmostBit_class_eq_bitFix`),
* `r = 3` (`Bool × Bool`: `bFlip` times *which* of the two disjoint cosets
  `family3RootClassOf_three_eq_union`/`_disjoint` exhibits `family3RootClassOf _ _ 3 bFlip` as). -/
abbrev Family3RootIdx : Type := (Unit ⊕ HeadIdx t) ⊕ Unit ⊕ Unit ⊕ Fin (t - 1) ⊕ Bool × Bool

/-- `Family3Other` layers (`family3OtherClassOf`). A dependent sum: `family3OtherClassOf`
fixes one position (`L.val % (t+3)`) to `bFlip` plus a range condition on `bZ`, single-coset only at
`bZ = true`; at `bZ = false` it splits into `L.val % (t+3)`-many leftmost-bit cosets, and that count
varies with `L`. -/
abbrev Family3OtherIdx : Type :=
  Σ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L},
    Bool × (Unit ⊕ Fin (L.1.val % (t + 3)))

/-- **`lastLayer`'s own two `genericClassOf` classes, finely split so every slot is a literal
coset** (see the `lastLayer` head-predecessor split below): the first `Bool` is which of
`genericClassOf (lastLayer t) true`/`false` (i.e. the value of `v.bits (flipIdxOf t (lastLayer
t))`); within that, `Sum.inl ()` is the singleton point agreeing with `headTarget t` on all `t + 2`
other free bits (`allZeroRange_class_eq_bitFix_target`), and `Sum.inr r` is the `r`-th
leftmost-disagreement-with-`headTarget` coset (`leftmostBit_class_eq_bitFix_target`), with the
same `Bool × (Unit ⊕ Fin _)` shape as `Family2ResIdx`. -/
abbrev HeadPredIdx : Type := Bool × (Unit ⊕ Fin (t + 2))

/-- **The combined class index.** An eight-way disjoint union of the families' own (possibly
further split) index sets, `O(t^2)` elements total: generic/family1/nodeSpecial contribute
`O(t^2)`, `O(t^2)`, `O(t)` (their layer counts, times an `O(1)` per-layer class count);
family2Node/family2Residual/family3Root/headPred are single layers with `O(t)` classes (from the
leftmost-bit splits); family3Other contributes `O(t)` layers times `O(t)` sub-splits, i.e.
`O(t^2)`. -/
abbrev CombinedIdx : Type :=
  GenericIdx t ⊕ NodeSpecialIdx t ⊕ Family1Idx t ⊕ Family2NodeIdx ⊕ Family2ResIdx t ⊕
    Family3RootIdx t ⊕ Family3OtherIdx t ⊕ HeadPredIdx t

instance instFintypeCombinedIdx : Fintype (CombinedIdx t) := by
  unfold CombinedIdx GenericIdx NodeSpecialIdx Family1Idx Family2NodeIdx Family2ResIdx
    Family3RootIdx Family3OtherIdx HeadPredIdx HeadIdx
  infer_instance

instance instDecidableEqCombinedIdx : DecidableEq (CombinedIdx t) := by
  unfold CombinedIdx GenericIdx NodeSpecialIdx Family1Idx Family2NodeIdx Family2ResIdx
    Family3RootIdx Family3OtherIdx HeadPredIdx HeadIdx
  infer_instance

/-! ## Part 2: `classOf` -/

/-- The leftmost set-bit position of a nonzero bit-range, bundled with its in-range proof. Used
for the three families whose `_eq_bitFix` identity has an extra "range is nonzero" branch
(`family2ResidualClassOf`, `family3RootClassOf _ _ 2 false`, `family3OtherClassOf`). -/
noncomputable def leftmostBitPos {k : ℕ} (w : Fin k → Bool) (lo n : ℕ)
    (h : bitField w lo n ≠ 0) : Fin n :=
  ⟨Nat.find ((bitField_ne_zero_iff_exists w lo n).mp h),
    (Nat.find_spec ((bitField_ne_zero_iff_exists w lo n).mp h)).1⟩

/-- **The leftmost-disagreement position, relative to a `target` word**, generalizing
`leftmostBitPos` from "leftmost `1`-bit" to "leftmost position disagreeing with `target`" (as
`existsUnique_leftmostDisagree`/`leftmostBit_class_eq_bitFix_target` generalize the all-zero
machinery). Used for the `lastLayer` head-predecessor split in `classOf`, where the "range" is
disagreement with `headTarget` rather than with the zero word. -/
noncomputable def leftmostDisagreePos {k : ℕ} (w target : Fin k → Bool) (lo n : ℕ)
    (h : ∃ j < n, bitAt w (lo + j) ≠ bitAt target (lo + j)) : Fin n :=
  ⟨(existsUnique_leftmostDisagree w target lo n h).choose,
    (existsUnique_leftmostDisagree w target lo n h).choose_spec.1.1⟩

/-- `leftmostDisagreePos` always satisfies its own defining leftmost-disagreement conditions
(mirrors `leftmostBitPos_spec`). -/
theorem leftmostDisagreePos_spec {k : ℕ} (w target : Fin k → Bool) (lo n : ℕ)
    (h : ∃ j < n, bitAt w (lo + j) ≠ bitAt target (lo + j)) :
    bitAt w (lo + (leftmostDisagreePos w target lo n h : ℕ)) ≠
        bitAt target (lo + (leftmostDisagreePos w target lo n h : ℕ)) ∧
      ∀ j < (leftmostDisagreePos w target lo n h : ℕ),
        bitAt w (lo + j) = bitAt target (lo + j) :=
  (existsUnique_leftmostDisagree w target lo n h).choose_spec.1.2

/-- The converse of `leftmostDisagreePos_spec`'s uniqueness half: any witness `r` satisfying the
leftmost-disagreement conditions equals `leftmostDisagreePos`'s own value (mirrors
`leftmostBitPos_eq_val`). -/
theorem leftmostDisagreePos_eq_val {k : ℕ} (w target : Fin k → Bool) (lo n r : ℕ) (hr : r < n)
    (h1 : bitAt w (lo + r) ≠ bitAt target (lo + r))
    (h0 : ∀ j < r, bitAt w (lo + j) = bitAt target (lo + j))
    (h : ∃ j < n, bitAt w (lo + j) ≠ bitAt target (lo + j)) :
    (leftmostDisagreePos w target lo n h : ℕ) = r :=
  ((existsUnique_leftmostDisagree w target lo n h).choose_spec.2 r ⟨hr, h1, h0⟩).symm

/-! ### The `lastLayer` head-predecessor split

`headVertex` is the layer-`0` vertex with bits `headTarget t` (`headVertex_bits_eq`).
Its two graph-predecessors under `deBruijnSucc` sit at `lastLayer t := (t+3)^2 - 1` (the layer
whose successor layer, mod `(t+3)^2`, is `0`): `v_false := (lastLayer t, headTarget t)` (the
straight edge, `branch = false`) and `v_true := (lastLayer t, flipBit (headTarget t) (t+2))` (the
flipped edge, `branch = true`, `deBruijnFlipIndex (lastLayer t) = t + 2`). Both sit at the *same*
layer `lastLayer t`, which is itself generic (`isGenericLayer_lastLayer`); `genericClassOf
(lastLayer t) b` (for `b = headTarget t (flipIdxOf t (lastLayer t))` and its negation) is a
`2^(t+2)`-point coset, but `codeFor`'s `v = headVertex` special case fires at exactly the single
point of that coset agreeing with `headTarget t` on the other `t+2` free bits, so the coset is
split into that singleton plus the `t+2` leftmost-disagreement pieces (`HeadPredIdx`), exactly as
`family2ResidualClassOf`/`family3RootClassOf`/`family3OtherClassOf` split their own non-coset
"range not all agreeing" branches. -/

/-- **`headVertex`'s bit pattern**, from `inputBits_completion`: the single bit at position
`t + 1` is set. -/
theorem headVertex_bits_eq (t : ℕ) :
    (headVertex t).bits = natToDeBruijnBits (t + 3) (2 * 2 ^ t) :=
  inputBits_completion t

/-- The bit pattern of `headVertex`, by definition. -/
def headTarget (t : ℕ) : Fin (t + 3) → Bool := (headVertex t).bits

/-- `headTarget`'s explicit `natToDeBruijnBits` form, for the bit-level proofs below. -/
theorem headTarget_eq (t : ℕ) : headTarget t = natToDeBruijnBits (t + 3) (2 * 2 ^ t) :=
  headVertex_bits_eq t

/-- **`headTarget`'s bits, at the `bitAt` level**: bit `q` is `1` exactly at `q = t + 1`
(`2 * 2 ^ t = 2 ^ (t + 1)` is a single set bit). In particular bits `0` and `t + 2` are both `0`, so
`headVertex` does *not* lie in `family3RootClassOf t _ 0 true`; it lies in `family3RootCond t 1`'s
own singleton slot (`classOf_eq_family3RootOne_iff`). -/
theorem bitAt_headTarget (t q : ℕ) (hq : q < t + 3) :
    bitAt (headTarget t) q = if q = t + 1 then 1 else 0 := by
  rw [bitAt_of_lt (headTarget t) hq, headTarget_eq]
  unfold natToDeBruijnBits
  rw [show (2 * 2 ^ t : ℕ) = 2 ^ (t + 1) by ring, Nat.testBit_two_pow]
  simp [eq_comm]

theorem lastLayer_val (t : ℕ) : (lastLayer t).val = (t + 3) ^ 2 - 1 := rfl

/-- Rewriting `lastLayer`'s value additively (avoiding truncated subtraction) to feed
`Nat.add_mul_div_right`/`Nat.add_mul_mod_self_right`. -/
theorem lastLayer_val_eq_add (t : ℕ) :
    (lastLayer t).val = (t + 2) + (t + 2) * (t + 3) := by
  have h2 : (t + 3) ^ 2 = (t + 2) + (t + 2) * (t + 3) + 1 := by ring
  rw [lastLayer_val]; omega

/-- **`lastLayer`'s flip index is `t + 2`.** -/
theorem lastLayer_mod_eq (t : ℕ) : (lastLayer t).val % (t + 3) = t + 2 := by
  rw [lastLayer_val_eq_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem lastLayer_div_eq (t : ℕ) : (lastLayer t).val / (t + 3) = t + 2 := by
  rw [lastLayer_val_eq_add, Nat.add_mul_div_right _ _ (show 0 < t + 3 by omega),
    Nat.div_eq_of_lt (show t + 2 < t + 3 by omega)]
  omega

/-- **`lastLayer` is itself a generic layer** (`i = i' = t + 2 ≠ 0`). -/
theorem isGenericLayer_lastLayer (t : ℕ) : isGenericLayer t (lastLayer t) := by
  unfold isGenericLayer
  rw [lastLayer_div_eq, lastLayer_mod_eq]
  omega

theorem flipIdxOf_lastLayer (t : ℕ) : (flipIdxOf t (lastLayer t) : ℕ) = t + 2 := by
  unfold flipIdxOf
  exact lastLayer_mod_eq t

variable {t}

/-- **The combined class index of a vertex.** Dispatches on which of the six layer families
`v.layer` lies in (`layerFamily_covers`/`layerFamily_pairwise_disjoint`; `isFamily2Layer`/
`isFamily3RootLayer` are absolute conditions on `v.layer` alone, so no external choice of "the"
`Family2`/`Family3Root` layer is needed here), then within those two single layers, on the finer
bit-pattern splits `Family2ResIdx`/`Family3RootIdx` need (see the module docstring). The layer
`lastLayer t` is handled first, by `HeadPredIdx`. -/
noncomputable def classOf (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    CombinedIdx t :=
  -- The `lastLayer` head-predecessor dispatch comes first: `lastLayer` itself satisfies
  -- `isGenericLayer` (`isGenericLayer_lastLayer`), so this branch must be tried before the
  -- generic-layer check below, or `lastLayer`'s vertices would be routed into `GenericIdx`
  -- (whose carrier excludes `lastLayer`) rather than `HeadPredIdx`.
  if hL : v.layer = lastLayer t then
    let b := v.bits (flipIdxOf t (lastLayer t))
    if hagree : ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j) then
      Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inl ())
    else
      have hex : ∃ j < t + 2, bitAt v.bits (0 + j) ≠ bitAt (headTarget t) (0 + j) := by
        push Not at hagree; exact hagree
      Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inr (leftmostDisagreePos v.bits (headTarget t) 0 (t + 2) hex))
  else if hg : isGenericLayer t v.layer then
    Sum.inl (⟨v.layer, ⟨hg, hL⟩⟩, v.bits (flipIdxOf t v.layer))
  else if hns : isNodeSpecialLayer t v.layer then
    Sum.inr <| Sum.inl (⟨v.layer, hns⟩,
      (decide (bitAt v.bits 0 = 1),
       decide (bitAt v.bits (t - v.layer.val / (t + 3) + 1) = 1),
       decide (bitAt v.bits (t - v.layer.val / (t + 3) + 2) = 1),
       decide (bitAt v.bits (t - v.layer.val / (t + 3) + 3) = 1)))
  else if hf1 : isFamily1Layer t v.layer then
    Sum.inr <| Sum.inr <| Sum.inl (⟨v.layer, hf1⟩, v.bits (flipIdxOf t v.layer))
  else if hf2 : isFamily2Layer t v.layer then
    let b0 := decide (bitAt v.bits 0 = 1)
    let b1 := decide (bitAt v.bits t = 1)
    let b2 := decide (bitAt v.bits (t + 1) = 1)
    let b3 := decide (bitAt v.bits (t + 2) = 1)
    if hpat : b1 = false ∧ b2 = true ∧ b3 = false then
      if hK : bitField v.bits 1 (t - 1) = 0 then
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl (b0, Sum.inl ())
      else
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <|
          Sum.inl (b0, Sum.inr (leftmostBitPos v.bits 1 (t - 1) hK))
    else
      Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl ⟨(b0, b1, b2, b3), hpat⟩
  else if hf3r : isFamily3RootLayer t v.layer then
    if _h0 : family3RootCond t 0 v.bits then
      -- Within the `r = 0` branch: `bFlip = false`
      -- stays a plain coset (`Sum.inl (Sum.inl ())`), while `bFlip = true` splits further into
      -- a singleton and its `t` leftmost-disagreement cosets (`HeadIdx`).
      if hbFlip : bitAt v.bits 0 = 1 then
        if hagree : ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j) then
          Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
            Sum.inl <| Sum.inr <| Sum.inl ()
        else
          have hex : ∃ j < t, bitAt v.bits (1 + j) ≠ bitAt (headTarget t) (1 + j) := by
            push Not at hagree; exact hagree
          Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
            Sum.inl <| Sum.inr <| Sum.inr (leftmostDisagreePos v.bits (headTarget t) 1 t hex)
      else
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <| Sum.inl <| Sum.inl ()
    else if _h1 : family3RootCond t 1 v.bits then
      Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
        Sum.inr <| Sum.inl ()
    else if h2 : family3RootCond t 2 v.bits then
      if _hbf : bitAt v.bits 0 = 1 then
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
          Sum.inr <| Sum.inr <| Sum.inl ()
      else
        have hK : bitField v.bits 1 (t - 1) ≠ 0 := by
          rw [family3RootCond_two_iff] at h2
          have hb0 : bitAt v.bits 0 = 0 := by
            have := bitAt_le_one v.bits 0; omega
          have hsplit : bitField v.bits 0 t = bitAt v.bits 0 + 2 * bitField v.bits 1 (t - 1) := by
            have h := bitField_zero_succ_eq v.bits (t - 1)
            rwa [show t - 1 + 1 = t from by omega] at h
          intro hz
          exact h2.2.2.2 (by rw [hsplit, hb0, hz])
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
          Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl (leftmostBitPos v.bits 1 (t - 1) hK)
    else
      if _h3c : bitAt v.bits (t + 2) = 1 then
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
          Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr (decide (bitAt v.bits 0 = 1), true)
      else
        Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
          Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr (decide (bitAt v.bits 0 = 1), false)
  else
    have hf3o : isFamily3OtherLayer t v.layer := by
      rcases layerFamily_covers t v.layer with h | h | h | h | h | h
      · exact absurd h hg
      · exact absurd h hns
      · exact absurd h hf1
      · exact absurd h hf2
      · exact absurd h hf3r
      · exact h
    Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inl <|
      (⟨⟨v.layer, hf3o⟩,
        decide (bitAt v.bits (v.layer.val % (t + 3)) = 1),
        if hZ : bitField v.bits 0 (v.layer.val % (t + 3)) = 0 then Sum.inl ()
        else Sum.inr (leftmostBitPos v.bits 0 (v.layer.val % (t + 3)) hZ)⟩ :
      Family3OtherIdx t)

/-! ## Part 3: `rep` -/

/-- The unique layer satisfying `isFamily2Layer`. -/
def theFamily2Layer (t : ℕ) : Fin ((t + 3) ^ 2) :=
  ⟨t + 3, by
    have h : (t + 3) ^ 2 = (t + 3) * (t + 3) := sq (t + 3)
    nlinarith⟩

theorem isFamily2Layer_theFamily2Layer (t : ℕ) : isFamily2Layer t (theFamily2Layer t) := by
  refine ⟨?_, ?_⟩ <;> simp [theFamily2Layer]

/-- The unique layer satisfying `isFamily3RootLayer`. -/
def theFamily3RootLayer (t : ℕ) : Fin ((t + 3) ^ 2) :=
  ⟨0, by positivity⟩

theorem isFamily3RootLayer_theFamily3RootLayer (t : ℕ) :
    isFamily3RootLayer t (theFamily3RootLayer t) := rfl

/-- **A representative vertex for each combined class.** Constructed directly from the same
`(P, val)` data as the corresponding family's `_eq_bitFix` lemma (extended by `false` on every
other position), so `classOf`'s dispatch recovers the same index back
(`classOf_rep`, proved branch-by-branch below). -/
noncomputable def rep (t : ℕ) : CombinedIdx t → DeBruijnVertex (t + 3) ((t + 3) ^ 2)
  | Sum.inl (⟨L, _⟩, b) =>
      vertexOfLayerBits t L (fun p => if p = flipIdxOf t L then b else false)
  | Sum.inr (Sum.inl (⟨L, _⟩, (b0, b1, b2, b3))) =>
      vertexOfLayerBits t L (fun p =>
        if p.val = 0 then b0
        else if p.val = t - L.val / (t + 3) + 1 then b1
        else if p.val = t - L.val / (t + 3) + 2 then b2
        else if p.val = t - L.val / (t + 3) + 3 then b3
        else false)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, b))) =>
      vertexOfLayerBits t L (fun p => if p = flipIdxOf t L then b else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(b0, b1, b2, b3), _⟩))) =>
      vertexOfLayerBits t (theFamily2Layer t) (fun p =>
        if p.val = 0 then b0
        else if p.val = t then b1
        else if p.val = t + 1 then b2
        else if p.val = t + 2 then b3
        else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) =>
      vertexOfLayerBits t (theFamily2Layer t) (fun p =>
        if p.val = 0 then b0
        else if p.val = t + 1 then true
        else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) =>
      vertexOfLayerBits t (theFamily2Layer t) (fun p =>
        if p.val = 0 then b0
        else if p.val = t + 1 then true
        else if p.val = 1 + r.val then true
        else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun _ => false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      -- Not `headTarget t` itself: that word does not satisfy `family3RootCond t 0` (its bit
      -- `t + 1` is set). The `r = 0`/`bFlip = true`
      -- bucket's fixed bits (`0 ↦ true`, `t + 1 ↦ false`, `t + 2 ↦ false`) are set
      -- explicitly here; only the free bits `1, …, t` come from `headTarget`.
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = 0 then true
        else if p.val = t + 1 then false
        else if p.val = t + 2 then false
        else headTarget t p)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r))))))))=>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = 0 then true
        else if p.val = t + 1 then false
        else if p.val = t + 2 then false
        else if p.val = 1 + r.val then !(headTarget t p) else headTarget t p)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p => if p.val = t + 1 then true else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = 0 then true else if p.val = t + 1 then true else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))))))=>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = t + 1 then true else if p.val = 1 + r.val then true else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) =>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = 0 then bFlip else if p.val = t + 2 then true else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) =>
      vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
        if p.val = 0 then bFlip
        else if p.val = t then true
        else if p.val = t + 1 then true
        else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, bFlip, Sum.inl ()⟩)))))) =>
      vertexOfLayerBits t L (fun p => if p.val = L.val % (t + 3) then bFlip else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, bFlip, Sum.inr r⟩)))))) =>
      vertexOfLayerBits t L (fun p =>
        if p.val = L.val % (t + 3) then bFlip else if p.val = r.val then true else false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) =>
      vertexOfLayerBits t (lastLayer t) (fun p => if p.val = t + 2 then b else headTarget t p)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) =>
      vertexOfLayerBits t (lastLayer t) (fun p =>
        if p.val = t + 2 then b
        else if p.val = r.val then !(headTarget t p) else headTarget t p)

/-! ## Part 4: `classOf ∘ rep = id`, i.e. `rep` really is a representative -/

/-- The leftmost-set-bit position `leftmostBitPos` computes is exactly `r`, given a witness word
whose bits vanish below `r` and are set at `r`. The one fact every leftmost-bit branch of `rep`
needs to prove `classOf` recovers it. -/
theorem leftmostBitPos_eq_val {k : ℕ} (w : Fin k → Bool) (lo n r : ℕ) (hr : r < n)
    (h1 : bitAt w (lo + r) = 1) (h0 : ∀ j < r, bitAt w (lo + j) = 0)
    (hne : bitField w lo n ≠ 0) :
    (leftmostBitPos w lo n hne : ℕ) = r := by
  unfold leftmostBitPos
  set hex := (bitField_ne_zero_iff_exists w lo n).mp hne with hex_def
  have hle : Nat.find hex ≤ r := Nat.find_min' hex ⟨hr, h1⟩
  have hge : r ≤ Nat.find hex := by
    by_contra hlt
    have hlt' : Nat.find hex < r := by omega
    have hspec := (Nat.find_spec hex).2
    have hz := h0 (Nat.find hex) hlt'
    omega
  show Nat.find hex = r
  omega

/-- **The converse of `leftmostBitPos_eq_val`**: `leftmostBitPos` itself always satisfies its own
defining leftmost-bit conditions. Needed to recover, from a combined-index slot's recorded
`leftmostBitPos`-value `r`, the bit facts (`bitAt (lo+r) = 1`, `∀ j < r, bitAt (lo+j) = 0`)
that `leftmostBit_class_eq_bitFix` needs. -/
theorem leftmostBitPos_spec {k : ℕ} (w : Fin k → Bool) (lo n : ℕ) (hne : bitField w lo n ≠ 0) :
    bitAt w (lo + (leftmostBitPos w lo n hne : ℕ)) = 1 ∧
      ∀ j < (leftmostBitPos w lo n hne : ℕ), bitAt w (lo + j) = 0 := by
  obtain ⟨r0, ⟨hr0n, hr01, hr00⟩, -⟩ := existsUnique_leftmostSetBit w lo n hne
  have hEq : (leftmostBitPos w lo n hne : ℕ) = r0 :=
    leftmostBitPos_eq_val w lo n r0 hr0n hr01 hr00 hne
  rw [hEq]
  exact ⟨hr01, hr00⟩

/-- Every `rep`-constructed vertex is sent back to its own index by `classOf`, including the two
`HeadPredIdx` cases of the `lastLayer` head-predecessor split. -/
theorem classOf_rep (ht : 1 ≤ t) (i : CombinedIdx t) : classOf ht (rep t i) = i := by
  match i with
  | Sum.inl (⟨L, hg⟩, b) =>
      show classOf ht (vertexOfLayerBits t L (fun p => if p = flipIdxOf t L then b else false)) =
        Sum.inl (⟨L, hg⟩, b)
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hg.2, dite_eq_left hg.1]
      simp
  | Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))) =>
      show classOf ht (vertexOfLayerBits t L (fun p => if p = flipIdxOf t L then b else false)) =
        Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b)))
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t L
      have hLne : L ≠ lastLayer t := fun hEq =>
        d_gf1 ⟨hEq ▸ isGenericLayer_lastLayer t, hf1⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf1 ⟨hg, hf1⟩), dite_eq_right (fun hns => d_nf1 ⟨hns, hf1⟩),
        dite_eq_left hf1]
      simp
  | Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) =>
      show classOf ht (vertexOfLayerBits t L (fun p =>
          if p.val = 0 then b0
          else if p.val = t - L.val / (t + 3) + 1 then b1
          else if p.val = t - L.val / (t + 3) + 2 then b2
          else if p.val = t - L.val / (t + 3) + 3 then b3
          else false)) =
        Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3)))
      have hgn : ¬ isGenericLayer t L := fun hg => (layerFamily_pairwise_disjoint t L).1 ⟨hg, hns⟩
      have hLne : L ≠ lastLayer t := fun hEq =>
        (layerFamily_pairwise_disjoint t L).1 ⟨hEq ▸ isGenericLayer_lastLayer t, hns⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right hgn, dite_eq_left hns]
      have hi2 : 2 ≤ L.val / (t + 3) := hns.2.1
      have hit : L.val / (t + 3) ≤ t := hns.2.2
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then b0
        else if p.val = t - L.val / (t + 3) + 1 then b1
        else if p.val = t - L.val / (t + 3) + 2 then b2
        else if p.val = t - L.val / (t + 3) + 3 then b3
        else false with hbits_def
      have hb0 : bitAt bits 0 = (if b0 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b0).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hb1 : bitAt bits (t - L.val / (t + 3) + 1) = (if b1 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b1).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hb2 : bitAt bits (t - L.val / (t + 3) + 2) = (if b2 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b2).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hb3 : bitAt bits (t - L.val / (t + 3) + 3) = (if b3 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b3).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      simp only [← decide_eq_one_of_ite hb0, ← decide_eq_one_of_ite hb1,
        ← decide_eq_one_of_ite hb2, ← decide_eq_one_of_ite hb3]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(b0, b1, b2, b3), hpat⟩))) =>
      show classOf ht (vertexOfLayerBits t (theFamily2Layer t) (fun p =>
          if p.val = 0 then b0
          else if p.val = t then b1
          else if p.val = t + 1 then b2
          else if p.val = t + 2 then b3
          else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(b0, b1, b2, b3), hpat⟩)))
      have hf2 := isFamily2Layer_theFamily2Layer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily2Layer t)
      have hLne : theFamily2Layer t ≠ lastLayer t := fun hEq =>
        d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf2 ⟨hg, hf2⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2⟩),
        dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2⟩), dite_eq_left hf2]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then b0
        else if p.val = t then b1
        else if p.val = t + 1 then b2
        else if p.val = t + 2 then b3
        else false with hbits_def
      have hb0 : bitAt bits 0 = (if b0 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b0).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hb1 : bitAt bits t = (if b1 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b1).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hb2 : bitAt bits (t + 1) = (if b2 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b2).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hb3 : bitAt bits (t + 2) = (if b3 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b3).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      simp only [← decide_eq_one_of_ite hb0, ← decide_eq_one_of_ite hb1,
        ← decide_eq_one_of_ite hb2, ← decide_eq_one_of_ite hb3]
      rw [dite_eq_right (show ¬ (b1 = false ∧ b2 = true ∧ b3 = false) from hpat)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t) (fun _ => false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun _ => false with hbits_def
      have hbt1 : bitAt bits (t + 1) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr (by simp [hbits_def])
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr (by simp [hbits_def])
      have hr0 : family3RootCond t 0 bits := (family3RootCond_zero_iff t bits).mpr ⟨hbt1, hbt2⟩
      rw [dite_eq_left hr0]
      have hne : ¬ bitAt bits 0 = 1 := by
        rw [bitAt_eq_one_iff bits (by omega)]; simp [hbits_def]
      rw [dite_eq_right hne]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
          if p.val = 0 then true
          else if p.val = t + 1 then false
          else if p.val = t + 2 then false
          else headTarget t p)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ()))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then true
        else if p.val = t + 1 then false
        else if p.val = t + 2 then false
        else headTarget t p with hbits_def
      have hbt1 : bitAt bits (t + 1) = 0 :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt2 : bitAt bits (t + 2) = 0 :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hr0 : family3RootCond t 0 bits := (family3RootCond_zero_iff t bits).mpr ⟨hbt1, hbt2⟩
      rw [dite_eq_left hr0]
      have hb0 : bitAt bits 0 = 1 :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      rw [dite_eq_left hb0]
      have hagree : ∀ j < t, bitAt bits (1 + j) = bitAt (headTarget t) (1 + j) := by
        intro j hj
        have hq : (1 : ℕ) + j < t + 3 := by omega
        rw [bitAt_eq_iff_bits_eq bits (headTarget t) (1 + j) hq]
        simp only [hbits_def]
        have e0 : ¬ ((⟨1 + j, hq⟩ : Fin (t + 3)).val = 0) := by show ¬ (1 + j = 0); omega
        have e1 : ¬ ((⟨1 + j, hq⟩ : Fin (t + 3)).val = t + 1) := by show ¬ (1 + j = t + 1); omega
        have e2 : ¬ ((⟨1 + j, hq⟩ : Fin (t + 3)).val = t + 2) := by show ¬ (1 + j = t + 2); omega
        rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2]
      rw [dite_eq_left hagree]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t) (fun p =>
          if p.val = 0 then true
          else if p.val = t + 1 then false
          else if p.val = t + 2 then false
          else if p.val = 1 + r.val then !(headTarget t p) else headTarget t p)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      have hrlt : r.val < t := r.isLt
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then true
        else if p.val = t + 1 then false
        else if p.val = t + 2 then false
        else if p.val = 1 + r.val then !(headTarget t p) else headTarget t p with hbits_def
      have hbt1 : bitAt bits (t + 1) = 0 :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt2 : bitAt bits (t + 2) = 0 :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hr0 : family3RootCond t 0 bits := (family3RootCond_zero_iff t bits).mpr ⟨hbt1, hbt2⟩
      rw [dite_eq_left hr0]
      have hb0 : bitAt bits 0 = 1 :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      rw [dite_eq_left hb0]
      have hq1r : (1 : ℕ) + r.val < t + 3 := by omega
      have hb1val : bits (⟨1 + r.val, hq1r⟩ : Fin (t + 3)) =
          !(headTarget t (⟨1 + r.val, hq1r⟩ : Fin (t + 3))) := by
        simp only [hbits_def]
        have g0 : ¬ ((⟨1 + r.val, hq1r⟩ : Fin (t + 3)).val = 0) := by
          show ¬ (1 + r.val = 0); omega
        have g1 : ¬ ((⟨1 + r.val, hq1r⟩ : Fin (t + 3)).val = t + 1) := by
          show ¬ (1 + r.val = t + 1); omega
        have g2 : ¬ ((⟨1 + r.val, hq1r⟩ : Fin (t + 3)).val = t + 2) := by
          show ¬ (1 + r.val = t + 2); omega
        rw [ite_eq_right g0, ite_eq_right g1, ite_eq_right g2]; simp
      have hbr' : bitAt bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) := by
        rw [ne_eq, bitAt_eq_iff_bits_eq bits (headTarget t) (1 + r.val) hq1r, hb1val]
        cases hht : headTarget t (⟨1 + r.val, hq1r⟩ : Fin (t + 3)) <;> simp_all
      have hj0 : ∀ j < r.val, bitAt bits (1 + j) = bitAt (headTarget t) (1 + j) := by
        intro j hj
        have hqj : (1 : ℕ) + j < t + 3 := by omega
        rw [bitAt_eq_iff_bits_eq bits (headTarget t) (1 + j) hqj]
        simp only [hbits_def]
        have f0 : ¬ ((⟨1 + j, hqj⟩ : Fin (t + 3)).val = 0) := by show ¬ (1 + j = 0); omega
        have f1 : ¬ ((⟨1 + j, hqj⟩ : Fin (t + 3)).val = t + 1) := by show ¬ (1 + j = t + 1); omega
        have f2 : ¬ ((⟨1 + j, hqj⟩ : Fin (t + 3)).val = t + 2) := by show ¬ (1 + j = t + 2); omega
        have f3 : ¬ ((⟨1 + j, hqj⟩ : Fin (t + 3)).val = 1 + r.val) := by
          show ¬ (1 + j = 1 + r.val); omega
        rw [ite_eq_right f0, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3]
      have hnagree : ¬ (∀ j < t, bitAt bits (1 + j) = bitAt (headTarget t) (1 + j)) := by
        intro hc; exact hbr' (hc r.val hrlt)
      have hex : ∃ j < t, bitAt bits (1 + j) ≠ bitAt (headTarget t) (1 + j) := ⟨r.val, hrlt, hbr'⟩
      rw [dite_eq_right hnagree]
      norm_num
      exact Fin.ext (leftmostDisagreePos_eq_val bits (headTarget t) 1 t r.val hrlt hbr' hj0 hex)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t)
          (fun p => if p.val = t + 1 then true else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun p => if p.val = t + 1 then true else false with hbits_def
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hzero : bitField bits 0 (t + 1) = 0 := (bitField_eq_zero_iff_forall bits 0 (t + 1)).mpr
        (fun j hj => by
          have hbaj : bitAt bits (0 + j) = (if (false : Bool) then 1 else 0) :=
            (bitAt_eq_ite_iff bits (by omega) false).mpr
              (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
          simpa using hbaj)
      have hbt1' : bitAt bits (t + 1) = 1 := by simpa using hbt1
      have hnr0 : ¬ family3RootCond t 0 bits := by
        rw [family3RootCond_zero_iff]
        rintro ⟨h1, -⟩
        omega
      have hr1 : family3RootCond t 1 bits := (family3RootCond_one_iff t bits).mpr
        ⟨by simpa using hbt1, by simpa using hbt2, hzero⟩
      rw [dite_eq_right hnr0, dite_eq_left hr1]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t)
          (fun p => if p.val = 0 then true else if p.val = t + 1 then true else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inl ()))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then true else if p.val = t + 1 then true else false with hbits_def
      have hb0 : bitAt bits 0 = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt : bitAt bits t = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hb0' : bitAt bits 0 = 1 := by simpa using hb0
      have hbt' : bitAt bits t = 0 := by simpa using hbt
      have hbt1' : bitAt bits (t + 1) = 1 := by simpa using hbt1
      have hbt2' : bitAt bits (t + 2) = 0 := by simpa using hbt2
      have hnr0 : ¬ family3RootCond t 0 bits := by
        rw [family3RootCond_zero_iff]; rintro ⟨h1, -⟩; omega
      have hfz1 : bitField bits 0 (t + 1) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 (t + 1)).mpr ⟨0, by omega, by simpa using hb0'⟩
      have hnr1 : ¬ family3RootCond t 1 bits := by
        rw [family3RootCond_one_iff]; rintro ⟨-, -, h3⟩; exact hfz1 h3
      have hfz2 : bitField bits 0 t ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 t).mpr ⟨0, by omega, by simpa using hb0'⟩
      have hr2 : family3RootCond t 2 bits :=
        (family3RootCond_two_iff t bits).mpr ⟨hbt', hbt1', hbt2', hfz2⟩
      rw [dite_eq_right hnr0, dite_eq_right hnr1, dite_eq_left hr2, dite_eq_left hb0']
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩)))))) =>
      show classOf ht (vertexOfLayerBits t L
          (fun p => if p.val = L.val % (t + 3) then bFlip else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩))))))
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t L
      have hLne : L ≠ lastLayer t := fun hEq =>
        d_gf3o ⟨hEq ▸ isGenericLayer_lastLayer t, hf3o⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3o ⟨hg, hf3o⟩),
        dite_eq_right (fun hns => d_nf3o ⟨hns, hf3o⟩),
        dite_eq_right (fun hf1 => d_f1f3o ⟨hf1, hf3o⟩), dite_eq_right (fun hf2 => d_f2f3o ⟨hf2, hf3o⟩),
        dite_eq_right (fun hf3r => d_f3rf3o ⟨hf3r, hf3o⟩)]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = L.val % (t + 3) then bFlip else false with hbits_def
      have hbi : bitAt bits (L.val % (t + 3)) = (if bFlip then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by have := Nat.mod_lt L.val (show 0 < t + 3 by omega); omega)
          bFlip).mpr (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hzero : bitField bits 0 (L.val % (t + 3)) = 0 :=
        (bitField_eq_zero_iff_forall bits 0 (L.val % (t + 3))).mpr
          (fun j hj => by
            have hbaj : bitAt bits (0 + j) = (if (false : Bool) then 1 else 0) :=
              (bitAt_eq_ite_iff bits
                (by have := Nat.mod_lt L.val (show 0 < t + 3 by omega); omega) false).mpr
                (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
            simpa using hbaj)
      simp only [← decide_eq_one_of_ite hbi, hzero, dite_eq_left trivial]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily2Layer t) (fun p =>
          if p.val = 0 then b0
          else if p.val = t + 1 then true
          else if p.val = 1 + r.val then true
          else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r)))))
      have hf2 := isFamily2Layer_theFamily2Layer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily2Layer t)
      have hLne : theFamily2Layer t ≠ lastLayer t := fun hEq =>
        d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf2 ⟨hg, hf2⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2⟩),
        dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2⟩), dite_eq_left hf2]
      have hrlt : r.val < t - 1 := r.isLt
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then b0
        else if p.val = t + 1 then true
        else if p.val = 1 + r.val then true
        else false with hbits_def
      have hb0 : bitAt bits 0 = (if b0 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b0).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt : bitAt bits t = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      simp only [← decide_eq_one_of_ite hb0, ← decide_eq_one_of_ite hbt,
        ← decide_eq_one_of_ite hbt1, ← decide_eq_one_of_ite hbt2]
      rw [dite_eq_left (⟨trivial, trivial, trivial⟩ : True ∧ True ∧ True)]
      have hbr : bitAt bits (1 + r.val) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbr' : bitAt bits (1 + r.val) = 1 := by simpa using hbr
      have hK : bitField bits 1 (t - 1) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 1 (t - 1)).mpr ⟨r.val, hrlt, hbr'⟩
      have hj0 : ∀ j < r.val, bitAt bits (1 + j) = 0 := by
        intro j hj
        have : bitAt bits (1 + j) = (if (false : Bool) then 1 else 0) :=
          (bitAt_eq_ite_iff bits (by omega) false).mpr
            (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
        simpa using this
      rw [dite_eq_right hK]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext (leftmostBitPos_eq_val bits 1 (t - 1) r.val hrlt hbr' hj0 hK)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t)
          (fun p => if p.val = t + 1 then true else if p.val = 1 + r.val then true else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      have hrlt : r.val < t - 1 := r.isLt
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = t + 1 then true else if p.val = 1 + r.val then true else false with hbits_def
      have hb0 : bitAt bits 0 = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt : bitAt bits t = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbr : bitAt bits (1 + r.val) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hb0' : bitAt bits 0 = 0 := by simpa using hb0
      have hbt' : bitAt bits t = 0 := by simpa using hbt
      have hbt1' : bitAt bits (t + 1) = 1 := by simpa using hbt1
      have hbt2' : bitAt bits (t + 2) = 0 := by simpa using hbt2
      have hbr' : bitAt bits (1 + r.val) = 1 := by simpa using hbr
      have hnr0 : ¬ family3RootCond t 0 bits := by
        rw [family3RootCond_zero_iff]; rintro ⟨h1, -⟩; omega
      have hfz1 : bitField bits 0 (t + 1) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 (t + 1)).mpr ⟨1 + r.val, by omega, by simpa using hbr'⟩
      have hnr1 : ¬ family3RootCond t 1 bits := by
        rw [family3RootCond_one_iff]; rintro ⟨-, -, h3⟩; exact hfz1 h3
      have hfz2 : bitField bits 0 t ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 t).mpr ⟨1 + r.val, by omega, by simpa using hbr'⟩
      have hr2 : family3RootCond t 2 bits :=
        (family3RootCond_two_iff t bits).mpr ⟨hbt', hbt1', hbt2', hfz2⟩
      have hnb0 : ¬ bitAt bits 0 = 1 := by omega
      have hj0 : ∀ j < r.val, bitAt bits (1 + j) = 0 := by
        intro j hj
        have : bitAt bits (1 + j) = (if (false : Bool) then 1 else 0) :=
          (bitAt_eq_ite_iff bits (by omega) false).mpr
            (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
        simpa using this
      have hK : bitField bits 1 (t - 1) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 1 (t - 1)).mpr ⟨r.val, hrlt, hbr'⟩
      rw [dite_eq_right hnr0, dite_eq_right hnr1, dite_eq_left hr2, dite_eq_right hnb0]
      simp only [Sum.inr.injEq, Sum.inl.injEq]
      exact Fin.ext (leftmostBitPos_eq_val bits 1 (t - 1) r.val hrlt hbr' hj0 hK)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t)
          (fun p => if p.val = 0 then bFlip else if p.val = t + 2 then true else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true))))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then bFlip else if p.val = t + 2 then true else false with hbits_def
      have hb0 : bitAt bits 0 = (if bFlip then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) bFlip).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt1 : bitAt bits (t + 1) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt2 : bitAt bits (t + 2) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt1' : bitAt bits (t + 1) = 0 := by simpa using hbt1
      have hbt2' : bitAt bits (t + 2) = 1 := by simpa using hbt2
      have hnr0 : ¬ family3RootCond t 0 bits := by
        rw [family3RootCond_zero_iff]; rintro ⟨-, h2⟩; omega
      have hnr1 : ¬ family3RootCond t 1 bits := by
        rw [family3RootCond_one_iff]; rintro ⟨-, h2, -⟩; omega
      have hnr2 : ¬ family3RootCond t 2 bits := by
        rw [family3RootCond_two_iff]; rintro ⟨-, -, h3, -⟩; omega
      have hb2' : bitAt bits (t + 2) = 1 := hbt2'
      rw [dite_eq_right hnr0, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_left hb2']
      simp only [← decide_eq_one_of_ite hb0]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily3RootLayer t)
          (fun p => if p.val = 0 then bFlip
            else if p.val = t then true
            else if p.val = t + 1 then true
            else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false))))))))))
      have hf3r := isFamily3RootLayer_theFamily3RootLayer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily3RootLayer t)
      have hLne : theFamily3RootLayer t ≠ lastLayer t := fun hEq =>
        d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r⟩),
        dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r⟩),
        dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r⟩),
        dite_eq_left hf3r]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then bFlip
        else if p.val = t then true
        else if p.val = t + 1 then true
        else false with hbits_def
      have hb0 : bitAt bits 0 = (if bFlip then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) bFlip).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt : bitAt bits t = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt' : bitAt bits t = 1 := by simpa using hbt
      have hbt1' : bitAt bits (t + 1) = 1 := by simpa using hbt1
      have hbt2' : bitAt bits (t + 2) = 0 := by simpa using hbt2
      have hnr0 : ¬ family3RootCond t 0 bits := by
        rw [family3RootCond_zero_iff]; rintro ⟨h1, -⟩; omega
      have hfz1 : bitField bits 0 (t + 1) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 (t + 1)).mpr ⟨t, by omega, by simpa using hbt'⟩
      have hnr1 : ¬ family3RootCond t 1 bits := by
        rw [family3RootCond_one_iff]; rintro ⟨-, -, h3⟩; exact hfz1 h3
      have hnr2 : ¬ family3RootCond t 2 bits := by
        rw [family3RootCond_two_iff]; rintro ⟨h1, -, -, -⟩; omega
      have hnb2 : ¬ bitAt bits (t + 2) = 1 := by omega
      rw [dite_eq_right hnr0, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnb2]
      simp only [← decide_eq_one_of_ite hb0]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩)))))) =>
      show classOf ht (vertexOfLayerBits t L (fun p =>
          if p.val = L.val % (t + 3) then bFlip
          else if p.val = r.val then true
          else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩))))))
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t L
      have hrlt : r.val < L.val % (t + 3) := r.isLt
      have hmodlt : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
      have hLne : L ≠ lastLayer t := fun hEq =>
        d_gf3o ⟨hEq ▸ isGenericLayer_lastLayer t, hf3o⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf3o ⟨hg, hf3o⟩),
        dite_eq_right (fun hns => d_nf3o ⟨hns, hf3o⟩),
        dite_eq_right (fun hf1 => d_f1f3o ⟨hf1, hf3o⟩), dite_eq_right (fun hf2 => d_f2f3o ⟨hf2, hf3o⟩),
        dite_eq_right (fun hf3r => d_f3rf3o ⟨hf3r, hf3o⟩)]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = L.val % (t + 3) then bFlip
        else if p.val = r.val then true
        else false with hbits_def
      have hbi : bitAt bits (L.val % (t + 3)) = (if bFlip then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) bFlip).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbr : bitAt bits r.val = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbr' : bitAt bits r.val = 1 := by simpa using hbr
      have hj0 : ∀ j < r.val, bitAt bits (0 + j) = 0 := by
        intro j hj
        have : bitAt bits (0 + j) = (if (false : Bool) then 1 else 0) :=
          (bitAt_eq_ite_iff bits (by omega) false).mpr
            (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
        simpa using this
      have hZ : bitField bits 0 (L.val % (t + 3)) ≠ 0 :=
        (bitField_ne_zero_iff_exists bits 0 (L.val % (t + 3))).mpr ⟨r.val, hrlt, by simpa using hbr'⟩
      simp only [← decide_eq_one_of_ite hbi]
      rw [dite_eq_right hZ]
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, true_and]
      exact Fin.ext (leftmostBitPos_eq_val bits 0 (L.val % (t + 3)) r.val hrlt (by simpa using hbr')
        hj0 hZ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) =>
      show classOf ht (vertexOfLayerBits t (theFamily2Layer t) (fun p =>
          if p.val = 0 then b0 else if p.val = t + 1 then true else false)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ())))))
      have hf2 := isFamily2Layer_theFamily2Layer t
      obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
        d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t (theFamily2Layer t)
      have hLne : theFamily2Layer t ≠ lastLayer t := fun hEq =>
        d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2⟩
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_right hLne, dite_eq_right (fun hg => d_gf2 ⟨hg, hf2⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2⟩),
        dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2⟩), dite_eq_left hf2]
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = 0 then b0 else if p.val = t + 1 then true else false with hbits_def
      have hb0 : bitAt bits 0 = (if b0 then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) b0).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl)
      have hbt : bitAt bits t = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
      have hbt1 : bitAt bits (t + 1) = (if (true : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) true).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      have hbt2 : bitAt bits (t + 2) = (if (false : Bool) then 1 else 0) :=
        (bitAt_eq_ite_iff bits (by omega) false).mpr
          (by simp only [hbits_def]; split_ifs <;> first | rfl | omega | simp_all)
      simp only [← decide_eq_one_of_ite hb0, ← decide_eq_one_of_ite hbt,
        ← decide_eq_one_of_ite hbt1, ← decide_eq_one_of_ite hbt2]
      rw [dite_eq_left (⟨trivial, trivial, trivial⟩ : True ∧ True ∧ True)]
      have hK : bitField bits 1 (t - 1) = 0 := (bitField_eq_zero_iff_forall bits 1 (t - 1)).mpr
        (fun j hj => by
          have : bitAt bits (1 + j) = (if (false : Bool) then 1 else 0) :=
            (bitAt_eq_ite_iff bits (by omega) false).mpr
              (by simp only [hbits_def]; split_ifs <;> first | rfl | omega)
          simpa using this)
      rw [dite_eq_left hK]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) =>
      show classOf ht (vertexOfLayerBits t (lastLayer t)
          (fun p => if p.val = t + 2 then b else headTarget t p)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ())))))))
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_left rfl]
      set bits : Fin (t + 3) → Bool := fun p => if p.val = t + 2 then b else headTarget t p
        with hbits_def
      have hbflip : bits (flipIdxOf t (lastLayer t)) = b := by
        simp only [hbits_def]
        rw [ite_eq_left (flipIdxOf_lastLayer t)]
      have hagree : ∀ j < t + 2, bitAt bits (0 + j) = bitAt (headTarget t) (0 + j) := by
        intro j hj
        rw [bitAt_eq_iff_bits_eq bits (headTarget t) (0 + j) (by omega)]
        simp only [hbits_def]
        split_ifs <;> first | rfl | omega
      rw [dite_eq_left hagree]
      simp [flipIdxOf_lastLayer]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) =>
      show classOf ht (vertexOfLayerBits t (lastLayer t)
          (fun p => if p.val = t + 2 then b
            else if p.val = r.val then !(headTarget t p) else headTarget t p)) =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r)))))))
      unfold classOf vertexOfLayerBits DeBruijnVertex.layer DeBruijnVertex.bits
      dsimp only
      rw [dite_eq_left rfl]
      have hrlt : r.val < t + 2 := r.isLt
      set bits : Fin (t + 3) → Bool := fun p =>
        if p.val = t + 2 then b
        else if p.val = r.val then !(headTarget t p) else headTarget t p with hbits_def
      have hbflip : bits (flipIdxOf t (lastLayer t)) = b := by
        simp only [hbits_def]
        rw [ite_eq_left (flipIdxOf_lastLayer t)]
      have hq : 0 + r.val < t + 3 := by omega
      have e1 : ¬ ((⟨0 + r.val, hq⟩ : Fin (t + 3)).val = t + 2) := by
        show ¬ (0 + r.val = t + 2); omega
      have e2 : (⟨0 + r.val, hq⟩ : Fin (t + 3)).val = r.val := by
        show 0 + r.val = r.val; omega
      have hbr' : bitAt bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) := by
        simp only [ne_eq]
        rw [bitAt_eq_iff_bits_eq bits (headTarget t) (0 + r.val) hq]
        simp only [hbits_def]
        rw [ite_eq_right e1, ite_eq_left e2]
        cases hht : headTarget t (⟨0 + r.val, hq⟩ : Fin (t + 3)) <;> simp_all
      have hj0 : ∀ j < r.val, bitAt bits (0 + j) = bitAt (headTarget t) (0 + j) := by
        intro j hj
        have hqj : 0 + j < t + 3 := by omega
        rw [bitAt_eq_iff_bits_eq bits (headTarget t) (0 + j) hqj]
        simp only [hbits_def]
        have f1 : ¬ ((⟨0 + j, hqj⟩ : Fin (t + 3)).val = t + 2) := by show ¬ (0 + j = t + 2); omega
        have f2 : ¬ ((⟨0 + j, hqj⟩ : Fin (t + 3)).val = r.val) := by show ¬ (0 + j = r.val); omega
        rw [ite_eq_right f1, ite_eq_right f2]
      have hnagree : ¬ (∀ j < t + 2, bitAt bits (0 + j) = bitAt (headTarget t) (0 + j)) := by
        intro hc; exact hbr' (hc r.val hrlt)
      have hex : ∃ j < t + 2, bitAt bits (0 + j) ≠ bitAt (headTarget t) (0 + j) := ⟨r.val, hrlt, hbr'⟩
      rw [dite_eq_right hnagree]
      simp only [flipIdxOf_lastLayer]
      norm_num
      exact Fin.ext (leftmostDisagreePos_eq_val bits (headTarget t) 0 (t + 2) r.val hrlt hbr' hj0 hex)

/-! ## Part 5: `classOf`'s fibers, as literal families/cosets

`hClassImg` (`bundledConstraint_circuit_exists`'s hypothesis) needs, for every `i : CombinedIdx t`,
the vertex-level fiber `{v | classOf ht v = i}` identified with a literal `binarySpanFinset` coset
image under `vertexEmbed`. This part characterizes each fiber as the corresponding named family
class (`genericClassOf`/`nodeClassOf`/`family2ResidualClassOf`/`family3RootClassOf`/
`family3OtherClassOf`), mirroring `classOf`'s own case dispatch; `bitClassOf_image_eq_coset`
composed with each family's own `_eq_bitFix` lemma then finishes the coset identification. -/

/-- **`classOf`'s fiber never lands in the wrong top-level summand.** If `v.layer` is not a generic
layer, `classOf ht v` is never of `Sum.inl` shape — every other branch of `classOf`'s definition
wraps its result in at least one `Sum.inr`. -/
theorem classOf_ne_generic_of_not_generic (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hg' : ¬ isGenericLayer t v.layer) (x : GenericIdx t) : classOf ht v ≠ Sum.inl x := by
  unfold classOf
  have hL' : v.layer ≠ lastLayer t := fun h => hg' (h ▸ isGenericLayer_lastLayer t)
  rw [dite_eq_right hL', dite_eq_right hg']
  by_cases hns : isNodeSpecialLayer t v.layer
  · rw [dite_eq_left hns]; simp
  by_cases hf1 : isFamily1Layer t v.layer
  · rw [dite_eq_right hns, dite_eq_left hf1]; simp
  by_cases hf2 : isFamily2Layer t v.layer
  · rw [dite_eq_right hns, dite_eq_right hf1, dite_eq_left hf2]
    dsimp only
    split_ifs <;> simp
  by_cases hf3r : isFamily3RootLayer t v.layer
  · rw [dite_eq_right hns, dite_eq_right hf1, dite_eq_right hf2, dite_eq_left hf3r]
    dsimp only
    split_ifs <;> simp
  · rw [dite_eq_right hns, dite_eq_right hf1, dite_eq_right hf2, dite_eq_right hf3r]
    simp

/-- **`classOf`'s fiber over a generic-layer index is exactly `genericClassOf`.** -/
theorem classOf_eq_generic_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (L : Fin ((t + 3) ^ 2)) (hg : isGenericLayer t L ∧ L ≠ lastLayer t) (b : Bool) :
    classOf ht v = Sum.inl (⟨L, hg⟩, b) ↔ v ∈ genericClassOf t L b := by
  rw [mem_genericClassOf_iff]
  constructor
  · intro h
    by_cases hL' : v.layer = lastLayer t
    · have hne : classOf ht v ≠ Sum.inl (⟨L, hg⟩, b) := by
        unfold classOf
        rw [dite_eq_left hL']
        dsimp only
        split_ifs <;> simp
      exact absurd h hne
    by_cases hg' : isGenericLayer t v.layer
    · unfold classOf at h
      rw [dite_eq_right hL', dite_eq_left hg'] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      exact ⟨h.1, h.1 ▸ h.2⟩
    · exact absurd h (classOf_ne_generic_of_not_generic ht v hg' _)
  · rintro ⟨hLv, hbit⟩
    have hg' : isGenericLayer t v.layer := hLv ▸ hg.1
    have hL' : v.layer ≠ lastLayer t := hLv ▸ hg.2
    unfold classOf
    rw [dite_eq_right hL', dite_eq_left hg']
    subst hLv
    simp [hbit]

/-- **`classOf`'s fiber over a `Family1`-layer index is exactly `genericClassOf`** (`Family1` uses
the same two-class-per-layer shape as the generic family). -/
theorem classOf_eq_family1_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (L : Fin ((t + 3) ^ 2)) (hf1 : isFamily1Layer t L) (b : Bool) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))) ↔ v ∈ genericClassOf t L b := by
  rw [mem_genericClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      exact ⟨h.1, h.1 ▸ h.2⟩
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hbit⟩
    have hf1' : isFamily1Layer t v.layer := hLv ▸ hf1
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf1 ⟨hEq ▸ isGenericLayer_lastLayer t, hf1'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf1 ⟨hg, hf1'⟩), dite_eq_right (fun hns => d_nf1 ⟨hns, hf1'⟩),
      dite_eq_left hf1']
    subst hLv
    simp [hbit]

/-- **`classOf`'s fiber over a node-special-layer index is exactly `nodeClassOf`.** -/
theorem classOf_eq_nodeSpecial_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (L : Fin ((t + 3) ^ 2)) (hns : isNodeSpecialLayer t L) (b0 b1 b2 b3 : Bool) :
    classOf ht v = Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) ↔
      v ∈ nodeClassOf t L b0 b1 b2 b3 := by
  rw [mem_nodeClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨hLv, h0, h1, h2, h3⟩ := h
      subst hLv
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0), h0]
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits (t - v.layer.val / (t + 3) + 1)),
          h1]
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits (t - v.layer.val / (t + 3) + 2)),
          h2]
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits (t - v.layer.val / (t + 3) + 3)),
          h3]
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, h0, h1, h2, h3⟩
    have hns' : isNodeSpecialLayer t v.layer := hLv ▸ hns
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gn ⟨hEq ▸ isGenericLayer_lastLayer t, hns'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gn ⟨hg, hns'⟩), dite_eq_left hns']
    subst hLv
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (decide_eq_one_of_ite h0).symm
    · exact (decide_eq_one_of_ite h1).symm
    · exact (decide_eq_one_of_ite h2).symm
    · exact (decide_eq_one_of_ite h3).symm

/-- `theFamily2Layer` is the unique family2 layer: any `L` satisfying `isFamily2Layer` equals it. -/
theorem isFamily2Layer_eq_theFamily2Layer {L : Fin ((t + 3) ^ 2)} (hL : isFamily2Layer t L) :
    L = theFamily2Layer t := by
  have hmem : L ∈ Finset.univ.filter (isFamily2Layer t) := by simp [hL]
  rw [filter_isFamily2Layer_eq_singleton t (theFamily2Layer t) (isFamily2Layer_theFamily2Layer t)]
    at hmem
  simpa using hmem

/-- **`classOf`'s fiber over a `Family2Node`-shaped index is exactly `nodeClassOf` at
`theFamily2Layer`.** (`Family2NodeIdx`'s own defining predicate is literally `classOf`'s `hpat`
guard, so this is the same computation as `classOf_eq_nodeSpecial_iff`, restricted to the
excluded-`(false,true,false)` slice.) -/
theorem classOf_eq_family2Node_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (p : Family2NodeIdx) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) ↔
      v ∈ nodeClassOf t (theFamily2Layer t) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 := by
  obtain ⟨⟨b0, b1, b2, b3⟩, hpat⟩ := p
  rw [mem_nodeClassOf_iff]
  have hf2 := isFamily2Layer_theFamily2Layer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h
      dsimp only at h
      have hLv : v.layer = theFamily2Layer t := isFamily2Layer_eq_theFamily2Layer hf2'
      split_ifs at h with hpat' hK'
      · simp at h
      · simp at h
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, h1, h2, h3⟩ := h
        rw [show (theFamily2Layer t).val / (t + 3) = 1 from by simp [theFamily2Layer]]
        refine ⟨hLv, ?_, ?_, ?_, ?_⟩
        · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0), h0]
        · rw [show t - 1 + 1 = t from by omega,
            eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits t), h1]
        · rw [show t - 1 + 2 = t + 1 from by omega,
            eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits (t + 1)), h2]
        · rw [show t - 1 + 3 = t + 2 from by omega,
            eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits (t + 2)), h3]
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, h0, h1, h2, h3⟩
    rw [show (theFamily2Layer t).val / (t + 3) = 1 from by
      simp [theFamily2Layer]] at h1 h2 h3
    have heq1 : t - 1 + 1 = t := by omega
    have heq2 : t - 1 + 2 = t + 1 := by omega
    have heq3 : t - 1 + 3 = t + 2 := by omega
    rw [heq1] at h1; rw [heq2] at h2; rw [heq3] at h3
    have hf2' : isFamily2Layer t v.layer := hLv ▸ hf2
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf2 ⟨hg, hf2'⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2'⟩),
      dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2'⟩), dite_eq_left hf2']
    dsimp only
    simp only [← decide_eq_one_of_ite h0, ← decide_eq_one_of_ite h1, ← decide_eq_one_of_ite h2,
      ← decide_eq_one_of_ite h3]
    rw [dite_eq_right hpat]

/-- **`classOf`'s fiber over the all-zero `Family2Res` index is exactly `family2ResidualClassOf`
at `bK = true`.** -/
theorem classOf_eq_family2ResTrue_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (b0 : Bool) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) ↔
      v ∈ family2ResidualClassOf t (theFamily2Layer t) b0 true := by
  rw [mem_family2ResidualClassOf_iff]
  have hf2 := isFamily2Layer_theFamily2Layer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h
      dsimp only at h
      have hLv : v.layer = theFamily2Layer t := isFamily2Layer_eq_theFamily2Layer hf2'
      split_ifs at h with hpat' hK'
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, -⟩ := h
        obtain ⟨hb1, hb2, hb3⟩ := hpat'
        have hb1' : ¬ bitAt v.bits t = 1 := by simpa using hb1
        have hb2' : bitAt v.bits (t + 1) = 1 := by simpa using hb2
        have hb3' : ¬ bitAt v.bits (t + 2) = 1 := by simpa using hb3
        have hle1 := bitAt_le_one v.bits t
        have hle3 := bitAt_le_one v.bits (t + 2)
        refine ⟨hLv, ?_, ?_, ?_, ?_, ?_⟩
        · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0), h0]
        · omega
        · exact hb2'
        · omega
        · simp [hK']
      · simp at h
      · simp at h
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, h0, h1, h2, h3, hK⟩
    have hf2' : isFamily2Layer t v.layer := hLv ▸ hf2
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf2 ⟨hg, hf2'⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2'⟩),
      dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2'⟩), dite_eq_left hf2']
    dsimp only
    have hb1 : bitAt v.bits t = 0 := h1
    have hb2 : bitAt v.bits (t + 1) = 1 := h2
    have hb3 : bitAt v.bits (t + 2) = 0 := h3
    rw [dite_eq_left (⟨by simp [hb1], by simpa using hb2, by simp [hb3]⟩ :
        decide (bitAt v.bits t = 1) = false ∧ decide (bitAt v.bits (t + 1) = 1) = true ∧
          decide (bitAt v.bits (t + 2) = 1) = false),
      dite_eq_left (by simpa using hK)]
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨(decide_eq_one_of_ite h0).symm, trivial⟩

/-- **`classOf`'s fiber over a leftmost-bit-split `Family2Res` index is `family2ResidualClassOf`
at `bK = false`, refined to the `r`-th leftmost-bit coset.** -/
theorem classOf_eq_family2ResSplit_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (b0 : Bool) (r : Fin (t - 1)) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) ↔
      v ∈ family2ResidualClassOf t (theFamily2Layer t) b0 false ∧
        bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0 := by
  rw [mem_family2ResidualClassOf_iff]
  have hf2 := isFamily2Layer_theFamily2Layer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h
      dsimp only at h
      have hLv : v.layer = theFamily2Layer t := isFamily2Layer_eq_theFamily2Layer hf2'
      split_ifs at h with hpat' hK'
      · simp at h
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, hr⟩ := h
        obtain ⟨hb1, hb2, hb3⟩ := hpat'
        have hb1' : ¬ bitAt v.bits t = 1 := by simpa using hb1
        have hb2' : bitAt v.bits (t + 1) = 1 := by simpa using hb2
        have hb3' : ¬ bitAt v.bits (t + 2) = 1 := by simpa using hb3
        have hle1 := bitAt_le_one v.bits t
        have hle3 := bitAt_le_one v.bits (t + 2)
        obtain ⟨hspec1, hspec0⟩ := leftmostBitPos_spec v.bits 1 (t - 1) hK'
        rw [hr] at hspec1 hspec0
        refine ⟨⟨hLv, ?_, ?_, ?_, ?_, ?_⟩, hspec1, hspec0⟩
        · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0), h0]
        · omega
        · exact hb2'
        · omega
        · simpa using hK'
      · simp at h
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, h0, h1, h2, h3, hKfalse⟩, hrspec1, hrspec0⟩
    have hf2' : isFamily2Layer t v.layer := hLv ▸ hf2
    have hK : bitField v.bits 1 (t - 1) ≠ 0 := by
      intro hz; rw [hz] at hKfalse; simp at hKfalse
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf2 ⟨hEq ▸ isGenericLayer_lastLayer t, hf2'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf2 ⟨hg, hf2'⟩), dite_eq_right (fun hns => d_nf2 ⟨hns, hf2'⟩),
      dite_eq_right (fun hf1 => d_f1f2 ⟨hf1, hf2'⟩), dite_eq_left hf2']
    dsimp only
    have hb1 : bitAt v.bits t = 0 := h1
    have hb2 : bitAt v.bits (t + 1) = 1 := h2
    have hb3 : bitAt v.bits (t + 2) = 0 := h3
    rw [dite_eq_left (⟨by simp [hb1], by simpa using hb2, by simp [hb3]⟩ :
        decide (bitAt v.bits t = 1) = false ∧ decide (bitAt v.bits (t + 1) = 1) = true ∧
          decide (bitAt v.bits (t + 2) = 1) = false),
      dite_eq_right hK]
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    refine ⟨(decide_eq_one_of_ite h0).symm, ?_⟩
    exact Fin.ext (leftmostBitPos_eq_val v.bits 1 (t - 1) r.val r.isLt hrspec1 hrspec0 hK)

/-- `theFamily3RootLayer` is the unique family3-root layer. -/
theorem isFamily3RootLayer_eq_theFamily3RootLayer {L : Fin ((t + 3) ^ 2)}
    (hL : isFamily3RootLayer t L) : L = theFamily3RootLayer t :=
  Fin.ext (hL.trans (isFamily3RootLayer_theFamily3RootLayer t).symm)

/-- **`classOf`'s fiber over the `r = 0, bFlip = false` `Family3Root` index is exactly
`family3RootClassOf` at `r = 0, bFlip = false`.** The `bFlip = true` coset is split further
(`classOf_eq_headTrue_iff`/`classOf_eq_headSplit_iff` below); this one is not. -/
theorem classOf_eq_family3RootZeroFalse_iff (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 false := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h
        by_cases hbFlip' : bitAt v.bits 0 = 1
        · rw [dite_eq_left hbFlip'] at h; split_ifs at h <;> simp_all
        · rw [dite_eq_right hbFlip'] at h
          refine ⟨hLv, h0', ?_⟩
          have hle := bitAt_le_one v.bits 0
          show bitAt v.bits 0 = 0
          omega
      · rw [dite_eq_right h0'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hcond, h0⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_left hcond]
    have hbFlip : ¬ bitAt v.bits 0 = 1 := by rw [h0]; decide
    rw [dite_eq_right hbFlip]

/-- **`classOf`'s fiber over the `headTrue` `HeadIdx` index is a single point**: the point of
`family3RootClassOf t (theFamily3RootLayer t) 0 true` agreeing with `headTarget t` on all `t` free
bits `1, …, t` (compare `classOf_eq_headPredTrue_iff`). -/
theorem classOf_eq_headTrue_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
        ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j) := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h
        by_cases hbFlip' : bitAt v.bits 0 = 1
        · rw [dite_eq_left hbFlip'] at h
          by_cases hagree : ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)
          · rw [dite_eq_left hagree] at h
            exact ⟨⟨hLv, h0', hbFlip'⟩, hagree⟩
          · rw [dite_eq_right hagree] at h; simp at h
        · rw [dite_eq_right hbFlip'] at h; simp at h
      · rw [dite_eq_right h0'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, hcond, hb0⟩, hagree⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_left hcond]
    have hbFlip : bitAt v.bits 0 = 1 := by rw [hb0]; decide
    rw [dite_eq_left hbFlip, dite_eq_left hagree]

/-- **`classOf`'s fiber over a `headSplit` `HeadIdx` index is the `r`-th
leftmost-disagreement-with-`headTarget` coset inside `family3RootClassOf t (theFamily3RootLayer t) 0
true`** (compare `classOf_eq_headPredSplit_iff`). -/
theorem classOf_eq_headSplit_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (r : Fin t) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
        bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
        ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j) := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h
        by_cases hbFlip' : bitAt v.bits 0 = 1
        · rw [dite_eq_left hbFlip'] at h
          by_cases hagree : ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)
          · rw [dite_eq_left hagree] at h; simp at h
          · rw [dite_eq_right hagree] at h
            simp only [Sum.inr.injEq, Sum.inl.injEq] at h
            have hrEq : r = leftmostDisagreePos v.bits (headTarget t) 1 t
                (by push Not at hagree; exact hagree) := h.symm
            obtain ⟨hspec1, hspec0⟩ := leftmostDisagreePos_spec v.bits (headTarget t) 1 t
              (by push Not at hagree; exact hagree)
            rw [← hrEq] at hspec1 hspec0
            exact ⟨⟨hLv, h0', hbFlip'⟩, hspec1, hspec0⟩
        · rw [dite_eq_right hbFlip'] at h; simp at h
      · rw [dite_eq_right h0'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, hcond, hb0⟩, hbne, hj0⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    have hex : ∃ j < t, bitAt v.bits (1 + j) ≠ bitAt (headTarget t) (1 + j) :=
      ⟨r.val, r.isLt, hbne⟩
    have hnagree : ¬ (∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)) := by
      intro hc; exact hbne (hc r.val r.isLt)
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_left hcond]
    have hbFlip : bitAt v.bits 0 = 1 := by rw [hb0]; decide
    rw [dite_eq_left hbFlip, dite_eq_right hnagree]
    exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl
        (Sum.inr (Sum.inr x)))))))))
      (Fin.ext (leftmostDisagreePos_eq_val v.bits (headTarget t) 1 t r.val r.isLt hbne hj0 hex))

/-- `family3RootCond`'s ranges `0` and `1` are mutually exclusive. -/
theorem not_family3RootCond_zero_of_one {w : Fin (t + 3) → Bool} (h1 : family3RootCond t 1 w) :
    ¬ family3RootCond t 0 w := by
  have e0 : family3RootCond t 0 w ↔ bitField w 0 (t + 3) < 2 ^ (t + 1) := Iff.rfl
  have e1 : family3RootCond t 1 w ↔ bitField w 0 (t + 3) = 2 ^ (t + 1) := Iff.rfl
  rw [e0]; rw [e1] at h1; omega

/-- **`classOf`'s fiber over the `r = 1` `Family3Root` index is exactly `family3RootClassOf` at
`r = 1, bFlip = false`** (`bFlip = true` is empty, so `Family3RootIdx`'s `r = 1` slot omits it). -/
theorem classOf_eq_family3RootOne_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 1 false := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h0'] at h
      by_cases h1' : family3RootCond t 1 v.bits
      · rw [dite_eq_left h1'] at h
        refine ⟨hLv, h1', ?_⟩
        obtain ⟨-, -, hrange⟩ := (family3RootCond_one_iff t v.bits).mp h1'
        have h00 : bitAt v.bits (0 + 0) = 0 := (bitField_eq_zero_iff_forall v.bits 0 (t+1)).mp
          hrange 0 (by omega)
        simpa using h00
      · rw [dite_eq_right h1'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hcond, h0⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_right (not_family3RootCond_zero_of_one hcond), dite_eq_left hcond]

/-- `family3RootCond`'s ranges `0`/`1` and `2` are mutually exclusive. -/
theorem not_family3RootCond_zero_of_two {w : Fin (t + 3) → Bool} (h2 : family3RootCond t 2 w) :
    ¬ family3RootCond t 0 w := by
  have e0 : family3RootCond t 0 w ↔ bitField w 0 (t + 3) < 2 ^ (t + 1) := Iff.rfl
  have e2 : family3RootCond t 2 w ↔
      2 ^ (t + 1) < bitField w 0 (t + 3) ∧ bitField w 0 (t + 3) < 3 * 2 ^ t := Iff.rfl
  rw [e0]; rw [e2] at h2; omega

theorem not_family3RootCond_one_of_two {w : Fin (t + 3) → Bool} (h2 : family3RootCond t 2 w) :
    ¬ family3RootCond t 1 w := by
  have e1 : family3RootCond t 1 w ↔ bitField w 0 (t + 3) = 2 ^ (t + 1) := Iff.rfl
  have e2 : family3RootCond t 2 w ↔
      2 ^ (t + 1) < bitField w 0 (t + 3) ∧ bitField w 0 (t + 3) < 3 * 2 ^ t := Iff.rfl
  rw [e1]; rw [e2] at h2; omega

/-- **`classOf`'s fiber over the `r = 2, bFlip = true` `Family3Root` index is exactly
`family3RootClassOf` at `r = 2, bFlip = true`.** -/
theorem classOf_eq_family3RootTwoTrue_iff (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 2 true := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h0'] at h
      by_cases h1' : family3RootCond t 1 v.bits
      · rw [dite_eq_left h1'] at h; simp at h
      rw [dite_eq_right h1'] at h
      by_cases h2' : family3RootCond t 2 v.bits
      · rw [dite_eq_left h2'] at h
        by_cases hbf' : bitAt v.bits 0 = 1
        · rw [dite_eq_left hbf'] at h
          exact ⟨hLv, h2', hbf'⟩
        · rw [dite_eq_right hbf'] at h; simp at h
      · rw [dite_eq_right h2'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hcond, h0⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_right (not_family3RootCond_zero_of_two hcond), dite_eq_right (not_family3RootCond_one_of_two hcond),
      dite_eq_left hcond, dite_eq_left (show bitAt v.bits 0 = 1 by simpa using h0)]

/-- **`family3RootCond t 2` with `bitAt _ 0 = 0` forces `bitField _ 1 (t-1) ≠ 0`** (the same
derivation `classOf`'s own definition inlines for this branch). -/
theorem bitField_one_ne_zero_of_family3RootCond_two (ht : 1 ≤ t)
    {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
    (h2 : family3RootCond t 2 v.bits) (hb0 : bitAt v.bits 0 = 0) :
    bitField v.bits 1 (t - 1) ≠ 0 := by
  rw [family3RootCond_two_iff] at h2
  have hsplit : bitField v.bits 0 t = bitAt v.bits 0 + 2 * bitField v.bits 1 (t - 1) := by
    have h := bitField_zero_succ_eq v.bits (t - 1)
    rwa [show t - 1 + 1 = t from by omega] at h
  intro hz
  exact h2.2.2.2 (by rw [hsplit, hb0, hz])

/-- **`classOf`'s fiber over a leftmost-bit-split `r = 2` `Family3Root` index is
`family3RootClassOf` at `r = 2, bFlip = false`, refined to the `r`-th leftmost-bit coset.** -/
theorem classOf_eq_family3RootTwoSplit_iff (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (r : Fin (t - 1)) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) ↔
      v ∈ family3RootClassOf t (theFamily3RootLayer t) 2 false ∧
        bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0 := by
  rw [mem_family3RootClassOf_iff]
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h0'] at h
      by_cases h1' : family3RootCond t 1 v.bits
      · rw [dite_eq_left h1'] at h; simp at h
      rw [dite_eq_right h1'] at h
      by_cases h2' : family3RootCond t 2 v.bits
      · rw [dite_eq_left h2'] at h
        by_cases hbf' : bitAt v.bits 0 = 1
        · rw [dite_eq_left hbf'] at h; simp at h
        · rw [dite_eq_right hbf'] at h
          have hle0 := bitAt_le_one v.bits 0
          have hb0 : bitAt v.bits 0 = 0 := by omega
          have hK' := bitField_one_ne_zero_of_family3RootCond_two ht h2' hb0
          simp only [Sum.inr.injEq, Sum.inl.injEq] at h
          obtain ⟨hspec1, hspec0⟩ := leftmostBitPos_spec v.bits 1 (t - 1) hK'
          rw [h] at hspec1 hspec0
          exact ⟨⟨hLv, h2', hb0⟩, hspec1, hspec0⟩
      · rw [dite_eq_right h2'] at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, hcond, h0'⟩, hrspec1, hrspec0⟩
    have h0 : bitAt v.bits 0 = 0 := by simpa using h0'
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    have hK := bitField_one_ne_zero_of_family3RootCond_two ht hcond h0
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hle0 := bitAt_le_one v.bits 0
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_right (not_family3RootCond_zero_of_two hcond), dite_eq_right (not_family3RootCond_one_of_two hcond),
      dite_eq_left hcond, dite_eq_right (show ¬ bitAt v.bits 0 = 1 by omega)]
    simp only [Sum.inr.injEq, Sum.inl.injEq]
    exact Fin.ext (leftmostBitPos_eq_val v.bits 1 (t - 1) r.val r.isLt hrspec1 hrspec0 hK)

/-- `family3RootCond`'s ranges `0,1,2` exhaust to `3` (by `existsUnique_family3RootCond`). -/
theorem family3RootCond_three_of_not_zero_one_two {w : Fin (t + 3) → Bool}
    (h0 : ¬ family3RootCond t 0 w) (h1 : ¬ family3RootCond t 1 w)
    (h2 : ¬ family3RootCond t 2 w) : family3RootCond t 3 w := by
  obtain ⟨r, hr, -⟩ := existsUnique_family3RootCond t w
  fin_cases r
  · exact absurd hr h0
  · exact absurd hr h1
  · exact absurd hr h2
  · exact hr

/-- **`classOf`'s fiber over the `r = 3, bitAt (t+2) = 1` `Family3Root` index is exactly the
first of `family3RootClassOf`'s two `r = 3` cosets.** -/
theorem classOf_eq_family3RootThreeTrue_iff (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (bFlip : Bool) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) ↔
      v.layer = theFamily3RootLayer t ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else true) := by
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h0'] at h
      by_cases h1' : family3RootCond t 1 v.bits
      · rw [dite_eq_left h1'] at h; simp at h
      rw [dite_eq_right h1'] at h
      by_cases h2' : family3RootCond t 2 v.bits
      · rw [dite_eq_left h2'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h2'] at h
      by_cases h3c' : bitAt v.bits (t + 2) = 1
      · rw [dite_eq_left h3c'] at h
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, -⟩ := h
        refine ⟨hLv, ?_⟩
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp <;> subst hp
        · exact (bitAt_eq_ite_iff v.bits (by omega) bFlip).mp
            ((eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0)).trans (by rw [h0]))
        · simpa using (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h3c')
      · rw [dite_eq_right h3c'] at h; simp at h
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hall⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    have h0 : v.bits (⟨0, by omega⟩ : Fin (t + 3)) = bFlip := by
      simpa using hall ⟨0, by omega⟩ (by simp)
    have h3c := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h3c
    have h3c' : bitAt v.bits (t + 2) = 1 := (bitAt_eq_ite_iff v.bits (by omega) true).mpr h3c
    have hn0 : ¬ family3RootCond t 0 v.bits := by
      rw [family3RootCond_zero_iff]; rintro ⟨-, h⟩; omega
    have hn1 : ¬ family3RootCond t 1 v.bits := by
      rw [family3RootCond_one_iff]; rintro ⟨-, h, -⟩; omega
    have hn2 : ¬ family3RootCond t 2 v.bits := by
      rw [family3RootCond_two_iff]; rintro ⟨-, -, h, -⟩; omega
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3c']
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨(decide_eq_one_of_ite ((bitAt_eq_ite_iff v.bits (by omega) bFlip).mpr h0)).symm, trivial⟩

/-- **`classOf`'s fiber over the `r = 3, bitAt (t+2) = 0` `Family3Root` index is exactly the
second of `family3RootClassOf`'s two `r = 3` cosets.** -/
theorem classOf_eq_family3RootThreeFalse_iff (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (bFlip : Bool) :
    classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) ↔
      v.layer = theFamily3RootLayer t ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else if p.val = t + 2 then false else true) := by
  have hf3r := isFamily3RootLayer_theFamily3RootLayer t
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h
      dsimp only at h
      have hLv : v.layer = theFamily3RootLayer t := isFamily3RootLayer_eq_theFamily3RootLayer hf3r'
      by_cases h0' : family3RootCond t 0 v.bits
      · rw [dite_eq_left h0'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h0'] at h
      by_cases h1' : family3RootCond t 1 v.bits
      · rw [dite_eq_left h1'] at h; simp at h
      rw [dite_eq_right h1'] at h
      by_cases h2' : family3RootCond t 2 v.bits
      · rw [dite_eq_left h2'] at h; split_ifs at h <;> simp_all
      rw [dite_eq_right h2'] at h
      by_cases h3c' : bitAt v.bits (t + 2) = 1
      · rw [dite_eq_left h3c'] at h; simp at h
      · rw [dite_eq_right h3c'] at h
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨h0, -⟩ := h
        have hb2 : bitAt v.bits (t + 2) = 0 := by have := bitAt_le_one v.bits (t + 2); omega
        have hcond3 : family3RootCond t 3 v.bits :=
          family3RootCond_three_of_not_zero_one_two h0' h1' h2'
        have hdisj := (family3RootCond_three_iff t v.bits).mp hcond3
        rcases hdisj with hd | ⟨-, hd1, hdt⟩
        · exact absurd hd h3c'
        refine ⟨hLv, ?_⟩
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp | hp | hp <;> subst hp
        · exact (bitAt_eq_ite_iff v.bits (by omega) bFlip).mp
            ((eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0)).trans (by rw [h0]))
        · simp only [ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : t ≠ t + 2)]
          exact (bitAt_eq_ite_iff v.bits (by omega) true).mp hdt
        · simp only [ite_eq_right (by omega : t + 1 ≠ 0), ite_eq_right (by omega : t + 1 ≠ t + 2)]
          exact (bitAt_eq_ite_iff v.bits (by omega) true).mp hd1
        · simp only [ite_eq_right (by omega : t + 2 ≠ 0)]
          exact (bitAt_eq_ite_iff v.bits (by omega) false).mp hb2
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨hLv, hall⟩
    have hf3r' : isFamily3RootLayer t v.layer := hLv ▸ hf3r
    have h0 : v.bits (⟨0, by omega⟩ : Fin (t + 3)) = bFlip := by
      simpa using hall ⟨0, by omega⟩ (by simp)
    have ht0 := hall ⟨t, by omega⟩ (by simp)
    have h1 := hall ⟨t + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : t ≠ t + 2)] at ht0
    simp only [ite_eq_right (by omega : t + 1 ≠ 0), ite_eq_right (by omega : t + 1 ≠ t + 2)] at h1
    have h2' : bitAt v.bits (t + 2) = 0 := by
      have := h2
      simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at this
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mpr (by simpa using this)
    have ht0' : bitAt v.bits t = 1 := (bitAt_eq_ite_iff v.bits (by omega) true).mpr ht0
    have h1' : bitAt v.bits (t + 1) = 1 := (bitAt_eq_ite_iff v.bits (by omega) true).mpr h1
    have hn0 : ¬ family3RootCond t 0 v.bits := by
      rw [family3RootCond_zero_iff]; rintro ⟨h, -⟩; omega
    have hn1 : ¬ family3RootCond t 1 v.bits := by
      rw [family3RootCond_one_iff, bitField_eq_zero_iff_forall]
      rintro ⟨-, -, hrange⟩
      have hzero : bitAt v.bits (0 + t) = 0 := hrange t (by omega)
      rw [Nat.zero_add] at hzero
      omega
    have hn2 : ¬ family3RootCond t 2 v.bits := by
      rw [family3RootCond_two_iff]; rintro ⟨h, -⟩; omega
    have hn3c : ¬ bitAt v.bits (t + 2) = 1 := by omega
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3r ⟨hEq ▸ isGenericLayer_lastLayer t, hf3r'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3r ⟨hg, hf3r'⟩),
      dite_eq_right (fun hns => d_nf3r ⟨hns, hf3r'⟩),
      dite_eq_right (fun hf1 => d_f1f3r ⟨hf1, hf3r'⟩), dite_eq_right (fun hf2 => d_f2f3r ⟨hf2, hf3r'⟩),
      dite_eq_left hf3r']
    rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3c]
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨(decide_eq_one_of_ite ((bitAt_eq_ite_iff v.bits (by omega) bFlip).mpr h0)).symm, trivial⟩

/-- **`classOf`'s fiber over the all-zero `Family3Other` index is exactly `family3OtherClassOf`
at `bZ = true`.** -/
theorem classOf_eq_family3OtherTrue_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (L : Fin ((t + 3) ^ 2)) (hf3o : isFamily3OtherLayer t L) (bFlip : Bool) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩ : Family3OtherIdx t))))))) ↔
      v ∈ family3OtherClassOf t L bFlip true := by
  rw [mem_family3OtherClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    have hf3o' : isFamily3OtherLayer t v.layer := by
      rcases layerFamily_covers t v.layer with hh | hh | hh | hh | hh | hh
      · exact absurd hh hg'
      · exact absurd hh hns'
      · exact absurd hh hf1'
      · exact absurd hh hf2'
      · exact absurd hh hf3r'
      · exact hh
    dsimp only at h
    by_cases hZ' : bitField v.bits 0 (v.layer.val % (t + 3)) = 0
    · rw [dite_eq_left hZ'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      injection h with hLv0 h2
      injection hLv0 with hLv
      subst hLv
      have h2' := eq_of_heq h2
      simp only [Prod.mk.injEq] at h2'
      obtain ⟨h1, -⟩ := h2'
      refine ⟨rfl, ?_, ?_⟩
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits _), h1]
      · simpa using hZ'
    · rw [dite_eq_right hZ'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      injection h with hLv0 h2
      injection hLv0 with hLv
      subst hLv
      have h2' := eq_of_heq h2
      simp only [Prod.mk.injEq] at h2'
      exact absurd h2'.2 (by simp)
  · rintro ⟨hLv, h1, hZ⟩
    subst hLv
    have hf3o' : isFamily3OtherLayer t v.layer := hf3o
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3o ⟨hEq ▸ isGenericLayer_lastLayer t, hf3o'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3o ⟨hg, hf3o'⟩),
      dite_eq_right (fun hns => d_nf3o ⟨hns, hf3o'⟩),
      dite_eq_right (fun hf1 => d_f1f3o ⟨hf1, hf3o'⟩), dite_eq_right (fun hf2 => d_f2f3o ⟨hf2, hf3o'⟩),
      dite_eq_right (fun hf3r => d_f3rf3o ⟨hf3r, hf3o'⟩)]
    have hZ' : bitField v.bits 0 (v.layer.val % (t + 3)) = 0 := by simpa using hZ
    dsimp only
    rw [dite_eq_left hZ']
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq]
    exact ⟨trivial, (decide_eq_one_of_ite h1).symm, trivial⟩

/-- **`classOf`'s fiber over a leftmost-bit-split `Family3Other` index is `family3OtherClassOf`
at `bZ = false`, refined to the `r`-th leftmost-bit coset.** -/
theorem classOf_eq_family3OtherSplit_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (L : Fin ((t + 3) ^ 2)) (hf3o : isFamily3OtherLayer t L) (bFlip : Bool)
    (r : Fin (L.val % (t + 3))) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩ : Family3OtherIdx t))))))) ↔
      v ∈ family3OtherClassOf t L bFlip false ∧
        bitAt v.bits (0 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (0 + j) = 0 := by
  rw [mem_family3OtherClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    dsimp only at h
    by_cases hZ' : bitField v.bits 0 (v.layer.val % (t + 3)) = 0
    · rw [dite_eq_left hZ'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      injection h with hLv0 h2
      injection hLv0 with hLv
      subst hLv
      have h2' := eq_of_heq h2
      simp only [Prod.mk.injEq] at h2'
      exact absurd h2'.2 (by simp)
    · rw [dite_eq_right hZ'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      injection h with hLv0 h2
      injection hLv0 with hLv
      subst hLv
      have h2' := eq_of_heq h2
      simp only [Prod.mk.injEq] at h2'
      obtain ⟨h1, hr⟩ := h2'
      injection hr with hrEq0
      have hrEq : (leftmostBitPos v.bits 0 (v.layer.val % (t + 3)) hZ' : ℕ) = r.val :=
        congrArg Fin.val hrEq0
      obtain ⟨hspec1, hspec0⟩ := leftmostBitPos_spec v.bits 0 (v.layer.val % (t + 3)) hZ'
      rw [hrEq] at hspec1 hspec0
      refine ⟨⟨rfl, ?_, ?_⟩, hspec1, hspec0⟩
      · rw [eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits _), h1]
      · simpa using hZ'
  · rintro ⟨⟨hLv, h1, hZ⟩, hrspec1, hrspec0⟩
    subst hLv
    have hf3o' : isFamily3OtherLayer t v.layer := hf3o
    have hZ' : bitField v.bits 0 (v.layer.val % (t + 3)) ≠ 0 := by
      intro hz; rw [hz] at hZ; simp at hZ
    obtain ⟨d_gn, d_gf1, d_gf2, d_gf3r, d_gf3o, d_nf1, d_nf2, d_nf3r, d_nf3o, d_f1f2, d_f1f3r,
      d_f1f3o, d_f2f3r, d_f2f3o, d_f3rf3o⟩ := layerFamily_pairwise_disjoint t v.layer
    have hL' : v.layer ≠ lastLayer t := by
      intro hEq; exact d_gf3o ⟨hEq ▸ isGenericLayer_lastLayer t, hf3o'⟩
    unfold classOf
    rw [dite_eq_right hL', dite_eq_right (fun hg => d_gf3o ⟨hg, hf3o'⟩),
      dite_eq_right (fun hns => d_nf3o ⟨hns, hf3o'⟩),
      dite_eq_right (fun hf1 => d_f1f3o ⟨hf1, hf3o'⟩), dite_eq_right (fun hf2 => d_f2f3o ⟨hf2, hf3o'⟩),
      dite_eq_right (fun hf3r => d_f3rf3o ⟨hf3r, hf3o'⟩)]
    dsimp only
    rw [dite_eq_right hZ']
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq]
    refine ⟨trivial, (decide_eq_one_of_ite h1).symm, ?_⟩
    exact Fin.ext (leftmostBitPos_eq_val v.bits 0 (v.layer.val % (t + 3)) r.val r.isLt hrspec1
      hrspec0 hZ')

/-! ## Part 7: the `lastLayer` head-predecessor split's own two fibers, and its totality

The `lastLayer` head-predecessor split (Part 2) carves `genericClassOf (lastLayer t) b`'s two
classes into `HeadPredIdx`'s slots: the singleton point agreeing with `headTarget t` everywhere
(`classOf_eq_headPredTrue_iff`) and the `t + 2` leftmost-disagreement cosets
(`classOf_eq_headPredSplit_iff`). `genericClassOf_lastLayer_eq_union` below shows the union of
these `t + 3` pieces is *exactly* `genericClassOf (lastLayer t) b`, and that they are pairwise
disjoint, playing the role `genericClassOf_disjUnion` plays for the plain generic split. None of
the `t + 3` pieces is empty: `classOf_rep`'s two `HeadPredIdx` branches exhibit
`rep t (Sum.inr (⋯ (b, Sum.inl ())⋯))`/`rep t (Sum.inr (⋯ (b, Sum.inr r)⋯))` as an explicit witness
for every `b` and every `r : Fin (t+2)`, so, unlike `family3RootClassOf _ _ 1 true`
(unconditionally empty), none of these classes needs a side condition to be inhabited. -/

/-- **`classOf`'s fiber over the all-agree `HeadPred` index is exactly the singleton point of
`genericClassOf (lastLayer t) b` agreeing with `headTarget t` on all `t + 2` free bits.** -/
theorem classOf_eq_headPredTrue_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (b : Bool) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (b, Sum.inl ()))))))) ↔
      v ∈ genericClassOf t (lastLayer t) b ∧
        ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j) := by
  rw [mem_genericClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h
      dsimp only at h
      by_cases hagree : ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)
      · rw [dite_eq_left hagree] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        exact ⟨⟨hL', h.1⟩, hagree⟩
      · rw [dite_eq_right hagree] at h; simp at h
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, hbit⟩, hagree⟩
    unfold classOf
    rw [dite_eq_left hLv]
    dsimp only
    rw [dite_eq_left hagree]
    simp [hbit]

/-- **`classOf`'s fiber over a leftmost-disagreement `HeadPred` index is the `r`-th
leftmost-disagreement-with-`headTarget` coset inside `genericClassOf (lastLayer t) b`.** -/
theorem classOf_eq_headPredSplit_iff (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (b : Bool) (r : Fin (t + 2)) :
    classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (b, Sum.inr r))))))) ↔
      v ∈ genericClassOf t (lastLayer t) b ∧
        bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
        ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j) := by
  rw [mem_genericClassOf_iff]
  constructor
  · intro h
    unfold classOf at h
    by_cases hL' : v.layer = lastLayer t
    · rw [dite_eq_left hL'] at h
      dsimp only at h
      by_cases hagree : ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)
      · rw [dite_eq_left hagree] at h; simp at h
      · rw [dite_eq_right hagree] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨hb, hr⟩ := h
        have hrEq : r = leftmostDisagreePos v.bits (headTarget t) 0 (t + 2)
            (by push Not at hagree; exact hagree) := hr.symm
        obtain ⟨hspec1, hspec0⟩ := leftmostDisagreePos_spec v.bits (headTarget t) 0 (t + 2)
          (by push Not at hagree; exact hagree)
        rw [← hrEq] at hspec1 hspec0
        exact ⟨⟨hL', hb⟩, hspec1, hspec0⟩
    rw [dite_eq_right hL'] at h
    by_cases hg' : isGenericLayer t v.layer
    · rw [dite_eq_left hg'] at h; simp at h
    rw [dite_eq_right hg'] at h
    by_cases hns' : isNodeSpecialLayer t v.layer
    · rw [dite_eq_left hns'] at h; simp at h
    rw [dite_eq_right hns'] at h
    by_cases hf1' : isFamily1Layer t v.layer
    · rw [dite_eq_left hf1'] at h; simp at h
    rw [dite_eq_right hf1'] at h
    by_cases hf2' : isFamily2Layer t v.layer
    · rw [dite_eq_left hf2'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf2'] at h
    by_cases hf3r' : isFamily3RootLayer t v.layer
    · rw [dite_eq_left hf3r'] at h; dsimp only at h; split_ifs at h <;> simp_all
    rw [dite_eq_right hf3r'] at h
    simp at h
  · rintro ⟨⟨hLv, hbit⟩, hbne, hj0⟩
    have hex : ∃ j < t + 2, bitAt v.bits (0 + j) ≠ bitAt (headTarget t) (0 + j) :=
      ⟨r.val, r.isLt, hbne⟩
    have hnagree : ¬ (∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)) := by
      intro hc; exact hbne (hc r.val r.isLt)
    unfold classOf
    rw [dite_eq_left hLv]
    dsimp only
    rw [dite_eq_right hnagree]
    simp only [hbit, Sum.inr.injEq, Prod.mk.injEq, true_and]
    exact Fin.ext (leftmostDisagreePos_eq_val v.bits (headTarget t) 0 (t + 2) r.val r.isLt hbne hj0
      hex)

/-- **Totality and disjointness for the `lastLayer` head-predecessor split.** The `t + 3`
`HeadPred`-slot fibers at a fixed `b` (the singleton "all-agree" piece and the `t + 2`
leftmost-disagreement pieces) are pairwise disjoint and their union is exactly `genericClassOf
(lastLayer t) b`. Since `classOf` is a function, the `HeadPred` fibers are automatically disjoint
from every *other* slot's fiber; what this theorem adds is that these `t + 3` fibers cover
`genericClassOf (lastLayer t) b` exactly, with no overlap among themselves. -/
theorem genericClassOf_lastLayer_eq_union (t : ℕ) (b : Bool) :
    genericClassOf t (lastLayer t) b =
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) ∪
      (Finset.univ : Finset (Fin (t + 2))).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) ∧
    Disjoint
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)))
      ((Finset.univ : Finset (Fin (t + 2))).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)))) ∧
    (↑(Finset.univ : Finset (Fin (t + 2))) : Set (Fin (t + 2))).PairwiseDisjoint (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) := by
  have hunion : genericClassOf t (lastLayer t) b =
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) ∪
      (Finset.univ : Finset (Fin (t + 2))).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro hv
      by_cases hagree : ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)
      · exact Or.inl ⟨hv, hagree⟩
      · push Not at hagree
        obtain ⟨r0, ⟨hr0n, hr01, hr00⟩, -⟩ := existsUnique_leftmostDisagree v.bits (headTarget t)
          0 (t + 2) hagree
        exact Or.inr ⟨⟨r0, hr0n⟩, hv, hr01, hr00⟩
    · rintro (⟨hv, -⟩ | ⟨r, hv, -, -⟩) <;> exact hv
  have hdisjMain : Disjoint
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)))
      ((Finset.univ : Finset (Fin (t + 2))).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)))) := by
    rw [Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
    obtain ⟨-, hagree⟩ := hv1
    obtain ⟨r, -, hbne, -⟩ := hv2
    exact hbne (hagree r.val r.isLt)
  have hdisjSplit : (↑(Finset.univ : Finset (Fin (t + 2))) : Set (Fin (t + 2))).PairwiseDisjoint
      (fun r => Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ genericClassOf t (lastLayer t) b ∧
          bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j))) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨-, hb1, hj1⟩ := hv1
    obtain ⟨-, hb2, hj2⟩ := hv2
    have hex' : ∃ j < t + 2, bitAt v.bits (0 + j) ≠ bitAt (headTarget t) (0 + j) :=
      ⟨r1.val, r1.isLt, hb1⟩
    obtain ⟨r0, -, huniq⟩ := existsUnique_leftmostDisagree v.bits (headTarget t) 0 (t + 2) hex'
    have e1 : r1.val = r0 := huniq r1.val ⟨r1.isLt, hb1, hj1⟩
    have e2 : r2.val = r0 := huniq r2.val ⟨r2.isLt, hb2, hj2⟩
    exact hne (Fin.ext (e1.trans e2.symm))
  exact ⟨hunion, hdisjMain, hdisjSplit⟩

/-- **Totality and disjointness for the `HeadIdx` split**, the analogue of
`genericClassOf_lastLayer_eq_union`: the singleton piece (agreeing with `headTarget t` on bits
`1, …, t`) and the `t` leftmost-disagreement pieces are pairwise disjoint and their union is exactly
`family3RootClassOf t (theFamily3RootLayer t) 0 true`. Each piece is realized by `rep`'s own
witness (`classOf_rep`). -/
theorem family3RootClassOf_zero_true_eq_union (t : ℕ) :
    family3RootClassOf t (theFamily3RootLayer t) 0 true =
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) ∪
      (Finset.univ : Finset (Fin t)).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) ∧
    Disjoint
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)))
      ((Finset.univ : Finset (Fin t)).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)))) ∧
    (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) := by
  have hunion : family3RootClassOf t (theFamily3RootLayer t) 0 true =
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) ∪
      (Finset.univ : Finset (Fin t)).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro hv
      by_cases hagree : ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)
      · exact Or.inl ⟨hv, hagree⟩
      · push Not at hagree
        obtain ⟨r0, ⟨hr0n, hr01, hr00⟩, -⟩ := existsUnique_leftmostDisagree v.bits (headTarget t)
          1 t hagree
        exact Or.inr ⟨⟨r0, hr0n⟩, hv, hr01, hr00⟩
    · rintro (⟨hv, -⟩ | ⟨r, hv, -, -⟩) <;> exact hv
  have hdisjMain : Disjoint
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)))
      ((Finset.univ : Finset (Fin t)).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)))) := by
    rw [Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
    obtain ⟨-, hagree⟩ := hv1
    obtain ⟨r, -, hbne, -⟩ := hv2
    exact hbne (hagree r.val r.isLt)
  have hdisjSplit : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
      (fun r => Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true ∧
          bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
          ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j))) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨-, hb1, hj1⟩ := hv1
    obtain ⟨-, hb2, hj2⟩ := hv2
    have hex' : ∃ j < t, bitAt v.bits (1 + j) ≠ bitAt (headTarget t) (1 + j) :=
      ⟨r1.val, r1.isLt, hb1⟩
    obtain ⟨r0, -, huniq⟩ := existsUnique_leftmostDisagree v.bits (headTarget t) 1 t hex'
    have e1 : r1.val = r0 := huniq r1.val ⟨r1.isLt, hb1, hj1⟩
    have e2 : r2.val = r0 := huniq r2.val ⟨r2.isLt, hb2, hj2⟩
    exact hne (Fin.ext (e1.trans e2.symm))
  exact ⟨hunion, hdisjMain, hdisjSplit⟩

/-! ## Part 8: `hLocalWeight`'s key lemma: the combined `classOf` fibers refine the seven
`vTypeOf`/`extraInputVertexOf`/`neighborIndexOf`-constancy classes

`bundledConstraint_circuit_exists`'s `hLocalWeight` needs the local rule and the selectors to be
constant across each `classOf`-class. Concretely, `localRule`/`selectorZero`/`selectorOne` depend on
a vertex only through `vTypeOf`/`extraInputVertexOf`/`neighborIndexOf` (in
`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets`), each already proved constant on the *coarse*
per-family classes (`genericClassOf`/`nodeClassOf`/`family2ResidualClassOf`/`family3RootClassOf`/
`family3OtherClassOf`). `classOf` only ever *refines* those coarse classes (splitting three of them
into `O(t)` leftmost-bit cosets, see the module docstring), never merges them, so two vertices
agreeing on `classOf` agree on the matching coarse class too, and the coarse constancy lemmas give
everything `hLocalWeight` needs. -/

/-- Membership in the first `r = 3` `Family3Root` coset (`bitAt (t+2) = 1`) implies membership in
the coarse `family3RootClassOf _ _ 3 bFlip` class (`family3RootClassOf_three_eq_union`'s first
summand). -/
theorem mem_family3RootClassOf_three_of_bitFixTrue (ht : 1 ≤ t) (bFlip : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer = theFamily3RootLayer t ∧
      ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
        v.bits p = (if p.val = 0 then bFlip else true)) :
    v ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip := by
  rw [family3RootClassOf_three_eq_union t (theFamily3RootLayer t) ht bFlip]
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Membership in the second `r = 3` `Family3Root` coset (`bitAt (t+2) = 0`) implies membership in
the coarse `family3RootClassOf _ _ 3 bFlip` class (`family3RootClassOf_three_eq_union`'s second
summand). -/
theorem mem_family3RootClassOf_three_of_bitFixFalse (ht : 1 ≤ t) (bFlip : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer = theFamily3RootLayer t ∧
      ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
          Finset (Fin (t + 3))),
        v.bits p = (if p.val = 0 then bFlip else if p.val = t + 2 then false else true)) :
    v ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip := by
  rw [family3RootClassOf_three_eq_union t (theFamily3RootLayer t) ht bFlip]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- **The constancy lemma `hLocalWeight` needs.** If `v0` and `w` land in the same combined class,
they lie in the *same* one of the seven coarse per-family vertex classes, hence agree on `vTypeOf`,
`extraInputVertexOf`, and (for every `S` and `branch`) `neighborIndexOf`. -/
theorem vType_extraInput_neighborIndex_const_of_classOf_eq
    (ht : 1 ≤ t) (v0 w : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hvw : classOf ht v0 = classOf ht w) :
    vTypeOf t v0 = vTypeOf t w ∧ (extraInputVertexOf t v0 ↔ extraInputVertexOf t w) ∧
      ∀ (S : Polynomial (ZMod 2)) (branch : Bool),
        neighborIndexOf t S v0 branch = neighborIndexOf t S w branch := by
  match hj : classOf ht v0 with
  | Sum.inl (⟨L, hg⟩, b) =>
      have hw : classOf ht w = Sum.inl (⟨L, hg⟩, b) := by rw [← hvw]; exact hj
      have hv0 : v0 ∈ genericClassOf t L b := (classOf_eq_generic_iff ht v0 L hg b).mp hj
      have hwm : w ∈ genericClassOf t L b := (classOf_eq_generic_iff ht w L hg b).mp hw
      exact ⟨vTypeOf_const_on_genericClassOf t L hg.1 b v0 w hv0 hwm,
        iff_of_false (not_extraInputVertexOf_on_genericClassOf t L hg.1 b v0 hv0)
          (not_extraInputVertexOf_on_genericClassOf t L hg.1 b w hwm),
        fun S branch => neighborIndexOf_const_on_genericClassOf t S L b branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) =>
      have hw : classOf ht w = Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ nodeClassOf t L b0 b1 b2 b3 :=
        (classOf_eq_nodeSpecial_iff ht v0 L hns b0 b1 b2 b3).mp hj
      have hwm : w ∈ nodeClassOf t L b0 b1 b2 b3 :=
        (classOf_eq_nodeSpecial_iff ht w L hns b0 b1 b2 b3).mp hw
      exact ⟨vTypeOf_const_on_nodeClassOf t L hns b0 b1 b2 b3 v0 w hv0 hwm,
        iff_of_false (not_extraInputVertexOf_on_nodeClassOf t L hns b0 b1 b2 b3 v0 hv0)
          (not_extraInputVertexOf_on_nodeClassOf t L hns b0 b1 b2 b3 w hwm),
        fun S branch =>
          neighborIndexOf_const_on_nodeClassOf t S L hns b0 b1 b2 b3 branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ genericClassOf t L b := (classOf_eq_family1_iff ht v0 L hf1 b).mp hj
      have hwm : w ∈ genericClassOf t L b := (classOf_eq_family1_iff ht w L hf1 b).mp hw
      exact ⟨vTypeOf_const_on_genericClassOf_family1 t L hf1 b v0 w hv0 hwm,
        iff_of_false (not_extraInputVertexOf_on_genericClassOf_family1 t L hf1 b v0 hv0)
          (not_extraInputVertexOf_on_genericClassOf_family1 t L hf1 b w hwm),
        fun S branch =>
          neighborIndexOf_const_on_genericClassOf_family1 t S L b branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(b0, b1, b2, b3), hpat⟩))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(b0, b1, b2, b3), hpat⟩))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ nodeClassOf t (theFamily2Layer t) b0 b1 b2 b3 :=
        (classOf_eq_family2Node_iff ht v0 ⟨(b0, b1, b2, b3), hpat⟩).mp hj
      have hwm : w ∈ nodeClassOf t (theFamily2Layer t) b0 b1 b2 b3 :=
        (classOf_eq_family2Node_iff ht w ⟨(b0, b1, b2, b3), hpat⟩).mp hw
      exact ⟨vTypeOf_const_on_nodeClassOf_family2 t (theFamily2Layer t)
          (isFamily2Layer_theFamily2Layer t) ht b0 b1 b2 b3 hpat v0 w hv0 hwm,
        iff_of_false
          (not_extraInputVertexOf_on_nodeClassOf_family2 t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 b1 b2 b3 v0 hv0)
          (not_extraInputVertexOf_on_nodeClassOf_family2 t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 b1 b2 b3 w hwm),
        fun S branch =>
          neighborIndexOf_const_on_nodeClassOf_family2 t S (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 b1 b2 b3 branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family2ResidualClassOf t (theFamily2Layer t) b0 true :=
        (classOf_eq_family2ResTrue_iff ht v0 b0).mp hj
      have hwm : w ∈ family2ResidualClassOf t (theFamily2Layer t) b0 true :=
        (classOf_eq_family2ResTrue_iff ht w b0).mp hw
      exact ⟨vTypeOf_const_on_family2ResidualClassOf t (theFamily2Layer t)
          (isFamily2Layer_theFamily2Layer t) ht b0 true v0 w hv0 hwm,
        iff_of_false
          (not_extraInputVertexOf_on_family2ResidualClassOf t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 true v0 hv0)
          (not_extraInputVertexOf_on_family2ResidualClassOf t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 true w hwm),
        fun S branch =>
          neighborIndexOf_const_on_family2ResidualClassOf t S (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 true branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family2ResidualClassOf t (theFamily2Layer t) b0 false :=
        ((classOf_eq_family2ResSplit_iff ht v0 b0 r).mp hj).1
      have hwm : w ∈ family2ResidualClassOf t (theFamily2Layer t) b0 false :=
        ((classOf_eq_family2ResSplit_iff ht w b0 r).mp hw).1
      exact ⟨vTypeOf_const_on_family2ResidualClassOf t (theFamily2Layer t)
          (isFamily2Layer_theFamily2Layer t) ht b0 false v0 w hv0 hwm,
        iff_of_false
          (not_extraInputVertexOf_on_family2ResidualClassOf t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 false v0 hv0)
          (not_extraInputVertexOf_on_family2ResidualClassOf t (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 false w hwm),
        fun S branch =>
          neighborIndexOf_const_on_family2ResidualClassOf t S (theFamily2Layer t)
            (isFamily2Layer_theFamily2Layer t) b0 false branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 0 false :=
        (classOf_eq_family3RootZeroFalse_iff ht v0).mp hj
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 0 false :=
        (classOf_eq_family3RootZeroFalse_iff ht w).mp hw
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 0 false v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 0 false v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 0 false branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl ())))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true :=
        ((classOf_eq_headTrue_iff ht v0).mp hj).1
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true :=
        ((classOf_eq_headTrue_iff ht w).mp hw).1
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 0 true v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 0 true v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 0 true branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr r)))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true :=
        ((classOf_eq_headSplit_iff ht v0 r).mp hj).1
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 0 true :=
        ((classOf_eq_headSplit_iff ht w r).mp hw).1
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 0 true v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 0 true v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 0 true branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 1 false :=
        (classOf_eq_family3RootOne_iff ht v0).mp hj
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 1 false :=
        (classOf_eq_family3RootOne_iff ht w).mp hw
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 1 false v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 1 false v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 1 false branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 2 true :=
        (classOf_eq_family3RootTwoTrue_iff ht v0).mp hj
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 2 true :=
        (classOf_eq_family3RootTwoTrue_iff ht w).mp hw
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 2 true v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 2 true v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 2 true branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 2 false :=
        ((classOf_eq_family3RootTwoSplit_iff ht v0 r).mp hj).1
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 2 false :=
        ((classOf_eq_family3RootTwoSplit_iff ht w r).mp hw).1
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 2 false v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 2 false v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 2 false branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip :=
        mem_family3RootClassOf_three_of_bitFixTrue ht bFlip v0
          ((classOf_eq_family3RootThreeTrue_iff ht v0 bFlip).mp hj)
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip :=
        mem_family3RootClassOf_three_of_bitFixTrue ht bFlip w
          ((classOf_eq_family3RootThreeTrue_iff ht w bFlip).mp hw)
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 3 bFlip v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 3 bFlip v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 3 bFlip branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) =>
      have hw : classOf ht w = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip :=
        mem_family3RootClassOf_three_of_bitFixFalse ht bFlip v0
          ((classOf_eq_family3RootThreeFalse_iff ht v0 bFlip).mp hj)
      have hwm : w ∈ family3RootClassOf t (theFamily3RootLayer t) 3 bFlip :=
        mem_family3RootClassOf_three_of_bitFixFalse ht bFlip w
          ((classOf_eq_family3RootThreeFalse_iff ht w bFlip).mp hw)
      exact ⟨vTypeOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) ht 3 bFlip v0 w hv0 hwm,
        extraInputVertexOf_const_on_family3RootClassOf t (theFamily3RootLayer t)
          (isFamily3RootLayer_theFamily3RootLayer t) 3 bFlip v0 w hv0 hwm,
        fun S branch =>
          neighborIndexOf_const_on_family3RootClassOf t S (theFamily3RootLayer t)
            (isFamily3RootLayer_theFamily3RootLayer t) 3 bFlip branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩)))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩)))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3OtherClassOf t L bFlip true :=
        (classOf_eq_family3OtherTrue_iff ht v0 L hf3o bFlip).mp hj
      have hwm : w ∈ family3OtherClassOf t L bFlip true :=
        (classOf_eq_family3OtherTrue_iff ht w L hf3o bFlip).mp hw
      exact ⟨vTypeOf_const_on_family3OtherClassOf t L hf3o bFlip true v0 w hv0 hwm,
        iff_of_false (not_extraInputVertexOf_on_family3OtherClassOf t L hf3o bFlip true v0 hv0)
          (not_extraInputVertexOf_on_family3OtherClassOf t L hf3o bFlip true w hwm),
        fun S branch =>
          neighborIndexOf_const_on_family3OtherClassOf t S L bFlip true branch v0 w hv0
            hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩)))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩)))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ family3OtherClassOf t L bFlip false :=
        ((classOf_eq_family3OtherSplit_iff ht v0 L hf3o bFlip r).mp hj).1
      have hwm : w ∈ family3OtherClassOf t L bFlip false :=
        ((classOf_eq_family3OtherSplit_iff ht w L hf3o bFlip r).mp hw).1
      exact ⟨vTypeOf_const_on_family3OtherClassOf t L hf3o bFlip false v0 w hv0 hwm,
        iff_of_false (not_extraInputVertexOf_on_family3OtherClassOf t L hf3o bFlip false v0 hv0)
          (not_extraInputVertexOf_on_family3OtherClassOf t L hf3o bFlip false w hwm),
        fun S branch =>
          neighborIndexOf_const_on_family3OtherClassOf t S L bFlip false branch v0 w hv0
            hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ genericClassOf t (lastLayer t) b :=
        ((classOf_eq_headPredTrue_iff ht v0 b).mp hj).1
      have hwm : w ∈ genericClassOf t (lastLayer t) b :=
        ((classOf_eq_headPredTrue_iff ht w b).mp hw).1
      exact ⟨vTypeOf_const_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t) b v0 w
          hv0 hwm,
        iff_of_false
          (not_extraInputVertexOf_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t)
            b v0 hv0)
          (not_extraInputVertexOf_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t)
            b w hwm),
        fun S branch =>
          neighborIndexOf_const_on_genericClassOf t S (lastLayer t) b branch v0 w hv0 hwm⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) =>
      have hw : classOf ht w =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) := by
        rw [← hvw]; exact hj
      have hv0 : v0 ∈ genericClassOf t (lastLayer t) b :=
        ((classOf_eq_headPredSplit_iff ht v0 b r).mp hj).1
      have hwm : w ∈ genericClassOf t (lastLayer t) b :=
        ((classOf_eq_headPredSplit_iff ht w b r).mp hw).1
      exact ⟨vTypeOf_const_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t) b v0 w
          hv0 hwm,
        iff_of_false
          (not_extraInputVertexOf_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t)
            b v0 hv0)
          (not_extraInputVertexOf_on_genericClassOf t (lastLayer t) (isGenericLayer_lastLayer t)
            b w hwm),
        fun S branch =>
          neighborIndexOf_const_on_genericClassOf t S (lastLayer t) b branch v0 w hv0 hwm⟩

/-! ## Part 9: `hLocalWeight`, and the `Fin k`-indexed form of `classOf` and `rep`

`bundledConstraint_circuit_exists` is stated with `classOf : V → Fin k`/`rep : Fin k → V` (`k` a
bare `ℕ`), whereas Parts 2/3 above build `classOf`/`rep` at the `CombinedIdx t` level directly. This
section supplies the `Fintype.equivFin` composition connecting the two, and discharges
`hLocalWeight` for the concrete choice `selectorZero v = neighborIndexOf t S v false`,
`selectorOne v = neighborIndexOf t S v true` (`neighborIndexOf` restates the
`selectorZero`/`selectorOne` of `PCP.BGHSV05.CSP.Universality`), given that `localRule` factors
through `(vTypeOf, extraInputVertexOf)`, using Part 8's constancy lemma. -/

/-- **The `Fin k`-indexed class map**, `k = Fintype.card (CombinedIdx t)`. -/
noncomputable def classOfFin (ht : 1 ≤ t) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    Fin (Fintype.card (CombinedIdx t)) :=
  (Fintype.equivFin (CombinedIdx t)) (classOf ht v)

/-- **The `Fin k`-indexed representative map.** -/
noncomputable def repFin (i : Fin (Fintype.card (CombinedIdx t))) :
    DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  rep t ((Fintype.equivFin (CombinedIdx t)).symm i)

/-- **`repFin` is a representative**: `classOf_rep` transported across `Fintype.equivFin`. -/
theorem classOfFin_repFin (ht : 1 ≤ t) (i : Fin (Fintype.card (CombinedIdx t))) :
    classOfFin ht (repFin i) = i := by
  unfold classOfFin repFin
  rw [classOf_rep, Equiv.apply_symm_apply]

/-- **`repFin (classOfFin v0)` lands back in `v0`'s own `CombinedIdx` class.** -/
theorem classOf_repFin_classOfFin (ht : 1 ≤ t) (v0 : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht (repFin (classOfFin ht v0)) = classOf ht v0 := by
  have h := classOfFin_repFin ht (classOfFin ht v0)
  unfold classOfFin at h
  exact (Fintype.equivFin (CombinedIdx t)).injective h

/-! ## Class-constancy versus `(vTypeOf, extraInputVertexOf)`-constancy

`hLocalWeight_of_vType_extraInput` and `bundledConstraint_circuit_exists_of_localRule` (Part 13)
below assume

```
hlocalRule : ∀ v v', vTypeOf t v = vTypeOf t v' →
    (extraInputVertexOf t v ↔ extraInputVertexOf t v') → localRule v = localRule v'
```

This hypothesis does not hold for the concrete local rule. The concrete codewords are
`codeFor v c = if v = headVertex then headCode c else normalCode c` (in
`PCP.BGHSV05.CSP.Universality`), and the local rule at `v` reads the codewords of `v` and of its two
de Bruijn successors `deBruijnSucc v false`, `deBruijnSucc v true`. On the layer `lastLayer t`,
`vTypeOf` is constant (`arrivalOf`/`transportOf` are `inert` there, see
`PCP.BGHSV05.Coloring.DeBruijnEmbedding`) and `extraInputVertexOf` is `False`, but the two
head-predecessors `v_false`/`v_true` (see "The `lastLayer` head-predecessor split" above) have
`headVertex` as a successor, so their local rule involves `headCode`, while every other vertex of
the layer involves only `normalCode`. Since `headCode ≠ normalCode` in general, `localRule` is not
constant on this `(vTypeOf, extraInputVertexOf)`-fiber, and `hlocalRule` fails for
`localRule := vertexLocalRule` at these codewords.

`HeadPredIdx` (Part 1) isolates `v_false`/`v_true` in singleton classes, and
`hLocalWeight_of_classOf_const` and `bundledConstraint_circuit_exists_of_localRule_classOf` state
the same two results under class-constancy of `localRule`, which by `vertexLocalRule_eq_of_data_eq`
(in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) reduces to equality of codeword data. The
`(vTypeOf, extraInputVertexOf)` versions follow from the `_classOf` versions by Part 8's implication
(equal `classOf` implies equal `(vTypeOf, extraInputVertexOf)`).

At the concrete codewords:
* `code0` changes only at `headVertex` (`codeFor`'s `v = headVertex` case), which is alone in the
  `Unit` slot of `family3RootCond t 1` (that condition is an equality against one `bitField`
  value, not a range); `headVertex` satisfies `family3RootCond t 1` and fails
  `family3RootCond t 0` (its bit `t + 1` is set). See `classOf_eq_iff_eq_headVertex` in
  `PCP.BGHSV05.ConstraintCircuit.BundledConstraint`.
* `code1`/`code2` change only where `deBruijnSucc v branch = headVertex`, and these vertices are
  isolated by `HeadPredIdx`, since `headTarget t := (headVertex t).bits`: the straight-edge
  predecessor `(lastLayer t, headTarget t)` lands in the singleton slot `(false, Sum.inl ())`, and
  the flipped-edge predecessor in `(true, Sum.inl ())`. See
  `deBruijnSucc_false_eq_headVertex_iff`, `code1_class_const` and `code2_class_const` in
  `PCP.BGHSV05.ConstraintCircuit.BundledConstraint`.

So the class-constancy hypothesis of `bundledConstraint_circuit_exists_of_localRule_classOf` holds
at the concrete `codeFor` for all four pieces of data (`code0`, `code1`, `code2`, and the `ok`/
`guard` lookup tables); `PCP.BGHSV05.ConstraintCircuit.BundledConstraint` proves this and assembles
the circuit. -/

/-- **`hLocalWeight`, for the class-constancy hypothesis.** If `localRule` is constant on every
`classOf`-class, it (composed with `localQueryMap`) is constant on every `classOfFin`-class.
`classOf_repFin_classOfFin` gives `v0`/`repFin (classOfFin ht v0)` a shared class, and
`hlocalRule` applies to it directly; Part 8's constancy lemma is used only for its
`neighborIndexOf` component, to match the `localQueryMap` arguments. -/
theorem hLocalWeight_of_classOf_const
    {F : Type*} [Field F] [DecidableEq F]
    (ht : 1 ≤ t) (S : Polynomial (ZMod 2))
    (localRule : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MvPolynomial (Fin 3) F)
    (hlocalRule : ∀ v v', classOf ht v = classOf ht v' → localRule v = localRule v')
    (v0 : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    MvPolynomial.rename
        (UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
          (fun v => neighborIndexOf t S v true) v0) (localRule v0) =
      MvPolynomial.rename
        (UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
          (fun v => neighborIndexOf t S v true) (repFin (classOfFin ht v0)))
        (localRule (repFin (classOfFin ht v0))) := by
  have hcls : classOf ht v0 = classOf ht (repFin (classOfFin ht v0)) :=
    (classOf_repFin_classOfFin ht v0).symm
  have hlr : localRule v0 = localRule (repFin (classOfFin ht v0)) := hlocalRule v0 _ hcls
  have hneighbor : ∀ branch : Bool,
      neighborIndexOf t S v0 branch =
        neighborIndexOf t S (repFin (classOfFin ht v0)) branch := fun branch =>
    (vType_extraInput_neighborIndex_const_of_classOf_eq ht v0 (repFin (classOfFin ht v0)) hcls).2.2
      S branch
  have hLQM : UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
      (fun v => neighborIndexOf t S v true) v0 =
      UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
      (fun v => neighborIndexOf t S v true) (repFin (classOfFin ht v0)) := by
    funext i
    fin_cases i <;>
      simp [UniColorConstraint.localQueryMap_zero, UniColorConstraint.localQueryMap_one,
        UniColorConstraint.localQueryMap_two, hneighbor false, hneighbor true]
  rw [hLQM, hlr]

/-- **`hLocalWeight`, for the concrete `neighborIndexOf`-based selectors, in the
`(vTypeOf, extraInputVertexOf)`-constancy form.** A corollary of `hLocalWeight_of_classOf_const`,
converting the hypothesis via Part 8's forward implication. Its hypothesis fails at the concrete
codewords (see the section note above). -/
theorem hLocalWeight_of_vType_extraInput
    {F : Type*} [Field F] [DecidableEq F]
    (ht : 1 ≤ t) (S : Polynomial (ZMod 2))
    (localRule : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MvPolynomial (Fin 3) F)
    (hlocalRule : ∀ v v', vTypeOf t v = vTypeOf t v' →
        (extraInputVertexOf t v ↔ extraInputVertexOf t v') → localRule v = localRule v')
    (v0 : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    MvPolynomial.rename
        (UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
          (fun v => neighborIndexOf t S v true) v0) (localRule v0) =
      MvPolynomial.rename
        (UniColorConstraint.localQueryMap (fun v => neighborIndexOf t S v false)
          (fun v => neighborIndexOf t S v true) (repFin (classOfFin ht v0)))
        (localRule (repFin (classOfFin ht v0))) :=
  hLocalWeight_of_classOf_const ht S localRule
    (fun v v' hcls =>
      hlocalRule v v'
        (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' hcls).1
        (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' hcls).2.1)
    v0

/-! ## Part 10: `hClassImg`: each combined-index slot's fiber is a literal coset image

`bundledConstraint_circuit_exists`'s `hClassImg` hypothesis (in
`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) needs, for every class index, the vertex-level
fiber's `vertexEmbed`-image to be *literally* a `binarySpanFinset` coset image, not merely equal to
it as a `Σ`-sum target. `bitClassOf_image_eq_coset` (in
`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets`) is the general image-level identity, for an
arbitrary `(L, P, val)` fixed-bit-set class; this part instantiates it once per `CombinedIdx` slot,
matching each slot's own `classOf_eq_..._iff` fiber characterization (Part 5) to the right
`(L, P, val)` data, composing for the non-atomic shapes (`family2ResSplit`, `family3RootTwoSplit`,
`family3OtherSplit`, and the `head`/`headPred` splits) with `leftmostBit_class_eq_bitFix`/
`allZeroRange_class_eq_bitFix` (or their `_target` versions) first, as the per-family circuit
theorems (`family2ResidualClassOf_{true,false}_nodalPolynomial_circuit_exists`) do at the sum level.
Each slot lemma is stated in `bitClassOf_image_eq_coset`'s own output shape (no re-simplification of
the `P.image (frameCoordEquiv _).symm` term), so `exact`ing the general lemma at the right
`(L, P, val)` closes it. -/

section ClassImageCoset

open FixedAffineEmbedding PCP.BenSassonSudan

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- **Slot `generic`.** `classOf`'s fiber over a generic-layer index is exactly
`genericClassOf`, which is already the `∀ p ∈ P, v.bits p = val p` shape at the singleton
`P = {flipIdxOf t L}`, `val = fun _ => b`. -/
theorem classOf_generic_image_eq_coset (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (hg : isGenericLayer t L ∧ L ≠ lastLayer t) (b : Bool) :
    (Finset.univ.filter (fun v => classOf ht v = Sum.inl (⟨L, hg⟩, b))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          ((({flipIdxOf t L} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        ((({flipIdxOf t L} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({flipIdxOf t L} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p)
            then (fun _ : Fin (t + 3) => b) ((frameCoordEquiv t L.val) j) else false) L.val + a) := by
  have hfilt : (Finset.univ.filter (fun v => classOf ht v = Sum.inl (⟨L, hg⟩, b))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ ({flipIdxOf t L} : Finset (Fin (t + 3))), v.bits p =
          (fun _ : Fin (t + 3) => b) p) := by
    apply Finset.filter_congr
    intro v _
    rw [classOf_eq_generic_iff ht v L hg b, mem_genericClassOf_iff]
    simp
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier L ({flipIdxOf t L} : Finset (Fin (t + 3)))
    (fun _ => b)

/-- **Slot `family1`.** Same shape as `generic` (`Family1` reuses `genericClassOf`), with
the `Sum.inr (Sum.inr (Sum.inl ...))` combined-index constructor. -/
theorem classOf_family1_image_eq_coset (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (hf1 : isFamily1Layer t L) (b : Bool) :
    (Finset.univ.filter (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          ((({flipIdxOf t L} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        ((({flipIdxOf t L} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({flipIdxOf t L} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p)
            then (fun _ : Fin (t + 3) => b) ((frameCoordEquiv t L.val) j) else false) L.val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ ({flipIdxOf t L} : Finset (Fin (t + 3))), v.bits p =
          (fun _ : Fin (t + 3) => b) p) := by
    apply Finset.filter_congr
    intro v _
    rw [classOf_eq_family1_iff ht v L hf1 b, mem_genericClassOf_iff]
    simp
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier L ({flipIdxOf t L} : Finset (Fin (t + 3)))
    (fun _ => b)

/-- **The node-special slot's fixed position set** `{0, t-i+1, t-i+2, t-i+3}`, `i := L.val/(t+3)`.
A named `def` (rather than an inline literal) so that the slot theorem's statement and proof stay
small enough for `bitClassOf_image_eq_coset` to unify against directly; inlining this `Finset`
literal (and `nodeSpecialVal` below) into the theorem's own type makes `whnf` time out, from term
size alone. -/
def nodeSpecialP (t : ℕ) (L : Fin ((t + 3) ^ 2)) (hi1 : 1 ≤ L.val / (t + 3))
    (hit : L.val / (t + 3) ≤ t) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t - L.val / (t + 3) + 1, by omega⟩, ⟨t - L.val / (t + 3) + 2, by omega⟩,
    ⟨t - L.val / (t + 3) + 3, by omega⟩}

/-- **The node-special slot's fixed value function.** -/
def nodeSpecialVal (t : ℕ) (L : Fin ((t + 3) ^ 2)) (b0 b1 b2 b3 : Bool) :
    Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then b0
    else if p.val = t - L.val / (t + 3) + 1 then b1
    else if p.val = t - L.val / (t + 3) + 2 then b2 else b3

/-- **Slot `nodeSpecial`.** `classOf`'s fiber over a node-special-layer index is
`nodeClassOf`, converted to the `∀ p ∈ P, v.bits p = val p` shape by `nodeClassOf_eq_bitFix` at
`i := L.val / (t + 3)`, `P = nodeSpecialP t L hi1 hit`. -/
theorem classOf_nodeSpecial_image_eq_coset (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (hns : isNodeSpecialLayer t L)
    (hi1 : 1 ≤ L.val / (t + 3)) (hit : L.val / (t + 3) ≤ t) (b0 b1 b2 b3 : Bool) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((nodeSpecialP t L hi1 hit).image
              (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((nodeSpecialP t L hi1 hit).image
            (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (nodeSpecialP t L hi1 hit).image
              (fun p => (frameCoordEquiv t L.val).symm p)
            then nodeSpecialVal t L b0 b1 b2 b3 ((frameCoordEquiv t L.val) j) else false) L.val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ nodeSpecialP t L hi1 hit, v.bits p = nodeSpecialVal t L b0 b1 b2 b3 p) := by
    apply Finset.filter_congr
    intro v _
    rw [classOf_eq_nodeSpecial_iff ht v L hns b0 b1 b2 b3]
    rw [nodeClassOf_eq_bitFix t L (L.val / (t + 3)) rfl hi1 hit b0 b1 b2 b3]
    simp only [nodeSpecialP, nodeSpecialVal, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier L (nodeSpecialP t L hi1 hit) (nodeSpecialVal t L b0 b1 b2 b3)

/-- **Slot `family2Node`.** Same `nodeClassOf`/`nodeSpecialP`/`nodeSpecialVal` shape as
`nodeSpecial`, at the fixed layer `theFamily2Layer t` (`i = 1`), restricted to the
`Family2NodeIdx` subtype. -/
theorem classOf_family2Node_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (p : Family2NodeIdx) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((nodeSpecialP t (theFamily2Layer t)
                (by rw [(isFamily2Layer_theFamily2Layer t).2])
                (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht)).image
              (fun q' => (frameCoordEquiv t (theFamily2Layer t).val).symm q'))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((nodeSpecialP t (theFamily2Layer t)
              (by rw [(isFamily2Layer_theFamily2Layer t).2])
              (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht)).image
            (fun q' => (frameCoordEquiv t (theFamily2Layer t).val).symm q'))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (nodeSpecialP t (theFamily2Layer t)
                (by rw [(isFamily2Layer_theFamily2Layer t).2])
                (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht)).image
              (fun q' => (frameCoordEquiv t (theFamily2Layer t).val).symm q')
            then nodeSpecialVal t (theFamily2Layer t) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
              ((frameCoordEquiv t (theFamily2Layer t).val) j) else false)
          (theFamily2Layer t).val + a) := by
  have hi1 : 1 ≤ (theFamily2Layer t).val / (t + 3) := by
    rw [(isFamily2Layer_theFamily2Layer t).2]
  have hit : (theFamily2Layer t).val / (t + 3) ≤ t := by
    rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          ∀ q' ∈ nodeSpecialP t (theFamily2Layer t) hi1 hit,
            v.bits q' = nodeSpecialVal t (theFamily2Layer t) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 q') := by
    apply Finset.filter_congr
    intro v _
    rw [classOf_eq_family2Node_iff ht v p]
    rw [nodeClassOf_eq_bitFix t (theFamily2Layer t) ((theFamily2Layer t).val / (t + 3)) rfl hi1 hit
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2]
    simp only [nodeSpecialP, nodeSpecialVal, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily2Layer t)
    (nodeSpecialP t (theFamily2Layer t) hi1 hit)
    (nodeSpecialVal t (theFamily2Layer t) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)

/-- **The `family2Residual` classes' shared base fixed-position set** (before the `K`-range),
`{0, t, t+1, t+2}`. -/
def family2ResBaseP (t : ℕ) (ht : 1 ≤ t) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- **The `family2Residual` classes' shared base fixed-value function.** -/
def family2ResBaseVal (t : ℕ) (b0 : Bool) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then b0 else if p.val = t then false else if p.val = t + 1 then true
    else false

theorem family2Res_hPdisj (t : ℕ) (ht : 1 ≤ t) :
    ∀ i (_hi : i < t - 1), (⟨1 + i, by omega⟩ : Fin (t + 3)) ∉ family2ResBaseP t ht := by
  intro i hi
  simp only [family2ResBaseP, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

/-- **Slot `family2ResTrue`.** The all-zero-range branch (`bK = true`) of
`family2ResidualClassOf`, a single coset via `allZeroRange_class_eq_bitFix` folding the `t-1`-bit
range into `family2ResBaseP`. -/
def family2ResTrueP (t : ℕ) (ht : 1 ≤ t) : Finset (Fin (t + 3)) :=
  family2ResBaseP t ht ∪ (Finset.univ : Finset (Fin (t - 1))).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `family2ResTrue`: `family2ResBaseVal` on the base positions, `false` on
the range bits `1, …, t - 1`. -/
def family2ResTrueVal (t : ℕ) (ht : 1 ≤ t) (b0 : Bool) : Fin (t + 3) → Bool :=
  fun p => if p ∈ family2ResBaseP t ht then family2ResBaseVal t b0 p else false

theorem classOf_family2ResTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (b0 : Bool) :
    (Finset.univ.filter
        (fun v => classOf ht v =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family2ResTrueP t ht).image
              (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family2ResTrueP t ht).image
            (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family2ResTrueP t ht).image
              (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p)
            then family2ResTrueVal t ht b0 ((frameCoordEquiv t (theFamily2Layer t).val) j)
            else false) (theFamily2Layer t).val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          ∀ p ∈ family2ResTrueP t ht, v.bits p = family2ResTrueVal t ht b0 p) := by
    have step1 : (Finset.univ.filter
        (fun v => classOf ht v =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))))) =
        family2ResidualClassOf t (theFamily2Layer t) b0 true := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact classOf_eq_family2ResTrue_iff ht v b0
    rw [step1, family2ResidualClassOf_eq_bitFix t (theFamily2Layer t) ht b0 true]
    show Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
          decide (bitField v.bits 1 (t - 1) = 0) = true) = _
    have step2 : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
          decide (bitField v.bits 1 (t - 1) = 0) = true) =
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily2Layer t ∧
            (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
            ∀ j < t - 1, bitAt v.bits (1 + j) = 0) := by
      apply Finset.filter_congr
      intro v _
      rw [decide_eq_true_eq, bitField_eq_zero_iff_forall]
    rw [step2, allZeroRange_class_eq_bitFix t 1 (t - 1) (by omega) (family2ResBaseP t ht)
      (family2Res_hPdisj t ht) (family2ResBaseVal t b0) (theFamily2Layer t)]
    rfl
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily2Layer t) (family2ResTrueP t ht)
    (family2ResTrueVal t ht b0)

/-- **Slot `family2ResSplit`.** The `r`-th leftmost-bit piece (`bK = false`) of
`family2ResidualClassOf`, via `leftmostBit_class_eq_bitFix` on the same `family2ResBaseP`. -/
def family2ResSplitP (t : ℕ) (ht : 1 ≤ t) (r : Fin (t - 1)) : Finset (Fin (t + 3)) :=
  family2ResBaseP t ht ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `family2ResSplit`: `family2ResBaseVal` on the base positions; on the
range bits `1, …, r + 1`, `true` exactly at the leftmost set bit `1 + r`. -/
def family2ResSplitVal (t : ℕ) (ht : 1 ≤ t) (b0 : Bool) (r : Fin (t - 1)) :
    Fin (t + 3) → Bool :=
  fun p => if p ∈ family2ResBaseP t ht then family2ResBaseVal t b0 p
    else decide (p.val = 1 + r.val)

theorem classOf_family2ResSplit_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (b0 : Bool) (r : Fin (t - 1)) :
    (Finset.univ.filter
        (fun v => classOf ht v =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family2ResSplitP t ht r).image
              (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family2ResSplitP t ht r).image
            (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family2ResSplitP t ht r).image
              (fun p => (frameCoordEquiv t (theFamily2Layer t).val).symm p)
            then family2ResSplitVal t ht b0 r ((frameCoordEquiv t (theFamily2Layer t).val) j)
            else false) (theFamily2Layer t).val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          ∀ p ∈ family2ResSplitP t ht r, v.bits p = family2ResSplitVal t ht b0 r p) := by
    have step0 : family2ResidualClassOf t (theFamily2Layer t) b0 false =
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily2Layer t ∧
            (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
            decide (bitField v.bits 1 (t - 1) = 0) = false) :=
      family2ResidualClassOf_eq_bitFix t (theFamily2Layer t) ht b0 false
    have stepLeft : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily2Layer t ∧
          (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
          bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0) =
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily2Layer t ∧
            ∀ p ∈ family2ResSplitP t ht r, v.bits p = family2ResSplitVal t ht b0 r p) :=
      leftmostBit_class_eq_bitFix t 1 (t - 1) (by omega) r.val r.isLt (family2ResBaseP t ht)
        (family2Res_hPdisj t ht) (family2ResBaseVal t b0) (theFamily2Layer t)
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family2ResSplit_iff ht v b0 r]
    constructor
    · rintro ⟨hmem, hb1, hj0⟩
      rw [step0] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hLv, hP, -⟩ := hmem
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily2Layer t ∧
            (∀ p ∈ family2ResBaseP t ht, v.bits p = family2ResBaseVal t b0 p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hLv, hP, hb1, hj0⟩
      rw [stepLeft] at hin
      simpa using hin
    · intro h
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily2Layer t ∧
            ∀ p ∈ family2ResSplitP t ht r, v.bits p = family2ResSplitVal t ht b0 r p) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      rw [← stepLeft] at hin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hin
      obtain ⟨hLv, hP, hb1, hj0⟩ := hin
      refine ⟨?_, hb1, hj0⟩
      rw [step0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hLv, hP, ?_⟩
      rw [decide_eq_false_iff_not]
      exact (bitField_ne_zero_iff_exists v.bits 1 (t - 1)).mpr ⟨r.val, r.isLt, hb1⟩
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily2Layer t) (family2ResSplitP t ht r)
    (family2ResSplitVal t ht b0 r)

/-- **Slot `family3RootZero`.** `family3RootClassOf` at `r = 0`, already a plain coset via
`family3RootClassOf_zero_eq_bitFix`. -/
def family3RootZeroP (t : ℕ) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values of `family3RootClassOf` at `r = 0`: bit `0` is `bFlip`, bits `t + 1, t + 2` are
`false`. -/
def family3RootZeroVal (t : ℕ) (bFlip : Bool) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then bFlip else false

theorem classOf_family3RootZeroFalse_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) :
    (Finset.univ.filter
        (fun v => classOf ht v =
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootZeroP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootZeroP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootZeroP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootZeroVal t false ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 0 false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootZeroP t, v.bits p = family3RootZeroVal t false p) :=
    family3RootClassOf_zero_eq_bitFix t (theFamily3RootLayer t) false
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootZeroP t, v.bits p = family3RootZeroVal t false p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family3RootZeroFalse_iff ht v, step0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootZeroP t)
    (family3RootZeroVal t false)

/-- **The `headTrue`/`headSplit` classes' shared base fixed-value data**: the same three bits
`family3RootClassOf _ _ 0` fixes (see `HeadIdx`), pinned to the `bFlip = true` values
`family3RootZeroVal t true` gives (bit `0` to `true`, bits `t + 1, t + 2` to `false`). -/
def headRootP (t : ℕ) : Finset (Fin (t + 3)) := family3RootZeroP t

/-- The fixed values on `headRootP`: `family3RootZeroVal t true`. -/
def headRootVal (t : ℕ) : Fin (t + 3) → Bool := family3RootZeroVal t true

/-- The `t` free bits `1, …, t` are disjoint from `headRootP`'s three fixed positions
`0, t + 1, t + 2`. -/
theorem head_hPdisj (t : ℕ) :
    ∀ j (_hj : j < t), (⟨1 + j, by omega⟩ : Fin (t + 3)) ∉ headRootP t := by
  intro j hj
  simp only [headRootP, family3RootZeroP, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- **Slot `headTrue`.** The single point of `family3RootClassOf t (theFamily3RootLayer t) 0 true`
agreeing with `headTarget t` on all `t` free bits, a single coset via
`allZeroRange_class_eq_bitFix_target` folding that range into `headRootP` (compare
`headPredTrueP`/`headPredTrueVal`). -/
def headTrueP (t : ℕ) : Finset (Fin (t + 3)) :=
  headRootP t ∪ (Finset.univ : Finset (Fin t)).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `headTrue`: `headRootVal` on the root positions and `headTarget t` on
the free bits. -/
def headTrueVal (t : ℕ) : Fin (t + 3) → Bool :=
  fun p => if p ∈ headRootP t then headRootVal t p else headTarget t p

set_option maxHeartbeats 4000000 in
/-- **Slot `headTrue`.** The `vertexEmbed`-image of `classOf`'s fiber over the `headTrue` index is
the `binarySpanFinset` coset fixing the positions `headTrueP t` (the three root positions and the
free bits `1, …, t`) to the values `headTrueVal t`. -/
theorem classOf_headTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) :
    (Finset.univ.filter (fun v => classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl
          ())))))))))).image (fun v => FixedAffineEmbedding.vertexEmbed (s := s)
        (frame := concreteFrame ((t + 3) ^ 2)) S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((headTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((headTrueP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (headTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then headTrueVal t ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 0 true =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ headRootP t, v.bits p = headRootVal t p) :=
    family3RootClassOf_zero_eq_bitFix t (theFamily3RootLayer t) true
  have step1 : (Finset.univ.filter (fun v => classOf ht v =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        ())))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ (∀ p ∈ headRootP t, v.bits p = headRootVal t p) ∧
        ∀ j < t, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_headTrue_iff ht v, step0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hfilt : (Finset.univ.filter (fun v => classOf ht v =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        ())))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ headTrueP t, v.bits p = headTrueVal t p) := by
    rw [step1, allZeroRange_class_eq_bitFix_target t 1 t (by omega) (headRootP t)
      (head_hPdisj t) (headRootVal t) (headTarget t) (theFamily3RootLayer t)]
    rfl
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (headTrueP t) (headTrueVal t)

/-- **Slot `headSplit`.** The `r`-th leftmost-disagreement-with-`headTarget` coset inside
`family3RootClassOf t (theFamily3RootLayer t) 0 true`, via `leftmostBit_class_eq_bitFix_target` on
the same `headRootP` (compare `headPredSplitP`/`headPredSplitVal`). -/
def headSplitP (t : ℕ) (r : Fin t) : Finset (Fin (t + 3)) :=
  headRootP t ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `headSplit`: `headRootVal` on the root positions; on the bits
`1, …, r + 1`, agreement with `headTarget t` except at the first disagreement `1 + r`. -/
def headSplitVal (t : ℕ) (r : Fin t) : Fin (t + 3) → Bool :=
  fun p => if p ∈ headRootP t then headRootVal t p
    else if p.val = 1 + r.val then !(headTarget t p) else headTarget t p

set_option maxHeartbeats 4000000 in
/-- **Slot `headSplit`.** The `vertexEmbed`-image of `classOf`'s fiber over the `r`-th `headSplit`
index is the `binarySpanFinset` coset fixing the positions `headSplitP t r` (the three root
positions and the bits `1, …, r + 1`) to the values `headSplitVal t r`. -/
theorem classOf_headSplit_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (r : Fin t) :
    (Finset.univ.filter (fun v => classOf ht v =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr
          r)))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((headSplitP t r).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((headSplitP t r).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (headSplitP t r).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then headSplitVal t r ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 0 true =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ headRootP t, v.bits p = headRootVal t p) :=
    family3RootClassOf_zero_eq_bitFix t (theFamily3RootLayer t) true
  have step1 : (Finset.univ.filter (fun v => classOf ht v =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        r)))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ (∀ p ∈ headRootP t, v.bits p = headRootVal t p) ∧
        bitAt v.bits (1 + r.val) ≠ bitAt (headTarget t) (1 + r.val) ∧
        ∀ j < r.val, bitAt v.bits (1 + j) = bitAt (headTarget t) (1 + j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_headSplit_iff ht v r, step0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hfilt : (Finset.univ.filter (fun v => classOf ht v =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        r)))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ headSplitP t r, v.bits p = headSplitVal t r p) := by
    rw [step1, leftmostBit_class_eq_bitFix_target t 1 t (by omega) r.val r.isLt
      (headRootP t) (head_hPdisj t) (headRootVal t) (headTarget t) (theFamily3RootLayer t)]
    rfl
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (headSplitP t r)
    (headSplitVal t r)

/-- **Slot `family3RootOne`.** `family3RootClassOf` at `r = 1, bFlip = false` (the only
nonempty one, `family3RootClassOf_one_true_eq_empty` excludes `bFlip = true`), folded from
`family3RootClassOf_one_false_eq_bitFix`'s base-plus-all-zero-range shape via
`allZeroRange_class_eq_bitFix`. -/
def family3RootOneBaseP (t : ℕ) : Finset (Fin (t + 3)) := {⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values on `family3RootOneBaseP`: bit `t + 1` is `true`, bit `t + 2` is `false`. -/
def family3RootOneBaseVal (t : ℕ) : Fin (t + 3) → Bool := fun p => if p.val = t + 1 then true
  else false

theorem family3RootOne_hPdisj (t : ℕ) :
    ∀ i (_hi : i < t + 1), (⟨0 + i, by omega⟩ : Fin (t + 3)) ∉ family3RootOneBaseP t := by
  intro i hi
  simp only [family3RootOneBaseP, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

/-- The fixed-position set of slot `family3RootOne`: `family3RootOneBaseP` together with the
all-zero range `0, …, t`. -/
def family3RootOneP (t : ℕ) : Finset (Fin (t + 3)) :=
  family3RootOneBaseP t ∪ (Finset.univ : Finset (Fin (t + 1))).image
    (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `family3RootOne`: `family3RootOneBaseVal` on the base positions,
`false` on the range. -/
def family3RootOneVal (t : ℕ) : Fin (t + 3) → Bool :=
  fun p => if p ∈ family3RootOneBaseP t then family3RootOneBaseVal t p else false

theorem classOf_family3RootOne_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inl ()))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootOneP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootOneP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootOneP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootOneVal t ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 1 false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = theFamily3RootLayer t ∧
        (∀ p ∈ family3RootOneBaseP t, v.bits p = family3RootOneBaseVal t p) ∧
        ∀ j < t + 1, bitAt v.bits (0 + j) = 0) :=
    family3RootClassOf_one_false_eq_bitFix t (theFamily3RootLayer t)
  have stepLeft : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
      v.layer = theFamily3RootLayer t ∧
        (∀ p ∈ family3RootOneBaseP t, v.bits p = family3RootOneBaseVal t p) ∧
        ∀ j < t + 1, bitAt v.bits (0 + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ family3RootOneP t, v.bits p = family3RootOneVal t p) :=
    allZeroRange_class_eq_bitFix t 0 (t + 1) (by omega) (family3RootOneBaseP t)
      (family3RootOne_hPdisj t) (family3RootOneBaseVal t) (theFamily3RootLayer t)
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (Sum.inr (Sum.inl ()))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧ ∀ p ∈ family3RootOneP t, v.bits p = family3RootOneVal t p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family3RootOne_iff ht v, step0, stepLeft]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootOneP t)
    (family3RootOneVal t)

/-- **Slot `family3RootTwoTrue`.** `family3RootClassOf` at `r = 2, bFlip = true`, already a
plain coset via `family3RootClassOf_two_true_eq_bitFix`. -/
def family3RootTwoTrueP (t : ℕ) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values of slot `family3RootTwoTrue`: bits `0` and `t + 1` are `true`, bits `t` and
`t + 2` are `false`. -/
def family3RootTwoTrueVal (t : ℕ) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then true else if p.val = t + 1 then true else false

theorem classOf_family3RootTwoTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (Sum.inr (Sum.inr (Sum.inl ())))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootTwoTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootTwoTrueP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootTwoTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootTwoTrueVal t ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 2 true =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootTwoTrueP t, v.bits p = family3RootTwoTrueVal t p) :=
    family3RootClassOf_two_true_eq_bitFix t (theFamily3RootLayer t) ht
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (Sum.inr (Sum.inr (Sum.inl ())))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootTwoTrueP t, v.bits p = family3RootTwoTrueVal t p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family3RootTwoTrue_iff ht v, step0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootTwoTrueP t)
    (family3RootTwoTrueVal t)

/-- **Slot `family3RootTwoSplit`.** `family3RootClassOf` at `r = 2, bFlip = false`,
refined to the `r`-th leftmost-bit coset (on range `[1, t-1)`, same range as `family2ResSplit`) via
`leftmostBit_class_eq_bitFix`. -/
def family3RootTwoBaseP (t : ℕ) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values on `family3RootTwoBaseP` for `bFlip = false`: bit `t + 1` is `true`, bits `0`,
`t`, `t + 2` are `false`. -/
def family3RootTwoBaseVal (t : ℕ) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then false else if p.val = t + 1 then true else false

theorem family3RootTwo_hPdisj (t : ℕ) (ht : 1 ≤ t) :
    ∀ i (_hi : i < t - 1), (⟨1 + i, by omega⟩ : Fin (t + 3)) ∉ family3RootTwoBaseP t := by
  intro i hi
  simp only [family3RootTwoBaseP, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

/-- The fixed-position set of slot `family3RootTwoSplit`: `family3RootTwoBaseP` together with the
range bits `1, …, r + 1`. -/
def family3RootTwoSplitP (t : ℕ) (r : Fin (t - 1)) : Finset (Fin (t + 3)) :=
  family3RootTwoBaseP t ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `family3RootTwoSplit`: `family3RootTwoBaseVal` on the base positions;
on the range bits, `true` exactly at the leftmost set bit `1 + r`. -/
def family3RootTwoSplitVal (t : ℕ) (r : Fin (t - 1)) : Fin (t + 3) → Bool :=
  fun p => if p ∈ family3RootTwoBaseP t then family3RootTwoBaseVal t p else decide (p.val = 1 + r.val)

theorem classOf_family3RootTwoSplit_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (r : Fin (t - 1)) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootTwoSplitP t r).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootTwoSplitP t r).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootTwoSplitP t r).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootTwoSplitVal t r ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have step0 : family3RootClassOf t (theFamily3RootLayer t) 2 false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          (∀ p ∈ family3RootTwoBaseP t, v.bits p = family3RootTwoBaseVal t p) ∧
          bitField v.bits 1 (t - 1) ≠ 0) :=
    family3RootClassOf_two_false_eq_bitFix t (theFamily3RootLayer t) ht
  have stepLeft : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
      v.layer = theFamily3RootLayer t ∧
        (∀ p ∈ family3RootTwoBaseP t, v.bits p = family3RootTwoBaseVal t p) ∧
        bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootTwoSplitP t r, v.bits p = family3RootTwoSplitVal t r p) :=
    leftmostBit_class_eq_bitFix t 1 (t - 1) (by omega) r.val r.isLt (family3RootTwoBaseP t)
      (family3RootTwo_hPdisj t ht) (family3RootTwoBaseVal t) (theFamily3RootLayer t)
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootTwoSplitP t r, v.bits p = family3RootTwoSplitVal t r p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family3RootTwoSplit_iff ht v r]
    constructor
    · rintro ⟨hmem, hb1, hj0⟩
      rw [step0] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hLv, hP, -⟩ := hmem
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily3RootLayer t ∧
            (∀ p ∈ family3RootTwoBaseP t, v.bits p = family3RootTwoBaseVal t p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hLv, hP, hb1, hj0⟩
      rw [stepLeft] at hin
      simpa using hin
    · intro h
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = theFamily3RootLayer t ∧
            ∀ p ∈ family3RootTwoSplitP t r, v.bits p = family3RootTwoSplitVal t r p) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      rw [← stepLeft] at hin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hin
      obtain ⟨hLv, hP, hb1, hj0⟩ := hin
      refine ⟨?_, hb1, hj0⟩
      rw [step0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hLv, hP, (bitField_ne_zero_iff_exists v.bits 1 (t - 1)).mpr ⟨r.val, r.isLt, hb1⟩⟩
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootTwoSplitP t r)
    (family3RootTwoSplitVal t r)

/-- **Slot `family3RootThreeTrue`.** `r = 3, bitAt _ (t+2) = 1`: already a plain coset, directly
from `classOf_eq_family3RootThreeTrue_iff`'s characterization (`classOf`'s own case split already
lands on one coset, so `family3RootClassOf_three_eq_union` is not needed). -/
def family3RootThreeTrueP (t : ℕ) : Finset (Fin (t + 3)) := {⟨0, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values of slot `family3RootThreeTrue`: bit `0` is `bFlip`, bit `t + 2` is `true`. -/
def family3RootThreeTrueVal (t : ℕ) (bFlip : Bool) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then bFlip else true

theorem classOf_family3RootThreeTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (bFlip : Bool) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootThreeTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootThreeTrueP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootThreeTrueP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootThreeTrueVal t bFlip ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootThreeTrueP t, v.bits p = family3RootThreeTrueVal t bFlip p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact classOf_eq_family3RootThreeTrue_iff ht v bFlip
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootThreeTrueP t)
    (family3RootThreeTrueVal t bFlip)

/-- **Slot `family3RootThreeFalse`.** `r = 3, bitAt _ (t+2) = 0`: already a plain coset,
directly from `classOf_eq_family3RootThreeFalse_iff`'s characterization. -/
def family3RootThreeFalseP (t : ℕ) : Finset (Fin (t + 3)) :=
  {⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩}

/-- The fixed values of slot `family3RootThreeFalse`: bit `0` is `bFlip`, bits `t` and `t + 1` are
`true`, bit `t + 2` is `false`. -/
def family3RootThreeFalseVal (t : ℕ) (bFlip : Bool) : Fin (t + 3) → Bool :=
  fun p => if p.val = 0 then bFlip else if p.val = t + 2 then false else true

theorem classOf_family3RootThreeFalse_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (bFlip : Bool) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3RootThreeFalseP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3RootThreeFalseP t).image
            (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3RootThreeFalseP t).image
              (fun p => (frameCoordEquiv t (theFamily3RootLayer t).val).symm p)
            then family3RootThreeFalseVal t bFlip ((frameCoordEquiv t (theFamily3RootLayer t).val) j)
            else false) (theFamily3RootLayer t).val + a) := by
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = theFamily3RootLayer t ∧
          ∀ p ∈ family3RootThreeFalseP t, v.bits p = family3RootThreeFalseVal t bFlip p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact classOf_eq_family3RootThreeFalse_iff ht v bFlip
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (theFamily3RootLayer t) (family3RootThreeFalseP t)
    (family3RootThreeFalseVal t bFlip)

/-- **Slot `family3OtherTrue`.** `family3OtherClassOf` at `bZ = true` (the all-zero-range
branch), a single coset via `allZeroRange_class_eq_bitFix` folding the `L.val % (t+3)`-bit range
into `family3OtherBaseP`'s single fixed position. The base position and the range length both vary
with `L` here, unlike the fixed-layer `family2Res`/`family3Root` slots. -/
def family3OtherBaseP (t : ℕ) (L : Fin ((t + 3) ^ 2)) : Finset (Fin (t + 3)) :=
  {⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩}

/-- The fixed value on `family3OtherBaseP`: the flip bit is `bFlip`. -/
def family3OtherBaseVal (t : ℕ) (bFlip : Bool) : Fin (t + 3) → Bool := fun _ => bFlip

theorem family3Other_hPdisj (t : ℕ) (L : Fin ((t + 3) ^ 2)) :
    ∀ j (_hj : j < L.val % (t + 3)),
      (⟨0 + j, by have := Nat.mod_lt L.val (y := t + 3) (by omega); omega⟩ : Fin (t + 3)) ∉
        family3OtherBaseP t L := by
  intro j hj
  simp only [family3OtherBaseP, Finset.mem_singleton, Fin.mk.injEq]
  omega

/-- The fixed-position set of slot `family3OtherTrue`: the flip position together with the range
`0, …, L.val % (t + 3) - 1`. -/
def family3OtherTrueP (t : ℕ) (L : Fin ((t + 3) ^ 2)) : Finset (Fin (t + 3)) :=
  family3OtherBaseP t L ∪ (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
    (fun i => (⟨0 + i.val, by have := Nat.mod_lt L.val (y := t + 3) (by omega); omega⟩ :
      Fin (t + 3)))

/-- The fixed values of slot `family3OtherTrue`: `bFlip` at the flip position, `false` on the
range. -/
def family3OtherTrueVal (t : ℕ) (L : Fin ((t + 3) ^ 2)) (bFlip : Bool) : Fin (t + 3) → Bool :=
  fun p => if p ∈ family3OtherBaseP t L then family3OtherBaseVal t bFlip p else false

theorem classOf_family3OtherTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (L : Fin ((t + 3) ^ 2))
    (hf3o : isFamily3OtherLayer t L) (bFlip : Bool) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩ : Family3OtherIdx t))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3OtherTrueP t L).image
              (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3OtherTrueP t L).image
            (fun p => (frameCoordEquiv t L.val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3OtherTrueP t L).image
              (fun p => (frameCoordEquiv t L.val).symm p)
            then family3OtherTrueVal t L bFlip ((frameCoordEquiv t L.val) j)
            else false) L.val + a) := by
  have step0 : family3OtherClassOf t L bFlip true =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
        decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = true) :=
    family3OtherClassOf_eq_bitFix t L bFlip true
  have stepLeft : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
        ∀ j < L.val % (t + 3), bitAt v.bits (0 + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ family3OtherTrueP t L, v.bits p = family3OtherTrueVal t L bFlip p) :=
    allZeroRange_class_eq_bitFix t 0 (L.val % (t + 3))
      (by have := Nat.mod_lt L.val (y := t + 3) (by omega); omega) (family3OtherBaseP t L)
      (family3Other_hPdisj t L) (family3OtherBaseVal t bFlip) L
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩ : Family3OtherIdx t))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ family3OtherTrueP t L, v.bits p = family3OtherTrueVal t L bFlip p) := by
    have step1 : (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩ : Family3OtherIdx t))))))))) =
        family3OtherClassOf t L bFlip true := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact classOf_eq_family3OtherTrue_iff ht v L hf3o bFlip
    rw [step1, step0]
    show Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
        decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = true) = _
    have step2 : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
        decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = true) =
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
          (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
          ∀ j < L.val % (t + 3), bitAt v.bits (0 + j) = 0) := by
      apply Finset.filter_congr
      intro v _
      rw [decide_eq_true_eq, bitField_eq_zero_iff_forall]
    rw [step2, stepLeft]
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier L (family3OtherTrueP t L) (family3OtherTrueVal t L bFlip)

/-- **Slot `family3OtherSplit`.** `family3OtherClassOf` at `bZ = false`, refined to the
`r`-th leftmost-bit coset (range `[0, L.val % (t+3))`, an `L`-varying length) via
`leftmostBit_class_eq_bitFix`. -/
def family3OtherSplitP (t : ℕ) (L : Fin ((t + 3) ^ 2)) (r : Fin (L.val % (t + 3))) :
    Finset (Fin (t + 3)) :=
  family3OtherBaseP t L ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
    (fun i => (⟨0 + i.val, by
      have := Nat.mod_lt L.val (y := t + 3) (by omega); have := r.isLt; omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `family3OtherSplit`: `bFlip` at the flip position; on the range bits
`0, …, r`, `true` exactly at the leftmost set bit `r`. -/
def family3OtherSplitVal (t : ℕ) (L : Fin ((t + 3) ^ 2)) (bFlip : Bool)
    (r : Fin (L.val % (t + 3))) : Fin (t + 3) → Bool :=
  fun p => if p ∈ family3OtherBaseP t L then family3OtherBaseVal t bFlip p
    else decide (p.val = 0 + r.val)

theorem classOf_family3OtherSplit_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (L : Fin ((t + 3) ^ 2))
    (hf3o : isFamily3OtherLayer t L) (bFlip : Bool) (r : Fin (L.val % (t + 3))) :
    (Finset.univ.filter
        (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          (⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩ : Family3OtherIdx t))))))))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((family3OtherSplitP t L r).image
              (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((family3OtherSplitP t L r).image
            (fun p => (frameCoordEquiv t L.val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (family3OtherSplitP t L r).image
              (fun p => (frameCoordEquiv t L.val).symm p)
            then family3OtherSplitVal t L bFlip r ((frameCoordEquiv t L.val) j)
            else false) L.val + a) := by
  have step0 : family3OtherClassOf t L bFlip false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
        decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = false) :=
    family3OtherClassOf_eq_bitFix t L bFlip false
  have stepLeft : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
      (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
      bitAt v.bits (0 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (0 + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ family3OtherSplitP t L r, v.bits p = family3OtherSplitVal t L bFlip r p) :=
    leftmostBit_class_eq_bitFix t 0 (L.val % (t + 3))
      (by have := Nat.mod_lt L.val (y := t + 3) (by omega); omega) r.val r.isLt
      (family3OtherBaseP t L) (family3Other_hPdisj t L) (family3OtherBaseVal t bFlip) L
  have hfilt : (Finset.univ.filter
      (fun v => classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩ : Family3OtherIdx t))))))))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ family3OtherSplitP t L r, v.bits p = family3OtherSplitVal t L bFlip r p) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_family3OtherSplit_iff ht v L hf3o bFlip r]
    constructor
    · rintro ⟨hmem, hb1, hj0⟩
      rw [step0] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hLv, hP, -⟩ := hmem
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = L ∧ (∀ p ∈ family3OtherBaseP t L, v.bits p = family3OtherBaseVal t bFlip p) ∧
          bitAt v.bits (0 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (0 + j) = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hLv, hP, hb1, hj0⟩
      rw [stepLeft] at hin
      simpa using hin
    · intro h
      have hin : v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = L ∧ ∀ p ∈ family3OtherSplitP t L r, v.bits p = family3OtherSplitVal t L bFlip r p) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      rw [← stepLeft] at hin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hin
      obtain ⟨hLv, hP, hb1, hj0⟩ := hin
      refine ⟨?_, hb1, hj0⟩
      rw [step0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hLv, hP, ?_⟩
      rw [decide_eq_false_iff_not]
      exact (bitField_ne_zero_iff_exists v.bits 0 (L.val % (t + 3))).mpr ⟨r.val, r.isLt, hb1⟩
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier L (family3OtherSplitP t L r)
    (family3OtherSplitVal t L bFlip r)

/-- **The `headPred` classes' shared base fixed-value data**: the single flip-index bit of
`lastLayer`, matching `genericClassOf (lastLayer t) b`'s own defining bit. -/
def headPredBaseP (t : ℕ) : Finset (Fin (t + 3)) := {flipIdxOf t (lastLayer t)}

/-- The fixed value on `headPredBaseP`: the flip bit of `lastLayer t` is `b`. -/
def headPredBaseVal (t : ℕ) (b : Bool) : Fin (t + 3) → Bool := fun _ => b

theorem headPred_hPdisj (t : ℕ) :
    ∀ j (_hj : j < t + 2), (⟨0 + j, by omega⟩ : Fin (t + 3)) ∉ headPredBaseP t := by
  intro j hj
  simp only [headPredBaseP, Finset.mem_singleton, Fin.ext_iff, flipIdxOf_lastLayer]
  omega

/-- **Slot `headPredTrue`.** The singleton point of `genericClassOf (lastLayer t) b`
agreeing with `headTarget t` on all `t + 2` free bits, a single coset via
`allZeroRange_class_eq_bitFix_target` folding that range into `headPredBaseP`. -/
def headPredTrueP (t : ℕ) : Finset (Fin (t + 3)) :=
  headPredBaseP t ∪ (Finset.univ : Finset (Fin (t + 2))).image
    (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `headPredTrue`: `b` at the flip position and `headTarget t` on the
other `t + 2` bits. -/
def headPredTrueVal (t : ℕ) (b : Bool) : Fin (t + 3) → Bool :=
  fun p => if p ∈ headPredBaseP t then headPredBaseVal t b p else headTarget t p

theorem classOf_headPredTrue_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (b : Bool) :
    (Finset.univ.filter (fun v => classOf ht v =
        (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
          (b, Sum.inl ())))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((headPredTrueP t).image
              (fun p => (frameCoordEquiv t (lastLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((headPredTrueP t).image
            (fun p => (frameCoordEquiv t (lastLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (headPredTrueP t).image
              (fun p => (frameCoordEquiv t (lastLayer t).val).symm p)
            then headPredTrueVal t b ((frameCoordEquiv t (lastLayer t).val) j)
            else false) (lastLayer t).val + a) := by
  have step1 : (Finset.univ.filter (fun v => classOf ht v =
      (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inl ())))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = lastLayer t ∧ (∀ p ∈ headPredBaseP t, v.bits p = headPredBaseVal t b p) ∧
        ∀ j < t + 2, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_headPredTrue_iff ht v b, mem_genericClassOf_iff]
    constructor
    · rintro ⟨⟨hLv, hbit⟩, hagree⟩
      refine ⟨hLv, ?_, hagree⟩
      intro p hp
      simp only [headPredBaseP, Finset.mem_singleton] at hp
      simp only [headPredBaseVal]
      rw [hp, hbit]
    · rintro ⟨hLv, hP, hagree⟩
      refine ⟨⟨hLv, ?_⟩, hagree⟩
      have := hP (flipIdxOf t (lastLayer t)) (Finset.mem_singleton_self _)
      simpa [headPredBaseVal] using this
  have hfilt : (Finset.univ.filter (fun v => classOf ht v =
      (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inl ())))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = lastLayer t ∧ ∀ p ∈ headPredTrueP t, v.bits p = headPredTrueVal t b p) := by
    rw [step1, allZeroRange_class_eq_bitFix_target t 0 (t + 2) (by omega) (headPredBaseP t)
      (headPred_hPdisj t) (headPredBaseVal t b) (headTarget t) (lastLayer t)]
    rfl
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (lastLayer t) (headPredTrueP t) (headPredTrueVal t b)

/-- **Slot `headPredSplit`.** The `r`-th leftmost-disagreement-with-`headTarget` coset
inside `genericClassOf (lastLayer t) b`, via `leftmostBit_class_eq_bitFix_target` on the same
`headPredBaseP`. -/
def headPredSplitP (t : ℕ) (r : Fin (t + 2)) : Finset (Fin (t + 3)) :=
  headPredBaseP t ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
    (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))

/-- The fixed values of slot `headPredSplit`: `b` at the flip position; on the bits `0, …, r`,
agreement with `headTarget t` except at the first disagreement `r`. -/
def headPredSplitVal (t : ℕ) (b : Bool) (r : Fin (t + 2)) : Fin (t + 3) → Bool :=
  fun p => if p ∈ headPredBaseP t then headPredBaseVal t b p
    else if p.val = 0 + r.val then !(headTarget t p) else headTarget t p

theorem classOf_headPredSplit_image_eq_coset (ht : 1 ≤ t)
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (b : Bool) (r : Fin (t + 2)) :
    (Finset.univ.filter (fun v => classOf ht v =
        (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
          (b, Sum.inr r)))).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          (((headPredSplitP t r).image
              (fun p => (frameCoordEquiv t (lastLayer t).val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        (((headPredSplitP t r).image
            (fun p => (frameCoordEquiv t (lastLayer t).val).symm p))ᶜ :
          Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (headPredSplitP t r).image
              (fun p => (frameCoordEquiv t (lastLayer t).val).symm p)
            then headPredSplitVal t b r ((frameCoordEquiv t (lastLayer t).val) j)
            else false) (lastLayer t).val + a) := by
  have step1 : (Finset.univ.filter (fun v => classOf ht v =
      (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inr r)))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = lastLayer t ∧ (∀ p ∈ headPredBaseP t, v.bits p = headPredBaseVal t b p) ∧
        bitAt v.bits (0 + r.val) ≠ bitAt (headTarget t) (0 + r.val) ∧
        ∀ j < r.val, bitAt v.bits (0 + j) = bitAt (headTarget t) (0 + j)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [classOf_eq_headPredSplit_iff ht v b r, mem_genericClassOf_iff]
    constructor
    · rintro ⟨⟨hLv, hbit⟩, hbne, hj0⟩
      refine ⟨hLv, ?_, hbne, hj0⟩
      intro p hp
      simp only [headPredBaseP, Finset.mem_singleton] at hp
      simp only [headPredBaseVal]
      rw [hp, hbit]
    · rintro ⟨hLv, hP, hbne, hj0⟩
      refine ⟨⟨hLv, ?_⟩, hbne, hj0⟩
      have := hP (flipIdxOf t (lastLayer t)) (Finset.mem_singleton_self _)
      simpa [headPredBaseVal] using this
  have hfilt : (Finset.univ.filter (fun v => classOf ht v =
      (Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr
        (b, Sum.inr r)))) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = lastLayer t ∧ ∀ p ∈ headPredSplitP t r, v.bits p = headPredSplitVal t b r p) := by
    rw [step1, leftmostBit_class_eq_bitFix_target t 0 (t + 2) (by omega) r.val r.isLt
      (headPredBaseP t) (headPred_hPdisj t) (headPredBaseVal t b) (headTarget t) (lastLayer t)]
    rfl
  rw [hfilt]
  exact bitClassOf_image_eq_coset t hcarrier (lastLayer t) (headPredSplitP t r)
    (headPredSplitVal t b r)

/-! ## Part 11: the `CombinedIdx`-level span data

`slotT`/`slotM`/`slotV`/`slotC` name the common `(L, P, val)`-parametrized pieces every slot
lemma's right-hand side is built from (`bitClassOf_image_eq_coset`'s `T`/span-level/generator/offset
formulas), so each literal occurs once (inside the `def` body) rather than being restated inside a
theorem's own type, which avoids the `whnf` timeouts noted in Part 10. `vIdx`/`mIdx`/`cIdx` match on
`i : CombinedIdx t` to pick each slot's own `(L, P, val)` and apply these named pieces;
`hClassImgIdx` re-derives the coset equality against them by `exact`ing the slot lemma, relying on
defeq unfolding of `slotV`/`slotT`/`slotM`/`slotC` (a single unfold each). Being *transparent*
(not `Classical.choose`n) is what lets `slotSpan_cardHset` below feed them straight into
`reorderEnum_binarySpanFinset_card`. -/

section SlotSpan

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- `CharP` is `Prop`-valued, so unlike `Algebra (ZMod 2) (AdjoinRoot q)` this local instance
carries no diamond risk: any two proofs of it are equal by proof irrelevance. -/
noncomputable local instance instCharPSlotSpan : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

/-- **Pinned to match `CardinalityBridge`'s convention** (the section `CardinalityBridge` of
`PCP.BGHSV05.ConstraintCircuit.VertexClassCosets`, with its
`reorderEnum_binarySpanFinset_card`/`LinearIndependent` machinery): fixing this to
`ZMod.algebra (AdjoinRoot q) 2`, rather than leaving Lean to find some other
`Algebra (ZMod 2) (AdjoinRoot q)` path (e.g. `AdjoinRoot`'s own canonical one), keeps `hli`'s
`Module (ZMod 2) (AdjoinRoot q)` structure defeq to the one `reorderEnum_binarySpanFinset_card`'s
statement uses, avoiding an `isDefEq` timeout. -/
noncomputable local instance instAlgebraSlotSpan : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

/-- **The frame-transported free-coordinate index set**, `bitClassOf_image_eq_coset`'s own `T`.
Named so it appears once (here), not duplicated across `reorderEnum`/`binarySpanFinset`/`.card`
occurrences. -/
def slotT (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (L : Fin ((t + 3) ^ 2))
    (P : Finset (Fin (t + 3))) : Finset (Fin carrierDim) :=
  (P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
    (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))

/-- **The span level.** -/
def slotM (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) : ℕ :=
  ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card

/-- **The span generator.** -/
noncomputable def slotV (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (L : Fin ((t + 3) ^ 2))
    (P : Finset (Fin (t + 3))) : ℕ → AdjoinRoot q :=
  reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim (slotT hcarrier L P)

/-- **The coset offset.** -/
noncomputable def slotC (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3)))
    (val : Fin (t + 3) → Bool) : AdjoinRoot q :=
  deBruijnFieldEmbedding (s := s) S q
    (fun j => if j ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p)
      then val ((frameCoordEquiv t L.val) j) else false) L.val

/-- **The `CombinedIdx`-indexed span generator.** -/
noncomputable def vIdx (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (i : CombinedIdx t) :
    ℕ → AdjoinRoot q :=
  match i with
  | Sum.inl (⟨L, _⟩, _) => slotV hcarrier L ({flipIdxOf t L} : Finset (Fin (t + 3)))
  | Sum.inr (Sum.inl (⟨L, hns⟩, _)) =>
      slotV hcarrier L
        (nodeSpecialP t L (by have := hns.2.1; omega) hns.2.2)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, _))) =>
      slotV hcarrier L ({flipIdxOf t L} : Finset (Fin (t + 3)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      slotV hcarrier (theFamily2Layer t)
        (nodeSpecialP t (theFamily2Layer t)
          (by rw [(isFamily2Layer_theFamily2Layer t).2])
          (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inl ()))))) =>
      slotV hcarrier (theFamily2Layer t) (family2ResTrueP t ht)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inr r))))) =>
      slotV hcarrier (theFamily2Layer t) (family2ResSplitP t ht r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootZeroP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (headTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (headSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootOneP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootTwoTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootTwoSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, true)))))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootThreeTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, false)))))))))) =>
      slotV hcarrier (theFamily3RootLayer t) (family3RootThreeFalseP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inl ()⟩)))))) =>
      slotV hcarrier L (family3OtherTrueP t L)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inr r⟩)))))) =>
      slotV hcarrier L (family3OtherSplitP t L r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inl ()))))))) =>
      slotV hcarrier (lastLayer t) (headPredTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inr r))))))) =>
      slotV hcarrier (lastLayer t) (headPredSplitP t r)

/-- **The `CombinedIdx`-indexed span level.** -/
def mIdx (ht : 1 ≤ t) (i : CombinedIdx t) : ℕ :=
  match i with
  | Sum.inl (⟨L, _⟩, _) => slotM L ({flipIdxOf t L} : Finset (Fin (t + 3)))
  | Sum.inr (Sum.inl (⟨L, hns⟩, _)) =>
      slotM L (nodeSpecialP t L (by have := hns.2.1; omega) hns.2.2)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, _))) =>
      slotM L ({flipIdxOf t L} : Finset (Fin (t + 3)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      slotM (theFamily2Layer t)
        (nodeSpecialP t (theFamily2Layer t)
          (by rw [(isFamily2Layer_theFamily2Layer t).2])
          (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inl ()))))) =>
      slotM (theFamily2Layer t) (family2ResTrueP t ht)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inr r))))) =>
      slotM (theFamily2Layer t) (family2ResSplitP t ht r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      slotM (theFamily3RootLayer t) (family3RootZeroP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      slotM (theFamily3RootLayer t) (headTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      slotM (theFamily3RootLayer t) (headSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      slotM (theFamily3RootLayer t) (family3RootOneP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      slotM (theFamily3RootLayer t) (family3RootTwoTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      slotM (theFamily3RootLayer t) (family3RootTwoSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, true)))))))))) =>
      slotM (theFamily3RootLayer t) (family3RootThreeTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, false)))))))))) =>
      slotM (theFamily3RootLayer t) (family3RootThreeFalseP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inl ()⟩)))))) =>
      slotM L (family3OtherTrueP t L)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inr r⟩)))))) =>
      slotM L (family3OtherSplitP t L r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inl ()))))))) =>
      slotM (lastLayer t) (headPredTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inr r))))))) =>
      slotM (lastLayer t) (headPredSplitP t r)

/-- **The `CombinedIdx`-indexed coset offset.** -/
noncomputable def cIdx (s : ℕ) (S : Polynomial (ZMod 2)) (ht : 1 ≤ t) (i : CombinedIdx t) :
    AdjoinRoot q :=
  match i with
  | Sum.inl (⟨L, _⟩, b) =>
      slotC (s := s) (S := S) L ({flipIdxOf t L} : Finset (Fin (t + 3))) (fun _ => b)
  | Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) =>
      slotC (s := s) (S := S) L (nodeSpecialP t L (by have := hns.2.1; omega) hns.2.2)
        (nodeSpecialVal t L b0 b1 b2 b3)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, b))) =>
      slotC (s := s) (S := S) L ({flipIdxOf t L} : Finset (Fin (t + 3))) (fun _ => b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      slotC (s := s) (S := S) (theFamily2Layer t)
        (nodeSpecialP t (theFamily2Layer t)
          (by rw [(isFamily2Layer_theFamily2Layer t).2])
          (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht))
        (nodeSpecialVal t (theFamily2Layer t) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) =>
      slotC (s := s) (S := S) (theFamily2Layer t) (family2ResTrueP t ht) (family2ResTrueVal t ht b0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) =>
      slotC (s := s) (S := S) (theFamily2Layer t) (family2ResSplitP t ht r)
        (family2ResSplitVal t ht b0 r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootZeroP t) (family3RootZeroVal t false)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (headTrueP t) (headTrueVal t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (headSplitP t r) (headSplitVal t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootOneP t) (family3RootOneVal t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootTwoTrueP t) (family3RootTwoTrueVal t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootTwoSplitP t r)
        (family3RootTwoSplitVal t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootThreeTrueP t)
        (family3RootThreeTrueVal t bFlip)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) =>
      slotC (s := s) (S := S) (theFamily3RootLayer t) (family3RootThreeFalseP t)
        (family3RootThreeFalseVal t bFlip)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, bFlip, Sum.inl ()⟩)))))) =>
      slotC (s := s) (S := S) L (family3OtherTrueP t L) (family3OtherTrueVal t L bFlip)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, bFlip, Sum.inr r⟩)))))) =>
      slotC (s := s) (S := S) L (family3OtherSplitP t L r) (family3OtherSplitVal t L bFlip r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) =>
      slotC (s := s) (S := S) (lastLayer t) (headPredTrueP t) (headPredTrueVal t b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) =>
      slotC (s := s) (S := S) (lastLayer t) (headPredSplitP t r) (headPredSplitVal t b r)

/-- **`hClassImg`, `CombinedIdx`-indexed, against the transparent `vIdx`/`mIdx`/`cIdx`.** Each
branch's `exact` closes by defeq: `vIdx`/`mIdx`/`cIdx` unfold (one `slotV`/`slotT`/`slotM`/`slotC`
step each) to exactly the literal the corresponding `classOf_..._image_eq_coset` lemma states. -/
theorem hClassImgIdx (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (i : CombinedIdx t) :
    (Finset.univ.filter (fun v => classOf ht v = i)).image
        (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v) =
      (binarySpanFinset (vIdx ht hcarrier i) (mIdx ht i)).image
        (fun a => cIdx s S ht i + a) := by
  match i with
  | Sum.inl (⟨L, hg⟩, b) => exact classOf_generic_image_eq_coset ht hcarrier L hg b
  | Sum.inr (Sum.inl (⟨L, hns⟩, (b0, b1, b2, b3))) =>
      have hi1 : 1 ≤ L.val / (t + 3) := by have := hns.2.1; omega
      exact classOf_nodeSpecial_image_eq_coset ht hcarrier L hns hi1 hns.2.2 b0 b1 b2 b3
  | Sum.inr (Sum.inr (Sum.inl (⟨L, hf1⟩, b))) =>
      exact classOf_family1_image_eq_coset ht hcarrier L hf1 b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      exact classOf_family2Node_image_eq_coset ht hcarrier p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inl ()))))) =>
      exact classOf_family2ResTrue_image_eq_coset ht hcarrier b0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b0, Sum.inr r))))) =>
      exact classOf_family2ResSplit_image_eq_coset ht hcarrier b0 r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      exact classOf_family3RootZeroFalse_image_eq_coset ht hcarrier
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      exact classOf_headTrue_image_eq_coset ht hcarrier
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      exact classOf_headSplit_image_eq_coset ht hcarrier r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      exact classOf_family3RootOne_image_eq_coset ht hcarrier
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      exact classOf_family3RootTwoTrue_image_eq_coset ht hcarrier
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      exact classOf_family3RootTwoSplit_image_eq_coset ht hcarrier r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, true)))))))))) =>
      exact classOf_family3RootThreeTrue_image_eq_coset ht hcarrier bFlip
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (bFlip, false)))))))))) =>
      exact classOf_family3RootThreeFalse_image_eq_coset ht hcarrier bFlip
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inl ()⟩)))))) =>
      exact classOf_family3OtherTrue_image_eq_coset ht hcarrier L hf3o bFlip
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl ⟨⟨L, hf3o⟩, bFlip, Sum.inr r⟩)))))) =>
      exact classOf_family3OtherSplit_image_eq_coset ht hcarrier L hf3o bFlip r
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inl ()))))))) =>
      exact classOf_headPredTrue_image_eq_coset ht hcarrier b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, Sum.inr r))))))) =>
      exact classOf_headPredSplit_image_eq_coset ht hcarrier b r

/-- **The span level never exceeds `carrierDim`.** `slotM L P ≤ (t+3) < carrierDim`, from
`hcarrier`. -/
theorem slotM_le_carrierDim (hcarrier : s + (t + 3) + 1 ≤ carrierDim) (L : Fin ((t + 3) ^ 2))
    (P : Finset (Fin (t + 3))) : slotM L P ≤ carrierDim := by
  have h1 : slotM L P ≤ t + 3 := by
    rw [slotM]
    calc ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card
        ≤ Fintype.card (Fin (t + 3)) := Finset.card_le_univ _
      _ = t + 3 := Fintype.card_fin _
  omega

/-- **The full-level and slot-level cardinality facts, plus reordering-invariance of the full
span.** All three come from `reorderEnum_binarySpanFinset_card`/`binarySpanFinset_eq_of_range_eq`
applied to `slotV`'s own concrete `reorderEnum`/`slotT` data — the reason `slotV`/`slotT` need to
stay *transparent* rather than `Classical.choose`n. -/
theorem slotSpan_cardHset (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) :
    (binarySpanFinset (slotV (q := q) hcarrier L P) carrierDim).card = 2 ^ carrierDim ∧
      (binarySpanFinset (slotV (q := q) hcarrier L P) (slotM L P)).card = 2 ^ (slotM L P) ∧
      binarySpanFinset (slotV (q := q) hcarrier L P) carrierDim =
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim := by
  have hVeq : slotV (q := q) hcarrier L P =
      reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim (slotT hcarrier L P) := rfl
  rw [hVeq]
  exact ⟨reorderEnum_binarySpanFinset_card (fun n => (AdjoinRoot.root q) ^ n) carrierDim
      (slotT hcarrier L P) hli carrierDim le_rfl,
    reorderEnum_binarySpanFinset_card (fun n => (AdjoinRoot.root q) ^ n) carrierDim
      (slotT hcarrier L P) hli (slotM L P) (slotM_le_carrierDim hcarrier L P),
    binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all
      (fun n => (AdjoinRoot.root q) ^ n) carrierDim (slotT hcarrier L P))⟩


/-- **`(ZMod 2)`-span membership does not depend on which `Module (ZMod 2) A` instance witnesses
it.** Two *different* `Algebra (ZMod 2) (AdjoinRoot q)` instances (`AdjoinRoot`'s own canonical
one, and `ZMod.algebra (AdjoinRoot q) 2`, used in this section to match
`reorderEnum_binarySpanFinset_card`'s convention) give non-defeq `Module (ZMod 2) (AdjoinRoot q)`
structures. Proving the two `Submodule.span`s equal as substructures runs into the same diamond one
level up (their `SetLike`/`AddCommMonoid` data also fails to unify). This lemma works at the
*membership* level via `Submodule.span_induction`, using only `zero_smul`/`one_smul` (which pin down
the `(ZMod 2)`-action completely, `0 • x = 0` and `1 • x = x`, whichever instance produced it), so
no instance-level defeq or `Subsingleton.elim` is needed. -/
theorem span_mem_of_span_mem_diamond {A : Type*} [AddCommMonoid A]
    (inst1 inst2 : Module (ZMod 2) A) (s : Set A) {x : A}
    (hx : x ∈ @Submodule.span (ZMod 2) A _ _ inst1 s) :
    x ∈ @Submodule.span (ZMod 2) A _ _ inst2 s := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
  | smul a y _ ihy =>
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
      · rw [inst1.zero_smul]; exact Submodule.zero_mem _
      · rwa [inst1.toDistribMulAction.toMulAction.one_smul]

/-- **Any coset offset produced by a fiber-image equation lies in the low-power carrier.** Purely
generic: evaluating the coset equation at `0 ∈ binarySpanFinset V M` (`binarySpanPoint`'s value at
the zero word) shows `C` itself is `vertexEmbed` of some fiber vertex, and
`affineVertex_mem_lowPower` bounds every vertex's embedding. -/
theorem coset_offset_mem_lowPower {s : ℕ} {S q : Polynomial (ZMod 2)}
    [Fact (Irreducible q)] [CharP (AdjoinRoot q) 2]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    {Fib : Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2))} {V : ℕ → AdjoinRoot q} {M : ℕ}
    {C : AdjoinRoot q}
    (hcoset : Fib.image (fun v => FixedAffineEmbedding.vertexEmbed (s := s)
        (frame := concreteFrame ((t + 3) ^ 2)) S q v) = (binarySpanFinset V M).image
        (fun a => C + a)) :
    C ∈ lowPowerSubmodule q (s + (t + 3) + 1) := by
  classical
  have h0mem : (0 : AdjoinRoot q) ∈ binarySpanFinset V M := by
    rw [binarySpanFinset_mem_iff, binarySpanMember_iff_mem_span]
    exact Submodule.zero_mem _
  have hCmem : C ∈ (binarySpanFinset V M).image (fun a => C + a) :=
    Finset.mem_image.mpr ⟨0, h0mem, by ring⟩
  rw [← hcoset] at hCmem
  obtain ⟨v0, -, hv0⟩ := Finset.mem_image.mp hCmem
  rw [← hv0]
  exact affineVertex_mem_lowPower hS hSdeg hs _ v0

/-- **`slotSpan_cardHset`, `CombinedIdx`-indexed against `vIdx`/`mIdx`.** Same match as
`hClassImgIdx`/`vIdx`/`mIdx`, each branch's own `(L, P)` fed to the generic `slotSpan_cardHset`. -/
theorem cardHsetIdx (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (i : CombinedIdx t) :
    (binarySpanFinset (vIdx ht hcarrier i : ℕ → AdjoinRoot q) carrierDim).card = 2 ^ carrierDim ∧
      (binarySpanFinset (vIdx ht hcarrier i : ℕ → AdjoinRoot q) (mIdx ht i)).card =
        2 ^ (mIdx ht i) ∧
      binarySpanFinset (vIdx ht hcarrier i) carrierDim =
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim := by
  match i with
  | Sum.inl (⟨L, _⟩, _) => exact slotSpan_cardHset hcarrier hli L ({flipIdxOf t L})
  | Sum.inr (Sum.inl (⟨L, hns⟩, _)) =>
      exact slotSpan_cardHset hcarrier hli L (nodeSpecialP t L (by have := hns.2.1; omega) hns.2.2)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, _))) =>
      exact slotSpan_cardHset hcarrier hli L ({flipIdxOf t L})
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily2Layer t)
        (nodeSpecialP t (theFamily2Layer t)
          (by rw [(isFamily2Layer_theFamily2Layer t).2])
          (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inl ()))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily2Layer t) (family2ResTrueP t ht)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inr r))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily2Layer t) (family2ResSplitP t ht r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootZeroP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (headTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (headSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootOneP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootTwoTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootTwoSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, true)))))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootThreeTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, false)))))))))) =>
      exact slotSpan_cardHset hcarrier hli (theFamily3RootLayer t) (family3RootThreeFalseP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inl ()⟩)))))) =>
      exact slotSpan_cardHset hcarrier hli L (family3OtherTrueP t L)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inr r⟩)))))) =>
      exact slotSpan_cardHset hcarrier hli L (family3OtherSplitP t L r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inl ()))))))) =>
      exact slotSpan_cardHset hcarrier hli (lastLayer t) (headPredTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inr r))))))) =>
      exact slotSpan_cardHset hcarrier hli (lastLayer t) (headPredSplitP t r)

/-- **`cIdx`'s value lies in the full-level span.** Combines `coset_offset_mem_lowPower` (applied
to `hClassImgIdx`) with `cardHsetIdx`'s `Hset`-invariance and `lowPower_mono`. -/
theorem cIdx_mem_lowPower (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    [CharP (AdjoinRoot q) 2] (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (i : CombinedIdx t) :
    cIdx s S ht i ∈ lowPowerSubmodule q carrierDim :=
  lowPower_mono (by omega) (coset_offset_mem_lowPower hS hSdeg hs (hClassImgIdx ht hcarrier i))

/-- **`hc`, `CombinedIdx`-indexed.** Converts `cIdx_mem_lowPower`'s `lowPowerSubmodule`
membership (stated against `AdjoinRoot q`'s canonical `Algebra (ZMod 2) (AdjoinRoot q)` instance)
into `binarySpanFinset` membership (via `binarySpanMember_iff_mem_span`, stated here against this
section's `instAlgebraSlotSpan := ZMod.algebra (AdjoinRoot q) 2`) using
`span_mem_of_span_mem_diamond`, since the two instances are not defeq. -/
theorem hcOffsetIdx (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    [CharP (AdjoinRoot q) 2]
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (i : CombinedIdx t) :
    cIdx s S ht i ∈ binarySpanFinset (vIdx (q := q) ht hcarrier i) carrierDim := by
  rw [(cardHsetIdx ht hcarrier hli i).2.2, binarySpanFinset_mem_iff, binarySpanMember_iff_mem_span]
  have hmem := cIdx_mem_lowPower (q := q) ht hcarrier hS hSdeg hs i
  unfold lowPowerSubmodule at hmem
  exact span_mem_of_span_mem_diamond _ _ _ hmem

/-- **`hζmem`, `CombinedIdx`-indexed.** From `hζ` (that `ζ` itself lies in the full-level span):
`Hset`, being the underlying set of a `Submodule`, is closed under adding `ζ` to any of its
members. -/
theorem hζmemOffsetIdx (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    [CharP (AdjoinRoot q) 2]
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (ζ : AdjoinRoot q)
    (hζ : ζ ∈ lowPowerSubmodule q carrierDim) (i : CombinedIdx t) :
    ζ + cIdx s S ht i ∈ binarySpanFinset (vIdx (q := q) ht hcarrier i) carrierDim := by
  rw [(cardHsetIdx ht hcarrier hli i).2.2, binarySpanFinset_mem_iff, binarySpanMember_iff_mem_span]
  have hmem := cIdx_mem_lowPower (q := q) ht hcarrier hS hSdeg hs i
  unfold lowPowerSubmodule at hmem hζ
  exact span_mem_of_span_mem_diamond _ _ _ (Submodule.add_mem _ hζ hmem)

/-- **`mIdx`'s value never exceeds `carrierDim`**, `CombinedIdx`-indexed (same match as
`vIdx`/`mIdx`/`cIdx`, each branch by `slotM_le_carrierDim`). -/
theorem mIdx_le_carrierDim (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (i : CombinedIdx t) : mIdx ht i ≤ carrierDim := by
  match i with
  | Sum.inl (⟨L, _⟩, _) => exact slotM_le_carrierDim hcarrier L ({flipIdxOf t L})
  | Sum.inr (Sum.inl (⟨L, hns⟩, _)) =>
      exact slotM_le_carrierDim hcarrier L (nodeSpecialP t L (by have := hns.2.1; omega) hns.2.2)
  | Sum.inr (Sum.inr (Sum.inl (⟨L, _⟩, _))) =>
      exact slotM_le_carrierDim hcarrier L ({flipIdxOf t L})
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      exact slotM_le_carrierDim hcarrier (theFamily2Layer t)
        (nodeSpecialP t (theFamily2Layer t)
          (by rw [(isFamily2Layer_theFamily2Layer t).2])
          (by rw [(isFamily2Layer_theFamily2Layer t).2]; exact ht))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inl ()))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily2Layer t) (family2ResTrueP t ht)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, Sum.inr r))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily2Layer t) (family2ResSplitP t ht r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ()))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootZeroP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (headTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr r)))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (headSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ()))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootOneP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootTwoTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootTwoSplitP t r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, true)))))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootThreeTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, false)))))))))) =>
      exact slotM_le_carrierDim hcarrier (theFamily3RootLayer t) (family3RootThreeFalseP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inl ()⟩)))))) =>
      exact slotM_le_carrierDim hcarrier L (family3OtherTrueP t L)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨L, _⟩, _, Sum.inr r⟩)))))) =>
      exact slotM_le_carrierDim hcarrier L (family3OtherSplitP t L r)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inl ()))))))) =>
      exact slotM_le_carrierDim hcarrier (lastLayer t) (headPredTrueP t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, Sum.inr r))))))) =>
      exact slotM_le_carrierDim hcarrier (lastLayer t) (headPredSplitP t r)

/-! ## Part 12: the `Fin k`-indexed transport, `k := Fintype.card (CombinedIdx t)`

`vFin`/`mFin`/`dFin`/`cFin` precompose the `CombinedIdx`-indexed data with `(Fintype.equivFin
(CombinedIdx t)).symm`, matching `classOfFin`/`repFin` (Part 9): the literal `Fin k`-indexed form
`bundledConstraint_circuit_exists` (in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) takes. -/

/-- **The `Fin k`-indexed span generator.** -/
noncomputable def vFin (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (j : Fin (Fintype.card (CombinedIdx t))) : ℕ → AdjoinRoot q :=
  vIdx (q := q) ht hcarrier ((Fintype.equivFin (CombinedIdx t)).symm j)

/-- **The `Fin k`-indexed span level.** -/
def mFin (ht : 1 ≤ t) (j : Fin (Fintype.card (CombinedIdx t))) : ℕ :=
  mIdx ht ((Fintype.equivFin (CombinedIdx t)).symm j)

/-- **The `Fin k`-indexed span deficit**, `carrierDim - mFin ht j`: `m i + d i = carrierDim`
(exactly, since `mIdx_le_carrierDim` bounds `mFin`). -/
def dFin (carrierDim : ℕ) (ht : 1 ≤ t)
    (j : Fin (Fintype.card (CombinedIdx t))) : ℕ :=
  carrierDim - mFin ht j

/-- **The `Fin k`-indexed coset offset.** -/
noncomputable def cFin (s : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (j : Fin (Fintype.card (CombinedIdx t))) : AdjoinRoot q :=
  cIdx s S ht ((Fintype.equivFin (CombinedIdx t)).symm j)

/-- **`m i + d i = carrierDim`, `Fin k`-indexed.** -/
theorem mFin_add_dFin (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (j : Fin (Fintype.card (CombinedIdx t))) :
    mFin ht j + dFin carrierDim ht j = carrierDim := by
  have := mIdx_le_carrierDim ht hcarrier ((Fintype.equivFin (CombinedIdx t)).symm j)
  unfold dFin mFin at *
  omega

/-- `classOfFin`'s fiber over `j` is `classOf`'s fiber over `j`'s `CombinedIdx` preimage. -/
theorem filter_classOfFin_eq (ht : 1 ≤ t) (j : Fin (Fintype.card (CombinedIdx t))) :
    (Finset.univ.filter (fun v => classOfFin ht v = j)) =
      Finset.univ.filter (fun v => classOf ht v = (Fintype.equivFin (CombinedIdx t)).symm j) := by
  apply Finset.filter_congr
  intro v _
  unfold classOfFin
  rw [Equiv.eq_symm_apply]

/-- **`hClassImg`, in the literal `Fin k`-indexed form `bundledConstraint_circuit_exists`
takes.** -/
theorem hClassImgFin (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (j : Fin (Fintype.card (CombinedIdx t))) :
    (Finset.univ.filter (fun v => classOfFin ht v = j)).image
        (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v) =
      (binarySpanFinset (vFin q ht hcarrier j) (mFin ht j)).image
        (fun a => cFin s S q ht j + a) := by
  rw [filter_classOfFin_eq]
  exact hClassImgIdx ht hcarrier _

/-- **`hcardH`, `Fin k`-indexed.** -/
theorem hcardHFin (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (j : Fin (Fintype.card (CombinedIdx t))) :
    (binarySpanFinset (vFin q ht hcarrier j) (mFin ht j + dFin carrierDim ht j)).card =
      2 ^ (mFin ht j + dFin carrierDim ht j) := by
  rw [mFin_add_dFin ht hcarrier]
  exact (cardHsetIdx ht hcarrier hli _).1

/-- **`hcardW`, `Fin k`-indexed.** -/
theorem hcardWFin (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (j : Fin (Fintype.card (CombinedIdx t))) :
    (binarySpanFinset (vFin q ht hcarrier j) (mFin ht j)).card = 2 ^ (mFin ht j) :=
  (cardHsetIdx ht hcarrier hli _).2.1

/-- **`hHset`, `Fin k`-indexed**: the ambient `Hset := binarySpanFinset (fun n => root q ^ n)
carrierDim` equals every class's own full-level span. -/
theorem hHsetFin (q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (j : Fin (Fintype.card (CombinedIdx t))) :
    binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim =
      binarySpanFinset (vFin q ht hcarrier j) (mFin ht j + dFin carrierDim ht j) := by
  rw [mFin_add_dFin ht hcarrier]
  exact (cardHsetIdx ht hcarrier hli _).2.2.symm

/-- **`hc`, `Fin k`-indexed.** -/
theorem hcFin (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    [CharP (AdjoinRoot q) 2]
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (j : Fin (Fintype.card (CombinedIdx t))) :
    cFin s S q ht j ∈ binarySpanFinset (vFin q ht hcarrier j) (mFin ht j + dFin carrierDim ht j) := by
  rw [mFin_add_dFin ht hcarrier]
  exact hcOffsetIdx ht hcarrier hli hS hSdeg hs _

/-- **`hζmem`, `Fin k`-indexed.** -/
theorem hζmemFin (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)]
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    [CharP (AdjoinRoot q) 2]
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (ζ : AdjoinRoot q)
    (hζ : ζ ∈ lowPowerSubmodule q carrierDim)
    (j : Fin (Fintype.card (CombinedIdx t))) :
    ζ + cFin s S q ht j ∈
      binarySpanFinset (vFin q ht hcarrier j) (mFin ht j + dFin carrierDim ht j) := by
  rw [mFin_add_dFin ht hcarrier]
  exact hζmemOffsetIdx ht hcarrier hli hS hSdeg hs ζ hζ _

/-! ## Part 13: the final assembled circuit

Applies `bundledConstraint_circuit_exists` (in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) to the
`Fin k`-indexed data built above (`vFin`/`mFin`/`dFin`/`cFin`/`classOfFin`/`repFin`, via
`hClassImgFin`/`hcardHFin`/`hcardWFin`/`hHsetFin`/`hcFin`/`hζmemFin`) and to
`hLocalWeight_of_classOf_const` (Part 9, using Part 8's constancy lemma). -/

/-- **The assembled circuit for `UniColorConstraint.bundledConstraint`, over class-constancy of
`localRule`.** The hypothesis `hlocalRule` asks `localRule` to be constant on every `classOf`-class.
Unlike the `(vTypeOf, extraInputVertexOf)`-constancy hypothesis of
`bundledConstraint_circuit_exists_of_localRule` below, it holds for `vertexLocalRule` at the
concrete codewords `codeFor` (see the note above `hLocalWeight_of_classOf_const`;
`PCP.BGHSV05.ConstraintCircuit.BundledConstraint` discharges it).

Three pieces are left abstract, since this file partitions *vertices* and proves nothing about
codewords or the embedding's injectivity:
* `hEmbed`, injectivity of the affine embedding, established for the concrete choice by
  `uniVertexEmbed_injective` (in `PCP.BGHSV05.CSP.Universality`);
* `localRule`/`hlocalRule`, the local constraint polynomial and its `classOf`-constancy;
  `hlocalRule` reduces, via `vertexLocalRule_eq_of_data_eq`, to
  constancy of the codeword/lookup *data* once `localRule := vertexLocalRule` is instantiated at
  concrete codeword tables constant on the same `classOf`-classes;
* `factor`/`hFactorEval`, the per-class arity-19 circuit; `vertexFactor`/`hFactorEval_vertexFactor`
  (in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) supply these generically once `localRule` is so
  instantiated.

`Fintype.card (CombinedIdx t)` is `O(t^2)` classes (`CombinedIdx`); with `factor i` of size
polynomial in the decision budget, `C.size` here stays polynomial in `t` and `carrierDim`. -/
theorem bundledConstraint_circuit_exists_of_localRule_classOf
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    [CharP (AdjoinRoot q) 2]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (ζ : AdjoinRoot q) (hζ : ζ ∈ lowPowerSubmodule q carrierDim)
    (hEmbed : Function.Injective (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v))
    (localRule : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MvPolynomial (Fin 3) (AdjoinRoot q))
    (hlocalRule : ∀ v v', classOf ht v = classOf ht v' → localRule v = localRule v')
    (colorSet : Finset (AdjoinRoot q))
    (factor : Fin (Fintype.card (CombinedIdx t)) → AlgCircuit (AdjoinRoot q) 19)
    (hFactorEval : ∀ i (z : Fin 19 → AdjoinRoot q), (factor i).eval z = MvPolynomial.eval z
        (MvPolynomial.rename (UniColorConstraint.localQueryMap
          (fun v => neighborIndexOf t S v false) (fun v => neighborIndexOf t S v true)
          (repFin i)) (localRule (repFin i)))) :
    ∃ C : AlgCircuit (AdjoinRoot q) 19,
      C.size ≤
        (Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) => (factor i).size +
              (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) +
        ((Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) =>
              1 + (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) + (4 * colorSet.card + 1) + 1) + 1 ∧
      ∀ z : Fin 19 → AdjoinRoot q, C.eval z =
        MvPolynomial.eval z
          (UniColorConstraint.bundledConstraint
            (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (fun v => FixedAffineEmbedding.vertexEmbed (s := s)
              (frame := concreteFrame ((t + 3) ^ 2)) S q v)
            ζ (fun v => neighborIndexOf t S v false) (fun v => neighborIndexOf t S v true)
            localRule colorSet) :=
  bundledConstraint_circuit_exists
    (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v)
    hEmbed ζ (fun v => neighborIndexOf t S v false) (fun v => neighborIndexOf t S v true)
    localRule colorSet
    (vFin q ht hcarrier) (mFin ht) (dFin carrierDim ht) (cFin s S q ht)
    (hHsetFin q ht hcarrier hli) (hcardHFin q ht hcarrier hli) (hcardWFin q ht hcarrier hli)
    (hcFin S q ht hcarrier hli hS hSdeg hs) (hζmemFin S q ht hcarrier hli hS hSdeg hs ζ hζ)
    (classOfFin ht) (hClassImgFin S q ht hcarrier) repFin
    (hLocalWeight_of_classOf_const ht S localRule hlocalRule)
    factor hFactorEval

/-- **The assembled circuit for `UniColorConstraint.bundledConstraint`**, over
`(vTypeOf, extraInputVertexOf)`-constancy of `localRule`. A corollary of
`bundledConstraint_circuit_exists_of_localRule_classOf`, converting `hlocalRule` via Part 8's
forward implication. Its hypothesis fails at the concrete codewords (see the note above
`hLocalWeight_of_classOf_const`), so `bundledConstraint_circuit_exists_of_localRule_classOf` is the
version that applies there. -/
theorem bundledConstraint_circuit_exists_of_localRule
    (ht : 1 ≤ t) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    [CharP (AdjoinRoot q) 2]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (ζ : AdjoinRoot q) (hζ : ζ ∈ lowPowerSubmodule q carrierDim)
    (hEmbed : Function.Injective (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v))
    (localRule : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MvPolynomial (Fin 3) (AdjoinRoot q))
    (hlocalRule : ∀ v v', vTypeOf t v = vTypeOf t v' →
        (extraInputVertexOf t v ↔ extraInputVertexOf t v') → localRule v = localRule v')
    (colorSet : Finset (AdjoinRoot q))
    (factor : Fin (Fintype.card (CombinedIdx t)) → AlgCircuit (AdjoinRoot q) 19)
    (hFactorEval : ∀ i (z : Fin 19 → AdjoinRoot q), (factor i).eval z = MvPolynomial.eval z
        (MvPolynomial.rename (UniColorConstraint.localQueryMap
          (fun v => neighborIndexOf t S v false) (fun v => neighborIndexOf t S v true)
          (repFin i)) (localRule (repFin i)))) :
    ∃ C : AlgCircuit (AdjoinRoot q) 19,
      C.size ≤
        (Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) => (factor i).size +
              (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) +
        ((Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) =>
              1 + (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) + (4 * colorSet.card + 1) + 1) + 1 ∧
      ∀ z : Fin 19 → AdjoinRoot q, C.eval z =
        MvPolynomial.eval z
          (UniColorConstraint.bundledConstraint
            (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (fun v => FixedAffineEmbedding.vertexEmbed (s := s)
              (frame := concreteFrame ((t + 3) ^ 2)) S q v)
            ζ (fun v => neighborIndexOf t S v false) (fun v => neighborIndexOf t S v true)
            localRule colorSet) :=
  bundledConstraint_circuit_exists_of_localRule_classOf ht hcarrier hli hS hSdeg hs ζ hζ hEmbed
    localRule
    (fun v v' hcls =>
      hlocalRule v v'
        (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' hcls).1
        (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' hcls).2.1)
    colorSet factor hFactorEval

end SlotSpan

end ClassImageCoset

end

end BundledPartition
end
end PCP.BGHSV05
