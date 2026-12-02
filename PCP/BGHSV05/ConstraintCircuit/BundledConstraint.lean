import PCP.BGHSV05.ConstraintCircuit.NodalSubspace
import PCP.BGHSV05.ConstraintCircuit.ClassPartition

/-!
# The bundled-constraint circuit at the concrete codewords `codeFor`

This file instantiates `vertexLocalRule` (`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) at the
codewords `codeFor` used in the construction of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*, discharges the class-constancy hypothesis of
`bundledConstraint_circuit_exists_of_localRule_classOf`
(`PCP.BGHSV05.ConstraintCircuit.ClassPartition`) at that instantiation, and reads off the final
size bound for the arity-19 circuit computing `UniColorConstraint.bundledConstraint`.

The vertex `headVertex t` has the bits `natToDeBruijnBits (t + 3) (2 * 2 ^ t)` (a single bit set,
at position `t + 1`; `inputBits_completion`), and `headTarget t` is defined as `(headVertex t).bits`
(`headVertex_bits_eq`, `bitAt_headTarget`). With this:

* `code0`'s jump (`codeFor`'s `v = headVertex t` case split) is isolated by the `Unit` slot of
  `family3RootCond t 1` (`classOf_eq_iff_eq_headVertex`).
* `code1`/`code2`'s jump (whether `deBruijnSucc v branch = headVertex t`) is isolated by
  `HeadPredIdx`'s two "all-agree" singleton slots (`(false, Sum.inl ())` for the straight edge,
  `(true, Sum.inl ())` for the flipped edge), anchored at `headVertex`'s bits
  (`deBruijnSucc_false_eq_headVertex_iff`/`deBruijnSucc_true_eq_headVertex_iff`). Since `codeFor`
  depends on its vertex argument only through the Boolean "is this `headVertex t`"
  (`headCode`/`normalCode` are functions of the color alone), this Boolean being
  `classOf`-constant is all `code1`/`code2`'s class-constancy needs.

## Main results

* `classOf_eq_iff_eq_headVertex`: `headVertex t` is alone in its `classOf`-class (`code0`).
* `ok_class_const` / `guard_class_const`: the `ok`/`guard` lookup tables built from
  `l47Coloring Mach` (the `GeneralizedDeBruijnGraphColoring` of Lemma 4.7;
  `(l47Coloring Mach).vType t v = vTypeOf t v` definitionally) are class-constant, via
  `vType_extraInput_neighborIndex_const_of_classOf_eq`.
* `code1_class_const` / `code2_class_const`: `codeFor` at `deBruijnSucc v branch` is class-constant,
  for both branches.
* `bghsv2_bundledConstraint_circuit_exists` and its corollary
  `bghsv2_bundledConstraint_circuit_exists_numeric`: the assembled circuit and its size bound.
-/

namespace PCP.BGHSV05
section
namespace BundledPartition

noncomputable section

/-! ## Part A: `headVertex` is alone in its `classOf`-class (`code0`) -/

/-- `headVertex t`'s bits satisfy `family3RootCond t 1`: their `bitField` is exactly `2^(t+1)`,
by `inputBits_completion` and `bitField_natToDeBruijnBits_full`. -/
theorem headVertex_family3RootCond_one (t : ℕ) :
    family3RootCond t 1 (headVertex t).bits := by
  show bitField (headVertex t).bits 0 (t + 3) = 2 ^ (t + 1)
  have hb : (headVertex t).bits = natToDeBruijnBits (t + 3) (2 * 2 ^ t) := inputBits_completion t
  rw [hb, bitField_natToDeBruijnBits_full (t + 3) (2 * 2 ^ t) (by
    have heq : (2 : ℕ) * 2 ^ t = 2 ^ (t + 1) := by ring
    rw [heq]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega))]
  ring

/-- `headVertex t`'s bit `0` is clear (it is the single bit at position `t + 1`). -/
theorem headVertex_bitAt_zero (t : ℕ) : bitAt (headVertex t).bits 0 = 0 := by
  have hb : (headVertex t).bits = natToDeBruijnBits (t + 3) (2 * 2 ^ t) := inputBits_completion t
  rw [hb]
  have h03 : (0 : ℕ) < t + 3 := by omega
  rw [bitAt_of_lt _ h03]
  show (if (natToDeBruijnBits (t + 3) (2 * 2 ^ t)) ⟨0, h03⟩ then 1 else 0) = 0
  unfold natToDeBruijnBits
  have heq : (2 * 2 ^ t : ℕ) = 2 ^ (t + 1) := by ring
  rw [heq, Nat.testBit_two_pow]
  simp

/-- `headVertex t` lies in the `family3RootCond t 1` class (the `Unit` slot right after
`Unit ⊕ HeadIdx t` in `Family3RootIdx`), which is already a singleton since `family3RootCond`'s
range `1` pins a vertex's *entire* bit pattern (an equality of `bitField`s, not a range). -/
theorem headVertex_mem_family3RootOne (t : ℕ) :
    headVertex t ∈ family3RootClassOf t (theFamily3RootLayer t) 1 false := by
  rw [mem_family3RootClassOf_iff]
  exact ⟨rfl, headVertex_family3RootCond_one t, by simp [headVertex_bitAt_zero t]⟩

/-- **`headVertex t` is alone in its `classOf`-class**, for every `t`; this isolates `code0`'s jump
discontinuity. The proof uses `classOf_eq_family3RootOne_iff`'s `Unit` slot. -/
theorem classOf_eq_iff_eq_headVertex {t : ℕ} (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    classOf ht v = classOf ht (headVertex t) ↔ v = headVertex t := by
  rw [classOf_eq_family3RootOne_iff ht (headVertex t) |>.mpr (headVertex_mem_family3RootOne t)]
  rw [classOf_eq_family3RootOne_iff ht v, mem_family3RootClassOf_iff]
  constructor
  · rintro ⟨hLv, hcond, -⟩
    have hb : v.bits = natToDeBruijnBits (t + 3) (bitField v.bits 0 (t + 3)) :=
      (natToDeBruijnBits_bitField v.bits).symm
    rw [hcond] at hb
    have hbh : (headVertex t).bits = natToDeBruijnBits (t + 3) (2 * 2 ^ t) :=
      inputBits_completion t
    have h2 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [h2] at hb
    exact Prod.ext hLv (hb.trans hbh.symm)
  · rintro rfl
    exact ⟨rfl, headVertex_family3RootCond_one t, by simp [headVertex_bitAt_zero t]⟩

/-- **`code0`'s class-constancy holds**, for any codeword gadget built from `codeFor`. -/
theorem codeFor_class_const {t : ℕ} (ht : 1 ≤ t) {Color : Type} [Fintype Color]
    (q : Polynomial (ZMod 2)) [Fact (Irreducible q)] {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hcls : classOf ht v = classOf ht v') :
    codeFor q t hC hbits tag hOfBitsF v = codeFor q t hC hbits tag hOfBitsF v' := by
  funext c
  rw [codeFor_eq, codeFor_eq]
  by_cases hv : v = headVertex t
  · have hv' : v' = headVertex t :=
      (classOf_eq_iff_eq_headVertex ht v').mp (by rw [← hcls, hv])
    rw [ite_eq_left hv, ite_eq_left hv']
  · have hv' : v' ≠ headVertex t := by
      intro hcontra
      exact hv ((classOf_eq_iff_eq_headVertex ht v).mp (by rw [hcls, hcontra]))
    rw [ite_eq_right hv, ite_eq_right hv']

/-! ## Part B: `ok`/`guard` are class-constant at the concrete coloring problem
`l47Coloring Mach` -/

open scoped Classical

variable {Q : Type} [Fintype Q] (Mach : BHMachine Q)

/-- **The `ok` lookup table is class-constant.** `(l47Coloring Mach).vType t v = vTypeOf t v`
definitionally, so this is `vType_extraInput_neighborIndex_const_of_classOf_eq`. -/
theorem ok_class_const {t : ℕ} (ht : 1 ≤ t) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : classOf ht v = classOf ht v') :
    (fun c0 c1 c2 => !((l47Coloring Mach).colorConstraint ((l47Coloring Mach).vType t v) c0 c1 c2)) =
      (fun c0 c1 c2 =>
        !((l47Coloring Mach).colorConstraint ((l47Coloring Mach).vType t v') c0 c1 c2)) := by
  have hvt := (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' h).1
  simp only [show (l47Coloring Mach).vType t v = vTypeOf t v from rfl,
    show (l47Coloring Mach).vType t v' = vTypeOf t v' from rfl, hvt]

/-- **The `guard` lookup table is class-constant.** `extraInputVertexOf` is `P`-independent, so
this needs only the `extraInputVertexOf` component of
`vType_extraInput_neighborIndex_const_of_classOf_eq`. -/
theorem guard_class_const {t : ℕ} (ht : 1 ≤ t) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : classOf ht v = classOf ht v') :
    (fun c0 : (l47Coloring Mach).Color =>
        decide (¬ extraInputVertexOf t v) || decide ((l47Coloring Mach).extract c0 = none)) =
      (fun c0 : (l47Coloring Mach).Color =>
        decide (¬ extraInputVertexOf t v') || decide ((l47Coloring Mach).extract c0 = none)) := by
  have hiff := (vType_extraInput_neighborIndex_const_of_classOf_eq ht v v' h).2.1
  funext c0
  rw [show extraInputVertexOf t v = extraInputVertexOf t v' from propext hiff]

/-! ## Part C: `code1`/`code2`'s class-constancy, via `HeadPredIdx`'s predecessor slots

`codeFor`'s only dependence on `v` is through `v = headVertex t` (`codeFor_eq`): `headCode`/
`normalCode` are functions of the color alone, not of the vertex. So `code1`/`code2`'s
class-constancy reduces to `deBruijnSucc v branch = headVertex t` being a function of `classOf ht
v`, which is what `HeadPredIdx`'s two "all-agree" slots (`(false, Sum.inl ())` for the straight
edge, `(true, Sum.inl ())` for the flipped edge) pin down. -/

/-- `L + 1` wraps to `0` (layer `0`, mod `(t + 3) ^ 2`) iff `L` is `lastLayer t`, the only layer
whose successor layer is `0`. -/
theorem layer_add_one_eq_zero_iff {t : ℕ} (L : Fin ((t + 3) ^ 2)) :
    L + 1 = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) ↔ L = lastLayer t := by
  have h2 : (1 : ℕ) < (t + 3) ^ 2 := by nlinarith [Nat.le_add_left 3 t]
  have hone : ((1 : Fin ((t + 3) ^ 2)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt h2]
  have hval : (L + 1 : Fin ((t + 3) ^ 2)).val =
      if (t + 3) ^ 2 ≤ L.val + 1 then L.val + 1 - (t + 3) ^ 2 else L.val + 1 := by
    rw [Fin.val_add_eq_ite, hone]
  have hL : L.val < (t + 3) ^ 2 := L.isLt
  have hlast : (lastLayer t).val = (t + 3) ^ 2 - 1 := lastLayer_val t
  have hzero0 : ((⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) : ℕ) = 0 := rfl
  constructor
  · intro h
    have hv0 : (L + 1 : Fin ((t + 3) ^ 2)).val = 0 := congrArg Fin.val h
    rw [hval] at hv0
    apply Fin.ext
    rw [hlast]
    split_ifs at hv0 with hif; omega
  · intro h
    apply Fin.ext
    have hLv : L.val = (t + 3) ^ 2 - 1 := by rw [h, hlast]
    rw [hval, hLv, hzero0]
    split_ifs with hif <;> omega

/-- `headTarget t`'s bit at `lastLayer t`'s flip index (position `t + 2`) is `false`. -/
theorem headTarget_flipIdxOf_lastLayer {t : ℕ} :
    headTarget t (flipIdxOf t (lastLayer t)) = false := by
  have hidx : flipIdxOf t (lastLayer t) = (⟨t + 2, by omega⟩ : Fin (t + 3)) :=
    Fin.ext (flipIdxOf_lastLayer t)
  rw [hidx]
  have hb : bitAt (headTarget t) (t + 2) = 0 := by
    rw [bitAt_headTarget t (t + 2) (by omega)]; simp
  rw [bitAt_of_lt (headTarget t) (show t + 2 < t + 3 by omega)] at hb
  cases hv : headTarget t (⟨t + 2, by omega⟩ : Fin (t + 3)) <;> simp_all

/-- **The straight-edge predecessor identity.** `deBruijnSucc v false = headVertex t` exactly on
`HeadPredIdx`'s `(false, Sum.inl ())` slot. -/
theorem deBruijnSucc_false_eq_headVertex_iff {t : ℕ} (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    deBruijnSucc v false = headVertex t ↔
      classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (false, Sum.inl ()))))))) := by
  rw [classOf_eq_headPredTrue_iff ht v false, mem_genericClassOf_iff]
  have hsucc : deBruijnSucc v false = (v.layer + 1, v.bits) := rfl
  constructor
  · intro heq
    rw [hsucc] at heq
    have hlayer : v.layer + 1 = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) := by
      have hh := congrArg DeBruijnVertex.layer heq; exact hh
    have hL : v.layer = lastLayer t := (layer_add_one_eq_zero_iff v.layer).mp hlayer
    have hbits : v.bits = headTarget t := by
      have hh := congrArg DeBruijnVertex.bits heq; exact hh
    exact ⟨⟨hL, by rw [hbits, headTarget_flipIdxOf_lastLayer]⟩, fun j _ => by rw [hbits]⟩
  · rintro ⟨⟨hL, hbit⟩, hagree⟩
    have hbits : v.bits = headTarget t := by
      funext p
      by_cases hp : p.val < t + 2
      · exact bits_eq_of_bitAt_eq v.bits (headTarget t) p.val p.isLt (by simpa using hagree p.val hp)
      · have hpeq : p = flipIdxOf t (lastLayer t) := by
          apply Fin.ext; rw [flipIdxOf_lastLayer]; omega
        rw [hpeq, hbit, headTarget_flipIdxOf_lastLayer]
    have hL0 : lastLayer t + 1 = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) :=
      (layer_add_one_eq_zero_iff (lastLayer t)).mpr rfl
    rw [hsucc, hL, hbits, hL0]; rfl

/-- **The flipped-edge predecessor identity.** `deBruijnSucc v true = headVertex t` exactly on
`HeadPredIdx`'s `(true, Sum.inl ())` slot. -/
theorem deBruijnSucc_true_eq_headVertex_iff {t : ℕ} (ht : 1 ≤ t)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    deBruijnSucc v true = headVertex t ↔
      classOf ht v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (true, Sum.inl ()))))))) := by
  rw [classOf_eq_headPredTrue_iff ht v true, mem_genericClassOf_iff]
  have hsucc : deBruijnSucc v true =
      (v.layer + 1, flipBit v.bits (flipIdxOf t v.layer)) := rfl
  constructor
  · intro heq
    rw [hsucc] at heq
    have hlayer : v.layer + 1 = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) := by
      have hh := congrArg DeBruijnVertex.layer heq; exact hh
    have hL : v.layer = lastLayer t := (layer_add_one_eq_zero_iff v.layer).mp hlayer
    have hflip : flipBit v.bits (flipIdxOf t (lastLayer t)) = headTarget t := by
      have hb : flipBit v.bits (flipIdxOf t v.layer) = headTarget t := by
        have hh := congrArg DeBruijnVertex.bits heq; exact hh
      rwa [hL] at hb
    have hself : v.bits (flipIdxOf t (lastLayer t)) = true := by
      have hh := congrFun hflip (flipIdxOf t (lastLayer t))
      rw [flipBit, Function.update_self, headTarget_flipIdxOf_lastLayer] at hh
      cases hv : v.bits (flipIdxOf t (lastLayer t)) <;> simp_all
    refine ⟨⟨hL, hself⟩, fun j hj => ?_⟩
    have hne : (⟨0 + j, by omega⟩ : Fin (t + 3)) ≠ flipIdxOf t (lastLayer t) := by
      simp only [ne_eq, Fin.ext_iff, flipIdxOf_lastLayer]
      omega
    have hh := congrFun hflip (⟨0 + j, by omega⟩ : Fin (t + 3))
    rw [flipBit, Function.update_of_ne hne] at hh
    rw [bitAt_eq_iff_bits_eq v.bits (headTarget t) (0 + j) (by omega)]
    exact hh
  · rintro ⟨⟨hL, hbit⟩, hagree⟩
    have hflip : flipBit v.bits (flipIdxOf t (lastLayer t)) = headTarget t := by
      funext p
      by_cases hp : (p : ℕ) = (flipIdxOf t (lastLayer t) : ℕ)
      · have hpe : p = flipIdxOf t (lastLayer t) := Fin.ext hp
        subst hpe
        rw [flipBit, Function.update_self, headTarget_flipIdxOf_lastLayer, hbit]; rfl
      · have hne : p ≠ flipIdxOf t (lastLayer t) := fun hc => hp (congrArg Fin.val hc)
        rw [flipBit, Function.update_of_ne hne]
        have hplt : (p : ℕ) < t + 2 := by
          have hpisLt := p.isLt
          rw [flipIdxOf_lastLayer] at hp
          omega
        exact bits_eq_of_bitAt_eq v.bits (headTarget t) p.val p.isLt (by simpa using hagree p.val hplt)
    have hL0 : lastLayer t + 1 = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) :=
      (layer_add_one_eq_zero_iff (lastLayer t)).mpr rfl
    rw [hsucc, hL, hflip, hL0]; rfl

/-- **`code1`'s class-constancy holds**: `codeFor` at the straight-edge successor
`deBruijnSucc v false` is class-constant. -/
theorem code1_class_const {t : ℕ} (ht : 1 ≤ t) {Color : Type} [Fintype Color]
    (q : Polynomial (ZMod 2)) [Fact (Irreducible q)] {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hcls : classOf ht v = classOf ht v') :
    codeFor q t hC hbits tag hOfBitsF (deBruijnSucc v false) =
      codeFor q t hC hbits tag hOfBitsF (deBruijnSucc v' false) := by
  funext c
  rw [codeFor_eq, codeFor_eq]
  by_cases hv : deBruijnSucc v false = headVertex t
  · have hXv := (deBruijnSucc_false_eq_headVertex_iff ht v).mp hv
    have hv' : deBruijnSucc v' false = headVertex t :=
     (deBruijnSucc_false_eq_headVertex_iff ht v').mpr (by rw [← hcls]; exact hXv)
    rw [ite_eq_left hv, ite_eq_left hv']
  · have hXv : classOf ht v ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (false, Sum.inl ())))))))  :=
      fun hc => hv ((deBruijnSucc_false_eq_headVertex_iff ht v).mpr hc)
    have hv' : deBruijnSucc v' false ≠ headVertex t := by
      intro hc
      exact hXv (by rw [hcls]; exact (deBruijnSucc_false_eq_headVertex_iff ht v').mp hc)
    rw [ite_eq_right hv, ite_eq_right hv']

/-- **`code2`'s class-constancy holds** — the flipped-edge counterpart of `code1_class_const`. -/
theorem code2_class_const {t : ℕ} (ht : 1 ≤ t) {Color : Type} [Fintype Color]
    (q : Polynomial (ZMod 2)) [Fact (Irreducible q)] {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hcls : classOf ht v = classOf ht v') :
    codeFor q t hC hbits tag hOfBitsF (deBruijnSucc v true) =
      codeFor q t hC hbits tag hOfBitsF (deBruijnSucc v' true) := by
  funext c
  rw [codeFor_eq, codeFor_eq]
  by_cases hv : deBruijnSucc v true = headVertex t
  · have hXv := (deBruijnSucc_true_eq_headVertex_iff ht v).mp hv
    have hv' : deBruijnSucc v' true = headVertex t :=
      (deBruijnSucc_true_eq_headVertex_iff ht v').mpr (by rw [← hcls]; exact hXv)
    rw [ite_eq_left hv, ite_eq_left hv']
  · have hXv : classOf ht v ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (true, Sum.inl ())))))))  :=
      fun hc => hv ((deBruijnSucc_true_eq_headVertex_iff ht v).mpr hc)
    have hv' : deBruijnSucc v' true ≠ headVertex t := by
      intro hc
      exact hXv (by rw [hcls]; exact (deBruijnSucc_true_eq_headVertex_iff ht v').mp hc)
    rw [ite_eq_right hv, ite_eq_right hv']

/-! ## Part D: the assembled circuit at the concrete codewords

`bundledConstraint_circuit_exists_of_localRule_classOf` takes three abstract pieces: `hEmbed`
(`uniVertexEmbed_injective`), `localRule`/`hlocalRule` (`vertexLocalRule` at `codeFor`,
class-constant by Parts A–C above via `vertexLocalRule_eq_of_data_eq`), and `factor`/`hFactorEval`
(`vertexFactor`/`hFactorEval_vertexFactor`, definitional). This section combines them. The
low-power submodule `H`, its basis, and the codeword-membership fact are existentially bound in the
conclusion rather than pinned to `lowPowerSubmodule`/`lowPowerBasis` literally: the only fact
about them the local rule needs is that `codeFor`'s values land in `H` (`codeFor_mem`), and leaving
them existential avoids spelling out the `hOfBits`/basis reconstruction in the statement. -/

open FixedAffineEmbedding

/-- **Transport of `LinearIndependent (ZMod 2) v` between two `Module (ZMod 2) A` structures.**
Companion to `span_mem_of_span_mem_diamond`, for the other place the
`Algebra (ZMod 2) (AdjoinRoot q)` diamond appears: `bundledConstraint_circuit_exists_of_localRule_
classOf` states its `hli` hypothesis relative to a *local* `ZMod.algebra (AdjoinRoot q) 2`
instance (`section SlotSpan`'s `instAlgebraSlotSpan`), while `lowPower_linearIndependent`
(`PCP.BGHSV05.CSP.LowPowerCarrier`) proves it relative to `AdjoinRoot q`'s own canonical
`Algebra` instance. These are different `Module (ZMod 2) (AdjoinRoot q)` structures, not defeq, and
asking the elaborator to unify one against the other directly makes `whnf` blow up. This lemma
compares them at the *value* level: for `ZMod 2`, every scalar is `0` or `1`, and `0 • x = 0`/
`1 • x = x` hold for *any* module structure, so the two instances' `Finsupp.linearCombination`
functions agree pointwise, and injectivity (`LinearIndependent`'s definition, `Iff.rfl`)
transfers. -/
theorem linearIndependent_diamond {A : Type*} [AddCommMonoid A]
    (inst1 inst2 : Module (ZMod 2) A) {ι : Type*} (v : ι → A)
    (hli : @LinearIndependent ι (ZMod 2) A v _ _ inst1) :
    @LinearIndependent ι (ZMod 2) A v _ _ inst2 := by
  have hfun : (⇑(@Finsupp.linearCombination ι A (ZMod 2) _ _ inst1 v) : (ι →₀ ZMod 2) → A) =
      (⇑(@Finsupp.linearCombination ι A (ZMod 2) _ _ inst2 v) : (ι →₀ ZMod 2) → A) := by
    funext a
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (a i) with h | h
    · rw [h, @Module.zero_smul (ZMod 2) A _ _ inst1, @Module.zero_smul (ZMod 2) A _ _ inst2]
    · rw [h, @one_smul (ZMod 2) A _ inst1.toMulAction, @one_smul (ZMod 2) A _ inst2.toMulAction]
  have hinj : Function.Injective
      (⇑(@Finsupp.linearCombination ι A (ZMod 2) _ _ inst2 v)) := by
    rw [← hfun]; exact hli
  exact hinj

/-- **The concrete local rule.** `vertexLocalRule` instantiated at the codewords `codeFor` (at `v`
and at its two de Bruijn successors) and at `l47Coloring Mach`'s `ok`/`guard` tables. It is a
top-level `def` rather than inline because, around the `Algebra (ZMod 2) (AdjoinRoot q)` diamond,
elaboration cost sits in the *signature*: a heavy application inside the stated type of
`bghsv2_bundledConstraint_circuit_exists` below is the pattern to avoid. -/
noncomputable def concreteLocalRule {Q : Type} [Fintype Q] (Mach : BHMachine Q) (t cBits : ℕ)
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)] [Fintype (AdjoinRoot q)]
    {carrierDim : ℕ} (H : Submodule (ZMod 2) (AdjoinRoot q))
    (hh : 0 < carrierDim) (bs : Module.Basis (Fin carrierDim) (ZMod 2) H)
    (hC : Fintype.card (l47Coloring Mach).Color ≤ 2 ^ cBits) (hbitsCarrier : cBits ≤ carrierDim)
    (tag : Fin carrierDim) (hOfBitsF : (Fin carrierDim → Bool) → AdjoinRoot q)
    (hmem : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : (l47Coloring Mach).Color),
      codeFor q t hC hbitsCarrier tag hOfBitsF v c ∈ H) :
    DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MvPolynomial (Fin 3) (AdjoinRoot q) :=
  vertexLocalRule H hh bs
    (codeFor q t hC hbitsCarrier tag hOfBitsF)
    (fun v => codeFor q t hC hbitsCarrier tag hOfBitsF (deBruijnSucc v false))
    (fun v => codeFor q t hC hbitsCarrier tag hOfBitsF (deBruijnSucc v true))
    hmem (fun v c => hmem (deBruijnSucc v false) c) (fun v c => hmem (deBruijnSucc v true) c)
    (fun v c0 c1 c2 => !((l47Coloring Mach).colorConstraint ((l47Coloring Mach).vType t v) c0 c1 c2))
    (fun v c0 => decide (¬ extraInputVertexOf t v) || decide ((l47Coloring Mach).extract c0 = none))

/-- **The bundled-constraint circuit at the concrete codewords.** Given `t ≥ 1`, a field/period
choice `choice : UnivariateFieldChoice t`, a carrier dimension `carrierDim` with `s + (t+3) + 1 ≤
carrierDim`, and a *fresh* monic irreducible `q` of degree at least `carrierDim` (large enough to
hold both the affine embedding and the color codewords; `choice.q` itself is too small, fixed at
degree `s + (t+3) + 1`), there is an arity-19 circuit computing
`UniColorConstraint.bundledConstraint` at the local rule `concreteLocalRule` (`vertexLocalRule`
instantiated at `codeFor`/`l47Coloring Mach`), with the stated size bound in terms of per-class
factor circuits, each of which also obeys a uniform size bound. -/
theorem bghsv2_bundledConstraint_circuit_exists
    {Q : Type} [Fintype Q] (Mach : BHMachine Q)
    {t carrierDim cBits : ℕ} (ht : 1 ≤ t) (choice : UnivariateFieldChoice t)
    (hcarrier : choice.s + (t + 3) + 1 ≤ carrierDim)
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)] [Fintype (AdjoinRoot q)]
    (hq : q.Monic) (hqdeg : choice.s + (t + 3) < q.natDegree) (hcarrierq : carrierDim ≤ q.natDegree)
    (hC : Fintype.card (l47Coloring Mach).Color ≤ 2 ^ cBits) (hbitsCarrier : cBits ≤ carrierDim)
    (tag : Fin carrierDim)
    -- `colorSet` is universally quantified, not chosen: the lemma
    -- `bundledConstraint_circuit_exists_of_localRule_classOf` takes it as an ordinary parameter.
    -- Binding it existentially would let the theorem speak about a *different* `bundledConstraint`
    -- than the caller's (and a small or empty `colorSet` would trivialize the
    -- `4 * colorSet.card + 1` term in the size bound).
    (colorSet : Finset (AdjoinRoot q)) :
    ∃ (H : Submodule (ZMod 2) (AdjoinRoot q)) (bs : Module.Basis (Fin carrierDim) (ZMod 2) H)
      (hOfBitsF : (Fin carrierDim → Bool) → AdjoinRoot q)
      (hmem : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : (l47Coloring Mach).Color),
        codeFor q t hC hbitsCarrier tag hOfBitsF v c ∈ H)
      -- `factor` is existential: it is the construction's own per-class circuit (`vertexFactor`,
      -- built from `concreteLocalRule` via `allowedCircuitOf`); `hFactorEval` pins its evaluation.
      (factor : Fin (Fintype.card (CombinedIdx t)) → AlgCircuit (AdjoinRoot q) 19)
      (C : AlgCircuit (AdjoinRoot q) 19),
      C.size ≤
        (Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) => (factor i).size +
              (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) +
        ((Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) =>
              1 + (7 * mFin ht i + 4 * (dFin carrierDim ht i) ^ 2 + 4 * (dFin carrierDim ht i) + 2) + 1))
          + Fintype.card (CombinedIdx t) + 1) + (4 * colorSet.card + 1) + 1) + 1 ∧
      -- A uniform per-class size bound (`vertexFactor_size_le`), which lets
      -- `bghsv2_bundledConstraint_circuit_exists_numeric` below replace the `(factor i).size` term
      -- above by a closed polynomial in `t`/`carrierDim`.
      (∀ i, (factor i).size ≤
        4 * ((Fintype.card (l47Coloring Mach).Color) ^ 3 * (9 * carrierDim + 11) + 1) +
          3 * carrierDim * (9 * carrierDim + 2)) ∧
      ∀ z : Fin 19 → AdjoinRoot q, C.eval z =
        MvPolynomial.eval z
          (UniColorConstraint.bundledConstraint
            (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (fun v => vertexEmbed (s := choice.s) (frame := concreteFrame ((t + 3) ^ 2)) choice.S q v)
            ((AdjoinRoot.root q) ^ (carrierDim - 1))
            (fun v => neighborIndexOf t choice.S v false)
            (fun v => neighborIndexOf t choice.S v true)
            (concreteLocalRule Mach t cBits H (by omega) bs hC hbitsCarrier tag hOfBitsF hmem)
            colorSet) := by
  classical
  have hh : 0 < carrierDim := by omega
  set H : Submodule (ZMod 2) (AdjoinRoot q) := lowPowerSubmodule q carrierDim with hHdef
  set bs : Module.Basis (Fin carrierDim) (ZMod 2) H := lowPowerBasis hq carrierDim hcarrierq with hbsdef
  have hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val) :=
    lowPower_linearIndependent hq hcarrierq
  have : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  -- The `Algebra (ZMod 2) (AdjoinRoot q)` diamond:
  -- `bundledConstraint_circuit_exists_of_localRule_classOf`'s `hli` hypothesis is stated relative
  -- to `section SlotSpan`'s local `ZMod.algebra (AdjoinRoot q) 2` instance, not the canonical one
  -- `lowPower_linearIndependent` uses; `linearIndependent_diamond` converts between them at the
  -- value level (never comparing the two `Module` instances themselves).
  have hli2 :
      @LinearIndependent (Fin carrierDim) (ZMod 2) (AdjoinRoot q)
        (fun i => (AdjoinRoot.root q) ^ i.val) _ _
        (@Algebra.toModule (ZMod 2) (AdjoinRoot q) _ _ (ZMod.algebra (AdjoinRoot q) 2)) :=
    linearIndependent_diamond (inferInstance : Module (ZMod 2) (AdjoinRoot q))
      (@Algebra.toModule (ZMod 2) (AdjoinRoot q) _ _ (ZMod.algebra (AdjoinRoot q) 2))
      (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val) hli
  set hOfBitsF : (Fin carrierDim → Bool) → AdjoinRoot q :=
    fun b => (hOfBits bs b : AdjoinRoot q) with hOfBitsFdef
  have hOfBitsF_mem : ∀ b, hOfBitsF b ∈ H := fun b => (hOfBits bs b).2
  have hmem : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : (l47Coloring Mach).Color),
      codeFor q t hC hbitsCarrier tag hOfBitsF v c ∈ H :=
    fun v c => codeFor_mem q t hC hbitsCarrier tag hOfBitsF H hOfBitsF_mem v c
  set code0 : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → (l47Coloring Mach).Color → AdjoinRoot q :=
    codeFor q t hC hbitsCarrier tag hOfBitsF with hcode0def
  set code1 : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → (l47Coloring Mach).Color → AdjoinRoot q :=
    fun v => codeFor q t hC hbitsCarrier tag hOfBitsF (deBruijnSucc v false) with hcode1def
  set code2 : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → (l47Coloring Mach).Color → AdjoinRoot q :=
    fun v => codeFor q t hC hbitsCarrier tag hOfBitsF (deBruijnSucc v true) with hcode2def
  set ok : DeBruijnVertex (t + 3) ((t + 3) ^ 2) →
      (l47Coloring Mach).Color → (l47Coloring Mach).Color → (l47Coloring Mach).Color → Bool :=
    fun v c0 c1 c2 => !((l47Coloring Mach).colorConstraint ((l47Coloring Mach).vType t v) c0 c1 c2)
    with hokdef
  set guard : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → (l47Coloring Mach).Color → Bool :=
    fun v c0 => decide (¬ extraInputVertexOf t v) || decide ((l47Coloring Mach).extract c0 = none)
    with hguarddef
  have mem0 : ∀ v c, code0 v c ∈ H := hmem
  have mem1 : ∀ v c, code1 v c ∈ H := fun v c => hmem (deBruijnSucc v false) c
  have mem2 : ∀ v c, code2 v c ∈ H := fun v c => hmem (deBruijnSucc v true) c
  have hlocalRule : ∀ v v', classOf ht v = classOf ht v' →
      vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard v =
        vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard v' := by
    intro v v' hcls
    exact vertexLocalRule_eq_of_data_eq H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard v v'
      (codeFor_class_const ht q hC hbitsCarrier tag hOfBitsF v v' hcls)
      (code1_class_const ht q hC hbitsCarrier tag hOfBitsF v v' hcls)
      (code2_class_const ht q hC hbitsCarrier tag hOfBitsF v v' hcls)
      (ok_class_const Mach ht v v' hcls) (guard_class_const Mach ht v v' hcls)
  set selectorZero : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → Fin 16 :=
    fun v => neighborIndexOf t choice.S v false with hselZerodef
  set selectorOne : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → Fin 16 :=
    fun v => neighborIndexOf t choice.S v true with hselOnedef
  set factor : Fin (Fintype.card (CombinedIdx t)) → AlgCircuit (AdjoinRoot q) 19 :=
    vertexFactor H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard selectorZero selectorOne repFin
    with hfactordef
  have hFactorEval : ∀ i (z : Fin 19 → AdjoinRoot q), (factor i).eval z = MvPolynomial.eval z
      (MvPolynomial.rename (UniColorConstraint.localQueryMap selectorZero selectorOne (repFin i))
        (vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard (repFin i))) :=
    hFactorEval_vertexFactor H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard
      selectorZero selectorOne repFin
  have hFactorSize : ∀ i, (factor i).size ≤
      4 * ((Fintype.card (l47Coloring Mach).Color) ^ 3 * (9 * carrierDim + 11) + 1) +
        3 * carrierDim * (9 * carrierDim + 2) := fun i =>
    vertexFactor_size_le H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard
      selectorZero selectorOne repFin i
  have hlbound : (t + 3) ^ 2 < 2 ^ choice.s - 1 := by
    have h := choice.hlbound
    rwa [choice.hk] at h
  have hs0 : 0 < choice.s := by have := choice.hs; omega
  have hEmbed : Function.Injective (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
      vertexEmbed (s := choice.s) (frame := concreteFrame ((t + 3) ^ 2)) choice.S q v) :=
    uniVertexEmbed_injective choice.hprimitive choice.hs hq hqdeg hlbound
  have hζ : (AdjoinRoot.root q) ^ (carrierDim - 1) ∈ lowPowerSubmodule q carrierDim :=
    root_pow_mem_lowPower (by omega)
  obtain ⟨C, hCsize, hCeval⟩ :=
    bundledConstraint_circuit_exists_of_localRule_classOf ht hcarrier hli2 choice.hS choice.hSdeg hs0
      ((AdjoinRoot.root q) ^ (carrierDim - 1)) hζ hEmbed
      (vertexLocalRule H hh bs code0 code1 code2 mem0 mem1 mem2 ok guard) hlocalRule
      colorSet factor hFactorEval
  exact ⟨H, bs, hOfBitsF, hmem, factor, C, hCsize, hFactorSize, hCeval⟩

/-- **The numeric corollary.** Same statement as `bghsv2_bundledConstraint_circuit_exists`, with
the `factor`-relative term in the size bound replaced via `vertexFactor_size_le`'s uniform per-class
bound (`hFactorSize`), so the bound is an explicit polynomial in `t`/`carrierDim`/
`Fintype.card Color`/`colorSet.card` with no `factor` in it. -/
theorem bghsv2_bundledConstraint_circuit_exists_numeric
    {Q : Type} [Fintype Q] (Mach : BHMachine Q)
    {t carrierDim cBits : ℕ} (ht : 1 ≤ t) (choice : UnivariateFieldChoice t)
    (hcarrier : choice.s + (t + 3) + 1 ≤ carrierDim)
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)] [Fintype (AdjoinRoot q)]
    (hq : q.Monic) (hqdeg : choice.s + (t + 3) < q.natDegree) (hcarrierq : carrierDim ≤ q.natDegree)
    (hC : Fintype.card (l47Coloring Mach).Color ≤ 2 ^ cBits) (hbitsCarrier : cBits ≤ carrierDim)
    (tag : Fin carrierDim) (colorSet : Finset (AdjoinRoot q)) :
    ∃ (H : Submodule (ZMod 2) (AdjoinRoot q)) (bs : Module.Basis (Fin carrierDim) (ZMod 2) H)
      (hOfBitsF : (Fin carrierDim → Bool) → AdjoinRoot q)
      (hmem : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : (l47Coloring Mach).Color),
        codeFor q t hC hbitsCarrier tag hOfBitsF v c ∈ H)
      (C : AlgCircuit (AdjoinRoot q) 19),
      C.size ≤
        (Fintype.card (CombinedIdx t) *
            (Finset.univ.sup (fun i : Fin (Fintype.card (CombinedIdx t)) =>
              (4 * ((Fintype.card (l47Coloring Mach).Color) ^ 3 * (9 * carrierDim + 11) + 1) +
                  3 * carrierDim * (9 * carrierDim + 2)) +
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
            (fun v => vertexEmbed (s := choice.s) (frame := concreteFrame ((t + 3) ^ 2)) choice.S q v)
            ((AdjoinRoot.root q) ^ (carrierDim - 1))
            (fun v => neighborIndexOf t choice.S v false)
            (fun v => neighborIndexOf t choice.S v true)
            (concreteLocalRule Mach t cBits H (by omega) bs hC hbitsCarrier tag hOfBitsF hmem)
            colorSet) := by
  obtain ⟨H, bs, hOfBitsF, hmem, factor, C, hCsize, hFactorSize, hCeval⟩ :=
    bghsv2_bundledConstraint_circuit_exists Mach ht choice hcarrier hq hqdeg hcarrierq hC
      hbitsCarrier tag colorSet
  refine ⟨H, bs, hOfBitsF, hmem, C, hCsize.trans ?_, hCeval⟩
  gcongr with i _
  exact hFactorSize i

end
end BundledPartition
end
end PCP.BGHSV05
