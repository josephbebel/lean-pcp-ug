import PCP.BGHSV05.Coloring.DeBruijnGraph
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-!
# An affine embedding of the extended de Bruijn graph

The extended de Bruijn graph of Definition 4.1 has vertices `(layer, word)`, and its two edges
advance the layer while optionally toggling one word bit.  This file constructs the elementary
affine embedding used in §6.1: use disjoint binary coordinates for the word and for the layer
name.  Every edge is then translation by a fixed field element (`affineNeighbor_covariance`), and
the map is injective as soon as the field has enough binary coordinates
(`vertexEmbed_injective`).

This is the structural part of the step following Ben-Sasson–Sudan [BS05]. It does not depend on
the choice of the field `GF(2^f)` or on the low-degree arithmetization of the constraints.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace ExtendedAffineEmbedding

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The `GF(2)` coefficient represented by a Boolean bit. -/
def boolCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem boolCoeff_false : boolCoeff false = 0 := by rfl

@[simp] theorem boolCoeff_true : boolCoeff true = 1 := by rfl

theorem boolCoeff_injective : Function.Injective boolCoeff := by
  intro a b
  cases a <;> cases b <;> simp

/-- The `GF(2)` coefficient vector of a Boolean word. -/
def boolCoeffs {n : ℕ} (w : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => boolCoeff (w i)

/-- The field element with coordinates `c` in the `GF(2)`-basis `b`. -/
def coeffEmbed {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (c : Fin f → ZMod 2) : F := b.equivFun.symm c

@[simp] theorem equivFun_coeffEmbed {f : ℕ}
    (b : Module.Basis (Fin f) (ZMod 2) F) (c : Fin f → ZMod 2) :
    b.equivFun (coeffEmbed b c) = c := by
  change b.equivFun (b.equivFun.symm c) = c
  exact b.equivFun.apply_symm_apply c

theorem coeffEmbed_add {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (c d : Fin f → ZMod 2) :
    coeffEmbed b (c + d) = coeffEmbed b c + coeffEmbed b d := by
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm (c + d)) =
    b.equivFun (b.equivFun.symm c + b.equivFun.symm d)
  simp only [map_add, b.equivFun.apply_symm_apply]

theorem coeffEmbed_single {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin f) : coeffEmbed b (Pi.single i (1 : ZMod 2)) = b i := by
  apply b.equivFun.injective
  simp [coeffEmbed, Module.Basis.equivFun_apply]

theorem boolCoeffs_flip_add {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    boolCoeffs (Function.update w i (!w i)) =
      boolCoeffs w + Pi.single i (1 : ZMod 2) := by
  funext j
  by_cases hji : j = i
  · subst j
    cases hw : w i with
    | false =>
        simp [boolCoeffs, boolCoeff, hw]
    | true =>
        simp [boolCoeffs, boolCoeff, hw]
        decide
  · simp [boolCoeffs, hji]

theorem coeffEmbed_flip {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (w : Fin f → Bool) (i : Fin f) :
    coeffEmbed b (boolCoeffs (Function.update w i (!w i))) =
      coeffEmbed b (boolCoeffs w) + b i := by
  rw [boolCoeffs_flip_add, coeffEmbed_add, coeffEmbed_single]

/-- Join word coordinates and layer coordinates into one basis-coordinate vector. -/
def joinedCoeffs {k r : ℕ} (w : Fin k → Bool) (layer : Fin r → Bool) :
    Fin (k + r) → ZMod 2 :=
  Fin.append (boolCoeffs w) (boolCoeffs layer)

/-- The first `r` binary digits of the natural number `i`. -/
def layerBits {r : ℕ} (i : ℕ) : Fin r → Bool :=
  fun j => i.testBit j.val

/-- The successor layer `i + 1 mod l`. -/
def nextLayer {l : ℕ} [NeZero l] (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne l))⟩

@[simp] theorem nextLayer_val {l : ℕ} [NeZero l] (i : Fin l) :
    (nextLayer i).val = (i.val + 1) % l := by rfl

/-- The embedding of a de Bruijn vertex `(layer, word)` into `F`: the word bits are the first `k`
`b`-coordinates and the binary digits of the layer the last `r`. -/
def vertexEmbed {k r l : ℕ} [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F)
    (v : Fin l × (Fin k → Bool)) : F :=
  coeffEmbed b (joinedCoeffs v.2 (layerBits (r := r) v.1.val))

/-- The field element encoding layer `i` alone (zero word coordinates). -/
def layerOffset {k r l : ℕ} [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F) (i : Fin l) : F :=
  coeffEmbed b (joinedCoeffs (fun _ => false) (layerBits (r := r) i.val))

/-- The affine map realizing the edge `branch` out of layer `i`: translation by the change of layer
encoding, plus the basis vector of the toggled word bit when `branch = true`. -/
def affineNeighbor {k r l : ℕ} [NeZero k] [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F)
    (i : Fin l) (branch : Bool) (x : F) : F :=
  x + (layerOffset b (nextLayer i) + layerOffset b i) +
    (if branch then b (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) else 0)

private theorem joinedCoeffs_layer_transport {k r : ℕ}
    (w : Fin k → Bool) (i j : ℕ) :
    joinedCoeffs w (layerBits (r := r) i) +
        joinedCoeffs (fun _ => false) (layerBits (r := r) i) +
        joinedCoeffs (fun _ => false) (layerBits (r := r) j) =
      joinedCoeffs w (layerBits (r := r) j) := by
  funext q
  induction q using Fin.addCases with
  | left q =>
      simp only [joinedCoeffs, Fin.append_left, Pi.add_apply, boolCoeffs]
      cases h : w q <;> simp [boolCoeff]
  | right q =>
      simp only [joinedCoeffs, Fin.append_right, Pi.add_apply, boolCoeffs]
      cases h : (layerBits i) q <;> cases h' : (layerBits j) q <;>
        simp [boolCoeff] <;> decide

private theorem joinedCoeffs_word_flip {k r : ℕ}
    (w : Fin k → Bool) (layer : Fin r → Bool) (q : Fin k) :
    joinedCoeffs (Function.update w q (!w q)) layer =
      joinedCoeffs w layer + Pi.single (Fin.castAdd r q) (1 : ZMod 2) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
      simp only [joinedCoeffs, Fin.append_left, Pi.add_apply, boolCoeffs]
      by_cases h : j = q
      · subst j
        cases hw : w q with
        | false =>
            simp [boolCoeff]
        | true =>
            simp [boolCoeff]
            decide
      · simp [h]
  | right j =>
      simp only [joinedCoeffs, Fin.append_right, Pi.add_apply, boolCoeffs]
      have hne : Fin.castAdd r q ≠ Fin.natAdd k j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [hne]

private theorem layerBits_injective {r l : ℕ} (hl : l ≤ 2 ^ r) :
    Function.Injective (fun i : Fin l => layerBits (r := r) i.val) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < r
  · exact congrFun hij ⟨q, hq⟩
  · have hpow : 2 ^ r ≤ 2 ^ q :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_gt hq)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.isLt (hl.trans hpow)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j.isLt (hl.trans hpow))]

/-- `vertexEmbed` is injective when the `r` layer coordinates can name all `l` layers. -/
theorem vertexEmbed_injective {k r l : ℕ} [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F) (hl : l ≤ 2 ^ r) :
    Function.Injective (vertexEmbed (F := F) b (k := k) (r := r) (l := l)) := by
  intro u v huv
  have hcoeff := congrArg b.equivFun huv
  simp only [vertexEmbed, equivFun_coeffEmbed] at hcoeff
  have hword : u.2 = v.2 := by
    funext q
    apply boolCoeff_injective
    have hq := congrFun hcoeff (Fin.castAdd r q)
    simpa [joinedCoeffs, boolCoeffs] using hq
  have hlayer : u.1 = v.1 := layerBits_injective hl (by
    funext q
    apply boolCoeff_injective
    have hq := congrFun hcoeff (Fin.natAdd k q)
    simpa [joinedCoeffs, boolCoeffs] using hq)
  exact Prod.ext hlayer hword

theorem affineNeighbor_covariance_zero {k r l : ℕ} [NeZero k] [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F)
    (i : Fin l) (w : Fin k → Bool) :
    affineNeighbor b i false (vertexEmbed b (i, w)) =
      vertexEmbed b (nextLayer i, w) := by
  unfold affineNeighbor layerOffset vertexEmbed
  rw [show coeffEmbed b (joinedCoeffs w (layerBits i.val)) +
        (coeffEmbed b (joinedCoeffs (fun _ => false) (layerBits (nextLayer i).val)) +
          coeffEmbed b (joinedCoeffs (fun _ => false) (layerBits i.val))) =
      coeffEmbed b (joinedCoeffs w (layerBits (nextLayer i).val)) by
    rw [← coeffEmbed_add, ← coeffEmbed_add]
    simpa [add_assoc, add_left_comm, add_comm] using
      congrArg (coeffEmbed b)
        (joinedCoeffs_layer_transport w i.val (nextLayer i).val)]
  simp

theorem affineNeighbor_covariance_one {k r l : ℕ} [NeZero k] [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F)
    (i : Fin l) (w : Fin k → Bool) :
    affineNeighbor b i true (vertexEmbed b (i, w)) =
      vertexEmbed (b := b) (nextLayer i, flipBit w (deBruijnFlipIndex (k := k) i)) := by
  unfold affineNeighbor layerOffset vertexEmbed
  change coeffEmbed b (joinedCoeffs w (layerBits (r := r) i.val)) +
        (coeffEmbed b (joinedCoeffs (fun _ => false)
          (layerBits (r := r) (nextLayer i).val)) +
          coeffEmbed b (joinedCoeffs (fun _ => false)
            (layerBits (r := r) i.val))) +
        b (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) =
      coeffEmbed b (joinedCoeffs (flipBit w (deBruijnFlipIndex (k := k) i))
        (layerBits (r := r) (nextLayer i).val))
  have htransport :
      joinedCoeffs w (layerBits (r := r) i.val) +
          (joinedCoeffs (fun _ => false)
            (layerBits (r := r) (nextLayer i).val) +
            joinedCoeffs (fun _ => false) (layerBits (r := r) i.val)) =
        joinedCoeffs w (layerBits (r := r) (nextLayer i).val) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      joinedCoeffs_layer_transport w i.val (nextLayer i).val
  have hflip :
      joinedCoeffs (flipBit w (deBruijnFlipIndex (k := k) i))
          (layerBits (r := r) (nextLayer i).val) =
        joinedCoeffs w (layerBits (r := r) (nextLayer i).val) +
          Pi.single (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) (1 : ZMod 2) :=
    joinedCoeffs_word_flip w (layerBits (r := r) (nextLayer i).val)
      (deBruijnFlipIndex (k := k) i)
  calc
    coeffEmbed b (joinedCoeffs w (layerBits (r := r) i.val)) +
          (coeffEmbed b (joinedCoeffs (fun _ => false)
            (layerBits (r := r) (nextLayer i).val)) +
            coeffEmbed b (joinedCoeffs (fun _ => false)
              (layerBits (r := r) i.val))) +
        b (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) =
      coeffEmbed b
          (joinedCoeffs w (layerBits (r := r) i.val) +
            (joinedCoeffs (fun _ => false)
              (layerBits (r := r) (nextLayer i).val) +
              joinedCoeffs (fun _ => false) (layerBits (r := r) i.val))) +
        b (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) := by
          symm
          rw [coeffEmbed_add, coeffEmbed_add]
    _ = coeffEmbed b (joinedCoeffs w (layerBits (r := r) (nextLayer i).val)) +
        b (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) := by
          rw [htransport]
    _ = coeffEmbed b
          (joinedCoeffs w (layerBits (r := r) (nextLayer i).val) +
            Pi.single (Fin.castAdd r (deBruijnFlipIndex (k := k) i)) (1 : ZMod 2)) := by
          rw [coeffEmbed_add, coeffEmbed_single]
    _ = coeffEmbed b
          (joinedCoeffs (flipBit w (deBruijnFlipIndex (k := k) i))
            (layerBits (r := r) (nextLayer i).val)) := by
          rw [hflip]

/-- Each edge map of the extended de Bruijn graph becomes the translation `affineNeighbor` under
`vertexEmbed`: `vertexEmbed` intertwines `deBruijnSucc · branch` with
`affineNeighbor b i branch`. -/

theorem affineNeighbor_covariance {k r l : ℕ} [NeZero k] [NeZero l]
    (b : Module.Basis (Fin (k + r)) (ZMod 2) F)
    (i : Fin l) (w : Fin k → Bool) (branch : Bool) :
    affineNeighbor b i branch (vertexEmbed b (i, w)) =
      vertexEmbed b (deBruijnSucc (k := k) (l := l) (i, w) branch) := by
  have hnext : (i : Fin l) + 1 = nextLayer i := by
    apply Fin.ext
    simp [nextLayer, Fin.val_add]
  cases branch
  · simpa [deBruijnSucc, DeBruijnVertex.layer, DeBruijnVertex.bits, hnext] using
      affineNeighbor_covariance_zero b i w
  · simpa [deBruijnSucc, DeBruijnVertex.layer, DeBruijnVertex.bits, hnext] using
      affineNeighbor_covariance_one b i w

end ExtendedAffineEmbedding

end
end
end PCP.BGHSV05
