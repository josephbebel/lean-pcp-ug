import Codes.Spielman.RecursiveDistance

/-!
# A fixed-length binary error-correcting code family (Spielman's Theorem 19)

`BinaryECCFamily` is a binary code family of constant rate and constant relative distance whose
encoders are explicit shared circuits of linear size. It is used by the binary robust-soundness
reductions of `PCP.BGHSV04` (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*) and, after padding and repetition, by
`PCP.BGHSV05` (the same authors, *Short PCPs verifiable in polylogarithmic time*). It has no
decoder: the original oracle is retained alongside the encoded oracle, as
in §8.3 of the robust-PCPP paper.

The family is inhabited by Spielman's recursive construction (Theorem 19 of *Linear-time
encodable and decodable error-correcting codes*), extended from the message widths `n₀ · 2^k` of
the recursion to all message widths by zero-padding (`exists_binaryECCFamily`). The finite
Tanner encoder used by the recursion is in `Codes.Spielman.Basic`.
-/

namespace Codes.Spielman

open PCP.RobustLTC
open PCP.DinurReingold.CodeAssembly
open SharedBinaryEncoderCircuit

noncomputable section

/-- A fixed-length binary ECC family with the properties used by `PCP.BGHSV04`: for every message
width `a` an encoder `Fin a → Bool` to `Fin (blockLength a) → Bool` with
`rate * a ≤ blockLength a ≤ expansion * a`, computed by an explicit shared circuit
(`circuit_eval`) with at most `circuitExpansion * a` gates, and relative distance at least
`distance > 0` between the encodings of distinct messages. There is no decoding field. -/
structure BinaryECCFamily where
  /-- The output length for messages of width `a`. -/
  blockLength : ℕ → ℕ
  /-- A positive constant bounding the block length from below: `rate * a ≤ blockLength a`. -/
  rate : ℕ
  rate_pos : 0 < rate
  /-- The block length is at least `rate` times the message width. -/
  rate_mul_le_blockLength : ∀ a, rate * a ≤ blockLength a
  /-- A fixed constant bounding output length by input length. -/
  expansion : ℕ
  expansion_pos : 0 < expansion
  blockLength_le : ∀ a, blockLength a ≤ expansion * a
  /-- The encoder. -/
  encode : ∀ a, (Fin a → Bool) → (Fin (blockLength a) → Bool)
  /-- An explicit shared fan-in-two circuit for the whole encoded word. -/
  circuit : ∀ a, SharedBinaryEncoderCircuit a (blockLength a)
  /-- The circuit denotation is exactly the encoder. -/
  circuit_eval : ∀ a x, (circuit a).evalOutputs x = encode a x
  /-- A fixed positive relative-distance lower bound. -/
  distance : ℝ
  distance_pos : 0 < distance
  minRelativeDistance : ∀ a (x y : Fin a → Bool), x ≠ y →
    distance ≤ relativeDistance (encode a x) (encode a y)
  /-- The encoder circuit has linear total gate count. -/
  circuitExpansion : ℕ
  circuitExpansion_pos : 0 < circuitExpansion
  circuit_size_le : ∀ a, (circuit a).size ≤ circuitExpansion * a

namespace BinaryECCFamily

variable (E : BinaryECCFamily)

@[simp] theorem circuit_eval_apply (a : ℕ) (x : Fin a → Bool) (j : Fin (E.blockLength a)) :
    (E.circuit a).evalOutputs x j = E.encode a x j := by
  exact congrFun (E.circuit_eval a x) j

theorem encode_injective (a : ℕ) : Function.Injective (E.encode a) := by
  intro x y hxy
  by_contra hxy'
  have hdist := E.minRelativeDistance a x y hxy'
  rw [hxy] at hdist
  simp [relativeDistance] at hdist
  linarith [E.distance_pos]

theorem output_length_le (a : ℕ) : E.blockLength a ≤ E.expansion * a :=
  E.blockLength_le a

theorem circuit_size_bound (a : ℕ) : (E.circuit a).size ≤ E.circuitExpansion * a :=
  E.circuit_size_le a

end BinaryECCFamily

/-! ## All message lengths

The recursive code has message widths `n₀ * 2^k`. For a message width `a > 0` the family below
uses level `k = log₂ a + 1`, the least `k` with `a < 2^k`, so that `a ≤ n₀ * 2^k ≤ 2 n₀ a`
(`spielman_message_bounds`), and zero-extends the input to width `n₀ * 2^k`. The extension is a
wire circuit, so it does not affect the linear circuit bound or the distance argument.
-/

/-- The recursion level `⌊log₂ a⌋ + 1` used for message width `a > 0` (and `0` for `a = 0`). -/
def spielmanLevel (a : ℕ) : ℕ :=
  if a = 0 then 0 else Nat.log2 a + 1

theorem spielman_blockLength_eq_four_message (n₀ k : ℕ) :
    blockLength n₀ k = 4 * messageLength n₀ k := by
  rw [blockLength_eq_messageLength_succ_succ]
  rw [messageLength_succ n₀ (k + 1), messageLength_succ n₀ k]
  ring

theorem spielman_message_bounds (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) :
    a ≤ messageLength D.n₀ (Nat.log2 a + 1) ∧
      messageLength D.n₀ (Nat.log2 a + 1) ≤ 2 * D.n₀ * a := by
  have hpow_lower : a ≤ 2 ^ (Nat.log2 a + 1) :=
    Nat.le_of_lt Nat.lt_log2_self
  have hn₀ : 1 ≤ D.n₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt D.n₀_pos)
  have hpow_upper : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (Nat.ne_of_gt ha)
  constructor
  · simp only [messageLength]
    calc
      a ≤ 1 * 2 ^ (Nat.log2 a + 1) := by simpa
      _ ≤ D.n₀ * 2 ^ (Nat.log2 a + 1) :=
        Nat.mul_le_mul_right _ hn₀
  · simp only [messageLength]
    rw [pow_succ]
    have hmul : 2 ^ Nat.log2 a * 2 ≤ a * 2 :=
      Nat.mul_le_mul_right 2 hpow_upper
    have hmul' := Nat.mul_le_mul_left D.n₀ hmul
    calc
      D.n₀ * (2 ^ Nat.log2 a * 2) ≤ D.n₀ * (a * 2) := hmul'
      _ = 2 * D.n₀ * a := by ring

theorem spielman_zeroExtendWord_injective
    {a N : ℕ} (hpad : a ≤ N) :
    Function.Injective (zeroExtendWord : (Fin a → Bool) → (Fin N → Bool)) := by
  intro x y hxy
  funext i
  let j : Fin N := Fin.cast (Nat.add_sub_of_le hpad) (Fin.castAdd (N - a) i)
  have hx : zeroExtendWord x j = x i := by
    rw [← zeroExtendCircuit_evalOutputs hpad x j]
    exact zeroExtendCircuit_evalOutputs_left hpad x i
  have hy : zeroExtendWord y j = y i := by
    rw [← zeroExtendCircuit_evalOutputs hpad y j]
    exact zeroExtendCircuit_evalOutputs_left hpad y i
  have h := congrFun hxy j
  rw [hx, hy] at h
  exact h

/-- The block length of the padded Spielman code at message width `a`: the block length of the
recursive code at level `log₂ a + 1`, and `0` for `a = 0`. -/
noncomputable def spielmanBlockLength (D : StrongRecursiveData) (a : ℕ) : ℕ :=
  if a = 0 then 0 else blockLength D.n₀ (Nat.log2 a + 1)

/-- The encoder circuit at message width `a`: zero-extension to width `n₀ · 2^{log₂ a + 1}`
followed by the recursive encoder circuit at that level (the empty circuit for `a = 0`). -/
noncomputable def spielmanCircuit (D : StrongRecursiveData) (a : ℕ) :
    SharedBinaryEncoderCircuit a (spielmanBlockLength D a) :=
  dite (a = 0)
    (fun ha => ha.symm ▸ castOutputs (by simp [spielmanBlockLength])
      (wireCircuit (Fin.elim0) : SharedBinaryEncoderCircuit 0 0))
    (fun ha =>
      let hbounds := spielman_message_bounds D (Nat.pos_of_ne_zero ha)
      let hpad : a ≤ messageLength D.n₀ (Nat.log2 a + 1) := hbounds.1
      castOutputs (by simp [spielmanBlockLength, ha])
        (compose (zeroExtendCircuit hpad)
          (recursiveCircuit D.encoderData (Nat.log2 a + 1))))

/-- The padded Spielman encoder at message width `a`, defined as the function computed by
`spielmanCircuit D a`. -/
noncomputable def spielmanEncode (D : StrongRecursiveData) (a : ℕ)
    (x : Fin a → Bool) : Fin (spielmanBlockLength D a) → Bool :=
  (spielmanCircuit D a).evalOutputs x

theorem spielmanEncode_eq_recursive
    (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) (x : Fin a → Bool) :
    spielmanEncode D a x =
      fun j =>
        recursiveCodeword D (Nat.log2 a + 1)
          (zeroExtendWord x)
          (Fin.cast (show spielmanBlockLength D a =
            blockLength D.n₀ (Nat.log2 a + 1) by
              simp [spielmanBlockLength, Nat.ne_of_gt ha]) j) := by
  classical
  unfold spielmanEncode spielmanCircuit
  simp only [dite_eq_right (Nat.ne_of_gt ha), castOutputs_evalOutputs]
  rw [compose_evalOutputs]
  have hzero :
      (zeroExtendCircuit (spielman_message_bounds D ha).1).evalOutputs x =
        zeroExtendWord x := by
    funext j
    exact zeroExtendCircuit_evalOutputs _ _ _
  rw [hzero]
  simp [recursiveCodeword]

theorem spielmanBlockLength_zero (D : StrongRecursiveData) :
    spielmanBlockLength D 0 = 0 := by
  simp [spielmanBlockLength]

theorem spielmanBlockLength_pos
    (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) :
    0 < spielmanBlockLength D a := by
  rw [show spielmanBlockLength D a = blockLength D.n₀ (Nat.log2 a + 1) by
    simp [spielmanBlockLength, Nat.ne_of_gt ha]]
  exact blockLength_pos D.n₀_pos _

theorem spielmanBlockLength_lower
    (D : StrongRecursiveData) (a : ℕ) :
    a ≤ spielmanBlockLength D a := by
  by_cases ha : a = 0
  · simp [ha, spielmanBlockLength]
  · have hbounds := spielman_message_bounds D (Nat.pos_of_ne_zero ha)
    rw [show spielmanBlockLength D a =
        blockLength D.n₀ (Nat.log2 a + 1) by
      simp [spielmanBlockLength, ha]]
    rw [spielman_blockLength_eq_four_message]
    exact hbounds.1.trans (by omega)

theorem spielmanBlockLength_upper
    (D : StrongRecursiveData) (a : ℕ) :
    spielmanBlockLength D a ≤ (8 * D.n₀) * a := by
  by_cases ha : a = 0
  · simp [ha, spielmanBlockLength]
  · have hbounds := spielman_message_bounds D (Nat.pos_of_ne_zero ha)
    rw [show spielmanBlockLength D a =
        blockLength D.n₀ (Nat.log2 a + 1) by
      simp [spielmanBlockLength, ha]]
    rw [spielman_blockLength_eq_four_message]
    nlinarith [hbounds.2]

theorem spielmanCircuit_size_le
    (D : StrongRecursiveData) (a : ℕ) :
    (spielmanCircuit D a).size ≤ (6 * D.supply.circuit.size * D.n₀ + 1) * a := by
  by_cases ha : a = 0
  · subst a
    simp only [spielmanCircuit]
    change (castOutputs (show 0 = spielmanBlockLength D 0 by
      simp [spielmanBlockLength]) (wireCircuit (Fin.elim0))).size ≤ _
    rw [castOutputs_size, wireCircuit_size]
    exact Nat.zero_le _
  · have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hbounds := spielman_message_bounds D ha'
    have hsize : (spielmanCircuit D a).size =
        (recursiveCircuit D.encoderData (Nat.log2 a + 1)).size := by
      simp only [spielmanCircuit, dite_eq_right ha]
      rw [castOutputs_size, compose_size, zeroExtendCircuit_size, Nat.zero_add]
    rw [hsize]
    have hrec := recursiveCircuit_size_le D (Nat.log2 a + 1)
    have hscaled := Nat.mul_le_mul_left
      (3 * D.supply.circuit.size) hbounds.2
    calc
      (recursiveCircuit D.encoderData (Nat.log2 a + 1)).size ≤
          3 * D.supply.circuit.size *
            messageLength D.n₀ (Nat.log2 a + 1) := hrec
      _ ≤ 3 * D.supply.circuit.size * (2 * D.n₀ * a) := hscaled
      _ ≤ (6 * D.supply.circuit.size * D.n₀ + 1) * a := by
        have heq : 3 * D.supply.circuit.size * (2 * D.n₀ * a) =
            (6 * D.supply.circuit.size * D.n₀) * a := by ring
        rw [heq]
        exact Nat.mul_le_mul_right a (Nat.le_succ _)

/-- Distinct messages of width `a > 0` have padded Spielman encodings at relative distance at least
`recursiveDistanceConstant D`. -/
theorem spielmanEncode_distance
    (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a)
    (x y : Fin a → Bool) (hxy : x ≠ y) :
    recursiveDistanceConstant D ≤
      relativeDistance (spielmanEncode D a x) (spielmanEncode D a y) := by
  have hpad := spielman_message_bounds D ha
  have hxy' : zeroExtendWord (inputs := a)
      (outputs := messageLength D.n₀ (Nat.log2 a + 1)) x ≠
      zeroExtendWord (inputs := a)
        (outputs := messageLength D.n₀ (Nat.log2 a + 1)) y := by
    intro heq
    exact hxy ((spielman_zeroExtendWord_injective hpad.1) heq)
  have hdist := recursiveCodeword_relativeDistance D (Nat.log2 a + 1)
    (zeroExtendWord x) (zeroExtendWord y) hxy'
  rw [spielmanEncode_eq_recursive D ha x, spielmanEncode_eq_recursive D ha y]
  unfold relativeDistance at ⊢
  rw [Fintype.card_fin]
  have hcast := hammingDistance_fin_cast
    (show blockLength D.n₀ (Nat.log2 a + 1) = spielmanBlockLength D a by
      simp [spielmanBlockLength, Nat.ne_of_gt ha])
    (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord x))
    (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord y))
  change recursiveDistanceConstant D ≤
    (PCP.DinurReingold.hammingDistance
      (fun j => recursiveCodeword D (Nat.log2 a + 1)
        (zeroExtendWord x) (Fin.cast _ j))
      (fun j => recursiveCodeword D (Nat.log2 a + 1)
        (zeroExtendWord y) (Fin.cast _ j)) : ℝ) /
      (spielmanBlockLength D a : ℝ)
  rw [hcast]
  rw [show spielmanBlockLength D a = blockLength D.n₀ (Nat.log2 a + 1) by
    simp [spielmanBlockLength, Nat.ne_of_gt ha]]
  have hdist' : recursiveDistanceConstant D ≤
      (PCP.DinurReingold.hammingDistance
        (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord x))
        (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord y)) : ℝ) /
      (blockLength D.n₀ (Nat.log2 a + 1) : ℝ) := by
    unfold relativeDistance at hdist
    rw [Fintype.card_fin] at hdist
    have hham : PCP.RobustLTC.hammingDistance
        (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord x))
        (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord y)) =
        PCP.DinurReingold.hammingDistance
          (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord x))
          (recursiveCodeword D (Nat.log2 a + 1) (zeroExtendWord y)) := by
      rfl
    rw [hham] at hdist
    exact hdist
  exact hdist'

/-!
## Spielman's Theorem 19

The family is built from the recursive construction of Spielman's Sections II, IV and V
(`exists_strongRecursiveData`), whose finite Definition 16 encoder is in `Codes.Spielman.Basic`.
-/

/-- Spielman's Theorem 19 without the decoder: a `BinaryECCFamily` exists.

The published theorem supplies a rate-`1/4`, constant-distance family with linear-time encoding
and linear-size logarithmic-depth encoding circuits.  Decoding is omitted because the
`PCP.BGHSV04` reductions do not use it.
-/
theorem exists_binaryECCFamily : Nonempty BinaryECCFamily := by
  obtain ⟨D⟩ := exists_strongRecursiveData
  have hdistance_pos : 0 < recursiveDistanceConstant D := by
    dsimp [recursiveDistanceConstant]
    have hden : (0 : ℝ) < 4 * D.n₀ := by
      exact_mod_cast (Nat.mul_pos (by norm_num) D.n₀_pos)
    exact lt_min (one_div_pos.mpr hden) (by norm_num)
  have hexpansion_pos : 0 < 8 * D.n₀ := by
    exact Nat.mul_pos (by norm_num) D.n₀_pos
  refine ⟨{
    blockLength := spielmanBlockLength D
    rate := 1
    rate_pos := by norm_num
    rate_mul_le_blockLength := by
      intro a
      simpa using spielmanBlockLength_lower D a
    expansion := 8 * D.n₀
    expansion_pos := hexpansion_pos
    blockLength_le := by
      intro a
      exact spielmanBlockLength_upper D a
    encode := spielmanEncode D
    circuit := spielmanCircuit D
    circuit_eval := by
      intro a x
      rfl
    distance := recursiveDistanceConstant D
    distance_pos := hdistance_pos
    minRelativeDistance := by
      intro a x y hxy
      by_cases ha : a = 0
      · subst a
        exact (hxy (by
          funext i
          exact Fin.elim0 i)).elim
      · exact spielmanEncode_distance D (Nat.pos_of_ne_zero ha) x y hxy
    circuitExpansion := 6 * D.supply.circuit.size * D.n₀ + 1
    circuitExpansion_pos := Nat.zero_lt_succ _
    circuit_size_le := by
      intro a
      exact spielmanCircuit_size_le D a
  }⟩

/-- A decoder-free Spielman family, chosen from `exists_binaryECCFamily`. -/
noncomputable def spielmanECCFamily : BinaryECCFamily :=
  Classical.choice exists_binaryECCFamily

end

end Codes.Spielman
