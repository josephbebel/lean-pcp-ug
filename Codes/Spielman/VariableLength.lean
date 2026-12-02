import Codes.Spielman.Family
import PCP.DinurReingold.Basic
import Boolean.FKN.CubeFourier

/-!
# Systematic and variable-length Spielman codes

This file builds two codes from the fixed-length binary code families of `Codes.Spielman.Family`.

* `systematicFamily E`: the systematic version of a family `E`, whose codeword for `x` is `x`
  followed by `E.encode a x`.
* `eccStar D m u`: a code for messages `u` of every length `m`. Its codeword interleaves an even
  track, carrying a Hadamard codeword of the binary expansion of `m` repeated periodically (the
  scale tag), with an odd track, carrying the systematic Spielman encoding of the self-delimiting
  block `1^m 0 u 0…0` of dyadic length `dyadicScale m`. `eccStarPadded D t m` repeats this codeword
  and pads it with zeros to the common length `2 * t`.

## Main results

* `systematicEncode_distance`: the systematic wrapper loses a factor `rate / (1 + rate)` in
  relative distance.
* `eccStarPadded_relativeDistance_lower`: padded codewords of distinct pairs `⟨m, u⟩ ≠ ⟨m', v⟩`
  are at relative distance at least `min (δ · 8n₀ / (4 (8n₀ + 1))) (1/16)`, where
  `δ = recursiveDistanceConstant D`. Same-length pairs are separated by the Spielman code, pairs of
  different lengths by the scale tags.
* `eccStarRecognize_eq_true_iff`: `eccStarRecognize` decides membership in the set of padded
  codewords.

These codes are used in `PCP.BGHSV05` (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs
verifiable in polylogarithmic time*) to encode messages of varying length into words of one
common length.
-/

namespace Codes.Spielman

open PCP.RobustLTC
open PCP.DinurReingold.CodeAssembly
open SharedBinaryEncoderCircuit

noncomputable section

/-- Block length `a + E.blockLength a` of the systematic version of the family `E`. -/
def systematicBlockLength (E : BinaryECCFamily) (a : ℕ) : ℕ :=
  a + E.blockLength a

/-- Systematic encoding: the message `x` followed by its codeword `E.encode a x`. -/
def systematicEncode (E : BinaryECCFamily) (a : ℕ) (x : Fin a → Bool) :
    Fin (systematicBlockLength E a) → Bool :=
  Fin.append x (E.encode a x)

/-- The encoder circuit of `systematicEncode`: identity wires for the message in parallel with
`E.circuit a`. -/
def systematicCircuit (E : BinaryECCFamily) (a : ℕ) :
    SharedBinaryEncoderCircuit a (systematicBlockLength E a) :=
  by
    change SharedBinaryEncoderCircuit a (a + E.blockLength a)
    exact parallel (wireCircuit (fun i : Fin a => i)) (E.circuit a)

@[simp] theorem systematicBlockLength_eq (E : BinaryECCFamily) (a : ℕ) :
    systematicBlockLength E a = a + E.blockLength a := rfl

theorem systematicCircuit_eval (E : BinaryECCFamily) (a : ℕ) (x : Fin a → Bool) :
    (systematicCircuit E a).evalOutputs x = systematicEncode E a x := by
  unfold systematicCircuit systematicEncode
  change (parallel (wireCircuit (fun i : Fin a => i)) (E.circuit a)).evalOutputs x = _
  rw [parallel_evalOutputs, wireCircuit_evalOutputs]
  rw [E.circuit_eval]

theorem systematicCircuit_size_le (E : BinaryECCFamily) (a : ℕ) :
    (systematicCircuit E a).size ≤ E.circuitExpansion * a := by
  change (parallel (wireCircuit (fun i : Fin a => i)) (E.circuit a)).size ≤ _
  rw [parallel_size, wireCircuit_size, Nat.zero_add]
  exact E.circuit_size_le a

/-- The systematic encoding of distinct messages of positive length `a` has relative distance at
least `E.distance * rate / (1 + rate)`. -/
theorem systematicEncode_distance (E : BinaryECCFamily) {a : ℕ} (ha : 0 < a)
    (x y : Fin a → Bool) (hxy : x ≠ y) :
    E.distance * (E.rate : ℝ) / (1 + E.rate) ≤
      relativeDistance (systematicEncode E a x) (systematicEncode E a y) := by
  classical
  have hblock_pos : 0 < E.blockLength a :=
    lt_of_lt_of_le (Nat.mul_pos E.rate_pos ha) (E.rate_mul_le_blockLength a)
  have hbase := E.minRelativeDistance a x y hxy
  have hbase' : E.distance ≤
      (PCP.RobustLTC.hammingDistance (E.encode a x) (E.encode a y) : ℝ) /
        (E.blockLength a : ℝ) := by
    simpa [PCP.RobustLTC.relativeDistance] using hbase
  have happend := hammingDistance_fin_append_right x y (E.encode a x) (E.encode a y)
  have happend' :
      (PCP.RobustLTC.hammingDistance (E.encode a x) (E.encode a y) : ℝ) ≤
        PCP.RobustLTC.hammingDistance (systematicEncode E a x) (systematicEncode E a y) := by
    change (PCP.DinurReingold.hammingDistance (E.encode a x) (E.encode a y) : ℝ) ≤
      PCP.DinurReingold.hammingDistance (systematicEncode E a x) (systematicEncode E a y)
    exact_mod_cast happend
  have hbase'' : E.distance * (E.blockLength a : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (E.encode a x) (E.encode a y) : ℝ) := by
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < E.blockLength a)).mp hbase'
  have htotal : E.distance * (E.blockLength a : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (systematicEncode E a x) (systematicEncode E a y) : ℝ) :=
    hbase''.trans happend'
  have hrate : (E.rate : ℝ) * a ≤ (E.blockLength a : ℝ) := by
    exact_mod_cast E.rate_mul_le_blockLength a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hrate_pos : (0 : ℝ) < E.rate := by exact_mod_cast E.rate_pos
  unfold PCP.RobustLTC.relativeDistance
  rw [Fintype.card_fin]
  simp only [systematicBlockLength]
  have hden_pos : (0 : ℝ) < ((a + E.blockLength a : ℕ) : ℝ) := by
    have hsum : 0 < a + E.blockLength a := by omega
    exact_mod_cast hsum
  apply (le_div_iff₀ hden_pos).2
  push_cast
  have hfactor :
      E.distance * (E.rate : ℝ) / (1 + E.rate) * (a + E.blockLength a) ≤
        E.distance * (E.blockLength a : ℝ) := by
    have hdist_nonneg : 0 ≤ E.distance := le_of_lt E.distance_pos
    have hden_rate : (0 : ℝ) < 1 + E.rate := by positivity
    calc
      E.distance * (E.rate : ℝ) / (1 + E.rate) * (a + E.blockLength a) =
          (E.distance * E.rate * (a + E.blockLength a)) / (1 + E.rate) := by ring
      _ ≤ E.distance * (E.blockLength a : ℝ) := by
        apply (div_le_iff₀ hden_rate).2
        have hprod := mul_le_mul_of_nonneg_left hrate hdist_nonneg
        calc
          E.distance * (E.rate : ℝ) * (a + E.blockLength a) ≤
              E.distance * (E.rate * a) + E.distance * E.rate * E.blockLength a := by
                nlinarith
          _ ≤ E.distance * E.blockLength a * (1 + E.rate) := by
            nlinarith [hprod]
  exact hfactor.trans htotal

/-- The systematic version of a binary code family `E`, with rate `E.rate + 1`, expansion
`E.expansion + 1` and distance `E.distance * rate / (1 + rate)`. -/
def systematicFamily (E : BinaryECCFamily) : BinaryECCFamily where
  blockLength := systematicBlockLength E
  rate := E.rate + 1
  rate_pos := by omega
  rate_mul_le_blockLength := by
    intro a
    dsimp [systematicBlockLength]
    have h := E.rate_mul_le_blockLength a
    calc
      (E.rate + 1) * a = E.rate * a + a := by ring
      _ ≤ E.blockLength a + a := Nat.add_le_add_right h a
      _ = a + E.blockLength a := Nat.add_comm _ _
  expansion := E.expansion + 1
  expansion_pos := by omega
  blockLength_le := by
    intro a
    dsimp [systematicBlockLength]
    have h := E.blockLength_le a
    calc
      a + E.blockLength a ≤ a + E.expansion * a := Nat.add_le_add_left h a
      _ = (E.expansion + 1) * a := by ring
  encode := systematicEncode E
  circuit := systematicCircuit E
  circuit_eval := by
    intro a x
    exact systematicCircuit_eval E a x
  distance := E.distance * (E.rate : ℝ) / (1 + E.rate)
  distance_pos := by
    have hrate_pos : (0 : ℝ) < E.rate := by exact_mod_cast E.rate_pos
    exact div_pos (mul_pos E.distance_pos hrate_pos) (by positivity)
  minRelativeDistance := by
    intro a x y hxy
    by_cases ha : a = 0
    · subst a
      exact (hxy (by
        funext i
        exact Fin.elim0 i)).elim
    · exact systematicEncode_distance E (Nat.pos_of_ne_zero ha) x y hxy
  circuitExpansion := E.circuitExpansion
  circuitExpansion_pos := E.circuitExpansion_pos
  circuit_size_le := by
    intro a
    exact systematicCircuit_size_le E a

theorem systematicFamily_encode (E : BinaryECCFamily) (a : ℕ) (x : Fin a → Bool) :
    (systematicFamily E).encode a x = systematicEncode E a x := rfl

namespace VariableLength

open Boolean.CubeFourier
open PCP.DinurReingold
open scoped BigOperators

/-! ## The dyadic scale tag

Codewords for messages of different lengths are separated by a scale tag: the Hadamard codeword
(the XOR character of the Boolean cube) indexed by the binary expansion of the message length.
Distinct tags are at relative distance `1/2` (`hadamard_relDist`). The tag is defined on the cube
`Fin j → Bool` and transported to positions `Fin (2^j)` by the bijection `cubeEquivFin`.
-/

/-- The support `{i | c i}` of a Boolean vector `c`. -/
def hadamardSupport {j : ℕ} (c : Fin j → Bool) : Finset (Fin j) :=
  Finset.univ.filter (fun i => c i)

/-- The Hadamard codeword of `c`: the linear form `x ↦ ⊕ᵢ cᵢ xᵢ` on the Boolean cube
`Fin j → Bool`. -/
def hadamardWord {j : ℕ} (c : Fin j → Bool) : (Fin j → Bool) → Bool :=
  xorLinearValue c

theorem signOf_xor (a b : Bool) :
    signOf (a ^^ b) = signOf a * signOf b := by
  cases a <;> cases b <;> norm_num [signOf]

theorem sign_hadamardWord_all {j : ℕ} (c x : Fin j → Bool) :
    signOf (hadamardWord c x) =
      ∏ i : Fin j, (if c i then signOf (x i) else 1) := by
  induction j with
  | zero =>
      simp [hadamardWord, xorLinearValue, signOf]
  | succ j ih =>
      rw [hadamardWord, xorLinearValue, signOf_xor, Fin.prod_univ_succ]
      have hi :
          signOf (xorLinearValue (fun i => c i.succ) (fun i => x i.succ)) =
            ∏ i : Fin j, (if c i.succ then signOf (x i.succ) else 1) := by
        simpa only [hadamardWord] using ih (fun i => c i.succ) (fun i => x i.succ)
      rw [hi]
      by_cases h : c 0 <;> simp [h]

theorem sign_hadamardWord {j : ℕ} (c x : Fin j → Bool) :
    signOf (hadamardWord c x) = Boolean.CubeFourier.chiB
      (hadamardSupport c) x := by
  rw [sign_hadamardWord_all, chiB_apply, hadamardSupport, Finset.prod_filter]

theorem signOf_injective : Function.Injective signOf := by
  intro a b h
  cases a <;> cases b <;> simp [signOf] at h ⊢ <;> norm_num at h

theorem sign_hadamard_zeroExtend {j k : ℕ} (c : Fin j → Bool) (x : Fin (j + k) → Bool) :
    signOf (hadamardWord (zeroExtendWord c) x) =
      signOf (hadamardWord c (fun i => x (Fin.castAdd k i))) := by
  rw [sign_hadamardWord_all, sign_hadamardWord_all, Fin.prod_univ_add]
  simp [zeroExtendWord]

theorem xorLinear_zeroExtend {j k : ℕ} (c : Fin j → Bool) (x : Fin (j + k) → Bool) :
    xorLinearValue (zeroExtendWord c) x =
      xorLinearValue c (fun i => x (Fin.castAdd k i)) := by
  apply signOf_injective
  exact sign_hadamard_zeroExtend c x

theorem hadamardSupport_ne {j : ℕ} {c d : Fin j → Bool} (hcd : c ≠ d) :
    hadamardSupport c ≠ hadamardSupport d := by
  intro h
  apply hcd
  funext i
  have hi := Finset.ext_iff.mp h i
  by_cases hc : c i <;> by_cases hd : d i <;>
    simp [hadamardSupport, hc, hd] at hi ⊢

theorem bool_ne_indicator (a b : Bool) :
    (if a ≠ b then (1 : ℝ) else 0) =
      (1 - signOf a * signOf b) / 2 := by
  cases a <;> cases b <;> norm_num [signOf]

theorem hadamard_hamming_sum {j : ℕ} (c d : Fin j → Bool) :
    (PCP.DinurReingold.hammingDistance (hadamardWord c) (hadamardWord d) : ℝ) =
      ∑ x : (Fin j → Bool),
        if hadamardWord c x ≠ hadamardWord d x then (1 : ℝ) else 0 := by
  unfold PCP.DinurReingold.hammingDistance
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Hadamard codewords of distinct vectors are at relative distance exactly `1/2`. -/
theorem hadamard_relDist {j : ℕ} {c d : Fin j → Bool} (hcd : c ≠ d) :
    PCP.DinurReingold.relDist (hadamardWord c) (hadamardWord d) = 1 / 2 := by
  classical
  have hsupp := hadamardSupport_ne hcd
  have hzero :
      Boolean.CubeFourier.expect
          (fun x => Boolean.CubeFourier.chiB (hadamardSupport c) x *
            Boolean.CubeFourier.chiB (hadamardSupport d) x) = 0 := by
    rw [expect_chiB_mul_chiB]
    simp [hsupp]
  have hsum :
      (∑ x : (Fin j → Bool),
          (if hadamardWord c x ≠ hadamardWord d x then (1 : ℝ) else 0)) =
        (Fintype.card (Fin j → Bool) : ℝ) / 2 := by
    calc
      (∑ x : (Fin j → Bool),
          (if hadamardWord c x ≠ hadamardWord d x then (1 : ℝ) else 0)) =
          ∑ x : (Fin j → Bool),
            (1 - signOf (hadamardWord c x) * signOf (hadamardWord d x)) / 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              exact bool_ne_indicator _ _
      _ = ((∑ x : (Fin j → Bool), (1 : ℝ)) -
            ∑ x : (Fin j → Bool),
              signOf (hadamardWord c x) * signOf (hadamardWord d x)) / 2 := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = (Fintype.card (Fin j → Bool) : ℝ) / 2 := by
              have hsumprod :
                  (∑ x : (Fin j → Bool),
                    signOf (hadamardWord c x) * signOf (hadamardWord d x)) = 0 := by
                have hcard : (Fintype.card (Fin j → Bool) : ℝ) ≠ 0 := by positivity
                have hnum :
                    (∑ x : (Fin j → Bool),
                      Boolean.CubeFourier.chiB (hadamardSupport c) x *
                        Boolean.CubeFourier.chiB (hadamardSupport d) x) = 0 := by
                  exact (Or.resolve_right (div_eq_zero_iff.mp hzero) hcard)
                rw [show (∑ x : (Fin j → Bool),
                  signOf (hadamardWord c x) * signOf (hadamardWord d x)) =
                    ∑ x : (Fin j → Bool),
                      Boolean.CubeFourier.chiB (hadamardSupport c) x *
                        Boolean.CubeFourier.chiB (hadamardSupport d) x by
                  apply Finset.sum_congr rfl
                  intro x hx
                  have hc := sign_hadamardWord c x
                  have hd := sign_hadamardWord d x
                  simp only [hadamardWord] at hc hd
                  change signOf (xorLinearValue c x) * signOf (xorLinearValue d x) = _
                  rw [hc, hd]]
                exact hnum
              rw [hsumprod]
              simp
  unfold PCP.DinurReingold.relDist
  rw [hadamard_hamming_sum, hsum]
  have hcard : (Fintype.card (Fin j → Bool) : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## Scale, payload, and finite-word transport -/

/-- The tag dimension `j` for message length `m`: `0` for `m = 0`, otherwise
`log₂ (2m + 1) + 1`, so that `2m + 1 ≤ 2^j ≤ 2 (2m + 1)`. -/
def dyadicDimension (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log2 (2 * m + 1) + 1

/-- The dyadic scale `2 ^ dyadicDimension m` attached to message length `m`. -/
def dyadicScale (m : ℕ) : ℕ := 2 ^ dyadicDimension m

theorem dyadicDimension_zero : dyadicDimension 0 = 0 := by
  simp [dyadicDimension]

theorem dyadicScale_zero : dyadicScale 0 = 1 := by
  simp [dyadicScale, dyadicDimension]

theorem dyadicScale_pos (m : ℕ) : 0 < dyadicScale m := by
  exact pow_pos (by norm_num) _

theorem dyadicScale_lower (m : ℕ) : 2 * m + 1 ≤ dyadicScale m := by
  by_cases hm : m = 0
  · simp [hm, dyadicScale_zero]
  · simp only [dyadicScale, dyadicDimension, hm, ↓reduceIte]
    exact Nat.le_of_lt (Nat.lt_log2_self (n := 2 * m + 1))

theorem dyadicScale_upper (m : ℕ) : dyadicScale m ≤ 2 * (2 * m + 1) := by
  by_cases hm : m = 0
  · simp [hm, dyadicScale_zero]
  · simp only [dyadicScale, dyadicDimension, hm, ↓reduceIte, pow_succ]
    have hq : 2 ^ Nat.log2 (2 * m + 1) ≤ 2 * m + 1 :=
      Nat.log2_self_le (by omega)
    calc
      2 ^ Nat.log2 (2 * m + 1) * 2 ≤ (2 * m + 1) * 2 :=
        Nat.mul_le_mul_right 2 hq
      _ = 2 * (2 * m + 1) := by ring

/-- The low `j` binary digits of the natural number `m`, as a Boolean vector. -/
def naturalBits (j m : ℕ) : Fin j → Bool :=
  fun i => Nat.testBit m i.val

theorem naturalBits_injective {j m m' : ℕ} (hm : m < 2 ^ j) (hm' : m' < 2 ^ j)
    (h : naturalBits j m = naturalBits j m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j
  · have hb := congrFun h ⟨i, hi⟩
    exact hb
  · have hji : j ≤ i := Nat.le_of_not_gt hi
    have hpow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hji
    have hmi : m < 2 ^ i := lt_of_lt_of_le hm hpow
    have hmi' : m' < 2 ^ i := lt_of_lt_of_le hm' hpow
    rw [Nat.testBit_eq_false_of_lt hmi, Nat.testBit_eq_false_of_lt hmi']

theorem naturalBits_zeroExtend {j k m : ℕ} (hm : m < 2 ^ j) :
    naturalBits (j + k) m =
      zeroExtendWord (naturalBits j m) := by
  funext i
  by_cases hi : i.val < j
  · simp [naturalBits, zeroExtendWord, hi]
  · have hji : j ≤ i.val := Nat.le_of_not_gt hi
    have hpow : 2 ^ j ≤ 2 ^ i.val := Nat.pow_le_pow_right (by norm_num) hji
    have hmi : m < 2 ^ i.val := lt_of_lt_of_le hm hpow
    simp [naturalBits, zeroExtendWord, hi, Nat.testBit_eq_false_of_lt hmi]

/-- The binary digits of `i : Fin (2^j)`; inverse to `Fin.ofBits`. -/
def finToBits (j : ℕ) (i : Fin (2 ^ j)) : Fin j → Bool :=
  fun k => Nat.testBit i.val k.val

theorem finToBits_ofBits {j : ℕ} (c : Fin j → Bool) :
    finToBits j (Fin.ofBits c) = c := by
  funext k
  unfold finToBits
  rw [Fin.val_ofBits, Nat.testBit_ofBits_lt c k.val k.isLt]

theorem ofBits_finToBits {j : ℕ} (i : Fin (2 ^ j)) :
    Fin.ofBits (finToBits j i) = i := by
  apply Fin.ext
  unfold finToBits
  rw [Fin.val_ofBits, Nat.ofBits_testBit, Nat.mod_eq_of_lt i.isLt]

theorem finToBits_mod_add {j k : ℕ} (i : Fin (2 ^ (j + k))) :
    finToBits j ⟨i.val % 2 ^ j, Nat.mod_lt _ (pow_pos (by norm_num) j)⟩ =
      fun l => finToBits (j + k) i (Fin.castAdd k l) := by
  let low : Fin j → Bool := fun l => finToBits (j + k) i (Fin.castAdd k l)
  have hlow : Fin.ofBits low =
      ⟨i.val % 2 ^ j, Nat.mod_lt _ (pow_pos (by norm_num) j)⟩ := by
    apply Fin.ext
    unfold low
    rw [Fin.val_ofBits]
    have hfun : (fun l : Fin j => finToBits (j + k) i (Fin.castAdd k l)) =
        (fun l : Fin j => Nat.testBit i.val l.val) := by
      funext l
      rfl
    rw [hfun, Nat.ofBits_testBit]
  rw [← hlow]
  exact finToBits_ofBits low

/-- The bijection between the cube `Fin j → Bool` and `Fin (2^j)` given by binary expansion. -/
def cubeEquivFin (j : ℕ) : (Fin j → Bool) ≃ Fin (2 ^ j) where
  toFun := Fin.ofBits
  invFun := finToBits j
  left_inv := finToBits_ofBits
  right_inv := ofBits_finToBits

theorem hammingDistance_comp_equiv
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f g : α → Bool) :
    PCP.DinurReingold.hammingDistance (f ∘ e.symm) (g ∘ e.symm) =
      PCP.DinurReingold.hammingDistance f g := by
  classical
  unfold PCP.DinurReingold.hammingDistance
  let s : Finset α := Finset.univ.filter (fun a => f a ≠ g a)
  let t : Finset β := Finset.univ.filter (fun b => (f ∘ e.symm) b ≠ (g ∘ e.symm) b)
  have ht : t = s.map e.toEmbedding := by
    ext b
    simp [s, t]
  rw [show t.card = s.card by rw [ht, Finset.card_map]]

/-- The scale tag of `m` in dimension `j`: the Hadamard codeword of the binary digits of `m`,
indexed by `Fin (2^j)`. -/
def hadamardTagFin (j m : ℕ) : Fin (2 ^ j) → Bool :=
  hadamardWord (naturalBits j m) ∘ (cubeEquivFin j).symm

theorem hadamardTagFin_cast {j j' m : ℕ} (h : j = j') (i : Fin (2 ^ j)) :
    hadamardTagFin j m i =
      hadamardTagFin j' m (Fin.cast (congrArg (fun q => 2 ^ q) h) i) := by
  cases h
  rfl

theorem hadamardTagFin_periodic_eq_add {j k m : ℕ} (i : Fin (2 ^ (j + k))) :
    hadamardTagFin j m
        ⟨i.val % 2 ^ j, Nat.mod_lt _ (pow_pos (by norm_num) j)⟩ =
      hadamardWord (zeroExtendWord (naturalBits j m))
        (finToBits (j + k) i) := by
  unfold hadamardTagFin
  change hadamardWord (naturalBits j m)
      (finToBits j ⟨i.val % 2 ^ j, Nat.mod_lt _ (pow_pos (by norm_num) j)⟩) = _
  rw [finToBits_mod_add]
  change xorLinearValue (naturalBits j m) _ =
    xorLinearValue (zeroExtendWord (naturalBits j m)) _
  rw [xorLinear_zeroExtend]

/-- A tag of a smaller dimension `j`, zero-extended to dimension `j + k`, is at relative distance
`1/2` from the tag of a different length `m'` in dimension `j + k`. -/
theorem hadamardTagFin_common_relDist {j k m m' : ℕ}
    (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m') :
    PCP.DinurReingold.relDist
        (fun i : Fin (2 ^ (j + k)) =>
          hadamardWord (zeroExtendWord (naturalBits j m))
            (finToBits (j + k) i))
        (hadamardTagFin (j + k) m') = 1 / 2 := by
  have hmlarge : m < 2 ^ (j + k) := by
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbits :
      zeroExtendWord (naturalBits j m) ≠
        naturalBits (j + k) m' := by
    intro hbits
    apply hmm'
    apply naturalBits_injective hmlarge hm'
    rw [naturalBits_zeroExtend hm]
    exact hbits
  unfold PCP.DinurReingold.relDist hadamardTagFin
  change PCP.DinurReingold.relDist
      (hadamardWord (zeroExtendWord (naturalBits j m)) ∘
        (cubeEquivFin (j + k)).symm)
      (hadamardWord (naturalBits (j + k) m') ∘ (cubeEquivFin (j + k)).symm) = 1 / 2
  unfold PCP.DinurReingold.relDist
  rw [hammingDistance_comp_equiv (cubeEquivFin (j + k))
    (hadamardWord (zeroExtendWord (naturalBits j m)))
    (hadamardWord (naturalBits (j + k) m'))]
  have hcube := hadamard_relDist hbits
  unfold PCP.DinurReingold.relDist at hcube
  have hcube' :
      (PCP.DinurReingold.hammingDistance
          (hadamardWord (zeroExtendWord (naturalBits j m)))
          (hadamardWord (naturalBits (j + k) m')) : ℝ) =
        (2 ^ (j + k) : ℝ) / 2 := by
    have hcard : (Fintype.card (Fin (j + k) → Bool) : ℝ) ≠ 0 := by positivity
    have h' := (div_eq_iff hcard).mp hcube
    rw [show Fintype.card (Fin (j + k) → Bool) = 2 ^ (j + k) by simp] at h'
    norm_num at h' ⊢
    nlinarith
  rw [hcube']
  simp only [Fintype.card_fin]
  have hcard : (2 ^ (j + k) : ℝ) ≠ 0 := by positivity
  field_simp
  norm_num

/-- Tags of distinct lengths `m, m' < 2^j` in the same dimension are at relative distance `1/2`. -/
theorem hadamardTagFin_relDist {j m m' : ℕ} (hm : m < 2 ^ j) (hm' : m' < 2 ^ j)
    (hmm' : m ≠ m') :
    PCP.DinurReingold.relDist (hadamardTagFin j m) (hadamardTagFin j m') = 1 / 2 := by
  have hbits : naturalBits j m ≠ naturalBits j m' := by
    intro hbits
    exact hmm' (naturalBits_injective hm hm' hbits)
  unfold PCP.DinurReingold.relDist
  unfold hadamardTagFin
  rw [hammingDistance_comp_equiv (cubeEquivFin j)
    (hadamardWord (naturalBits j m)) (hadamardWord (naturalBits j m'))]
  have hcube :
      PCP.DinurReingold.hammingDistance (hadamardWord (naturalBits j m))
          (hadamardWord (naturalBits j m')) =
        (Fintype.card (Fin j → Bool) : ℝ) / 2 := by
    have h := hadamard_relDist hbits
    unfold PCP.DinurReingold.relDist at h
    have hcard : (Fintype.card (Fin j → Bool) : ℝ) ≠ 0 := by positivity
    have h' := (div_eq_iff hcard).mp h
    norm_num at h' ⊢
    nlinarith
  rw [hcube]
  simp only [Fintype.card_fin]
  have hcard : Fintype.card (Fin j → Bool) = 2 ^ j := by simp
  rw [hcard]
  have hp : (2 ^ j : ℝ) ≠ 0 := by positivity
  field_simp

/-- The self-delimiting block `1^m 0 u` of length `m + 1 + m`. -/
def payloadCore {m : ℕ} (u : Fin m → Bool) : Fin (m + 1 + m) → Bool :=
  Fin.append (Fin.snoc (fun _ : Fin m => true) false) u

/-- The self-delimiting block `1^m 0 u` padded with zeros to length `N` (truncated if
`N < m + 1 + m`). -/
def selfDelimitingPayload {m N : ℕ} (u : Fin m → Bool) :
    Fin N → Bool :=
  zeroExtendWord (payloadCore u)

theorem payloadCore_prefix {m : ℕ} (u : Fin m → Bool) (i : Fin m) :
    payloadCore u (Fin.castAdd m i.castSucc) = true := by
  simp [payloadCore]

theorem payloadCore_delimiter {m : ℕ} (u : Fin m → Bool) :
    payloadCore u (Fin.castAdd m (Fin.last m)) = false := by
  simp [payloadCore]

theorem payloadCore_message {m : ℕ} (u : Fin m → Bool) (i : Fin m) :
    payloadCore u (Fin.natAdd (m + 1) i) = u i := by
  simp [payloadCore]

theorem zeroExtendWord_left {a N : ℕ} (h : a ≤ N) (x : Fin a → Bool) (i : Fin a) :
    zeroExtendWord x
        (Fin.cast (Nat.add_sub_of_le h) (Fin.castAdd (N - a) i)) = x i := by
  simp [zeroExtendWord]

theorem selfDelimitingPayload_prefix {m N : ℕ} (h : m + 1 + m ≤ N)
    (u : Fin m → Bool) (i : Fin m) :
    selfDelimitingPayload (N := N) u
        (Fin.cast (Nat.add_sub_of_le h)
          (Fin.castAdd (N - (m + 1 + m)) (Fin.castAdd m i.castSucc))) = true := by
  rw [selfDelimitingPayload, zeroExtendWord_left h, payloadCore_prefix]

theorem selfDelimitingPayload_delimiter {m N : ℕ} (h : m + 1 + m ≤ N)
    (u : Fin m → Bool) :
    selfDelimitingPayload (N := N) u
        (Fin.cast (Nat.add_sub_of_le h)
          (Fin.castAdd (N - (m + 1 + m)) (Fin.castAdd m (Fin.last m)))) = false := by
  rw [selfDelimitingPayload, zeroExtendWord_left h, payloadCore_delimiter]

theorem selfDelimitingPayload_message {m N : ℕ} (h : m + 1 + m ≤ N)
    (u : Fin m → Bool) (i : Fin m) :
    selfDelimitingPayload (N := N) u
        (Fin.cast (Nat.add_sub_of_le h)
          (Fin.castAdd (N - (m + 1 + m)) (Fin.natAdd (m + 1) i))) = u i := by
  rw [selfDelimitingPayload, zeroExtendWord_left h, payloadCore_message]

/-- When it fits in length `N`, the padded self-delimiting block determines the message. -/
theorem selfDelimitingPayload_injective {m N : ℕ} (h : m + 1 + m ≤ N) :
    Function.Injective (selfDelimitingPayload : (Fin m → Bool) → (Fin N → Bool)) := by
  intro u v huv
  funext i
  have hi := congrFun huv
    (Fin.cast (Nat.add_sub_of_le h)
      (Fin.castAdd (N - (m + 1 + m)) (Fin.natAdd (m + 1) i)))
  rw [selfDelimitingPayload_message h u i, selfDelimitingPayload_message h v i] at hi
  exact hi

/-! ## The systematic Spielman code -/

/-- Block length `N + spielmanBlockLength D N` of the systematic Spielman code. -/
def spielmanSystematicBlockLength (D : StrongRecursiveData) (N : ℕ) : ℕ :=
  N + spielmanBlockLength D N

theorem spielmanSystematicBlockLength_pos (D : StrongRecursiveData) {N : ℕ}
    (hN : 0 < N) : 0 < spielmanSystematicBlockLength D N := by
  dsimp [spielmanSystematicBlockLength]
  omega

/-- Systematic Spielman encoding: the message `x` followed by `spielmanEncode D N x`. -/
def spielmanSystematicEncode (D : StrongRecursiveData) (N : ℕ) (x : Fin N → Bool) :
    Fin (spielmanSystematicBlockLength D N) → Bool :=
  Fin.append x (spielmanEncode D N x)

theorem spielmanSystematicEncode_left (D : StrongRecursiveData) (N : ℕ)
    (x : Fin N → Bool) (i : Fin N) :
    spielmanSystematicEncode D N x
        (Fin.castAdd (spielmanBlockLength D N) i) = x i := by
  simp [spielmanSystematicEncode]

/-- The encoder circuit of `spielmanSystematicEncode`: identity wires in parallel with
`spielmanCircuit D N`. -/
def spielmanSystematicCircuit (D : StrongRecursiveData) (N : ℕ) :
    SharedBinaryEncoderCircuit N (spielmanSystematicBlockLength D N) := by
  change SharedBinaryEncoderCircuit N (N + spielmanBlockLength D N)
  exact parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)

theorem spielmanSystematicCircuit_eval (D : StrongRecursiveData) (N : ℕ)
    (x : Fin N → Bool) :
    (spielmanSystematicCircuit D N).evalOutputs x = spielmanSystematicEncode D N x := by
  unfold spielmanSystematicCircuit spielmanSystematicEncode
  change (parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)).evalOutputs x = _
  rw [parallel_evalOutputs, wireCircuit_evalOutputs]
  rw [show (spielmanCircuit D N).evalOutputs x = spielmanEncode D N x by rfl]

theorem spielmanSystematicCircuit_size_le (D : StrongRecursiveData) (N : ℕ) :
    (spielmanSystematicCircuit D N).size ≤
      (6 * D.supply.circuit.size * D.n₀ + 1) * N := by
  change (parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)).size ≤ _
  rw [parallel_size, wireCircuit_size, Nat.zero_add]
  exact spielmanCircuit_size_le D N

/-- Distinct messages of positive length have systematic Spielman encodings at Hamming distance at
least `recursiveDistanceConstant D * spielmanBlockLength D N`. -/
theorem spielmanSystematicEncode_hamming_lower (D : StrongRecursiveData) {N : ℕ}
    (hN : 0 < N) (x y : Fin N → Bool) (hxy : x ≠ y) :
    recursiveDistanceConstant D * (spielmanBlockLength D N : ℝ) ≤
      PCP.DinurReingold.hammingDistance (spielmanSystematicEncode D N x)
        (spielmanSystematicEncode D N y) := by
  have hbase := spielmanEncode_distance D hN x y hxy
  have hbase' : recursiveDistanceConstant D ≤
      (PCP.RobustLTC.hammingDistance (spielmanEncode D N x) (spielmanEncode D N y) : ℝ) /
        (spielmanBlockLength D N : ℝ) := by
    simpa [PCP.RobustLTC.relativeDistance] using hbase
  have hblock_pos : (0 : ℝ) < spielmanBlockLength D N := by
    exact_mod_cast spielmanBlockLength_pos D hN
  have htotal_base : recursiveDistanceConstant D * (spielmanBlockLength D N : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (spielmanEncode D N x) (spielmanEncode D N y) : ℝ) := by
    exact (le_div_iff₀ hblock_pos).mp hbase'
  have happend := hammingDistance_fin_append_right x y
    (spielmanEncode D N x) (spielmanEncode D N y)
  have happend' :
      (PCP.RobustLTC.hammingDistance (spielmanEncode D N x) (spielmanEncode D N y) : ℝ) ≤
        PCP.RobustLTC.hammingDistance (spielmanSystematicEncode D N x)
          (spielmanSystematicEncode D N y) := by
    change (PCP.DinurReingold.hammingDistance (spielmanEncode D N x) (spielmanEncode D N y) : ℝ) ≤
      PCP.DinurReingold.hammingDistance
        (Fin.append x (spielmanEncode D N x))
        (Fin.append y (spielmanEncode D N y))
    exact_mod_cast happend
  change recursiveDistanceConstant D * (spielmanBlockLength D N : ℝ) ≤
    (PCP.RobustLTC.hammingDistance (spielmanSystematicEncode D N x)
      (spielmanSystematicEncode D N y) : ℝ)
  exact htotal_base.trans happend'

theorem spielmanBlockLength_dyadic (D : StrongRecursiveData) (j : ℕ) :
    spielmanBlockLength D (2 ^ j) = (8 * D.n₀) * 2 ^ j := by
  have hpos : 0 < 2 ^ j := pow_pos (by norm_num) _
  rw [show spielmanBlockLength D (2 ^ j) =
      blockLength D.n₀ (Nat.log2 (2 ^ j) + 1) by
    simp [spielmanBlockLength]]
  rw [spielman_blockLength_eq_four_message, messageLength, Nat.log2_two_pow, pow_succ]
  ring

theorem spielmanSystematicBlockLength_dyadic (D : StrongRecursiveData) (j : ℕ) :
    spielmanSystematicBlockLength D (2 ^ j) =
      (8 * D.n₀ + 1) * 2 ^ j := by
  unfold spielmanSystematicBlockLength
  rw [spielmanBlockLength_dyadic]
  ring

/-- The word `w` of length `n` repeated `k` times, as a word of length `k * n`. -/
def periodicWord {n k : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    Fin (k * n) → Bool := fun i =>
  w ⟨i.val % n, Nat.mod_lt _ hn⟩

theorem periodicWord_apply {n k : ℕ} (hn : 0 < n) (w : Fin n → Bool)
    (i : Fin (k * n)) :
    periodicWord hn w i = w ⟨i.val % n, Nat.mod_lt _ hn⟩ := rfl

theorem periodicWord_hamming_eq {n k : ℕ} (hn : 0 < n)
    (w w' : Fin n → Bool) :
    PCP.DinurReingold.hammingDistance (periodicWord (k := k) hn w)
        (periodicWord (k := k) hn w') =
      k * PCP.DinurReingold.hammingDistance w w' := by
  let e : (Fin k × Fin n) ≃ Fin (k * n) := finProdFinEquiv
  let f : Fin k × Fin n → Bool := fun p => w p.2
  let f' : Fin k × Fin n → Bool := fun p => w' p.2
  have heq : periodicWord (k := k) hn w = f ∘ e.symm := by
    funext i
    change w ⟨i.val % n, Nat.mod_lt _ hn⟩ = w (e.symm i).2
    exact congrArg w (by apply Fin.ext; rfl)
  have heq' : periodicWord (k := k) hn w' = f' ∘ e.symm := by
    funext i
    change w' ⟨i.val % n, Nat.mod_lt _ hn⟩ = w' (e.symm i).2
    exact congrArg w' (by apply Fin.ext; rfl)
  rw [heq, heq']
  rw [hammingDistance_comp_equiv e f f']
  unfold PCP.DinurReingold.hammingDistance
  simp only [f, f']
  rw [show Finset.univ = (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ by
    symm
    exact Finset.univ_product_univ]
  rw [Finset.filter_product_right (fun i : Fin n => w i ≠ w' i)]
  rw [Finset.card_product]
  simp

/-- The number `⌈t / L⌉` of copies of a length-`L` word needed to cover length `t`. -/
def repeatCount (t L : ℕ) : ℕ := (t + L - 1) / L

theorem repeatCount_mul_le {t L : ℕ} (hL : 0 < L) (hLt : L ≤ t) :
    repeatCount t L * L ≤ 2 * t := by
  unfold repeatCount
  calc
    (t + L - 1) / L * L ≤ t + L - 1 := Nat.div_mul_le_self _ _
    _ ≤ 2 * t := by omega

theorem repeatCount_mul_ge {t L : ℕ} (hL : 0 < L) :
    t ≤ repeatCount t L * L := by
  unfold repeatCount
  have hdiv :
      (t + L - 1) / L * L + (t + L - 1) % L = t + L - 1 := by
    calc
      (t + L - 1) / L * L + (t + L - 1) % L =
          (t + L - 1) % L + L * ((t + L - 1) / L) := by ac_rfl
      _ = t + L - 1 := Nat.mod_add_div _ _
  have hmod := Nat.mod_lt (t + L - 1) hL
  omega

/-- The word `w` of length `L` repeated `repeatCount t L` times, then padded with `false` to
length `2 * t`. -/
def paddedRepeat {t L : ℕ} (hL : 0 < L)
    (hq : repeatCount t L * L ≤ 2 * t) (w : Fin L → Bool) :
    Fin (2 * t) → Bool := fun i =>
  (Fin.append
      (periodicWord (k := repeatCount t L) hL w)
      (fun _ : Fin (2 * t - repeatCount t L * L) => false))
    (Fin.cast (Nat.add_sub_of_le hq).symm i)

theorem paddedRepeat_hamming_lower {t L : ℕ} (hL : 0 < L)
    (hq : repeatCount t L * L ≤ 2 * t) (w w' : Fin L → Bool) :
    PCP.DinurReingold.hammingDistance
        (periodicWord (k := repeatCount t L) hL w)
        (periodicWord (k := repeatCount t L) hL w') ≤
      PCP.DinurReingold.hammingDistance
        (paddedRepeat hL hq w) (paddedRepeat hL hq w') := by
  let tail : Fin (2 * t - repeatCount t L * L) → Bool := fun _ => false
  have happend := hammingDistance_fin_append_left
    (periodicWord (k := repeatCount t L) hL w)
    (periodicWord (k := repeatCount t L) hL w') tail tail
  have hcast := hammingDistance_fin_cast (Nat.add_sub_of_le hq)
    (Fin.append (periodicWord (k := repeatCount t L) hL w) tail)
    (Fin.append (periodicWord (k := repeatCount t L) hL w') tail)
  calc
    PCP.DinurReingold.hammingDistance
        (periodicWord (k := repeatCount t L) hL w)
        (periodicWord (k := repeatCount t L) hL w') ≤
        PCP.DinurReingold.hammingDistance
          (Fin.append (periodicWord (k := repeatCount t L) hL w) tail)
          (Fin.append (periodicWord (k := repeatCount t L) hL w') tail) := happend
    _ = PCP.DinurReingold.hammingDistance
        (paddedRepeat hL hq w) (paddedRepeat hL hq w') := by
      change PCP.DinurReingold.hammingDistance
          (Fin.append (periodicWord (k := repeatCount t L) hL w) tail)
          (Fin.append (periodicWord (k := repeatCount t L) hL w') tail) =
        PCP.DinurReingold.hammingDistance
          (fun j : Fin (2 * t) =>
            (Fin.append (periodicWord (k := repeatCount t L) hL w) tail)
              (Fin.cast (Nat.add_sub_of_le hq).symm j))
          (fun j : Fin (2 * t) =>
            (Fin.append (periodicWord (k := repeatCount t L) hL w') tail)
              (Fin.cast (Nat.add_sub_of_le hq).symm j))
      exact hcast.symm

theorem paddedRepeat_hamming_lower_mul {t L : ℕ} (hL : 0 < L)
    (hLt : L ≤ t) (w w' : Fin L → Bool) :
    repeatCount t L * PCP.DinurReingold.hammingDistance w w' ≤
      PCP.DinurReingold.hammingDistance
        (paddedRepeat hL (repeatCount_mul_le hL hLt) w)
        (paddedRepeat hL (repeatCount_mul_le hL hLt) w') := by
  rw [← periodicWord_hamming_eq hL]
  exact paddedRepeat_hamming_lower hL (repeatCount_mul_le hL hLt) w w'

theorem paddedRepeat_prefix_eq_periodic {t L r : ℕ} (hL : 0 < L)
    (hq : repeatCount t L * L ≤ 2 * t) (hr : r * L ≤ t)
    (w : Fin L → Bool) (i : Fin (r * L)) :
    paddedRepeat hL hq w
        (Fin.castLE (by omega : r * L ≤ 2 * t) i) =
      periodicWord (k := r) hL w i := by
  unfold paddedRepeat
  have hrep : t ≤ repeatCount t L * L := repeatCount_mul_ge hL
  have hi := i.isLt
  have hprefix :
      (Fin.cast (Nat.add_sub_of_le hq).symm
        (Fin.castLE (by omega : r * L ≤ 2 * t) i)).val <
        repeatCount t L * L := by
    change i.val < repeatCount t L * L
    omega
  let j : Fin (repeatCount t L * L) := ⟨i.val, hprefix⟩
  have hidx :
      Fin.cast (Nat.add_sub_of_le hq).symm
          (Fin.castLE (by omega : r * L ≤ 2 * t) i) =
        Fin.castAdd (2 * t - repeatCount t L * L) j := by
    apply Fin.ext
    rfl
  rw [hidx, Fin.append_left]
  rfl

theorem paddedRepeat_firstBlock {t L : ℕ} (hL : 0 < L)
    (hLt : L ≤ t) (w : Fin L → Bool) (i : Fin L) :
    paddedRepeat hL (repeatCount_mul_le hL hLt) w
        (Fin.castLE (by omega : L ≤ 2 * t) i) = w i := by
  have hp := paddedRepeat_prefix_eq_periodic
    (t := t) (L := L) (r := 1) hL
    (repeatCount_mul_le hL hLt) (by omega) w
    (⟨i.val, by omega⟩ : Fin (1 * L))
  have hi :
      Fin.castLE (by omega : L ≤ 2 * t) i =
        Fin.castLE (by omega : 1 * L ≤ 2 * t)
          (⟨i.val, by omega⟩ : Fin (1 * L)) := by
    apply Fin.ext
    rfl
  rw [hi, hp]
  rw [periodicWord_apply]
  apply congrArg w
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

theorem hammingDistance_fin_prefix_le {p q : ℕ} (hpq : p ≤ q)
    (f g : Fin q → Bool) :
    PCP.DinurReingold.hammingDistance
        (fun i : Fin p => f (Fin.castLE hpq i))
        (fun i : Fin p => g (Fin.castLE hpq i)) ≤
      PCP.DinurReingold.hammingDistance f g := by
  classical
  let source : Finset (Fin p) :=
    Finset.univ.filter (fun i => f (Fin.castLE hpq i) ≠ g (Fin.castLE hpq i))
  let target : Finset (Fin q) :=
    Finset.univ.filter (fun i => f i ≠ g i)
  have hsub : source.image (Fin.castLE hpq) ⊆ target := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hj'⟩
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image (Fin.castLE hpq)).card := by
        symm
        exact Finset.card_image_of_injective source (Fin.castLE_injective hpq)
      _ ≤ target.card := Finset.card_le_card hsub
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

theorem periodicWord_reblock {L K r q : ℕ} (hL : 0 < L) (hK : 0 < K)
    (hdiv : q * L = K) (w : Fin L → Bool) (i : Fin (r * K)) :
    periodicWord (k := r * q) hL w
        (Fin.cast (by rw [← hdiv]; ring : r * K = (r * q) * L) i) =
      periodicWord (k := r) hK
        (fun j : Fin K => periodicWord (k := q) hL w
          (Fin.cast hdiv.symm j)) i := by
  have hLdiv : L ∣ K := by
    refine ⟨q, ?_⟩
    rw [← hdiv]
    ring
  simp [periodicWord, Nat.mod_mod_of_dvd i.val hLdiv]

theorem hadamard_periodic_common_relDist {b j k m m' : ℕ}
    (hb : 0 < b) (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m') :
    PCP.DinurReingold.relDist
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (fun i : Fin (2 ^ (j + k)) =>
            hadamardWord (zeroExtendWord (naturalBits j m))
              (finToBits (j + k) i)))
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (hadamardTagFin (j + k) m')) = 1 / 2 := by
  let shortBase : Fin (2 ^ (j + k)) → Bool := fun i =>
    hadamardWord (zeroExtendWord (naturalBits j m))
      (finToBits (j + k) i)
  let largeBase : Fin (2 ^ (j + k)) → Bool :=
    hadamardTagFin (j + k) m'
  have hbase := hadamardTagFin_common_relDist hm hm' hmm'
  unfold PCP.DinurReingold.relDist at hbase
  rw [Fintype.card_fin] at hbase
  have hbase' : (PCP.DinurReingold.hammingDistance shortBase largeBase : ℝ) =
      (2 ^ (j + k) : ℝ) / 2 := by
    have hden : ((2 ^ (j + k) : ℕ) : ℝ) ≠ 0 := by positivity
    have h' := (div_eq_iff hden).mp hbase
    norm_num at h'
    ring_nf at h' ⊢
    simpa [shortBase, largeBase] using h'
  have hperiodic := periodicWord_hamming_eq
    (k := b) (pow_pos (by norm_num) (j + k)) (w := shortBase) (w' := largeBase)
  unfold PCP.DinurReingold.relDist
  rw [Fintype.card_fin]
  push_cast
  change (PCP.DinurReingold.hammingDistance
      (periodicWord (k := b) (pow_pos (by norm_num) (j + k)) shortBase)
      (periodicWord (k := b) (pow_pos (by norm_num) (j + k)) largeBase) : ℝ) /
      (b * (2 ^ (j + k)) : ℝ) = 1 / 2
  have hperiodic' :
      (PCP.DinurReingold.hammingDistance
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k)) shortBase)
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k)) largeBase) : ℝ) =
        (b : ℝ) * PCP.DinurReingold.hammingDistance shortBase largeBase := by
    exact_mod_cast hperiodic
  rw [hperiodic', hbase']
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hmR : (2 ^ (j + k) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The interleaving of two words of length `k`: `left` on the even positions, `right` on the odd
positions. -/
def interleaveWord {k : ℕ} (left right : Fin k → Bool) : Fin (k + k) → Bool :=
  fun i => if h : i.val % 2 = 0 then
      left ⟨i.val / 2, by omega⟩
    else right ⟨i.val / 2, by omega⟩

theorem interleaveWord_left {k : ℕ} (left right : Fin k → Bool) (i : Fin k) :
    interleaveWord left right ⟨2 * i.val, by omega⟩ = left i := by
  simp [interleaveWord]

theorem interleaveWord_right {k : ℕ} (left right : Fin k → Bool) (i : Fin k) :
    interleaveWord left right ⟨2 * i.val + 1, by omega⟩ = right i := by
  have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
  simp [interleaveWord, hdiv]

theorem periodicInterleave_even {k q : ℕ} (hk : 0 < k)
    (left right : Fin k → Bool) (i : Fin (q * k)) :
    periodicWord (k := q) (by omega : 0 < k + k) (interleaveWord left right)
        ⟨2 * i.val, by
          have hi := i.isLt
          have heq : q * (k + k) = 2 * (q * k) := by ring
          rw [heq]
          omega⟩ =
      periodicWord (k := q) hk left i := by
  simp only [periodicWord, interleaveWord]
  have hmod : (2 * i.val) % (k + k) = 2 * (i.val % k) := by
    rw [show k + k = 2 * k by omega]
    rw [Nat.mul_mod_mul_left]
  have hdiv : (2 * i.val % (k + k)) / 2 = i.val % k := by
    rw [hmod]
    simp
  simp [hmod]

theorem periodicInterleave_left_hamming_lower {k q : ℕ} (hk : 0 < k)
    (left right : Fin k → Bool)
    (left' right' : Fin (q * k) → Bool) :
    PCP.DinurReingold.hammingDistance
        (periodicWord (k := q) (by omega : 0 < k + k)
          (interleaveWord left right))
        (fun i : Fin (q * (k + k)) =>
          interleaveWord left' right'
            (Fin.cast (by ring : q * (k + k) = q * k + q * k) i)) ≥
      PCP.DinurReingold.hammingDistance (periodicWord (k := q) hk left) left' := by
  classical
  have hsum : q * (k + k) = q * k + q * k := by ring
  let A : Fin (q * (k + k)) → Bool :=
    periodicWord (k := q) (by omega : 0 < k + k) (interleaveWord left right)
  let B : Fin (q * (k + k)) → Bool := fun i =>
    interleaveWord left' right'
      (Fin.cast hsum i)
  let source : Finset (Fin (q * k)) :=
    Finset.univ.filter (fun i => periodicWord (k := q) hk left i ≠ left' i)
  let target : Finset (Fin (q * (k + k))) :=
    Finset.univ.filter (fun i => A i ≠ B i)
  let embed : Fin (q * k) → Fin (q * (k + k)) := fun i =>
    ⟨2 * i.val, by
      have hi := i.isLt
      rw [hsum]
      omega⟩
  have hembed : Function.Injective embed := by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (q * (k + k)) => z.val) h
    dsimp [embed] at hv
    omega
  have hsub : source.image embed ⊆ target := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hA : A (embed j) = periodicWord (k := q) hk left j := by
      exact periodicInterleave_even hk left right j
    have hB : B (embed j) = left' j := by
      dsimp [B, embed]
      simpa using interleaveWord_left left' right' j
    rw [hA, hB]
    exact hj'
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image embed).card := by
        symm
        exact Finset.card_image_of_injective source hembed
      _ ≤ target.card := Finset.card_le_card hsub
  change PCP.DinurReingold.hammingDistance A B ≥
    PCP.DinurReingold.hammingDistance (periodicWord (k := q) hk left) left'
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

theorem interleaveWord_hammingDistance_left {k : ℕ}
    (left left' right right' : Fin k → Bool) :
    PCP.DinurReingold.hammingDistance left left' ≤
      PCP.DinurReingold.hammingDistance (interleaveWord left right)
        (interleaveWord left' right') := by
  classical
  let source : Finset (Fin k) := Finset.univ.filter (fun i => left i ≠ left' i)
  let target : Finset (Fin (k + k)) :=
    Finset.univ.filter (fun i => interleaveWord left right i ≠
      interleaveWord left' right' i)
  let embed : Fin k → Fin (k + k) := fun i => ⟨2 * i.val, by omega⟩
  have hembed : Function.Injective embed := by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (k + k) => z.val) h
    dsimp [embed] at hv
    omega
  have hsub : source.image embed ⊆ target := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simpa [embed, interleaveWord, hdiv] using hj'
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image embed).card := by
        symm
        exact Finset.card_image_of_injective source hembed
      _ ≤ target.card := Finset.card_le_card hsub
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

theorem interleaveWord_hammingDistance_right {k : ℕ}
    (left left' right right' : Fin k → Bool) :
    PCP.DinurReingold.hammingDistance right right' ≤
      PCP.DinurReingold.hammingDistance (interleaveWord left right)
        (interleaveWord left' right') := by
  classical
  let source : Finset (Fin k) := Finset.univ.filter (fun i => right i ≠ right' i)
  let target : Finset (Fin (k + k)) :=
    Finset.univ.filter (fun i => interleaveWord left right i ≠
      interleaveWord left' right' i)
  let embed : Fin k → Fin (k + k) := fun i => ⟨2 * i.val + 1, by omega⟩
  have hembed : Function.Injective embed := by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (k + k) => z.val) h
    dsimp [embed] at hv
    omega
  have hsub : source.image embed ⊆ target := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simpa [embed, interleaveWord, hdiv] using hj'
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image embed).card := by
        symm
        exact Finset.card_image_of_injective source hembed
      _ ≤ target.card := Finset.card_le_card hsub
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

/-- The length of `eccStar D m`: twice the systematic Spielman block length at the scale
`dyadicScale m`. -/
def eccStarLength (D : StrongRecursiveData) (m : ℕ) : ℕ :=
  spielmanSystematicBlockLength D (dyadicScale m) +
    spielmanSystematicBlockLength D (dyadicScale m)

theorem eccStarLength_lower (D : StrongRecursiveData) {m : ℕ} :
    4 * m ≤ eccStarLength D m := by
  have hs : 2 * m ≤ dyadicScale m := by
    have h := dyadicScale_lower m
    omega
  have hK : dyadicScale m ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    simp [spielmanSystematicBlockLength]
  unfold eccStarLength
  calc
    4 * m ≤ 2 * dyadicScale m := by omega
    _ ≤ 2 * spielmanSystematicBlockLength D (dyadicScale m) :=
      Nat.mul_le_mul_left 2 hK
    _ = spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m) := by omega

theorem eccStarLength_upper (D : StrongRecursiveData) (m : ℕ) :
    eccStarLength D m ≤ 4 * (8 * D.n₀ + 1) * (2 * m + 1) := by
  have hblock := spielmanBlockLength_upper D (dyadicScale m)
  have hK : spielmanSystematicBlockLength D (dyadicScale m) ≤
      (8 * D.n₀ + 1) * dyadicScale m := by
    unfold spielmanSystematicBlockLength
    calc
      dyadicScale m + spielmanBlockLength D (dyadicScale m) ≤
          dyadicScale m + (8 * D.n₀) * dyadicScale m :=
        Nat.add_le_add_left hblock _
      _ = (8 * D.n₀ + 1) * dyadicScale m := by ring
  have hscale := dyadicScale_upper m
  unfold eccStarLength
  have htwo : spielmanSystematicBlockLength D (dyadicScale m) +
      spielmanSystematicBlockLength D (dyadicScale m) =
      2 * spielmanSystematicBlockLength D (dyadicScale m) := by omega
  rw [htwo]
  calc
    2 * spielmanSystematicBlockLength D (dyadicScale m) ≤
        2 * ((8 * D.n₀ + 1) * dyadicScale m) :=
      Nat.mul_le_mul_left 2 hK
    _ ≤ 2 * ((8 * D.n₀ + 1) * (2 * (2 * m + 1))) := by
      exact Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left (8 * D.n₀ + 1) hscale)
    _ = 4 * (8 * D.n₀ + 1) * (2 * m + 1) := by ring

theorem dyadicPayload_bound (m : ℕ) : m + 1 + m ≤ dyadicScale m := by
  have h := dyadicScale_lower m
  omega

theorem eccStarInnerLength_eq (D : StrongRecursiveData) (m : ℕ) :
    spielmanSystematicBlockLength D (dyadicScale m) =
      (8 * D.n₀ + 1) * dyadicScale m := by
  simpa [dyadicScale] using spielmanSystematicBlockLength_dyadic D (dyadicDimension m)

/-- The data track of `eccStar D m u`: the systematic Spielman encoding of the self-delimiting
block of `u`, padded to length `dyadicScale m`. -/
def eccStarData (D : StrongRecursiveData) (m : ℕ) (u : Fin m → Bool) :
    Fin (spielmanSystematicBlockLength D (dyadicScale m)) → Bool :=
  spielmanSystematicEncode D (dyadicScale m)
    (selfDelimitingPayload (N := dyadicScale m) u)

/-- The tag track of `eccStar D m`: the scale tag of `m` repeated periodically over the data
track's length. It does not depend on the message. -/
def eccStarTag (D : StrongRecursiveData) (m : ℕ) :
    Fin (spielmanSystematicBlockLength D (dyadicScale m)) → Bool :=
  periodicWord (dyadicScale_pos m) (hadamardTagFin (dyadicDimension m) m) ∘
    Fin.cast (eccStarInnerLength_eq D m)

theorem eccStarTag_apply (D : StrongRecursiveData) (m : ℕ)
    (i : Fin (spielmanSystematicBlockLength D (dyadicScale m))) :
    eccStarTag D m i =
      hadamardTagFin (dyadicDimension m) m
        ⟨i.val % dyadicScale m, Nat.mod_lt _ (dyadicScale_pos m)⟩ := by
  simp [eccStarTag, periodicWord]
  congr 1

/-- The tag track of a shorter length `m`, repeated periodically to the length of the tag track
of `m'`, is at relative distance `1/2` from the tag track of `m'`, when `m ≠ m'` and the tag
dimension of `m'` is at least that of `m`. -/
theorem eccStarTag_common_relDist (D : StrongRecursiveData) {j k m m' : ℕ}
    (hj : dyadicDimension m = j) (hj' : dyadicDimension m' = j + k)
    (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m') :
    PCP.DinurReingold.relDist
        (fun i : Fin (spielmanSystematicBlockLength D (dyadicScale m')) =>
          eccStarTag D m
            ⟨i.val % spielmanSystematicBlockLength D (dyadicScale m), by
              exact Nat.mod_lt _ (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))⟩)
        (eccStarTag D m') = 1 / 2 := by
  let b := 8 * D.n₀ + 1
  let N := 2 ^ j
  let M := 2 ^ (j + k)
  have hscale : dyadicScale m = N := by
    simp [N, dyadicScale, hj]
  have hscale' : dyadicScale m' = M := by
    simp [M, dyadicScale, hj']
  have hNdivM : N ∣ M := by
    refine ⟨2 ^ k, ?_⟩
    dsimp [N, M]
    rw [Nat.pow_add]
  have hshort : spielmanSystematicBlockLength D (dyadicScale m) = b * N := by
    rw [hscale]
    simpa [b, N] using spielmanSystematicBlockLength_dyadic D j
  have hlarge : spielmanSystematicBlockLength D (dyadicScale m') = b * M := by
    rw [hscale']
    simpa [b, M] using spielmanSystematicBlockLength_dyadic D (j + k)
  have htag_short (r : Fin (spielmanSystematicBlockLength D (dyadicScale m))) :
      eccStarTag D m r =
        hadamardTagFin j m
          ⟨r.val % N, Nat.mod_lt _ (by simp [N])⟩ := by
    cases hj
    have hi := eccStarTag_apply D m r
    simpa [N, hscale] using hi
  have htag_large (r : Fin (spielmanSystematicBlockLength D (dyadicScale m'))) :
      eccStarTag D m' r =
        hadamardTagFin (j + k) m'
          ⟨r.val % M, Nat.mod_lt _ (by simp [M])⟩ := by
    have hi := eccStarTag_apply D m' r
    let q : Fin (2 ^ dyadicDimension m') :=
      ⟨r.val % (2 ^ dyadicDimension m'), Nat.mod_lt _ (pow_pos (by norm_num) _ )⟩
    have hi' : eccStarTag D m' r = hadamardTagFin (dyadicDimension m') m' q := by
      simpa [q, dyadicScale] using hi
    have htag := hadamardTagFin_cast (m := m') hj' q
    have hq : Fin.cast (congrArg (fun x => 2 ^ x) hj') q =
        (⟨r.val % M, Nat.mod_lt _ (by simp [M])⟩ : Fin M) := by
      apply Fin.ext
      change r.val % (2 ^ dyadicDimension m') = r.val % (2 ^ (j + k))
      rw [hj']
    calc
      eccStarTag D m' r = hadamardTagFin (dyadicDimension m') m' q := hi'
      _ = hadamardTagFin (j + k) m'
          (Fin.cast (congrArg (fun x => 2 ^ x) hj') q) := htag
      _ = hadamardTagFin (j + k) m'
          ⟨r.val % M, Nat.mod_lt _ (by simp [M])⟩ := by
        rw [hq]
  let A : Fin (spielmanSystematicBlockLength D (dyadicScale m')) → Bool := fun i =>
    eccStarTag D m
      ⟨i.val % spielmanSystematicBlockLength D (dyadicScale m), by
        exact Nat.mod_lt _ (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))⟩
  let B : Fin (spielmanSystematicBlockLength D (dyadicScale m')) → Bool := eccStarTag D m'
  have hA :
      (fun i : Fin (b * M) => A (Fin.cast hlarge.symm i)) =
        periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (fun q : Fin M =>
            hadamardWord (zeroExtendWord (naturalBits j m))
              (finToBits (j + k) q)) := by
    funext i
    dsimp [A]
    rw [htag_short]
    dsimp [M]
    unfold periodicWord
    have hindex :
        (⟨i.val % spielmanSystematicBlockLength D (dyadicScale m) % N,
            Nat.mod_lt _ (by dsimp [N]; positivity)⟩ : Fin N) =
          (⟨(i.val % 2 ^ (j + k)) % N,
            Nat.mod_lt _ (by dsimp [N]; positivity)⟩ : Fin N) := by
      apply Fin.ext
      change i.val % spielmanSystematicBlockLength D (dyadicScale m) % N =
        (i.val % 2 ^ (j + k)) % N
      rw [hshort]
      rw [Nat.mod_mod_of_dvd i.val (by
        refine ⟨b, ?_⟩
        ring)]
      rw [Nat.mod_mod_of_dvd i.val hNdivM]
    rw [hindex]
    rw [hadamardTagFin_periodic_eq_add (j := j) (k := k) (m := m)
      ⟨i.val % 2 ^ (j + k), Nat.mod_lt _ (pow_pos (by norm_num) (j + k))⟩]
  have hB :
      (fun i : Fin (b * M) => B (Fin.cast hlarge.symm i)) =
        periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (hadamardTagFin (j + k) m') := by
    funext i
    dsimp [B]
    rw [htag_large]
    rfl
  have hcast := hammingDistance_fin_cast hlarge A B
  rw [hA, hB] at hcast
  have hrel := hadamard_periodic_common_relDist (b := b) (j := j) (k := k)
    (m := m) (m' := m') (by exact_mod_cast (show 0 < b by dsimp [b]; omega)) hm hm' hmm'
  change PCP.DinurReingold.relDist A B = 1 / 2
  unfold PCP.DinurReingold.relDist at hrel ⊢
  rw [Fintype.card_fin] at hrel ⊢
  have hcast' :
      (PCP.DinurReingold.hammingDistance
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (fun q : Fin M =>
            hadamardWord (zeroExtendWord (naturalBits j m))
              (finToBits (j + k) q)))
        (periodicWord (k := b) (pow_pos (by norm_num) (j + k))
          (hadamardTagFin (j + k) m')) : ℝ) =
      PCP.DinurReingold.hammingDistance A B := by
    exact_mod_cast hcast
  rw [hcast'] at hrel
  simpa [hlarge, b, M] using hrel

/-- The variable-length codeword of a message `u` of length `m`: the tag track `eccStarTag D m`
interleaved with the data track `eccStarData D m u`. -/
def eccStar (D : StrongRecursiveData) (m : ℕ) (u : Fin m → Bool) :
    Fin (eccStarLength D m) → Bool := by
  exact fun i => interleaveWord (eccStarTag D m) (eccStarData D m u) i

theorem eccStarLength_pos (D : StrongRecursiveData) (m : ℕ) :
    0 < eccStarLength D m := by
  unfold eccStarLength
  have hK := spielmanSystematicBlockLength_pos D (dyadicScale_pos m)
  omega

/-- The codeword `eccStar D m u` repeated and zero-padded to the common length `2 * t`, for any
`t ≥ eccStarLength D m`. -/
def eccStarPadded (D : StrongRecursiveData) (t m : ℕ)
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) : Fin (2 * t) → Bool :=
  paddedRepeat (eccStarLength_pos D m)
    (repeatCount_mul_le (eccStarLength_pos D m) hL) (eccStar D m u)

theorem eccStarPadded_odd_data {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool)
    (i : Fin (spielmanSystematicBlockLength D (dyadicScale m))) :
    eccStarPadded D t m hL u
        ⟨2 * i.val + 1, by
          have hL' := hL
          unfold eccStarLength at hL'
          omega⟩ = eccStarData D m u i := by
  have hL' := hL
  unfold eccStarLength at hL'
  let j : Fin (eccStarLength D m) := ⟨2 * i.val + 1, by
    unfold eccStarLength
    omega⟩
  have hidx :
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)) =
        Fin.castLE (by omega : eccStarLength D m ≤ 2 * t) j := by
    apply Fin.ext
    rfl
  have hblock := paddedRepeat_firstBlock (t := t)
    (L := eccStarLength D m) (eccStarLength_pos D m) hL
    (eccStar D m u) j
  have hjstar : eccStar D m u j = eccStarData D m u i := by
    have hj : j =
        (⟨2 * i.val + 1, by
          unfold eccStarLength
          omega⟩ : Fin (eccStarLength D m)) := by
      apply Fin.ext
      rfl
    rw [hj]
    unfold eccStar
    change interleaveWord (eccStarTag D m) (eccStarData D m u)
        (⟨2 * i.val + 1, by omega⟩ :
          Fin (spielmanSystematicBlockLength D (dyadicScale m) +
            spielmanSystematicBlockLength D (dyadicScale m))) = _
    exact interleaveWord_right _ _ i
  unfold eccStarPadded
  rw [hidx, hblock, hjstar]

/-- The negated odd positions of a word of length `2 * t`. On a padded codeword these are the
negated data-track bits, which begin with the self-delimiting block `1^m 0 u`, so the first
`true` sits at position `m`. -/
def eccStarDelimiterTrack {t : ℕ} (w : Fin (2 * t) → Bool) : Fin t → Bool :=
  fun i => !(w ⟨2 * i.val + 1, by omega⟩)

/-- The first position at which `eccStarDelimiterTrack w` is `true`, if any; on a padded codeword
this is the message length (`eccStarScaleRecognizer_valid`). -/
def eccStarScaleRecognizer {t : ℕ} (w : Fin (2 * t) → Bool) : Option (Fin t) :=
  Fin.find? (eccStarDelimiterTrack w)

theorem eccStarScaleRecognizer_eq_some_iff {t : ℕ}
    (w : Fin (2 * t) → Bool) (i : Fin t) :
    eccStarScaleRecognizer w = some i ↔
      eccStarDelimiterTrack w i = true ∧
        ∀ j : Fin t, j < i → eccStarDelimiterTrack w j = false := by
  exact Fin.find?_eq_some_iff

theorem eccStarPadded_delimiterTrack_prefix {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) (i : Fin m) :
    eccStarDelimiterTrack (eccStarPadded D t m hL u)
        ⟨i.val, by
          have hscale := dyadicScale_lower m
          have hKscale : dyadicScale m ≤
              spielmanSystematicBlockLength D (dyadicScale m) := by
            unfold spielmanSystematicBlockLength
            omega
          have hinner : m < eccStarLength D m := by
            unfold eccStarLength
            omega
          omega⟩ = false := by
  have hscale := dyadicScale_lower m
  have hKscale : dyadicScale m ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    unfold spielmanSystematicBlockLength
    omega
  have hK : m + 1 ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    omega
  have hL' := hL
  unfold eccStarLength at hL'
  let iK : Fin (spielmanSystematicBlockLength D (dyadicScale m)) :=
    ⟨i.val, by omega⟩
  have hidx :
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)) =
        (⟨2 * iK.val + 1, by omega⟩ : Fin (2 * t)) := by
    apply Fin.ext
    rfl
  have hdata : eccStarData D m u iK =
      selfDelimitingPayload (N := dyadicScale m) u ⟨i.val, by omega⟩ := by
    let x : Fin (dyadicScale m) := ⟨i.val, by omega⟩
    have hx : iK = Fin.castAdd (spielmanBlockLength D (dyadicScale m)) x := by
      apply Fin.ext
      rfl
    rw [hx]
    unfold eccStarData
    rw [spielmanSystematicEncode_left]
  have hpayload :
      selfDelimitingPayload (N := dyadicScale m) u ⟨i.val, by omega⟩ = true := by
    have hi :
        (⟨i.val, by omega⟩ : Fin (dyadicScale m)) =
          Fin.cast (Nat.add_sub_of_le (dyadicPayload_bound m))
            (Fin.castAdd (dyadicScale m - (m + 1 + m))
              (Fin.castAdd m i.castSucc)) := by
      apply Fin.ext
      rfl
    rw [hi]
    exact selfDelimitingPayload_prefix (dyadicPayload_bound m) u i
  unfold eccStarDelimiterTrack
  rw [hidx, eccStarPadded_odd_data, hdata, hpayload]
  rfl

theorem eccStarPadded_delimiterTrack_delimiter {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    eccStarDelimiterTrack (eccStarPadded D t m hL u)
        ⟨m, by
          have hscale := dyadicScale_lower m
          have hKscale : dyadicScale m ≤
              spielmanSystematicBlockLength D (dyadicScale m) := by
            unfold spielmanSystematicBlockLength
            omega
          have hinner : m < eccStarLength D m := by
            unfold eccStarLength
            omega
          omega⟩ = true := by
  have hscale := dyadicScale_lower m
  have hKscale : dyadicScale m ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    unfold spielmanSystematicBlockLength
    omega
  have hK : m + 1 ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    omega
  have hL' := hL
  unfold eccStarLength at hL'
  let iK : Fin (spielmanSystematicBlockLength D (dyadicScale m)) :=
    ⟨m, by omega⟩
  have hidx :
      (⟨2 * m + 1, by omega⟩ : Fin (2 * t)) =
        (⟨2 * iK.val + 1, by omega⟩ : Fin (2 * t)) := by
    apply Fin.ext
    rfl
  have hdata : eccStarData D m u iK =
      selfDelimitingPayload (N := dyadicScale m) u ⟨m, by omega⟩ := by
    let x : Fin (dyadicScale m) := ⟨m, by omega⟩
    have hx : iK = Fin.castAdd (spielmanBlockLength D (dyadicScale m)) x := by
      apply Fin.ext
      rfl
    rw [hx]
    unfold eccStarData
    rw [spielmanSystematicEncode_left]
  have hpayload :
      selfDelimitingPayload (N := dyadicScale m) u ⟨m, by omega⟩ = false := by
    have hi :
        (⟨m, by omega⟩ : Fin (dyadicScale m)) =
          Fin.cast (Nat.add_sub_of_le (dyadicPayload_bound m))
            (Fin.castAdd (dyadicScale m - (m + 1 + m))
              (Fin.castAdd m (Fin.last m))) := by
      apply Fin.ext
      rfl
    rw [hi]
    exact selfDelimitingPayload_delimiter (dyadicPayload_bound m) u
  unfold eccStarDelimiterTrack
  rw [hidx, eccStarPadded_odd_data, hdata, hpayload]
  rfl

/-- On the padded codeword of `u : Fin m → Bool`, the scale recognizer returns `m`. -/
theorem eccStarScaleRecognizer_valid {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    eccStarScaleRecognizer (eccStarPadded D t m hL u) =
      some (⟨m, by
        have hscale := dyadicScale_lower m
        have hKscale : dyadicScale m ≤
            spielmanSystematicBlockLength D (dyadicScale m) := by
          unfold spielmanSystematicBlockLength
          omega
        have hinner : m < eccStarLength D m := by
          unfold eccStarLength
          omega
        omega⟩ : Fin t) := by
  let r : Fin t := ⟨m, by
    have hscale := dyadicScale_lower m
    have hKscale : dyadicScale m ≤
        spielmanSystematicBlockLength D (dyadicScale m) := by
      unfold spielmanSystematicBlockLength
      omega
    have hinner : m < eccStarLength D m := by
      unfold eccStarLength
      omega
    omega⟩
  change eccStarScaleRecognizer (eccStarPadded D t m hL u) = some r
  dsimp [r]
  rw [eccStarScaleRecognizer_eq_some_iff]
  constructor
  · exact eccStarPadded_delimiterTrack_delimiter hL u
  · intro j hj
    have hjm : j.val < m := by omega
    have hp := eccStarPadded_delimiterTrack_prefix hL u ⟨j.val, hjm⟩
    unfold eccStarDelimiterTrack at hp ⊢
    simpa only [Fin.val_mk] using hp

/-- The `m` message bits read from the odd positions `2 (m + 1 + i) + 1` of a word, just after the
delimiter. -/
def eccStarMessage {t m : ℕ} (hmt : m + 1 + m ≤ t)
    (w : Fin (2 * t) → Bool) : Fin m → Bool :=
  fun i => w ⟨2 * (m + 1 + i.val) + 1, by omega⟩

/-- On the padded codeword of `u`, `eccStarMessage` returns `u`. -/
theorem eccStarMessage_valid {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    let hmt : m + 1 + m ≤ t := by
      have hscale := dyadicScale_lower m
      have hKscale : dyadicScale m ≤
          spielmanSystematicBlockLength D (dyadicScale m) := by
        unfold spielmanSystematicBlockLength
        omega
      have hL' := hL
      unfold eccStarLength at hL'
      omega
    eccStarMessage hmt (eccStarPadded D t m hL u) = u := by
  dsimp
  have hscale := dyadicScale_lower m
  have hKscale : dyadicScale m ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    unfold spielmanSystematicBlockLength
    omega
  have hK : m + 1 ≤ spielmanSystematicBlockLength D (dyadicScale m) := by
    omega
  have hL' := hL
  unfold eccStarLength at hL'
  funext i
  let iK : Fin (spielmanSystematicBlockLength D (dyadicScale m)) :=
    ⟨m + 1 + i.val, by omega⟩
  have hidx :
      (⟨2 * (m + 1 + i.val) + 1, by omega⟩ : Fin (2 * t)) =
        (⟨2 * iK.val + 1, by omega⟩ : Fin (2 * t)) := by
    apply Fin.ext
    rfl
  have hdata : eccStarData D m u iK =
      selfDelimitingPayload (N := dyadicScale m) u
        ⟨m + 1 + i.val, by omega⟩ := by
    let x : Fin (dyadicScale m) := ⟨m + 1 + i.val, by omega⟩
    have hx : iK = Fin.castAdd (spielmanBlockLength D (dyadicScale m)) x := by
      apply Fin.ext
      rfl
    rw [hx]
    unfold eccStarData
    rw [spielmanSystematicEncode_left]
  have hpayload :
      selfDelimitingPayload (N := dyadicScale m) u
          ⟨m + 1 + i.val, by omega⟩ = u i := by
    have hi :
        (⟨m + 1 + i.val, by omega⟩ : Fin (dyadicScale m)) =
          Fin.cast (Nat.add_sub_of_le (dyadicPayload_bound m))
            (Fin.castAdd (dyadicScale m - (m + 1 + m))
              (Fin.natAdd (m + 1) i)) := by
      apply Fin.ext
      rfl
    rw [hi]
    exact selfDelimitingPayload_message (dyadicPayload_bound m) u i
  unfold eccStarMessage
  rw [hidx, eccStarPadded_odd_data hL u iK, hdata, hpayload]

/-- The result of parsing a word of length `2 * t`: a scale `scale < t`, the bound
`scale + 1 + scale ≤ t` needed to read the message, and the `scale` message bits. -/
structure ECCStarParsed (t : ℕ) where
  scale : Fin t
  fits : scale.val + 1 + scale.val ≤ t
  message : Fin scale.val → Bool

/-- Parse a word of length `2 * t`: find the scale with `eccStarScaleRecognizer`, check that the
message fits, and read it with `eccStarMessage`. -/
def eccStarParse {t : ℕ} (w : Fin (2 * t) → Bool) : Option (ECCStarParsed t) :=
  match eccStarScaleRecognizer w with
  | none => none
  | some m =>
      if hmt : m.val + 1 + m.val ≤ t then
        some { scale := m, fits := hmt, message := eccStarMessage hmt w }
      else none

/-- Parsing the padded codeword of `u : Fin m → Bool` returns the scale `m` and the message `u`. -/
theorem eccStarParse_valid {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    let r : Fin t := ⟨m, by
      have hscale := dyadicScale_lower m
      have hKscale : dyadicScale m ≤
          spielmanSystematicBlockLength D (dyadicScale m) := by
        unfold spielmanSystematicBlockLength
        omega
      have hinner : m < eccStarLength D m := by
        unfold eccStarLength
        omega
      omega⟩
    let hmt : r.val + 1 + r.val ≤ t := by
      change m + 1 + m ≤ t
      have hscale := dyadicScale_lower m
      have hKscale : dyadicScale m ≤
          spielmanSystematicBlockLength D (dyadicScale m) := by
        unfold spielmanSystematicBlockLength
        omega
      have hL' := hL
      unfold eccStarLength at hL'
      omega
    eccStarParse (eccStarPadded D t m hL u) = some ⟨r, hmt, u⟩ := by
  dsimp
  have hrec := eccStarScaleRecognizer_valid hL u
  unfold eccStarParse
  rw [hrec]
  dsimp
  split
  · rename_i hmt
    have hmessage :
        eccStarMessage hmt (eccStarPadded D t m hL u) = u := by
      simpa using (eccStarMessage_valid hL u)
    have hs := congrArg (fun f : Fin m → Bool =>
      (some (ECCStarParsed.mk (⟨m, by omega⟩ : Fin t) hmt f) :
        Option (ECCStarParsed t))) hmessage
    simpa using hs
  · rename_i hmt
    have hfit : m + 1 + m ≤ t := by
      have hscale := dyadicScale_lower m
      have hKscale : dyadicScale m ≤
          spielmanSystematicBlockLength D (dyadicScale m) := by
        unfold spielmanSystematicBlockLength
        omega
      have hL' := hL
      unfold eccStarLength at hL'
      omega
    exact (hmt hfit).elim

/-- Boolean equality by a single finite scan of two words of the same length. -/
def eccStarWordEqual {n : ℕ} (w w' : Fin n → Bool) : Bool :=
  decide (PCP.DinurReingold.hammingDistance w w' = 0)

theorem eccStarWordEqual_eq_true_iff {n : ℕ} (w w' : Fin n → Bool) :
    eccStarWordEqual w w' = true ↔ w = w' := by
  classical
  unfold eccStarWordEqual
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    funext i
    by_contra hne
    have hi : i ∈ (Finset.univ.filter (fun j => w j ≠ w' j)) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hcard : 0 < (Finset.univ.filter (fun j => w j ≠ w' j)).card :=
      Finset.card_pos.mpr ⟨i, hi⟩
    have hdist : 0 < PCP.DinurReingold.hammingDistance w w' := by
      simpa [PCP.DinurReingold.hammingDistance] using hcard
    omega
  · intro h
    subst w'
    simp [PCP.DinurReingold.hammingDistance]

/-- The recognizer for padded `eccStar` codewords: parse the word, re-encode the parsed message
with `eccStarPadded` and compare with the input. -/
def eccStarRecognize (D : StrongRecursiveData) {t : ℕ}
    (w : Fin (2 * t) → Bool) : Bool :=
  match eccStarParse w with
  | none => false
  | some parsed =>
      if hL : eccStarLength D parsed.scale.val ≤ t then
        eccStarWordEqual w
          (eccStarPadded D t parsed.scale.val hL parsed.message)
      else false

theorem eccStarRecognize_valid {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    eccStarRecognize D (eccStarPadded D t m hL u) = true := by
  unfold eccStarRecognize
  rw [eccStarParse_valid hL u]
  dsimp
  split
  · rename_i hL'
    rw [eccStarWordEqual_eq_true_iff]
  · rename_i hL'
    exact (hL' hL).elim

/-- `eccStarRecognize D` accepts exactly the padded codewords `eccStarPadded D t m hL u` with
`m < t`. -/
theorem eccStarRecognize_eq_true_iff {D : StrongRecursiveData} {t : ℕ}
    (w : Fin (2 * t) → Bool) :
    eccStarRecognize D w = true ↔
      ∃ (m : Fin t) (hL : eccStarLength D m.val ≤ t) (u : Fin m.val → Bool),
        w = eccStarPadded D t m.val hL u := by
  constructor
  · intro hw
    unfold eccStarRecognize at hw
    cases hparse : eccStarParse w with
    | none =>
        rw [hparse] at hw
        simp at hw
    | some parsed =>
        rw [hparse] at hw
        dsimp at hw
        by_cases hL : eccStarLength D parsed.scale.val ≤ t
        · rw [dite_eq_left hL] at hw
          have heq := (eccStarWordEqual_eq_true_iff w
            (eccStarPadded D t parsed.scale.val hL parsed.message)).mp hw
          exact ⟨parsed.scale, hL, parsed.message, heq⟩
        · rw [dite_eq_right hL] at hw
          simp at hw
  · rintro ⟨m, hL, u, rfl⟩
    exact eccStarRecognize_valid (m := m.val) hL u

theorem eccStarPadded_apply_block {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) (i : Fin (2 * t)) :
    eccStarPadded D t m hL u i =
      (Fin.append
        (periodicWord (k := repeatCount t (eccStarLength D m))
          (eccStarLength_pos D m) (eccStar D m u))
        (fun _ : Fin (2 * t - repeatCount t (eccStarLength D m) * eccStarLength D m) => false))
        (Fin.cast (Nat.add_sub_of_le
          (repeatCount_mul_le (eccStarLength_pos D m) hL)).symm i) := rfl

/-- Same-length separation: distinct messages of length `m` have `eccStar` codewords at Hamming
distance at least `recursiveDistanceConstant D * 8n₀ * dyadicScale m`, from the data track. -/
theorem eccStar_sameScale_hamming_lower (D : StrongRecursiveData) (m : ℕ)
    (u v : Fin m → Bool) (huv : u ≠ v) :
    recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) ≤
      PCP.DinurReingold.hammingDistance (eccStar D m u) (eccStar D m v) := by
  have hpayload :
      selfDelimitingPayload (N := dyadicScale m) u ≠
        selfDelimitingPayload (N := dyadicScale m) v := by
    intro h
    exact huv ((selfDelimitingPayload_injective (dyadicPayload_bound m)) h)
  have hdata := spielmanSystematicEncode_hamming_lower D (dyadicScale_pos m)
    (selfDelimitingPayload (N := dyadicScale m) u)
    (selfDelimitingPayload (N := dyadicScale m) v) hpayload
  have hcode : spielmanBlockLength D (dyadicScale m) =
      (8 * D.n₀) * dyadicScale m := by
    simpa [dyadicScale] using spielmanBlockLength_dyadic D (dyadicDimension m)
  have hdata' :
      recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) ≤
        (PCP.RobustLTC.hammingDistance (eccStarData D m u) (eccStarData D m v) : ℝ) := by
    change recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (spielmanSystematicEncode D (dyadicScale m)
          (selfDelimitingPayload (N := dyadicScale m) u))
        (spielmanSystematicEncode D (dyadicScale m)
          (selfDelimitingPayload (N := dyadicScale m) v)) : ℝ)
    calc
      recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) =
          recursiveDistanceConstant D * (spielmanBlockLength D (dyadicScale m) : ℝ) := by
            rw [hcode]
            push_cast
            ring
      _ ≤ _ := hdata
  have hinter := interleaveWord_hammingDistance_right
    (eccStarTag D m) (eccStarTag D m) (eccStarData D m u) (eccStarData D m v)
  have hinter' :
      (PCP.RobustLTC.hammingDistance (eccStarData D m u) (eccStarData D m v) : ℝ) ≤
        PCP.RobustLTC.hammingDistance (eccStar D m u) (eccStar D m v) := by
    change (PCP.DinurReingold.hammingDistance (eccStarData D m u) (eccStarData D m v) : ℝ) ≤
      PCP.DinurReingold.hammingDistance (eccStar D m u) (eccStar D m v)
    have heccu : eccStar D m u =
        interleaveWord (eccStarTag D m) (eccStarData D m u) := by rfl
    have heccv : eccStar D m v =
        interleaveWord (eccStarTag D m) (eccStarData D m v) := by rfl
    rw [heccu, heccv]
    exact_mod_cast hinter
  change recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) ≤
    (PCP.RobustLTC.hammingDistance (eccStarData D m u) (eccStarData D m v) : ℝ) at hdata'
  change recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ) ≤
    (PCP.RobustLTC.hammingDistance (eccStar D m u) (eccStar D m v) : ℝ)
  exact hdata'.trans hinter'

/-- Cross-length separation: for `m ≠ m'` with tag dimensions `j` and `j + k`, the codeword of `u`
repeated `2^k` times and the codeword of `v` are at Hamming distance at least a quarter of their
common length, from the tag tracks. -/
theorem eccStar_crossScale_hamming_lower {D : StrongRecursiveData} {j k m m' : ℕ}
    (hj : dyadicDimension m = j) (hj' : dyadicDimension m' = j + k)
    (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m')
    (u : Fin m → Bool) (v : Fin m' → Bool) :
    ((eccStarLength D m' : ℝ) / 4) ≤
      (PCP.DinurReingold.hammingDistance
        (periodicWord (k := 2 ^ k) (eccStarLength_pos D m) (eccStar D m u))
        (fun i : Fin ((2 ^ k) * eccStarLength D m) =>
          eccStar D m' v (Fin.cast (by
            unfold eccStarLength
            rw [eccStarInnerLength_eq D m, eccStarInnerLength_eq D m']
            simp [dyadicScale, hj, hj']
            rw [Nat.pow_add]
            ring) i)) : ℝ) := by
  let b := 8 * D.n₀ + 1
  let N := 2 ^ j
  let M := 2 ^ (j + k)
  let q := 2 ^ k
  have hshortInner : spielmanSystematicBlockLength D (dyadicScale m) = b * N := by
    rw [show dyadicScale m = N by simp [N, dyadicScale, hj]]
    simpa [b, N] using spielmanSystematicBlockLength_dyadic D j
  have hlargeInner : spielmanSystematicBlockLength D (dyadicScale m') = b * M := by
    rw [show dyadicScale m' = M by simp [M, dyadicScale, hj']]
    simpa [b, M] using spielmanSystematicBlockLength_dyadic D (j + k)
  have hshortFull : eccStarLength D m = 2 * (b * N) := by
    unfold eccStarLength
    rw [hshortInner]
    omega
  have hlargeFull : eccStarLength D m' = 2 * (b * M) := by
    unfold eccStarLength
    rw [hlargeInner]
    omega
  have hinnerCast : q * spielmanSystematicBlockLength D (dyadicScale m) =
      spielmanSystematicBlockLength D (dyadicScale m') := by
    rw [hshortInner, hlargeInner]
    dsimp [q, N, M]
    rw [Nat.pow_add]
    ring
  have hfullCast : q * eccStarLength D m = eccStarLength D m' := by
    rw [hshortFull, hlargeFull]
    dsimp [q, N, M]
    rw [Nat.pow_add]
    ring
  let left' : Fin (q * spielmanSystematicBlockLength D (dyadicScale m)) → Bool :=
    fun i => eccStarTag D m'
      (Fin.cast hinnerCast i)
  let right' : Fin (q * spielmanSystematicBlockLength D (dyadicScale m)) → Bool :=
    fun i => eccStarData D m' v
      (Fin.cast hinnerCast i)
  have htag :
      PCP.DinurReingold.relDist
        (fun i : Fin (spielmanSystematicBlockLength D (dyadicScale m')) =>
          eccStarTag D m
            ⟨i.val % spielmanSystematicBlockLength D (dyadicScale m), by
              exact Nat.mod_lt _ (spielmanSystematicBlockLength_pos D
                (dyadicScale_pos m))⟩)
        (eccStarTag D m') = 1 / 2 :=
    eccStarTag_common_relDist D hj hj' hm hm' hmm'
  have htag' :
      (PCP.DinurReingold.hammingDistance
        (periodicWord (k := q)
          (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))
          (eccStarTag D m))
        left' : ℝ) =
        (spielmanSystematicBlockLength D (dyadicScale m') : ℝ) / 2 := by
    let A : Fin (spielmanSystematicBlockLength D (dyadicScale m')) → Bool := fun i =>
      eccStarTag D m
        ⟨i.val % spielmanSystematicBlockLength D (dyadicScale m), by
          exact Nat.mod_lt _ (spielmanSystematicBlockLength_pos D
            (dyadicScale_pos m))⟩
    let B : Fin (spielmanSystematicBlockLength D (dyadicScale m')) → Bool :=
      eccStarTag D m'
    have htag_hamming :
        (PCP.DinurReingold.hammingDistance A B : ℝ) =
          (spielmanSystematicBlockLength D (dyadicScale m') : ℝ) / 2 := by
      have htag0 := htag
      unfold PCP.DinurReingold.relDist at htag0
      rw [Fintype.card_fin] at htag0
      have hden :
          ((spielmanSystematicBlockLength D (dyadicScale m') : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt
          (spielmanSystematicBlockLength_pos D (dyadicScale_pos m')))
      have h' := (div_eq_iff hden).mp htag0
      norm_num at h'
      ring_nf at h' ⊢
      simpa [A, B] using h'
    have hcast := hammingDistance_fin_cast hinnerCast
      (periodicWord (k := q)
        (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))
        (eccStarTag D m))
      (fun i => eccStarTag D m' (Fin.cast hinnerCast i))
    have hleft :
        (fun i : Fin (spielmanSystematicBlockLength D (dyadicScale m')) =>
          periodicWord (k := q)
            (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))
            (eccStarTag D m)
            (Fin.cast hinnerCast.symm i)) = A := by
      funext i
      dsimp [A]
      simp [periodicWord]
    have hright :
        (fun i : Fin (spielmanSystematicBlockLength D (dyadicScale m')) =>
          (fun z => eccStarTag D m' (Fin.cast hinnerCast z))
            (Fin.cast hinnerCast.symm i)) = B := by
      funext i
      dsimp [B]
    rw [hleft, hright] at hcast
    rw [← hcast]
    exact htag_hamming
  have hgeneric := periodicInterleave_left_hamming_lower
    (k := spielmanSystematicBlockLength D (dyadicScale m)) (q := q)
    (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))
    (eccStarTag D m) (eccStarData D m u) left' right'
  have hsum :
      q * (spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m)) =
          q * spielmanSystematicBlockLength D (dyadicScale m) +
          q * spielmanSystematicBlockLength D (dyadicScale m) := by ring
  have hfullSum :
      q * (spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m)) =
        eccStarLength D m' := by
    change q * eccStarLength D m = eccStarLength D m'
    exact hfullCast
  have hlargeLen :
      eccStarLength D m' =
        spielmanSystematicBlockLength D (dyadicScale m') +
          spielmanSystematicBlockLength D (dyadicScale m') := by
    rfl
  have hfullBlock :
      q * (spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m)) =
        spielmanSystematicBlockLength D (dyadicScale m') +
          spielmanSystematicBlockLength D (dyadicScale m') :=
    hfullSum.trans hlargeLen
  have htarget :
      (fun i : Fin (q *
          (spielmanSystematicBlockLength D (dyadicScale m) +
            spielmanSystematicBlockLength D (dyadicScale m))) =>
        interleaveWord left' right' (Fin.cast hsum i)) =
      (fun i : Fin (q *
          (spielmanSystematicBlockLength D (dyadicScale m) +
            spielmanSystematicBlockLength D (dyadicScale m))) =>
        interleaveWord (eccStarTag D m') (eccStarData D m' v)
          (Fin.cast hfullBlock i)) := by
    funext i
    dsimp [left', right']
    simp [interleaveWord]
  have hgenR :
      (spielmanSystematicBlockLength D (dyadicScale m') : ℝ) / 2 ≤
        (PCP.DinurReingold.hammingDistance
          (periodicWord (k := q) (eccStarLength_pos D m)
            (interleaveWord (eccStarTag D m) (eccStarData D m u)))
          (fun i : Fin (q *
            (spielmanSystematicBlockLength D (dyadicScale m) +
              spielmanSystematicBlockLength D (dyadicScale m))) =>
            interleaveWord left' right' (Fin.cast hsum i)) : ℝ) := by
    calc
      (spielmanSystematicBlockLength D (dyadicScale m') : ℝ) / 2 =
          (PCP.DinurReingold.hammingDistance
            (periodicWord (k := q)
              (spielmanSystematicBlockLength_pos D (dyadicScale_pos m))
              (eccStarTag D m)) left' : ℝ) := htag'.symm
      _ ≤ _ := by exact_mod_cast hgeneric
  have hlength :
      (eccStarLength D m' : ℝ) / 4 =
        (spielmanSystematicBlockLength D (dyadicScale m') : ℝ) / 2 := by
    rw [hlargeFull, hlargeInner]
    push_cast
    ring
  have hsource :
      periodicWord (k := q) (eccStarLength_pos D m)
          (interleaveWord (eccStarTag D m) (eccStarData D m u)) =
        periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u) := by
    rfl
  have hcurrent :
      (fun i : Fin (q *
          (spielmanSystematicBlockLength D (dyadicScale m) +
            spielmanSystematicBlockLength D (dyadicScale m))) =>
        eccStar D m' v (Fin.cast hfullCast i)) =
      (fun i : Fin (q *
          (spielmanSystematicBlockLength D (dyadicScale m) +
            spielmanSystematicBlockLength D (dyadicScale m))) =>
        interleaveWord (eccStarTag D m') (eccStarData D m' v)
          (Fin.cast hfullBlock i)) := by
    funext i
    change interleaveWord (eccStarTag D m') (eccStarData D m' v)
        (Fin.cast hlargeLen (Fin.cast hfullCast i)) =
      interleaveWord (eccStarTag D m') (eccStarData D m' v)
        (Fin.cast hfullBlock i)
    have hi : Fin.cast hlargeLen (Fin.cast hfullCast i) =
        Fin.cast hfullBlock i := by
      apply Fin.ext
      rfl
    rw [hi]
  rw [htarget] at hgenR
  rw [hsource] at hgenR
  rw [← hcurrent] at hgenR
  rw [hlength]
  exact hgenR



/-- Cross-length separation after padding: padded codewords of messages of distinct lengths `m`
and `m'` (with tag dimension of `m` at most that of `m'`) are at Hamming distance at least
`t / 8`. -/
theorem eccStarPadded_crossScale_hamming_lower {D : StrongRecursiveData} {t j k m m' : ℕ}
    (hj : dyadicDimension m = j) (hj' : dyadicDimension m' = j + k)
    (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m')
    (hshort : eccStarLength D m ≤ t) (hlarge : eccStarLength D m' ≤ t)
    (u : Fin m → Bool) (v : Fin m' → Bool) :
    (t : ℝ) / 8 ≤
      (PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hshort u)
        (eccStarPadded D t m' hlarge v) : ℝ) := by
  let b := 8 * D.n₀ + 1
  let N := 2 ^ j
  let M := 2 ^ (j + k)
  let q := 2 ^ k
  let Ls := eccStarLength D m
  let Ll := eccStarLength D m'
  let r := t / Ll
  have hshortInner : spielmanSystematicBlockLength D (dyadicScale m) = b * N := by
    rw [show dyadicScale m = N by simp [N, dyadicScale, hj]]
    simpa [b, N] using spielmanSystematicBlockLength_dyadic D j
  have hlargeInner : spielmanSystematicBlockLength D (dyadicScale m') = b * M := by
    rw [show dyadicScale m' = M by simp [M, dyadicScale, hj']]
    simpa [b, M] using spielmanSystematicBlockLength_dyadic D (j + k)
  have hshortFull : Ls = 2 * (b * N) := by
    dsimp [Ls]
    unfold eccStarLength
    rw [hshortInner]
    omega
  have hlargeFull : Ll = 2 * (b * M) := by
    dsimp [Ll]
    unfold eccStarLength
    rw [hlargeInner]
    omega
  have hinnerCast : q * spielmanSystematicBlockLength D (dyadicScale m) =
      spielmanSystematicBlockLength D (dyadicScale m') := by
    rw [hshortInner, hlargeInner]
    dsimp [q, N, M]
    rw [Nat.pow_add]
    ring
  have hfullCast : q * Ls = Ll := by
    rw [hshortFull, hlargeFull]
    dsimp [q, N, M]
    rw [Nat.pow_add]
    ring
  have hLspos : 0 < Ls := eccStarLength_pos D m
  have hLlpos : 0 < Ll := eccStarLength_pos D m'
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hNM : N ≤ M := by
    dsimp [N, M]
    rw [Nat.pow_add]
    have hq0 : 0 < 2 ^ k := by positivity
    have hq1 : 1 ≤ 2 ^ k := by omega
    have := Nat.mul_le_mul_left (2 ^ j) hq1
    simpa [Nat.mul_comm] using this
  have hLsLl : Ls ≤ Ll := by
    rw [hshortFull, hlargeFull]
    have hb := Nat.mul_le_mul_left b hNM
    have hb2 := Nat.mul_le_mul_left 2 hb
    simpa [Nat.mul_assoc] using hb2
  have hrLl : r * Ll ≤ t := by
    exact Nat.div_mul_le_self t Ll
  have hrLs : r * Ls ≤ t := by
    exact (Nat.mul_le_mul_left r hLsLl).trans hrLl
  have hprefix : r * Ll ≤ 2 * t := by omega
  let blockShort : Fin Ll → Bool := fun i =>
    periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u)
      (Fin.cast hfullCast.symm i)
  let blockLarge : Fin Ll → Bool := eccStar D m' v
  have hshortPrefix (i : Fin (r * Ll)) :
      eccStarPadded D t m hshort u (Fin.castLE hprefix i) =
        periodicWord (k := r)
          hLlpos
          (fun z : Fin Ll =>
            periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u)
              (Fin.cast hfullCast.symm z)) i := by
    let hlen : r * Ll = (r * q) * Ls := by
      rw [← hfullCast]
      ring
    let z : Fin ((r * q) * Ls) := ⟨i.val, by
      rw [← hlen]
      exact i.isLt⟩
    have hp := paddedRepeat_prefix_eq_periodic
      (t := t) (L := Ls) (r := r * q) (eccStarLength_pos D m)
      (repeatCount_mul_le (eccStarLength_pos D m) hshort) (by
        rw [← hlen]
        exact hrLl) (eccStar D m u) z
    have hz :
        Fin.castLE (by omega : (r * q) * Ls ≤ 2 * t) z =
          Fin.castLE hprefix i := by
      apply Fin.ext
      rfl
    change paddedRepeat (eccStarLength_pos D m)
        (repeatCount_mul_le (eccStarLength_pos D m) hshort)
        (eccStar D m u) (Fin.castLE hprefix i) = _
    rw [← hz]
    calc
      paddedRepeat (eccStarLength_pos D m)
          (repeatCount_mul_le (eccStarLength_pos D m) hshort)
          (eccStar D m u) (Fin.castLE (by omega : (r * q) * Ls ≤ 2 * t) z) =
          periodicWord (k := r * q) (eccStarLength_pos D m)
            (eccStar D m u) z := hp
      _ = periodicWord (k := r) hLlpos blockShort i := by
        have hz' : z = Fin.cast hlen i := by
          apply Fin.ext
          rfl
        rw [hz']
        have hreb := periodicWord_reblock
          (eccStarLength_pos D m) hLlpos hfullCast
          (eccStar D m u) i
        convert hreb using 1
  have hlargePrefix (i : Fin (r * Ll)) :
      eccStarPadded D t m' hlarge v (Fin.castLE hprefix i) =
        periodicWord (k := r) (eccStarLength_pos D m')
          (eccStar D m' v) i := by
    simpa [eccStarPadded] using
      (paddedRepeat_prefix_eq_periodic
        (t := t) (L := Ll) (r := r) (eccStarLength_pos D m')
        (repeatCount_mul_le (eccStarLength_pos D m') hlarge) hrLl
        (eccStar D m' v) i)
  have hblock : (Ll : ℝ) / 4 ≤
      (PCP.DinurReingold.hammingDistance blockShort blockLarge : ℝ) := by
    have hcross := eccStar_crossScale_hamming_lower
      (D := D) (j := j) (k := k) (m := m) (m' := m')
      hj hj' hm hm' hmm' u v
    have hcast := hammingDistance_fin_cast hfullCast
      (periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u))
      (fun i => eccStar D m' v (Fin.cast hfullCast i))
    have hcast' :
        (PCP.DinurReingold.hammingDistance blockShort blockLarge : ℝ) =
          (PCP.DinurReingold.hammingDistance
            (periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u))
            (fun i => eccStar D m' v (Fin.cast hfullCast i)) : ℝ) := by
      have hleft :
          (fun i : Fin Ll =>
            periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u)
              (Fin.cast hfullCast.symm i)) = blockShort := by
        rfl
      have hright :
          (fun i : Fin Ll =>
            (fun z => eccStar D m' v (Fin.cast hfullCast z))
              (Fin.cast hfullCast.symm i)) = blockLarge := by
        funext i
        dsimp [blockLarge]
      rw [hleft, hright] at hcast
      exact_mod_cast hcast
    calc
      (Ll : ℝ) / 4 ≤
          (PCP.DinurReingold.hammingDistance
            (periodicWord (k := q) (eccStarLength_pos D m) (eccStar D m u))
            (fun i => eccStar D m' v (Fin.cast hfullCast i)) : ℝ) := by
        simpa [Ll] using hcross
      _ = _ := hcast'.symm
  have hprefixNat :
      PCP.DinurReingold.hammingDistance
        (fun i : Fin (r * Ll) =>
          eccStarPadded D t m hshort u (Fin.castLE hprefix i))
        (fun i : Fin (r * Ll) =>
          eccStarPadded D t m' hlarge v (Fin.castLE hprefix i)) ≤
      PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hshort u) (eccStarPadded D t m' hlarge v) := by
    exact hammingDistance_fin_prefix_le hprefix _ _
  have hprefixReal :
      (PCP.DinurReingold.hammingDistance
        (fun i : Fin (r * Ll) =>
          eccStarPadded D t m hshort u (Fin.castLE hprefix i))
        (fun i : Fin (r * Ll) =>
          eccStarPadded D t m' hlarge v (Fin.castLE hprefix i)) : ℝ) ≤
      (PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hshort u) (eccStarPadded D t m' hlarge v) : ℝ) := by
    exact_mod_cast hprefixNat
  have hrepeat :
      (r : ℝ) * ((Ll : ℝ) / 4) ≤
        (PCP.DinurReingold.hammingDistance
          (fun i : Fin (r * Ll) =>
            eccStarPadded D t m hshort u (Fin.castLE hprefix i))
          (fun i : Fin (r * Ll) =>
            eccStarPadded D t m' hlarge v (Fin.castLE hprefix i)) : ℝ) := by
    rw [show (fun i : Fin (r * Ll) =>
      eccStarPadded D t m hshort u (Fin.castLE hprefix i)) =
        periodicWord (k := r) hLlpos
          blockShort by
          funext i
          exact hshortPrefix i]
    rw [show (fun i : Fin (r * Ll) =>
      eccStarPadded D t m' hlarge v (Fin.castLE hprefix i)) =
        periodicWord (k := r) (eccStarLength_pos D m')
          blockLarge by
          funext i
          exact hlargePrefix i]
    rw [periodicWord_hamming_eq hLlpos]
    have hblock' := hblock
    exact_mod_cast (mul_le_mul_of_nonneg_left hblock' (by positivity : (0 : ℝ) ≤ r))
  have hcount : t ≤ 2 * (r * Ll) := by
    have hdiv : r * Ll + t % Ll = t := by
      dsimp [r]
      calc
        t / Ll * Ll + t % Ll = t % Ll + Ll * (t / Ll) := by ac_rfl
        _ = t := Nat.mod_add_div _ _
    have hmod := Nat.mod_lt t hLlpos
    have hr : 1 ≤ r := by
      dsimp [r]
      apply (Nat.le_div_iff_mul_le hLlpos).2
      simpa using hlarge
    have hrl : Ll ≤ r * Ll := by
      have := Nat.mul_le_mul_right Ll hr
      simpa using this
    omega
  have hcountReal : (t : ℝ) / 8 ≤ (r : ℝ) * ((Ll : ℝ) / 4) := by
    have hcount' : (t : ℝ) ≤ 2 * ((r : ℝ) * Ll) := by
      exact_mod_cast hcount
    nlinarith
  exact hcountReal.trans (hrepeat.trans hprefixReal)

/-- Padded codewords of messages of distinct lengths `m` and `m'` (with tag dimension of `m` at most
that of `m'`) are at relative distance at least `1/16`. -/
theorem eccStarPadded_crossScale_relativeDistance_lower
    {D : StrongRecursiveData} {t j k m m' : ℕ}
    (hj : dyadicDimension m = j) (hj' : dyadicDimension m' = j + k)
    (hm : m < 2 ^ j) (hm' : m' < 2 ^ (j + k)) (hmm' : m ≠ m')
    (hshort : eccStarLength D m ≤ t) (hlarge : eccStarLength D m' ≤ t)
    (u : Fin m → Bool) (v : Fin m' → Bool) :
    (1 / 16 : ℝ) ≤
      PCP.RobustLTC.relativeDistance
        (eccStarPadded D t m hshort u) (eccStarPadded D t m' hlarge v) := by
  have hcross := eccStarPadded_crossScale_hamming_lower hj hj' hm hm' hmm'
    hshort hlarge u v
  have hpos := eccStarLength_pos D m
  have htpos : 0 < t := lt_of_lt_of_le hpos hshort
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have hden : 0 < ((2 * t : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by norm_num) htpos)
  apply (le_div_iff₀ hden).2
  calc
    (1 / 16 : ℝ) * ((2 * t : ℕ) : ℝ) = (t : ℝ) / 8 := by norm_num; ring
    _ ≤ (PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hshort u) (eccStarPadded D t m' hlarge v) : ℝ) := hcross


theorem eccStarPadded_sameScale_hamming_lower {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u v : Fin m → Bool) (huv : u ≠ v) :
    (repeatCount t (eccStarLength D m) : ℝ) *
        (recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ)) ≤
      (PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hL u) (eccStarPadded D t m hL v) : ℝ) := by
  have hbase := eccStar_sameScale_hamming_lower D m u v huv
  have hrep := paddedRepeat_hamming_lower_mul
    (eccStarLength_pos D m) hL (eccStar D m u) (eccStar D m v)
  have hrep' :
      (repeatCount t (eccStarLength D m) : ℝ) *
          (PCP.DinurReingold.hammingDistance (eccStar D m u) (eccStar D m v) : ℝ) ≤
        (PCP.DinurReingold.hammingDistance
          (eccStarPadded D t m hL u) (eccStarPadded D t m hL v) : ℝ) := by
    exact_mod_cast hrep
  calc
    (repeatCount t (eccStarLength D m) : ℝ) *
        (recursiveDistanceConstant D * (8 * D.n₀ : ℝ) * (dyadicScale m : ℝ)) ≤
        (repeatCount t (eccStarLength D m) : ℝ) *
          (PCP.DinurReingold.hammingDistance (eccStar D m u) (eccStar D m v) : ℝ) := by
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ _ := hrep'

/-- Padded codewords of distinct messages of the same length are at relative distance at least
`δ · 8n₀ / (4 (8n₀ + 1))`, where `δ = recursiveDistanceConstant D`. -/
theorem eccStarPadded_sameScale_relativeDistance_lower
    {D : StrongRecursiveData} {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u v : Fin m → Bool) (huv : u ≠ v) :
    recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) /
        (4 * (8 * (D.n₀ : ℝ) + 1)) ≤
      PCP.RobustLTC.relativeDistance
        (eccStarPadded D t m hL u) (eccStarPadded D t m hL v) := by
  have hbase := eccStarPadded_sameScale_hamming_lower hL u v huv
  have hLpos := eccStarLength_pos D m
  have hrepeat := repeatCount_mul_ge (t := t) (L := eccStarLength D m) hLpos
  have hlen : eccStarLength D m =
      2 * ((8 * D.n₀ + 1) * dyadicScale m) := by
    unfold eccStarLength
    rw [eccStarInnerLength_eq]
    omega
  have hrepeatR : (t : ℝ) ≤
      (repeatCount t (eccStarLength D m) : ℝ) *
        (eccStarLength D m : ℝ) := by
    exact_mod_cast hrepeat
  have hdistpos : 0 < recursiveDistanceConstant D := by
    dsimp [recursiveDistanceConstant]
    have hden' : (0 : ℝ) < 4 * D.n₀ := by
      exact_mod_cast (Nat.mul_pos (by norm_num) D.n₀_pos)
    exact lt_min (one_div_pos.mpr hden') (by norm_num)
  have hcoef : 0 ≤ recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) := by
    positivity
  have hden : 0 < 2 * (8 * (D.n₀ : ℝ) + 1) := by positivity
  have hmul :
      (t : ℝ) * (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) /
          (2 * (8 * (D.n₀ : ℝ) + 1)) ≤
        (repeatCount t (eccStarLength D m) : ℝ) *
          (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) *
            (dyadicScale m : ℝ) := by
    apply (div_le_iff₀ hden).2
    calc
      (t : ℝ) * (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) ≤
          ((repeatCount t (eccStarLength D m) : ℝ) *
            (eccStarLength D m : ℝ)) *
            (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) := by
        exact mul_le_mul_of_nonneg_right hrepeatR hcoef
      _ = ((repeatCount t (eccStarLength D m) : ℝ) *
            (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) *
            (dyadicScale m : ℝ)) *
            (2 * (8 * (D.n₀ : ℝ) + 1)) := by
        rw [hlen]
        push_cast
        ring
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have htpos : 0 < ((2 * t : ℕ) : ℝ) := by
    have : 0 < t := lt_of_lt_of_le hLpos hL
    exact_mod_cast (Nat.mul_pos (by norm_num) this)
  apply (le_div_iff₀ htpos).2
  calc
    (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) /
        (4 * (8 * (D.n₀ : ℝ) + 1))) * ((2 * t : ℕ) : ℝ) =
        (t : ℝ) * (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) /
          (2 * (8 * (D.n₀ : ℝ) + 1)) := by
      norm_num
      field_simp
      ring
    _ ≤ (repeatCount t (eccStarLength D m) : ℝ) *
        (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ))) *
          (dyadicScale m : ℝ) := hmul
    _ ≤ (PCP.DinurReingold.hammingDistance
        (eccStarPadded D t m hL u) (eccStarPadded D t m hL v) : ℝ) := by
      simpa [mul_assoc] using hbase

/-- Distance of the padded variable-length code: for distinct pairs `⟨m, u⟩ ≠ ⟨m', v⟩` with
`eccStarLength D m ≤ t` and `eccStarLength D m' ≤ t`, the padded codewords are at relative
distance at least `min (δ · 8n₀ / (4 (8n₀ + 1))) (1/16)`, where
`δ = recursiveDistanceConstant D`. -/
theorem eccStarPadded_relativeDistance_lower
    {D : StrongRecursiveData} {t : ℕ}
    (p q : Σ m : ℕ, Fin m → Bool)
    (hp : eccStarLength D p.1 ≤ t) (hq : eccStarLength D q.1 ≤ t)
    (hpq : p ≠ q) :
    min (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) /
          (4 * (8 * (D.n₀ : ℝ) + 1))) (1 / 16 : ℝ) ≤
      PCP.RobustLTC.relativeDistance
        (eccStarPadded D t p.1 hp p.2) (eccStarPadded D t q.1 hq q.2) := by
  rcases p with ⟨m, u⟩
  rcases q with ⟨m', v⟩
  by_cases hmm' : m = m'
  · subst m'
    have huv : u ≠ v := by
      intro huv
      apply hpq
      subst v
      rfl
    exact (min_le_left _ _).trans
      (eccStarPadded_sameScale_relativeDistance_lower hp u v huv)
  · have hdim : dyadicDimension m ≤ dyadicDimension m' ∨
        dyadicDimension m' ≤ dyadicDimension m := le_total _ _
    rcases hdim with hdim | hdim
    · let k := dyadicDimension m' - dyadicDimension m
      have hdim' : dyadicDimension m' = dyadicDimension m + k := by
        dsimp [k]
        omega
      have hmfit : m < 2 ^ dyadicDimension m := by
        have hscale := dyadicScale_lower m
        dsimp [dyadicScale] at hscale
        omega
      have hm'fit : m' < 2 ^ dyadicDimension m' := by
        have hscale := dyadicScale_lower m'
        dsimp [dyadicScale] at hscale
        omega
      have hcross := eccStarPadded_crossScale_relativeDistance_lower
        (j := dyadicDimension m) (k := k) (m := m) (m' := m')
        rfl hdim' hmfit (by
          rw [← hdim']
          exact hm'fit) hmm' hp hq u v
      exact (min_le_right _ _).trans hcross
    · let k := dyadicDimension m - dyadicDimension m'
      have hdim' : dyadicDimension m = dyadicDimension m' + k := by
        dsimp [k]
        omega
      have hmfit : m < 2 ^ dyadicDimension m := by
        have hscale := dyadicScale_lower m
        dsimp [dyadicScale] at hscale
        omega
      have hm'fit : m' < 2 ^ dyadicDimension m' := by
        have hscale := dyadicScale_lower m'
        dsimp [dyadicScale] at hscale
        omega
      have hcross := eccStarPadded_crossScale_relativeDistance_lower
        (j := dyadicDimension m') (k := k) (m := m') (m' := m)
        rfl hdim' hm'fit (by
          rw [← hdim']
          exact hmfit) (Ne.symm hmm') hq hp v u
      have hcomm :
          PCP.RobustLTC.relativeDistance
              (eccStarPadded D t m hp u) (eccStarPadded D t m' hq v) =
            PCP.RobustLTC.relativeDistance
              (eccStarPadded D t m' hq v) (eccStarPadded D t m hp u) := by
        simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance, ne_comm]
      rw [hcomm]
      exact (min_le_right _ _).trans hcross

/-- The padded variable-length code is injective on pairs `⟨m, u⟩`. -/
theorem eccStarPadded_injective
    {D : StrongRecursiveData} {t : ℕ}
    (p q : Σ m : ℕ, Fin m → Bool)
    (hp : eccStarLength D p.1 ≤ t) (hq : eccStarLength D q.1 ≤ t)
    (heq : eccStarPadded D t p.1 hp p.2 =
      eccStarPadded D t q.1 hq q.2) :
    p = q := by
  by_contra hpq
  have hdist := eccStarPadded_relativeDistance_lower p q hp hq hpq
  have hdistpos : 0 < min (recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) /
      (4 * (8 * (D.n₀ : ℝ) + 1))) (1 / 16 : ℝ) := by
    have hbase : 0 < recursiveDistanceConstant D := by
      dsimp [recursiveDistanceConstant]
      have hden : (0 : ℝ) < 4 * D.n₀ := by
        exact_mod_cast (Nat.mul_pos (by norm_num) D.n₀_pos)
      exact lt_min (one_div_pos.mpr hden) (by norm_num)
    have hn : (0 : ℝ) < (D.n₀ : ℝ) := by
      exact_mod_cast D.n₀_pos
    have hnum : 0 < recursiveDistanceConstant D * (8 * (D.n₀ : ℝ)) := by
      positivity
    have hden' : (0 : ℝ) < 4 * (8 * (D.n₀ : ℝ) + 1) := by positivity
    exact lt_min (div_pos hnum hden') (by norm_num)
  rw [heq] at hdist
  have hzero :
      PCP.RobustLTC.relativeDistance
          (eccStarPadded D t q.1 hq q.2) (eccStarPadded D t q.1 hq q.2) = 0 := by
    simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
  rw [hzero] at hdist
  exact (not_le_of_gt hdistpos) hdist

end VariableLength

end

end Codes.Spielman
