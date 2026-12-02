import PCP.BGHSV05.AdditiveFFT.LinearCircuit

/-!
# One inverse additive FFT butterfly as a Boolean linear circuit

The inverse additive FFT (`inverseAdditiveFFT`) combines two coefficient values `q₀, q₁` by the
characteristic-two butterfly `p₁ = c⁻¹ (q₀ + q₁)`, `p₀ = q₀ + a p₁`. For fixed `a, c` this map is
additive, so when field elements are written in a bit encoding `enc` that turns field addition into
coordinatewise XOR, it is a linear map over `𝔽₂` on the encoded bits. This file realizes it as a
multi-output XOR circuit (`additiveButterflySharedCircuit`) of size at most `(2b)²`, where `b` is
the number of bits per field element, and shows that it computes the butterfly on encoded inputs.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman

/-- The lower encoded field element in a pair of consecutive bit blocks. -/
def additivePairLowerBits {b : ℕ} (bits : Fin (b + b) → Bool) : Fin b → Bool :=
  fun j => bits (Fin.castAdd b j)

/-- The upper encoded field element in a pair of consecutive bit blocks. -/
def additivePairUpperBits {b : ℕ} (bits : Fin (b + b) → Bool) : Fin b → Bool :=
  fun j => bits (Fin.natAdd b j)

/-- The field-level inverse butterfly `(q₀, q₁) ↦ (q₀ + a p₁, p₁)` with `p₁ = c⁻¹ (q₀ + q₁)`.
The output order is the low coefficient followed by the high coefficient, matching
`inverseAdditiveFFT`. -/
def inverseAdditiveButterfly {F : Type} [Field F] (a c q0 q1 : F) : F × F :=
  let p1 := c⁻¹ * (q0 + q1)
  (q0 + a * p1, p1)

/-- A fixed inverse butterfly is additive in its pair of inputs. -/
theorem inverseAdditiveButterfly_add
    {F : Type} [Field F] (a c q0 q1 r0 r1 : F) :
    inverseAdditiveButterfly a c (q0 + r0) (q1 + r1) =
      ((inverseAdditiveButterfly a c q0 q1).1 +
          (inverseAdditiveButterfly a c r0 r1).1,
        (inverseAdditiveButterfly a c q0 q1).2 +
          (inverseAdditiveButterfly a c r0 r1).2) := by
  ext <;> simp [inverseAdditiveButterfly] <;> ring

/-- Decode two input blocks, apply the inverse butterfly, and encode its two outputs. -/
noncomputable def additiveButterflyBitMap
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (bits : Fin (b + b) → Bool) : Fin (b + b) → Bool :=
  let q0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits bits)
  let q1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits bits)
  let p := inverseAdditiveButterfly a c q0 q1
  Fin.append (enc p.1) (enc p.2)

theorem additiveButterflyBitMap_zero
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    additiveButterflyBitMap enc hinj hcard a c (fun _ => false) =
      fun _ => false := by
  have hlower : additivePairLowerBits (fun _ : Fin (b + b) => false) =
      fun _ => false := by
    rfl
  have hupper : additivePairUpperBits (fun _ : Fin (b + b) => false) =
      fun _ => false := by
    rfl
  unfold additiveButterflyBitMap
  rw [hlower, hupper, additiveDecodeBits_zero enc hinj hadd hcard]
  simp [inverseAdditiveButterfly, additiveEncoding_zero enc hadd]
  funext k
  induction k using Fin.addCases with
  | left j => simp [Fin.append_left]
  | right j =>
      change Fin.append (fun _ : Fin b => false) (fun _ : Fin b => false)
        (Fin.natAdd b j) = false
      rw [Fin.append_right]

theorem additiveButterflyBitMap_xor
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (x y : Fin (b + b) → Bool) :
    additiveButterflyBitMap enc hinj hcard a c (fun i => x i ^^ y i) =
      fun j =>
        additiveButterflyBitMap enc hinj hcard a c x j ^^
          additiveButterflyBitMap enc hinj hcard a c y j := by
  let x0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits x)
  let x1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits x)
  let y0 := additiveDecodeBits enc hinj hcard (additivePairLowerBits y)
  let y1 := additiveDecodeBits enc hinj hcard (additivePairUpperBits y)
  let px := inverseAdditiveButterfly a c x0 x1
  let py := inverseAdditiveButterfly a c y0 y1
  have hxmap :
      additiveButterflyBitMap enc hinj hcard a c x =
        Fin.append (enc px.1) (enc px.2) := by
    rfl
  have hymap :
      additiveButterflyBitMap enc hinj hcard a c y =
        Fin.append (enc py.1) (enc py.2) := by
    rfl
  have hlower :
      additivePairLowerBits (fun i => x i ^^ y i) =
        fun j => additivePairLowerBits x j ^^ additivePairLowerBits y j := by
    rfl
  have hupper :
      additivePairUpperBits (fun i => x i ^^ y i) =
        fun j => additivePairUpperBits x j ^^ additivePairUpperBits y j := by
    rfl
  have hxyMap :
      additiveButterflyBitMap enc hinj hcard a c (fun i => x i ^^ y i) =
        Fin.append (enc (px.1 + py.1)) (enc (px.2 + py.2)) := by
    unfold additiveButterflyBitMap
    rw [hlower, hupper,
      additiveDecodeBits_xor enc hinj hadd hcard,
      additiveDecodeBits_xor enc hinj hadd hcard]
    exact congrArg (fun p : F × F => Fin.append (enc p.1) (enc p.2))
      (inverseAdditiveButterfly_add a c x0 x1 y0 y1)
  rw [hxyMap, hxmap, hymap]
  funext k
  induction k using Fin.addCases with
  | left j =>
      simp only [Fin.append_left]
      exact hadd px.1 py.1 j
  | right j =>
      rw [Fin.append_right, Fin.append_right, Fin.append_right]
      exact hadd px.2 py.2 j

/-- The shared Boolean circuit for one inverse additive FFT butterfly. -/
noncomputable def additiveButterflySharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    SharedBinaryEncoderCircuit (b + b) (b + b) :=
  xorHomSharedCircuit (additiveButterflyBitMap enc hinj hcard a c)

theorem additiveButterflySharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c : F)
    (bits : Fin (b + b) → Bool) :
    (additiveButterflySharedCircuit enc hinj hcard a c).evalOutputs bits =
      additiveButterflyBitMap enc hinj hcard a c bits := by
  exact xorHomSharedCircuit_eval _
    (additiveButterflyBitMap_zero enc hinj hadd hcard a c)
    (additiveButterflyBitMap_xor enc hinj hadd hcard a c) bits

theorem additiveButterflySharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c : F) :
    (additiveButterflySharedCircuit enc hinj hcard a c).size ≤
      (b + b) * (b + b) := by
  exact xorHomSharedCircuit_size_le _

theorem additiveButterflyBitMap_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (a c q0 q1 : F) :
    additiveButterflyBitMap enc hinj hcard a c
        (Fin.append (enc q0) (enc q1)) =
      let p := inverseAdditiveButterfly a c q0 q1
      Fin.append (enc p.1) (enc p.2) := by
  have hlower :
      additivePairLowerBits (Fin.append (enc q0) (enc q1)) = enc q0 := by
    funext j
    exact Fin.append_left _ _ j
  have hupper :
      additivePairUpperBits (Fin.append (enc q0) (enc q1)) = enc q1 := by
    funext j
    exact Fin.append_right _ _ j
  unfold additiveButterflyBitMap
  rw [hlower, hupper, additiveDecodeBits_encode, additiveDecodeBits_encode]

/-- On the concatenated encodings of `q₀` and `q₁`, the butterfly circuit outputs the concatenated
encodings of the two butterfly outputs. Requires `enc` to turn addition into XOR. -/
theorem additiveButterflySharedCircuit_eval_encode_pair
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (a c q0 q1 : F) :
    (additiveButterflySharedCircuit enc hinj hcard a c).evalOutputs
        (Fin.append (enc q0) (enc q1)) =
      let p := inverseAdditiveButterfly a c q0 q1
      Fin.append (enc p.1) (enc p.2) := by
  rw [additiveButterflySharedCircuit_eval enc hinj hadd hcard]
  exact additiveButterflyBitMap_encode_pair enc hinj hcard a c q0 q1

end

end
end PCP.BGHSV05
