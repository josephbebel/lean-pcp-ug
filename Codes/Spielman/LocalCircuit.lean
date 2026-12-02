import Codes.Spielman.Basic
import PCP.DinurReingold.Codes.Lemma21

/-!
# Fan-in-two circuits for fixed binary linear forms

The local code in Spielman's Definition 16 is fixed once the expander degree is fixed, so its
check coordinates are binary linear forms in a fixed number of message coordinates. This file
builds a circuit for each such form by folding XOR gates over the selected input wires, and
packages a systematic subspace `S ⊆ 𝔽₂^(degree + checkLength)` with an information set `I` as a
`LocalBinaryCode` with explicit circuits of size at most `checkLength * degree`.

## Main definitions
* `xorLinearCircuit`: the XOR circuit of the linear form with coefficient vector `c`.
* `systematicLocalCode`: the local code whose check bits are the coordinates outside `I` of the
  codeword of `S` that agrees with the message on `I`.

## References
* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*.
-/

namespace Codes.Spielman

noncomputable section

open BoolCircuit
open PCP.DinurReingold
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- Use the same pointwise instances that define the information-set API in
-- `PCP.DinurReingold.Codes.Lemma21`.
local instance instBinaryFunctionAddCommMonoid {N : ℕ} : AddCommMonoid (Fin N → ZMod 2) :=
  PCP.DinurReingold.instFunctionAddCommMonoid

local instance instBinaryFunctionModule {N : ℕ} : Module (ZMod 2) (Fin N → ZMod 2) :=
  PCP.DinurReingold.instFunctionModule

/-- The binary linear form `∑ᵢ cᵢ xᵢ` over `𝔽₂`, computed on Boolean vectors as an XOR of the
selected input bits. -/
def xorLinearValue : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | Nat.succ _, c, x =>
      (if c 0 then x 0 else false) ^^
        xorLinearValue (fun i => c i.succ) (fun i => x i.succ)

/-- A circuit computing `xorLinearValue c`: an XOR chain over the inputs `i` with `c i = true`,
using at most `n` gates (`xorLinearCircuit_size_le`). -/
def xorLinearCircuit : {n : ℕ} → (Fin n → Bool) → BoolCircuit n
  | 0, _ => BoolCircuit.const false
  | Nat.succ _, c =>
      BoolCircuit.xor (if c 0 then BoolCircuit.var 0 else BoolCircuit.const false)
        (BoolCircuit.mapVars Fin.succ
          (xorLinearCircuit (fun i => c i.succ)))

@[simp] theorem xorLinearCircuit_eval {n : ℕ} (c : Fin n → Bool) (x : Fin n → Bool) :
    (xorLinearCircuit c).eval x = xorLinearValue c x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorLinearCircuit, BoolCircuit.eval, BoolCircuit.eval_mapVars, ih,
       xorLinearValue]
    split <;> rfl

theorem xorLinearCircuit_size_le {n : ℕ} (c : Fin n → Bool) :
    (xorLinearCircuit c).size ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : c 0
    · simp [h, xorLinearCircuit, BoolCircuit.size, BoolCircuit.size_mapVars, ih]
    · simp [h, xorLinearCircuit, BoolCircuit.size, BoolCircuit.size_mapVars, ih]

@[simp] theorem bitOfBool_xor (a b : Bool) :
    bitOfBool (a ^^ b) = bitOfBool a + bitOfBool b := by
  cases a <;> cases b <;> decide

@[simp] theorem bitOfBool_if (c x : Bool) :
    bitOfBool (if c then x else false) = bitOfBool c * bitOfBool x := by
  cases c <;> cases x <;> decide

theorem bitOfBool_xorLinearValue {n : ℕ} (c x : Fin n → Bool) :
    bitOfBool (xorLinearValue c x) =
      ∑ i, bitOfBool (c i) * bitOfBool (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorLinearValue, bitOfBool_xor, Fin.sum_univ_succ]
    simp only [bitOfBool_if, ih]

/-- The `i`-th coordinate projection `𝔽₂^N → 𝔽₂` as a linear map. -/
def coordinateLinear {N : ℕ} (i : Fin N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' x y := by rfl
  map_smul' a x := by rfl

/-- The systematic encoding map of `S` with respect to the information set `I`: it sends a
message in `𝔽₂^degree` (indexed through an enumeration of `I`) to the unique codeword of `S`
whose restriction to `I` is that message. It is the inverse of `informationSetEquiv`. -/
noncomputable def systematicLinear
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I) :
    (Fin degree → ZMod 2) →ₗ[ZMod 2] S := by
  let hIrank : I.card = Module.finrank (ZMod 2) S := hIcard.trans hdim.symm
  let eI : {x // x ∈ I} ≃ Fin degree := Finset.equivFinOfCardEq hIcard
  let info := informationSetEquiv S I hIrank hsep
  exact ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eI).trans info.symm).toLinearMap

theorem systematicLinear_mem
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (x : Fin degree → ZMod 2) :
    (systematicLinear S I hdim hIcard hsep x).val ∈ S := by
  exact (systematicLinear S I hdim hIcard hsep x).property

/-- The `j`-th check form of the systematic code: the coordinate of the systematic codeword at
the `j`-th position outside `I`, as a linear form in the message. -/
noncomputable def systematicCheckLinear
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) (j : Fin checkLength) :
    (Fin degree → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (coordinateLinear ((Finset.equivFinOfCardEq hJcard).symm j).val).comp
    (S.subtype.comp (systematicLinear S I hdim hIcard hsep))

/-- The circuits computing all check forms `systematicCheckLinear … j`, each built with
`xorLinearCircuit` from the form's values on the unit vectors. -/
noncomputable def systematicCheckCircuit
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) : BinaryEncoderCircuit degree checkLength where
  output := fun j =>
    xorLinearCircuit (fun i =>
      boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j
        (Pi.single i 1)))

theorem systematicCheckCircuit_eval
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength)
    (x : Fin degree → Bool) :
    (systematicCheckCircuit S I hdim hIcard hsep hJcard).eval x =
      fun j => boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j
        (fun i => bitOfBool (x i))) := by
  funext j
  rw [BinaryEncoderCircuit.eval_apply, systematicCheckCircuit, xorLinearCircuit_eval,
    ← bitOfBool_injective.eq_iff, bitOfBool_xorLinearValue, bitOfBool_boolOfBit]
  let L := systematicCheckLinear S I hdim hIcard hsep hJcard j
  change (∑ i, bitOfBool (boolOfBit (L (Pi.single i 1))) * bitOfBool (x i)) =
    L (fun i => bitOfBool (x i))
  simp only [bitOfBool_boolOfBit]
  calc
    (∑ i, L (Pi.single i 1) * bitOfBool (x i)) =
        ∑ i, L (bitOfBool (x i) • Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      simp [smul_eq_mul, mul_comm]
    _ = L (∑ i, bitOfBool (x i) • Pi.single i 1) := by
      rw [map_sum]
    _ = L (fun i => bitOfBool (x i)) := by
      congr 1
      funext k
      classical
      have hsumEval : ∀ s : Finset (Fin degree),
          s.sum (fun i => bitOfBool (x i) • Pi.single i (1 : ZMod 2)) k =
            s.sum (fun i => (bitOfBool (x i) • Pi.single i (1 : ZMod 2)) k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert i s hi ih =>
            rw [Finset.sum_insert hi]
            rw [Finset.sum_insert hi]
            rw [Pi.add_apply, ih]
      change (Finset.univ.sum fun i => bitOfBool (x i) • Pi.single i (1 : ZMod 2)) k =
        bitOfBool (x k)
      rw [hsumEval Finset.univ]
      simp [Pi.smul_apply, Pi.single_apply]

/-- The `LocalBinaryCode` determined by a subspace `S` of dimension `degree` and an information
set `I` of size `degree`: its check bits are the coordinates of the systematic codeword outside
`I`, and its circuit is `systematicCheckCircuit`. -/
noncomputable def systematicLocalCode
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) : LocalBinaryCode degree checkLength where
  check := fun x j => boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j
    (fun i => bitOfBool (x i)))
  circuit := systematicCheckCircuit S I hdim hIcard hsep hJcard
  circuit_eval := systematicCheckCircuit_eval S I hdim hIcard hsep hJcard

/-- The circuit of `systematicLocalCode` has at most `checkLength * degree` gates. -/
theorem systematicLocalCode_circuit_size_le
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) :
    (systematicLocalCode S I hdim hIcard hsep hJcard).circuit.size ≤ checkLength * degree := by
  classical
  unfold systematicLocalCode BinaryEncoderCircuit.size systematicCheckCircuit
  calc
    (∑ j, (xorLinearCircuit (fun i =>
        boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j (Pi.single i 1)))).size) ≤
        ∑ _j : Fin checkLength, degree := by
      apply Finset.sum_le_sum
      intro j hj
      exact xorLinearCircuit_size_le _
    _ = checkLength * degree := by simp

end
end Codes.Spielman
