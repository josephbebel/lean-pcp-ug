import PCP.BGHSV05.PhysicalCircuit.BalancedLocal
import PCP.BGHSV05.PhysicalCircuit.ReedSolomon

/-!
# Reed–Solomon line circuits on bundle symbols

Each proof symbol of the bundled Main-Construct verifier is a bundle: a tuple of field values
indexed by a finite type `S`, encoded coordinatewise in an `F₂`-basis of `F`. This file wires one
bundle coordinate, read along a whole line of `|F|` queried symbols, into the additive-FFT
Reed–Solomon circuit `encodedLineSharedDecisionCircuit`. The circuit decides
`lowDegreeLineAccepts` for that coordinate when `100 (d + 1) ≤ |F|`
(`structuredLineSharedDecisionCircuit_eval_eq_true_iff`) and has at most
`f · 2 ^ f · (2f)² + 2 · 2 ^ f · f + 1` gates (`structuredLineSharedDecisionCircuit_size_le`).
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

/-- The indexing of the bits of a line of basis-encoded field values: bit `p` is basis bit `j` of
the value at point `t`, for `(t, j)` the image of `p`. -/
noncomputable def structuredFieldLineIndexEquiv
    (F : Type*) [Fintype F] (f : ℕ) :
    Fin (Fintype.card F * f) ≃ F × Fin f :=
  finProdFinEquiv.symm.trans
    ((Fintype.equivFin F).symm.prodCongr (Equiv.refl (Fin f)))

/-- The position, in the word of `N` encoded bundle symbols, of basis bit `j` of coordinate
`bundleSlot` of the symbol at query `pointSlot t`. -/
noncomputable def structuredLineInputBitIndex
    (S F : Type*) [Fintype S] [Fintype F] {f N : ℕ}
    (pointSlot : F → Fin N) (bundleSlot : S) :
    Fin (Fintype.card F * f) → Fin (N * (Fintype.card S * f)) := fun p =>
  let tj := structuredFieldLineIndexEquiv F f p
  finProdFinEquiv
    (pointSlot tj.1, finProdFinEquiv ((Fintype.equivFin S) bundleSlot, tj.2))

/-- The Reed–Solomon line circuit applied to coordinate `bundleSlot` of the bundle symbols at the
queries `pointSlot t`, `t ∈ F`. -/
noncomputable def structuredLineSharedDecisionCircuit
    (S : Type*) (F : Type) [Fintype S] [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {f N : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (pointSlot : F → Fin N) (bundleSlot : S) (degreeBound : ℕ) :
    SharedBinaryEncoderCircuit (N * (Fintype.card S * f)) 1 :=
  compose
    (wireCircuit (structuredLineInputBitIndex S F pointSlot bundleSlot))
    (encodedLineSharedDecisionCircuit
      (structuredFieldLineIndexEquiv F f) (fieldBasisBitsEquiv basis)
      (fieldBasisBitsEquiv basis).injective (fieldBasisBitsEquiv_card basis)
      degreeBound)

/-- When `100 (degreeBound + 1) ≤ |F|`, the circuit accepts the encoded word iff coordinate
`bundleSlot` along the line is a Reed–Solomon codeword of degree at most `degreeBound`. -/
theorem structuredLineSharedDecisionCircuit_eval_eq_true_iff
    (S : Type*) (F : Type) [Fintype S] [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {f N : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (pointSlot : F → Fin N) (bundleSlot : S) (degreeBound : ℕ)
    (hmargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (view : Fin N → Fin (2 ^ (Fintype.card S * f))) :
    (structuredLineSharedDecisionCircuit S F basis pointSlot bundleSlot degreeBound).evalOutputs
        (symbolWordBits view) 0 = true ↔
      lowDegreeLineAccepts degreeBound
        (fun t => (bundleBasisSymbolEquiv S basis).symm (view (pointSlot t)) bundleSlot) := by
  let idx := structuredFieldLineIndexEquiv F f
  let enc := fieldBasisBitsEquiv basis
  let y : Fin (Fintype.card F * f) → Fin 2 := fun p =>
    eccBoolToFinTwo
      (symbolWordBits view (structuredLineInputBitIndex S F pointSlot bundleSlot p))
  have hy : (fun p =>
      symbolWordBits view (structuredLineInputBitIndex S F pointSlot bundleSlot p)) =
      fun p => decide (y p = 1) := by
    funext p
    change _ = decide (eccBoolToFinTwo _ = 1)
    simp [eccBoolToFinTwo]
  rw [structuredLineSharedDecisionCircuit, compose_evalOutputs,
    wireCircuit_evalOutputs, hy]
  rw [encodedLineSharedDecisionCircuit_eval_eq_true_iff idx enc enc.injective
    (fieldBasisBitsEquiv_add basis) (fieldBasisBitsEquiv_card basis)
    degreeBound hmargin Unit () y]
  rw [encodedLineLanguage_iff_lowDegreeLineAccepts idx enc enc.injective
    (fieldBasisBitsEquiv_card basis) degreeBound Unit () y]
  have hvalues :
      decodedEncodedLineValues idx enc enc.injective
          (fieldBasisBitsEquiv_card basis) y =
        fun t => (bundleBasisSymbolEquiv S basis).symm (view (pointSlot t)) bundleSlot := by
    funext t
    apply enc.injective
    funext j
    rw [decodedEncodedLineValues_encoding idx enc enc.injective
      (fieldBasisBitsEquiv_card basis) y t j]
    simp [y, structuredLineInputBitIndex, idx, enc, symbolWordBits, eccBoolToFinTwo,
      bundleBasisSymbolEquiv_symm_coordinate]
  rw [hvalues]

theorem structuredLineSharedDecisionCircuit_size_le
    (S : Type*) (F : Type) [Fintype S] [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {f N : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (pointSlot : F → Fin N) (bundleSlot : S) (degreeBound : ℕ) :
    (structuredLineSharedDecisionCircuit S F basis pointSlot bundleSlot degreeBound).size ≤
      f * 2 ^ f * ((f + f) * (f + f)) + 2 * (2 ^ f * f) + 1 := by
  rw [structuredLineSharedDecisionCircuit, compose_size, wireCircuit_size, zero_add]
  exact encodedLineSharedDecisionCircuit_size_le
    (structuredFieldLineIndexEquiv F f) (fieldBasisBitsEquiv basis)
      (fieldBasisBitsEquiv basis).injective (fieldBasisBitsEquiv_card basis) degreeBound

end
end PCP.BGHSV05
