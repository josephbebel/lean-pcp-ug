import PCP.BGHSV05.AdditiveFFT.MonomialEvaluation

/-!
# Interpolation circuit for the zero-propagation test

The zero-propagation test of the bundled Main-Construct verifier (§8.2 of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*)
checks the all-points identity of Equation (4) of §6.3 of that paper: for every component `i`,
index `c`, bit `b` and point `t` of the current zero-propagation line, the value of constraint
component `(i, c + 1, b)` at `t` equals `∑ₖ vₖ tᵏ`, where the `vₖ` (`k < h`) are the queried node values of component
`(i, c, b)`. This file decides that identity with the monomial-evaluation circuit
`monomialEvaluationDecisionSharedCircuit`: the current line is read in the additive-span order of
the inverse FFT, and the node values are padded by zeros to `|F|` coefficients.

## Main results
* `structuredPhysicalZeroInterpolationSharedCircuitTiled_eval_eq_true_iff`: when `h ≤ |F|`, the
  conjoined circuit decides `structuredPhysicalZeroInterpolationAcceptsTiled`.
* `structuredPhysicalZeroInterpolationSharedCircuitTiled_size_le`: its gate bound.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

/-- The coefficient sequence `k ↦ values k` for `k < h` and `0` for `k ≥ h`. -/
def zeroPaddedCoefficients
    {F : Type} [Zero F] {h : ℕ} (values : Fin h → F) (k : ℕ) : F :=
  if hk : k < h then values ⟨k, hk⟩ else 0

/-- When `h ≤ 2 ^ f`, the polynomial with the first `2 ^ f` zero-padded coefficients evaluates at
`t` to `∑ₖ values k · tᵏ`. -/
theorem monomialPolynomialPrefix_zeroPadded_eval
    {F : Type} [Field F] {f h : ℕ} (values : Fin h → F)
    (hh : h ≤ 2 ^ f) (t : F) :
    Polynomial.eval t
        (monomialPolynomialPrefix f (zeroPaddedCoefficients values)) =
      ∑ k : Fin h, values k * t ^ (k : ℕ) := by
  classical
  have hrhs :
      (∑ k : Fin h, values k * t ^ (k : ℕ)) =
        ∑ k ∈ Finset.range h, zeroPaddedCoefficients values k * t ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [zeroPaddedCoefficients]
  rw [hrhs]
  simp only [monomialPolynomialPrefix, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← Finset.sum_range_add_sum_Ico _ hh]
  have htail :
      (∑ k ∈ Finset.Ico h (2 ^ f),
        zeroPaddedCoefficients values k * t ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hge : h ≤ k := (Finset.mem_Ico.mp hk).1
    simp [zeroPaddedCoefficients, Nat.not_lt.mpr hge]
  rw [htail, add_zero]

/-- The position, in the full answer word, of bit `j` of constraint component `(i, c + 1, bit)` at
the `k`-th point of the current zero-propagation line, with points listed in the additive-span order
of the inverse FFT circuit. -/
noncomputable def structuredZeroCurrentInterpolationBitIndex
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) :
    Fin ((2 ^ f) * f) →
      Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let kj := finProdFinEquiv.symm p
  let t := additiveEncodingSpanEquiv
    (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
    (fieldBasisBitsEquiv_add basis) (fieldBasisBitsEquiv_card basis) kj.1
  finProdFinEquiv
    (structuredFullZeroLineSlotFin w F h (0 : Fin 2) t,
    finProdFinEquiv
      (Fintype.equivFin _ (constraintSlot i c.succ bit), kj.2))

/-- The position of bit `j` of the `k`-th zero-padded coefficient in the answer word extended by
one constant-false bit at position `0`: for `k < h`, the corresponding bit of node value `k`;
otherwise the constant-false bit. -/
noncomputable def structuredZeroPaddedNodeInterpolationBitIndex
    (w : ℕ) (F : Type) [Field F] [Fintype F]
    {f l n h : ℕ}
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) :
    Fin ((2 ^ f) * f) →
      Fin (1 + Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) := fun p =>
  let kj := finProdFinEquiv.symm p
  if hk : (kj.1 : ℕ) < h then
    Fin.natAdd 1
      (structuredZeroNodeValueBitIndex w F
        (Fintype.equivFin _ (i, c, bit, ⟨kj.1, hk⟩, kj.2)))
  else
    Fin.castAdd
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f))
      (0 : Fin 1)

/-- The input wiring of the monomial-evaluation circuit: the current-line values followed by the
zero-padded node coefficients, read from the answer word extended by one constant-false bit. -/
noncomputable def structuredZeroInterpolationInputBitIndex
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) :
    Fin (((2 ^ f) * f) + ((2 ^ f) * f)) →
      Fin (1 + Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) :=
  Fin.addCases
    (fun p => Fin.natAdd 1
      (structuredZeroCurrentInterpolationBitIndex w F basis i c bit p))
    (structuredZeroPaddedNodeInterpolationBitIndex w F i c bit)

/-- The interpolation check for component `i`, index `c` and bit `bit`. -/
noncomputable def structuredZeroInterpolationOneSharedCircuit
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (parallel
      (constFalseSharedCircuit
        (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
          (Fintype.card (proofOracleSlot l (n + 1)) * f)))
      (wireCircuit id))
    (compose
      (wireCircuit
        (structuredZeroInterpolationInputBitIndex w F basis i c bit))
      (monomialEvaluationDecisionSharedCircuit
        (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
        (fieldBasisBitsEquiv_card basis)))

/-- Gate bound for one interpolation check. -/
theorem structuredZeroInterpolationOneSharedCircuit_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) :
    (structuredZeroInterpolationOneSharedCircuit (h := h)
        w F basis i c bit).size ≤
      f * (2 ^ f) * ((f + f) * (f + f)) +
        ((2 ^ f * (f + 1) ^ 2) * (f * (f + f))) +
        (3 * ((2 ^ f) * f) + 1) := by
  simpa [structuredZeroInterpolationOneSharedCircuit, compose_size,
    parallel_size, constFalseSharedCircuit_size, wireCircuit_size] using
    monomialEvaluationDecisionSharedCircuit_size_le
      (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
      (fieldBasisBitsEquiv_card basis)

/-- The value of constraint component `(i, c + 1, bit)` at point `t` of the current
zero-propagation line. -/
noncomputable def structuredZeroCurrentValueTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) (t : F) : F :=
  (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
    (view (structuredFullZeroLineSlotFin w F h (0 : Fin 2) t))
    (constraintSlot i c.succ bit)

/-- The queried node value `k` of constraint component `(i, c, bit)`. -/
noncomputable def structuredZeroNodeValueTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) (k : Fin h) : F :=
  (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
    (view (Fintype.equivFin _
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))))))
    (constraintSlot i c.castSucc bit)

set_option linter.style.haveILetI false in
/-- When `h ≤ |F|`, the interpolation check for `(i, c, bit)` accepts the encoded word iff the
all-points identity of Equation (4) holds for it: the current-line value at every `t` equals
`∑ₖ vₖ tᵏ` over the node values `vₖ`. -/
theorem structuredZeroInterpolationOneSharedCircuit_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2)
    (hh : h ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredZeroInterpolationOneSharedCircuit w F basis i c bit).evalOutputs
        (symbolWordBits view) 0 = true ↔
      ∀ t : F,
        structuredZeroCurrentValueTiled w basis view i c bit t =
          ∑ k : Fin h,
            structuredZeroNodeValueTiled w basis view i c bit k *
              t ^ (k : ℕ) := by
  letI : CharP F 2 :=
    charP_of_injective_algebraMap
      (RingHom.injective (algebraMap (ZMod 2) F)) 2
  let span := additiveEncodingSpanEquiv
    (fieldBasisBitsEquiv basis) (fieldBasisBitsEquiv basis).injective
    (fieldBasisBitsEquiv_add basis) (fieldBasisBitsEquiv_card basis)
  let current : ℕ → F := fun k =>
    if hk : k < 2 ^ f then
      structuredZeroCurrentValueTiled w basis view i c bit (span ⟨k, hk⟩)
    else 0
  let nodeValues : Fin h → F := fun k =>
    structuredZeroNodeValueTiled w basis view i c bit k
  let coeff : ℕ → F := zeroPaddedCoefficients nodeValues
  have hinput :
      (fun z => Fin.append (fun _ : Fin 1 => false) (symbolWordBits view)
        (structuredZeroInterpolationInputBitIndex w F basis i c bit z)) =
        Fin.append
          (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis)
            (fun k : Fin (2 ^ f) => current k))
          (additiveEncodedFieldBlock (fieldBasisBitsEquiv basis)
            (fun k : Fin (2 ^ f) => coeff k)) := by
    funext z
    refine Fin.addCases ?_ ?_ z
    · intro p
      let kj := finProdFinEquiv.symm p
      have hcoord := bundleBasisSymbolEquiv_symm_coordinate
        (proofOracleSlot l (n + 1)) basis
        (view (structuredFullZeroLineSlotFin w F h (0 : Fin 2) (span kj.1)))
        (constraintSlot i c.succ bit) kj.2
      simpa [structuredZeroInterpolationInputBitIndex,
        structuredZeroCurrentInterpolationBitIndex, symbolWordBits,
        additiveEncodedFieldBlock, structuredZeroCurrentValueTiled,
        current, span, kj] using hcoord.symm
    · intro p
      rw [structuredZeroInterpolationInputBitIndex, Fin.addCases_right,
        Fin.append_right]
      let kj := finProdFinEquiv.symm p
      by_cases hk : (kj.1 : ℕ) < h
      · have hkP : p.val / f < h := by
          simpa [kj, finProdFinEquiv] using hk
        rw [structuredZeroPaddedNodeInterpolationBitIndex, dite_eq_left hk,
          Fin.append_right]
        let k : Fin h := ⟨p.val / f, hkP⟩
        have hcoord := bundleBasisSymbolEquiv_symm_coordinate
          (proofOracleSlot l (n + 1)) basis
          (view (Fintype.equivFin _
            (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))))))
          (constraintSlot i c.castSucc bit) p.modNat
        simpa [structuredZeroNodeValueBitIndex, symbolWordBits,
          additiveEncodedFieldBlock, structuredZeroNodeValueTiled,
          zeroPaddedCoefficients, nodeValues, coeff, kj, hkP, k] using hcoord.symm
      · have hkP : ¬ p.val / f < h := by
          simpa [kj, finProdFinEquiv] using hk
        rw [structuredZeroPaddedNodeInterpolationBitIndex, dite_eq_right hk,
          Fin.append_left]
        simp [additiveEncodedFieldBlock, zeroPaddedCoefficients,
          coeff, hkP, fieldBasisBitsEquiv_zero basis]
  rw [structuredZeroInterpolationOneSharedCircuit, compose_evalOutputs,
    compose_evalOutputs, parallel_evalOutputs, constFalseSharedCircuit_eval]
  simp only [wireCircuit_evalOutputs, id_eq]
  rw [hinput,
    monomialEvaluationDecisionSharedCircuit_eval_eq_true_iff
      (hadd := fieldBasisBitsEquiv_add basis)]
  change (∀ t : F,
      current (span.symm t) =
        Polynomial.eval t (monomialPolynomialPrefix f coeff)) ↔ _
  have hh' : h ≤ 2 ^ f := by
    rw [fieldBasisBitsEquiv_card basis]
    exact hh
  constructor
  · intro hall t
    have ht := hall t
    rw [monomialPolynomialPrefix_zeroPadded_eval nodeValues hh' t] at ht
    simpa [current, coeff, nodeValues] using ht
  · intro hall t
    rw [monomialPolynomialPrefix_zeroPadded_eval nodeValues hh' t]
    simpa [current, coeff, nodeValues] using hall t

/-- The interpolation clause: the all-points identity of Equation (4) holds for every component
`i`, index `c` and bit `bit`. -/
def structuredPhysicalZeroInterpolationAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  ∀ (i : Fin l) (c : Fin (n + 1)) (bit : Fin 2) (t : F),
    structuredZeroCurrentValueTiled w basis view i c bit t =
      ∑ k : Fin h,
        structuredZeroNodeValueTiled w basis view i c bit k *
          t ^ (k : ℕ)

/-- The interpolation checks, indexed by `Fin (l * ((n + 1) * 2))` through `finProdFinEquiv`. -/
noncomputable def structuredZeroInterpolationSharedCircuitFamilyTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Fin (l * ((n + 1) * 2)) →
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 := fun p =>
  let iz := finProdFinEquiv.symm p
  let cb := finProdFinEquiv.symm iz.2
  structuredZeroInterpolationOneSharedCircuit w F basis iz.1 cb.1 cb.2

theorem structuredZeroInterpolationSharedCircuitFamilyTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh : h ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (p : Fin (l * ((n + 1) * 2))) :
    (structuredZeroInterpolationSharedCircuitFamilyTiled w F basis p).evalOutputs
        (symbolWordBits view) 0 = true ↔
      let iz := finProdFinEquiv.symm p
      let cb := finProdFinEquiv.symm iz.2
      ∀ t : F,
        structuredZeroCurrentValueTiled w basis view iz.1 cb.1 cb.2 t =
          ∑ k : Fin h,
            structuredZeroNodeValueTiled w basis view iz.1 cb.1 cb.2 k *
              t ^ (k : ℕ) := by
  rw [structuredZeroInterpolationSharedCircuitFamilyTiled]
  exact structuredZeroInterpolationOneSharedCircuit_eval_eq_true_iff
    w F basis _ _ _ hh view

/-- The conjunction of all interpolation checks. -/
noncomputable def structuredPhysicalZeroInterpolationSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  andDecisionFamilySharedCircuit
    (structuredZeroInterpolationSharedCircuitFamilyTiled w F basis)

/-- When `h ≤ |F|`, the conjoined interpolation circuit accepts the encoded word iff it satisfies
`structuredPhysicalZeroInterpolationAcceptsTiled`. -/
theorem structuredPhysicalZeroInterpolationSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh : h ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalZeroInterpolationSharedCircuitTiled w F basis).evalOutputs
        (symbolWordBits view) 0 = true ↔
      structuredPhysicalZeroInterpolationAcceptsTiled w basis view := by
  rw [structuredPhysicalZeroInterpolationSharedCircuitTiled,
    andDecisionFamilySharedCircuit_eval_eq_true_iff]
  constructor
  · intro hall i c bit
    have hcheck := hall
      (finProdFinEquiv (i, finProdFinEquiv (c, bit)))
    rw [structuredZeroInterpolationSharedCircuitFamilyTiled_eval_eq_true_iff
      w F basis hh view] at hcheck
    simpa [structuredPhysicalZeroInterpolationAcceptsTiled,
      Equiv.symm_apply_apply] using hcheck
  · intro hall p
    let iz := finProdFinEquiv.symm p
    let cb := finProdFinEquiv.symm iz.2
    rw [structuredZeroInterpolationSharedCircuitFamilyTiled_eval_eq_true_iff
      w F basis hh view]
    exact hall iz.1 cb.1 cb.2

/-- Gate bound for the conjoined interpolation circuit: `2l(n + 1)` checks plus their
conjunction. -/
theorem structuredPhysicalZeroInterpolationSharedCircuitTiled_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) :
    (structuredPhysicalZeroInterpolationSharedCircuitTiled
        (l := l) (n := n) (h := h) w F basis).size ≤
      (l * ((n + 1) * 2)) *
          (f * (2 ^ f) * ((f + f) * (f + f)) +
            ((2 ^ f * (f + 1) ^ 2) * (f * (f + f))) +
            (3 * ((2 ^ f) * f) + 1)) +
        (l * ((n + 1) * 2)) + 1 := by
  rw [structuredPhysicalZeroInterpolationSharedCircuitTiled]
  apply andDecisionFamilySharedCircuit_size_le
  intro p
  rw [structuredZeroInterpolationSharedCircuitFamilyTiled]
  exact structuredZeroInterpolationOneSharedCircuit_size_le
    w F basis _ _ _

end

end
end PCP.BGHSV05
