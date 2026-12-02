import PCP.BGHSV05.FieldCircuit.CSPDecision
import PCP.BenSassonSudan.Composition
import PCP.BenSassonSudan.Recursive.Verifier

/-!
# Circuits for the composition-level accept predicates of the Reed–Solomon PCPP

The Reed–Solomon PCP of proximity (PCPP) of Ben-Sasson and Sudan, as used in Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, has three
kinds of local accept predicate: the base case (handled by `exists_rsBaseAcceptCircuit` in
`PCP.BGHSV05.FieldCircuit.CSPDecision`) and the two composition-level predicates treated here.
Each result builds a circuit with an explicit size bound from given circuits for the accept
predicates of the child verifiers. (The bare statement "some circuit of some size decides
`accept`" would carry no information, since a lookup table on the finite domain
`Fin q → GaloisField 2 f` always works.)

* **`PCP.BenSassonSudan.vanishingAccept`** (in `PCP.BenSassonSudan.Composition`): the base
  verifier accepts, and `a(inputCheckSlot) = c * a(quotientCheckSlot)` with `c = g_H(r.2)` a fixed
  field constant. `exists_vanishingAcceptCircuit` combines a given circuit for the base verifier's
  `accept` (an arbitrary structure field, so its circuit is a hypothesis) with a quasi-linear
  circuit for the field equation.
* **`PCP.BenSassonSudan.structuredRecursiveAccept`** (in `PCP.BenSassonSudan.Recursive.Verifier`):
  the recursive row/column dispatch. The dispatching randomness `r` is a fixed parameter of the
  predicate, not an input wire, so `exists_structuredRecursiveAcceptCircuit` returns the given row
  circuit or the given column circuit according to `r.1`, and the selection needs no gates.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

noncomputable section

/-! ## `vanishingAccept`: base-verifier check plus one field equation -/

/-- Restrict a `(q + 2) * f`-wide shared input to its first `q * f`-wide block (the base
verifier's own queries), and feed it to a caller-supplied accept-circuit for the base verifier's
`accept` predicate. -/
noncomputable def vanishingAcceptBaseCircuit {f q : ℕ}
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    SharedBinaryEncoderCircuit ((q + 2) * f) 1 :=
  compose
    (wireCircuit (fun p : Fin (q * f) =>
      finProdFinEquiv (Fin.castAdd 2 (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)))
    acceptCircuit

theorem vanishingAcceptBaseCircuit_eval {f q : ℕ}
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (w : Fin ((q + 2) * f) → Bool) :
    (vanishingAcceptBaseCircuit acceptCircuit).evalOutputs w =
      acceptCircuit.evalOutputs (fun p =>
        w (finProdFinEquiv (Fin.castAdd 2 (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2))) := by
  rw [vanishingAcceptBaseCircuit, compose_evalOutputs, wireCircuit_evalOutputs]

theorem vanishingAcceptBaseCircuit_size {f q : ℕ}
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    (vanishingAcceptBaseCircuit acceptCircuit).size = acceptCircuit.size := by
  rw [vanishingAcceptBaseCircuit, compose_size, wireCircuit_size, Nat.zero_add]

/-- The one extra field equation `a(inputCheckSlot) = c * a(quotientCheckSlot)`, decided by
multiplying the quotient block by the fixed constant `c` (`rsBaseSyndromeConstMulSharedCircuit`,
quasi-linear) and comparing the result to the input block (`wordEqSharedCircuit`, linear). -/
noncomputable def vanishingEquationCircuit {f : ℕ} (q : ℕ)
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit ((q + 2) * f) 1 :=
  compose
    (parallel
      (compose
        (wireCircuit (fun j : Fin f =>
          finProdFinEquiv (PCP.BenSassonSudan.quotientCheckSlot q, j)))
        (rsBaseSyndromeConstMulSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c))
      (wireCircuit (fun j : Fin f =>
        finProdFinEquiv (PCP.BenSassonSudan.inputCheckSlot q, j))))
    (wordEqSharedCircuit f)

theorem vanishingEquationCircuit_size_le {f : ℕ} (q : ℕ)
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f) :
    (vanishingEquationCircuit q hf k hk hfk θ p hpdeg hproot s hsparse basis c).size ≤
      (f + qlMulBound k s) + (3 * f + 1) := by
  rw [vanishingEquationCircuit, compose_size, parallel_size, compose_size, wireCircuit_size,
    wireCircuit_size, Nat.zero_add]
  have h1 := rsBaseSyndromeConstMulSharedCircuit_size_le hf k hk hfk θ p hpdeg hproot s hsparse
    basis c
  have h2 := wordEqSharedCircuit_size_le f
  omega

theorem vanishingEquationCircuit_eval {f : ℕ} (q : ℕ)
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (c : GaloisField 2 f)
    (a : Fin (q + 2) → GaloisField 2 f) :
    (vanishingEquationCircuit q hf k hk hfk θ p hpdeg hproot s hsparse basis c).evalOutputs
        (fun p' => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p').1) (finProdFinEquiv.symm p').2) 0 = true ↔
      a (PCP.BenSassonSudan.inputCheckSlot q) = c * a (PCP.BenSassonSudan.quotientCheckSlot q) := by
  rw [vanishingEquationCircuit, compose_evalOutputs, parallel_evalOutputs, compose_evalOutputs,
    wireCircuit_evalOutputs]
  simp only [Equiv.symm_apply_apply]
  have hquot : (fun j : Fin f => fieldBasisBitsEquiv basis
      (a (PCP.BenSassonSudan.quotientCheckSlot q)) j) = fieldBasisBitsEquiv basis
      (a (PCP.BenSassonSudan.quotientCheckSlot q)) := rfl
  rw [hquot, rsBaseSyndromeConstMulSharedCircuit_eval hf k hk hfk θ p hpdeg hproot s hsparse
    basis hbasis]
  have hinput : (wireCircuit (fun j : Fin f =>
      finProdFinEquiv (PCP.BenSassonSudan.inputCheckSlot q, j))).evalOutputs
      (fun p' => fieldBasisBitsEquiv basis
        (a (finProdFinEquiv.symm p').1) (finProdFinEquiv.symm p').2) =
      fieldBasisBitsEquiv basis (a (PCP.BenSassonSudan.inputCheckSlot q)) := by
    rw [wireCircuit_evalOutputs]
    simp only [Equiv.symm_apply_apply]
  rw [hinput, wordEqSharedCircuit_eval]
  constructor
  · intro h
    have heq : fieldBasisBitsEquiv basis (c * a (PCP.BenSassonSudan.quotientCheckSlot q)) =
        fieldBasisBitsEquiv basis (a (PCP.BenSassonSudan.inputCheckSlot q)) := by
      funext i
      have hi := h i
      rwa [Fin.append_left, Fin.append_right] at hi
    exact ((fieldBasisBitsEquiv basis).injective heq).symm
  · intro h i
    rw [Fin.append_left, Fin.append_right, h]

/-- **The circuit for `vanishingAccept`, generic in a supplied base accept-circuit.** `c` is a
fixed field constant, and `acceptCircuit` has to decide `baseAccept`. -/
noncomputable def vanishingAcceptSharedCircuit {f q : ℕ}
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    SharedBinaryEncoderCircuit ((q + 2) * f) 1 :=
  compose
    (parallel (vanishingAcceptBaseCircuit acceptCircuit)
      (vanishingEquationCircuit q hf k hk hfk θ p hpdeg hproot s hsparse basis c))
    andGateSharedCircuit

theorem vanishingAcceptSharedCircuit_size_le {f q : ℕ}
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (c : GaloisField 2 f)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1) :
    (vanishingAcceptSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c
        acceptCircuit).size ≤
      acceptCircuit.size + ((f + qlMulBound k s) + (3 * f + 1)) + 1 := by
  rw [vanishingAcceptSharedCircuit, compose_size, parallel_size, andGateSharedCircuit_size,
    vanishingAcceptBaseCircuit_size]
  have h := vanishingEquationCircuit_size_le q hf k hk hfk θ p hpdeg hproot s hsparse basis c
  omega

theorem vanishingAcceptSharedCircuit_eval {f q : ℕ}
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (c : GaloisField 2 f)
    (baseAccept : (Fin q → GaloisField 2 f) → Prop)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (hacc : ∀ x : Fin q → GaloisField 2 f,
      acceptCircuit.evalOutputs
          (fun p' => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p').1)
            (finProdFinEquiv.symm p').2) 0 = true ↔ baseAccept x)
    (a : Fin (q + 2) → GaloisField 2 f) :
    (vanishingAcceptSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c
        acceptCircuit).evalOutputs
        (fun p' => fieldBasisBitsEquiv basis (a (finProdFinEquiv.symm p').1)
          (finProdFinEquiv.symm p').2) 0 = true ↔
      baseAccept (fun i => a (Fin.castAdd 2 i)) ∧
        a (PCP.BenSassonSudan.inputCheckSlot q) = c * a (PCP.BenSassonSudan.quotientCheckSlot q) := by
  have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [vanishingAcceptSharedCircuit, compose_evalOutputs, andGateSharedCircuit_eval,
    parallel_evalOutputs]
  simp only [h0, h1, Fin.append_left, Fin.append_right, Bool.and_eq_true]
  rw [vanishingAcceptBaseCircuit_eval]
  have hbase : (fun p' : Fin (q * f) => (fun p'' => fieldBasisBitsEquiv basis
      (a (finProdFinEquiv.symm p'').1) (finProdFinEquiv.symm p'').2)
      (finProdFinEquiv (Fin.castAdd 2 (finProdFinEquiv.symm p').1, (finProdFinEquiv.symm p').2))) =
      (fun p'' => fieldBasisBitsEquiv basis
        ((fun i => a (Fin.castAdd 2 i)) (finProdFinEquiv.symm p'').1) (finProdFinEquiv.symm p'').2) := by
    funext p'
    simp only [Equiv.symm_apply_apply]
  rw [hbase, hacc (fun i => a (Fin.castAdd 2 i)),
    vanishingEquationCircuit_eval q hf k hk hfk θ p hpdeg hproot s hsparse basis hbasis c a]

/-- **A circuit for `PCP.BenSassonSudan.vanishingAccept`.** Given a circuit `acceptCircuit`
deciding the base verifier's `V.accept r.1` on the basis encoding of `q` answers, there is a
circuit deciding `vanishingAccept S H V r` on `q + 2` answers, of size at most
`acceptCircuit.size + f + qlMulBound k s + 3 * f + 2`. -/
theorem exists_vanishingAcceptCircuit {f q : ℕ}
    (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) [DecidableEq (GaloisField 2 f)]
    {ProofIndex Rand : Type} [Fintype ProofIndex] [Fintype Rand] [DecidableEq ProofIndex]
    (S H : Finset (GaloisField 2 f)) (d' : ℕ)
    (V : PCP.BenSassonSudan.PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (PCP.BenSassonSudan.reedSolomonCode S d') (fun _ => 0))
    (r : Rand × S)
    (acceptCircuit : SharedBinaryEncoderCircuit (q * f) 1)
    (hacc : ∀ x : Fin q → GaloisField 2 f,
      acceptCircuit.evalOutputs
          (fun p' => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm p').1)
            (finProdFinEquiv.symm p').2) 0 = true ↔ V.accept r.1 x) :
    ∃ C : SharedBinaryEncoderCircuit ((q + 2) * f) 1,
      (∀ a : Fin (q + 2) → GaloisField 2 f,
          C.evalOutputs
              (fun p' => fieldBasisBitsEquiv basis (a (finProdFinEquiv.symm p').1)
                (finProdFinEquiv.symm p').2) 0 = true ↔
            PCP.BenSassonSudan.vanishingAccept S H V r a) ∧
      C.size ≤ acceptCircuit.size +
        (((f + qlMulBound k s) + (3 * f + 1)) + 1) :=
  ⟨vanishingAcceptSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis
      ((PCP.BenSassonSudan.vanishingPolynomial H).eval (r.2 : GaloisField 2 f)) acceptCircuit,
    fun a => vanishingAcceptSharedCircuit_eval hf k hk hfk θ p hpdeg hproot s hsparse basis
      hbasis _ (V.accept r.1) acceptCircuit hacc a,
    vanishingAcceptSharedCircuit_size_le hf k hk hfk θ p hpdeg hproot s hsparse basis _
      acceptCircuit⟩

/-! ## `structuredRecursiveAccept`: the row/column dispatch

The dispatching randomness `r` is a fixed parameter of the predicate (not an input wire), so the
dispatch needs no gates of its own: the circuit is the given row or column circuit, according to
`r.1`. -/

/-- **A circuit for `PCP.BenSassonSudan.structuredRecursiveAccept`.** Given circuits deciding the
`accept` predicates of the row child verifier and of the column child verifier at the row/column
and randomness sampled by `r`, there is a circuit of size at most the larger of their sizes deciding
`structuredRecursiveAccept … V r`: the row circuit if `r.1` holds, the column circuit otherwise. -/
theorem exists_structuredRecursiveAcceptCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : PCP.BenSassonSudan.StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (r : PCP.BenSassonSudan.structuredRecursiveRandom L1 L00 Rand)
    {n : ℕ} (encode : (Fin q → F) → (Fin n → Bool))
    (rowCircuit : SharedBinaryEncoderCircuit n 1)
    (hrow : ∀ answers, rowCircuit.evalOutputs (encode answers) 0 = true ↔
      (V.row r.2.1.1).accept r.2.1.2 answers)
    (columnCircuit : SharedBinaryEncoderCircuit n 1)
    (hcolumn : ∀ answers, columnCircuit.evalOutputs (encode answers) 0 = true ↔
      (V.column r.2.2.1).accept r.2.2.2 answers) :
    ∃ C : SharedBinaryEncoderCircuit n 1,
      (∀ answers : Fin q → F, C.evalOutputs (encode answers) 0 = true ↔
        PCP.BenSassonSudan.structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand s
          rowFintype columnFintype V r answers) ∧
      C.size ≤ max rowCircuit.size columnCircuit.size := by
  unfold PCP.BenSassonSudan.structuredRecursiveAccept
  by_cases hr : r.1
  · refine ⟨rowCircuit, fun answers => ?_, le_max_left _ _⟩
    simp only [hr]
    exact hrow answers
  · refine ⟨columnCircuit, fun answers => ?_, le_max_right _ _⟩
    simp only [hr]
    exact hcolumn answers

end
end
end PCP.BGHSV05
