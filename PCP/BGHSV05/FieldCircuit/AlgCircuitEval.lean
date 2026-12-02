import PCP.BGHSV05.FieldCircuit.TailEquation
import PCP.BGHSV05.Arithmetization

/-!
# Gate-by-gate `AlgCircuit` evaluation as a shared binary circuit

`PCP.BGHSV05.FieldCircuit.ArithmeticDecision` and `PCP.BGHSV05.FieldCircuit.TailEquation`
evaluate the CSP's constraint polynomial by **expanding it into monomials**:
`fieldConstraintTailEquationSharedCircuitQL_size_le_of_degree` costs
`Θ(f)·[(D+1)^19 + (D+1)^20·((log f)^4 + s)]`, where `D = P.C.poly.totalDegree` is the total degree
of the constructed CSP's constraint polynomial and `19 = d + 1` is its arity. That bound is only
useful if `D` is an absolute constant, and it is not: `PCP.BGHSV05.CSP.Universality` and
`PCP.BGHSV05.Arithmetization` bound the degree of the constructed CSP's polynomial by
`Nat.card H * 2 ^ C.depth`, and `Nat.card H = 2 ^ h` with `h` growing with the instance.

The CSP's constraint function is, however, given by an `AlgCircuit` (`UniAlgCSP.C : AlgCircuit 𝔽
(d + 1)`), not by a list of monomials, and `AlgCircuit` is a small inductive type with
constructors `var`/`const`/`add`/`mul`/`letIn`. Evaluating it **gate by gate** costs `O(size C)`
field operations, not `(totalDegree C + 1)^arity`; a polynomial of huge degree can have a small
circuit, which is why the paper specifies `C` as a circuit rather than a polynomial. This file
builds that gate-by-gate evaluator as a `SharedBinaryEncoderCircuit`.

## Packing convention

The evaluator reads its `n` input field elements packed into `n * f` input bits in the same way
as `fieldVariableWireCircuit`, `fieldProductListSharedCircuitQL` and `mvPolynomialSharedCircuitQL`:
`finProdFinEquiv : Fin arity × Fin f ≃ Fin (arity * f)` packs variable index and basis-bit index
together. `packAlgInput` below is this convention specialized to the `n` free variables of an
`AlgCircuit`, so the evaluator reads the same wire layout as `mvPolynomialSharedCircuitQL`.

## Sharing under `letIn`

`AlgCircuit.size (letIn e b) = size e + size b`: the `letIn` constructor reuses a value at no
extra cost, whereas literally repeating a subterm duplicates its cost in `AlgCircuit.size` itself.
The translation matches this: the circuit of `letIn e b` is
`compose (castOutputs _ (parallel (wireCircuit id) (evalCircuit e))) (evalCircuit b)`, where
`wireCircuit id` and `castOutputs` have size `0` (`wireCircuit_size`/`castOutputs_size`), so
`size (letIn e b) = size (evalCircuit e) + size (evalCircuit b)` (`algCircuitSharedCircuit_size_le`
below). Nesting causes no multiplicative blowup: each use of the bound value inside `b` is an
`AlgCircuit.var` leaf of `b` reading the same packed input wires (free fan-out:
`SharedBinaryEncoderCircuit` is a circuit with shared nodes, not a tree), not a new copy of the
circuit of `e`.

## Main results

* `packAlgInput`, `packAlgInput_snoc`: the packing convention, and the fact that the arity increase
  `n → n + 1` of a `letIn` corresponds to `Fin.append`ing one more packed block.
* `algCircuitSharedCircuit`: the gate-by-gate evaluator.
* `algCircuitSharedCircuit_eval`: correctness against `AlgCircuit.eval`, under the hypotheses that
  `quasiLinearFieldMulSharedCircuit_eval` needs for its multiplication gate (`hbasis`, a sparse
  modulus of `θ`, and so on).
* `algCircuitSharedCircuit_size_le`: `size ≤ C.size * (f + qlMulBound k s)`, linear in `size C`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

variable {f k : ℕ} (hf : f ≠ 0) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))

/-! ## Packing `n` field elements into `n * f` bits -/

/-- Pack `n` field elements into `n * f` input bits: block `i` (via `finProdFinEquiv`) holds the
`basis`-coordinate encoding of `x i`. This is the convention of `fieldVariableWireCircuit`,
`fieldProductListSharedCircuitQL` and `mvPolynomialSharedCircuitQL`, specialized to the `n` free
variables of an `AlgCircuit`. -/
def packAlgInput {n : ℕ} (x : Fin n → GaloisField 2 f) : Fin (n * f) → Bool :=
  fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

/-- The gluing fact behind `letIn`: appending one more packed field-element block
(`Fin.append`) and reindexing along `n * f + f = (n + 1) * f` is the same as packing the
`Fin.snoc`-extended input vector directly. -/
theorem packAlgInput_snoc {n : ℕ} (x : Fin n → GaloisField 2 f) (z : GaloisField 2 f)
    (j : Fin (n * f + f)) :
    Fin.append (packAlgInput basis x) (fieldBasisBitsEquiv basis z) j =
      packAlgInput basis (Fin.snoc x z) (Fin.cast (Nat.succ_mul n f).symm j) := by
  induction j using Fin.addCases with
  | left j =>
      rw [Fin.append_left]
      unfold packAlgInput
      have hval : ((Fin.cast (Nat.succ_mul n f).symm (Fin.castAdd f j) : Fin ((n + 1) * f)) : ℕ)
          = (j : ℕ) := by simp
      have h1 : (finProdFinEquiv.symm
            (Fin.cast (Nat.succ_mul n f).symm (Fin.castAdd f j) : Fin ((n + 1) * f))).1
          = Fin.castSucc (finProdFinEquiv.symm j).1 := by
        apply Fin.ext; simp
      have h2 : (finProdFinEquiv.symm
            (Fin.cast (Nat.succ_mul n f).symm (Fin.castAdd f j) : Fin ((n + 1) * f))).2
          = (finProdFinEquiv.symm j).2 := by
        apply Fin.ext; simp
      rw [h1, h2, Fin.snoc_castSucc]
  | right j =>
      rw [Fin.append_right]
      unfold packAlgInput
      have hval : ((Fin.cast (Nat.succ_mul n f).symm (Fin.natAdd (n * f) j) : Fin ((n + 1) * f)) : ℕ)
          = n * f + (j : ℕ) := by simp
      have h1 : (finProdFinEquiv.symm
            (Fin.cast (Nat.succ_mul n f).symm (Fin.natAdd (n * f) j) : Fin ((n + 1) * f))).1
          = Fin.last n := by
        apply Fin.ext
        show ((Fin.cast (Nat.succ_mul n f).symm (Fin.natAdd (n * f) j) : Fin ((n + 1) * f)) : ℕ) / f
            = n
        rw [hval, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt]
        omega
      have h2 : (finProdFinEquiv.symm
            (Fin.cast (Nat.succ_mul n f).symm (Fin.natAdd (n * f) j) : Fin ((n + 1) * f))).2
          = j := by
        apply Fin.ext
        show ((Fin.cast (Nat.succ_mul n f).symm (Fin.natAdd (n * f) j) : Fin ((n + 1) * f)) : ℕ) % f
            = (j : ℕ)
        rw [hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [h1, h2, Fin.snoc_last]

/-- `packAlgInput_snoc` with the cast on the *output* side, the form in which it is used for the
`letIn` case (matching `castOutputs_evalOutputs`). -/
theorem packAlgInput_snoc_cast {n : ℕ} (x : Fin n → GaloisField 2 f) (z : GaloisField 2 f)
    (j : Fin ((n + 1) * f)) :
    Fin.append (packAlgInput basis x) (fieldBasisBitsEquiv basis z)
        (Fin.cast (Nat.succ_mul n f) j) =
      packAlgInput basis (Fin.snoc x z) j := by
  have h := packAlgInput_snoc basis x z (Fin.cast (Nat.succ_mul n f) j)
  simpa using h

/-! ## The gate-by-gate evaluator -/

/-- Evaluate an `AlgCircuit` gate by gate, with the packing convention of
`mvPolynomialSharedCircuitQL`: `var`/`letIn` cost no extra gates, `const`/`add` cost at most `f`,
and `mul` costs at most `qlMulBound k s`. See the module docstring for why `letIn` does not
increase the size multiplicatively. -/
noncomputable def algCircuitSharedCircuit :
    {n : ℕ} → AlgCircuit (GaloisField 2 f) n → SharedBinaryEncoderCircuit (n * f) f
  | n, AlgCircuit.var i => fieldVariableWireCircuit n f i
  | n, AlgCircuit.const c => fieldConstantSharedCircuit basis (n * f) c
  | _, AlgCircuit.add a b =>
      compose (parallel (algCircuitSharedCircuit a) (algCircuitSharedCircuit b))
        (rsBaseAddSharedCircuit f)
  | _, AlgCircuit.mul a b =>
      compose (parallel (algCircuitSharedCircuit a) (algCircuitSharedCircuit b))
        (quasiLinearFieldMulSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse)
  | n, AlgCircuit.letIn e b =>
      compose
        (castOutputs (Nat.succ_mul n f).symm
          (parallel (wireCircuit id) (algCircuitSharedCircuit e)))
        (algCircuitSharedCircuit b)

include hbasis in
/-- **Correctness.** `algCircuitSharedCircuit` computes the function of the `AlgCircuit`, under
the hypotheses of `quasiLinearFieldMulSharedCircuit_eval` for the multiplication gate. -/
theorem algCircuitSharedCircuit_eval {n : ℕ} (C : AlgCircuit (GaloisField 2 f) n) :
    ∀ x : Fin n → GaloisField 2 f,
      (algCircuitSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse basis C).evalOutputs
          (packAlgInput basis x) =
        fieldBasisBitsEquiv basis (C.eval x) := by
  induction C with
  | @var n i =>
      intro x
      rw [algCircuitSharedCircuit]
      exact fieldVariableWireCircuit_eval n basis i x
  | @const n c =>
      intro x
      rw [algCircuitSharedCircuit]
      exact fieldConstantSharedCircuit_eval basis (n * f) c (packAlgInput basis x)
  | @add n a b iha ihb =>
      intro x
      rw [algCircuitSharedCircuit, compose_evalOutputs, parallel_evalOutputs, iha x, ihb x,
        rsBaseAddSharedCircuit_eval_field basis (a.eval x) (b.eval x)]
      rfl
  | @mul n a b iha ihb =>
      intro x
      rw [algCircuitSharedCircuit, compose_evalOutputs, parallel_evalOutputs, iha x, ihb x,
        quasiLinearFieldMulSharedCircuit_eval hf hk hfk θ p hpdeg hproot s hsparse basis
          hbasis]
      rfl
  | @letIn n e b ihe ihb =>
      intro x
      simp only [algCircuitSharedCircuit, compose_evalOutputs, castOutputs_evalOutputs,
        parallel_evalOutputs, wireCircuit_evalOutputs, id_eq, ihe x]
      have hfun : (fun j : Fin ((n + 1) * f) =>
          Fin.append (packAlgInput basis x) (fieldBasisBitsEquiv basis (e.eval x))
            (Fin.cast (Nat.succ_mul n f) j)) =
          packAlgInput basis (Fin.snoc x (e.eval x)) := by
        funext j
        exact packAlgInput_snoc_cast basis x (e.eval x) j
      rw [hfun, ihb (Fin.snoc x (e.eval x))]
      rfl

/-! ## Size bound -/

/-- **Size bound**: linear in `C.size`, not `(totalDegree C + 1)^arity`. `var`/`letIn` cost `0`,
`const`/`add` cost `≤ f`, `mul` costs `≤ qlMulBound k s`, and the gate count of `letIn` is exactly
that of its two children, with no multiplicative overhead from nesting. -/
theorem algCircuitSharedCircuit_size_le {n : ℕ} (C : AlgCircuit (GaloisField 2 f) n) :
    (algCircuitSharedCircuit hf hk hfk θ p hpdeg hproot s hsparse basis C).size ≤
      C.size * (f + qlMulBound k s) := by
  induction C with
  | @var n i =>
      simp only [algCircuitSharedCircuit, fieldVariableWireCircuit, wireCircuit_size,
        AlgCircuit.size]
      omega
  | @const n c =>
      simp only [algCircuitSharedCircuit, AlgCircuit.size]
      have hc := fieldConstantSharedCircuit_size_le basis (n * f) c
      omega
  | @add n a b iha ihb =>
      simp only [algCircuitSharedCircuit, compose_size, parallel_size, AlgCircuit.size]
      have hadd := rsBaseAddSharedCircuit_size_le f
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | @mul n a b iha ihb =>
      simp only [algCircuitSharedCircuit, compose_size, parallel_size, AlgCircuit.size]
      have hmul := quasiLinearFieldMulSharedCircuit_size_le hf hk hfk θ p hpdeg hproot s
        hsparse
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | @letIn n e b ihe ihb =>
      simp only [algCircuitSharedCircuit, compose_size, castOutputs_size, parallel_size,
        wireCircuit_size, AlgCircuit.size]
      rw [Nat.add_mul]
      omega

end
end
end PCP.BGHSV05
