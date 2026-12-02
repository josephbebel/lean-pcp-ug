import PCP.BGHSV05.Theorem26.TerminalBase
import PCP.BGHSV05.Spec.BinaryECC
import PCP.BGHSV05.Spec.Proposition72
import PCP.BGHSV04.Bundle.PCPP.Uniform

/-!
# Bounded-arity transports for the decision-circuit requirement

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The level-0 verifier of
`PCP.BGHSV05.exists_theorem26_basicVerifierData` needs a circuit presentation of its local
predicate. This module shows that `BoundedArityLocalPredicate` (the local predicate is a
conjunction of at most `c₀ · queryCount` checks, each reading `k` answer bits) holds for full-query
verifiers and is preserved by several verifier transformations.

For a verifier with an absolute query count, taking the whole local predicate as one check gives
arity equal to that query count. The mixed binary lift gives arity
`binaryQueryCount a queryCount`. These are general constructions, but their cost bounds do not
cover the FieldCSP verifier, whose mixed answer width `a = Module.finrank P.𝔹 P.𝔽` grows with the
NTIME instance. The repeated-input transformation preserves the same witnesses because its local
predicate is unchanged. `PCPPVerifier.ofPointwise` preserves the property when one check count `m`
and arity `k` work uniformly, with query data and selectors allowed to depend on the explicit
input. A bounded but varying check count would additionally require padding and `k ≤ queryCount`.

For the FieldCSP verifier the obstruction is quantitative. The field rank grows with the instance
size `m`, so the induced arity grows with `m`. The bounded-arity circuit cost
`4 + c₀·(2^k·(k+2)+k+4)` cannot be absorbed by a fixed `decisionBudget cIn q = cIn·q·logFactor q^4`
when the verifier query count is only polylogarithmic in `m`. This excludes obtaining that
circuit presentation from the full-query construction, not the presentation itself; the latter
needs a direct bit-level `GF(2^k)` arithmetic circuit, including the predicates of the
Reed–Solomon PCPP sub-verifiers, which this file does not provide.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

/-! ## A general instance at a fixed query count -/

/-- **Every `PCPPVerifier`'s local decision predicate is a one-check conjunction of arity equal to
its own query count.**

Take `m := 1` and the single check `Q` to be the decision predicate itself, reading every position
of the local view (`sel := id`).  This is a `BoundedArityLocalPredicate 1 queryCount` instance for
*any* verifier, at the price of arity `k = queryCount`.  It is useful only when `queryCount` is an
absolute constant not growing with the instance size; the §6.2 FieldCSP verifier is not such a
case (its binary-lifted query count grows with the field rank `a`, which grows with `m`; see the
module docstring). -/
theorem boundedArityLocalPredicate_of_full_query {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s) (hq : 0 < queryCount) :
    BoundedArityLocalPredicate 1 queryCount V := by
  classical
  have hb : ∀ b : Fin 2, (if decide (b = 1) then (1 : Fin 2) else 0) = b := by decide
  refine ⟨1,
    fun p _ bits => decide (PCP.BGHSV04.compositionInnerLang V p (fun i => if bits i then 1 else 0)),
    fun _ _ => id, by omega, fun _ _ => Function.injective_id, ?_⟩
  intro p w
  have hw : (fun i : Fin queryCount => if decide (w i = 1) then (1 : Fin 2) else 0) = w := by
    funext i; exact hb (w i)
  constructor
  · intro hacc j _
    show decide (PCP.BGHSV04.compositionInnerLang V p
      (fun i => if decide (w (id i) = 1) then (1 : Fin 2) else 0)) = true
    have heq : PCP.BGHSV04.compositionInnerLang V p
        (fun i => if decide (w (id i) = 1) then (1 : Fin 2) else 0) := by
      simp only [id]; rw [hw]; exact hacc
    exact decide_eq_true_iff.mpr heq
  · intro h
    have h0 := h 0 (by omega)
    have h0' : decide (PCP.BGHSV04.compositionInnerLang V p
        (fun i => if decide (w (id i) = 1) then (1 : Fin 2) else 0)) = true := h0
    have hP := decide_eq_true_iff.mp h0'
    simp only [id] at hP
    rwa [hw] at hP

/-- The binary lift of any mixed verifier has a `BoundedArityLocalPredicate` instance, at the
arity `binaryQueryCount a queryCount` given by `boundedArityLocalPredicate_of_full_query`.  At the
FieldCSP verifier `a = Module.finrank P.𝔹 P.𝔽` grows with the NTIME instance size, so this arity is
not an absolute constant there (see the module docstring); the instance is useful when `a` is
fixed. -/
theorem boundedArityLocalPredicate_binaryPCPPVerifier_of_mixed
    {X : Type} {Rand : Type} [Fintype Rand] {K proofLen a queryCount : ℕ}
    {L : BinaryPairLanguage X K} {δ s : ℝ}
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s) (hA : 0 < a)
    (hq : 0 < queryCount) :
    BoundedArityLocalPredicate 1 (binaryQueryCount a queryCount)
      (binaryPCPPVerifier_of_mixed V hA) :=
  boundedArityLocalPredicate_of_full_query _
    (Nat.mul_pos hq (by omega : 0 < a + eccBlockLength a))

/-! ## The repeated-input transformation preserves `BoundedArityLocalPredicate`

The verifier returned by `repeatedInputPCPPVerifier_of_complete` has `acceptLocal := fun _ R
answers => V.toQueryVerifier.acceptLocal () R answers`, i.e. `V`'s own local predicate unchanged;
only the *query* map (which `PCP.BGHSV04.compositionInnerLang` never inspects) is remapped by the
fixed `repeatedInputTransportFullMap`. So `compositionInnerLang` of the result is definitionally
equal to `compositionInnerLang V` (same `queryCount`, same `Rand`), and the same `(m, Q, sel)`
witness applies unchanged, just as `repeatedInputPCPPVerifier_of_complete_langInhabited`
transfers `LangInhabited`. -/
theorem boundedArityLocalPredicate_repeatedInputPCPPVerifier_of_complete
    {Rand : Type} [Fintype Rand] {proofLen q : ℕ} {δ s : ℝ}
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTle : T ≤ t * K)
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    {Lcomplete : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1}
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool,
        M₀ x T K (fun i => eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (t * K + T) → Fin 2,
      Lcomplete () w ↔ repeatedInputAccepts M₀ x T K t ht
        (fun i => eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (t * K + T) proofLen 1 q Rand Lcomplete δ s)
    {c₀ k : ℕ} (h : BoundedArityLocalPredicate c₀ k V) :
    BoundedArityLocalPredicate c₀ k
      (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V) := by
  obtain ⟨m, Q, sel, hm, hsel, hLc⟩ := h
  exact ⟨m, Q, sel, hm, hsel, fun p w => hLc p w⟩

/-! ## `PCPPVerifier.ofPointwise` preserves `BoundedArityLocalPredicate` at a uniform check count

`PCP.BGHSV04.PCPPVerifier.ofPointwise` glues a family
`V : ∀ x, PCPPVerifier Unit K proofLen 1 queryCount Rand (fun _ y => L x y) δ s` into one verifier
over explicit input `X`; `accepts`/`localView`/`localDistToAccept` at `x` are *definitionally*
those of the `x`-th member, so `compositionInnerLang (ofPointwise V) (x, R)` is definitionally
equal to `compositionInnerLang (V x) ((), R)`.

The lemma below handles the case where a single shape works uniformly across every `x`: the check
*count* `m` and *arity* `k` do not depend on `x`, only the data `Q`/`sel` do. This is the shape
`decisionComplexityPresented_of_boundedArityLocalPredicate` uses (it charges a cost depending only
on `c₀, k`, never on a per-`x` count). If different `x` need different bounded check counts
`m_x`, each member's conjunction would have to be padded to a common `m := c₀ * queryCount` with
always-true dummy checks, which additionally needs `k ≤ queryCount` to supply an injective `sel`
for the padding slots; that case is not treated here. -/
theorem boundedArityLocalPredicate_ofPointwise
    {X : Type} {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ} {c₀ m k : ℕ}
    (V : ∀ x : X, PCP.BGHSV04.PCPPVerifier Unit K proofLen 1 queryCount Rand (fun _ y => L x y) δ s)
    (Q : X → Unit × Rand → ℕ → (Fin k → Bool) → Bool)
    (sel : X → Unit × Rand → ℕ → Fin k → Fin queryCount)
    (hm : m ≤ c₀ * queryCount)
    (hsel : ∀ x p j, Function.Injective (sel x p j))
    (hLc : ∀ (x : X) (p : Unit × Rand) (w : PCP.BGHSV04.ImplicitInput queryCount 1),
      PCP.BGHSV04.compositionInnerLang (V x) p w ↔
        ∀ j, j < m → Q x p j (fun i => decide (w (sel x p j i) = 1)) = true) :
    BoundedArityLocalPredicate c₀ k (PCP.BGHSV04.PCPPVerifier.ofPointwise V) :=
  ⟨m, fun p j => Q p.1 ((), p.2) j, fun p j => sel p.1 ((), p.2) j, hm,
    fun p j => hsel p.1 ((), p.2) j, fun p w => hLc p.1 ((), p.2) w⟩

end

end
end PCP.BGHSV05
