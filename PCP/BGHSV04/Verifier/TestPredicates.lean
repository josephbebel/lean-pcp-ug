import PCP.BGHSV04.Verifier.QuerySlots
import PCP.BGHSV04.Robustness.Claim83
import PCP.BGHSV04.Verifier.IdentityTest
import Mathlib.Algebra.Polynomial.Roots

/-!
# Local predicates for the algebraic Short tests

These are the finite field-valued predicates applied to the local views of the tests in §6.3.
They keep the full line, interpolation-node, layer, component, and fiber coordinates explicit.
The binary verifier predicate composes these with field-symbol decoding and ECC checks.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The low-degree line test: the values on the line agree with a univariate polynomial of degree
at most `degreeBound`. -/
def lowDegreeLineAccepts
    {F : Type*} [Field F]
    (degreeBound : ℕ) (values : F → F) : Prop :=
  ∃ p : Polynomial F, p.natDegree ≤ degreeBound ∧ ∀ t : F, values t = p.eval t

/-- The Zero Propagation line test of Equation (4), with node values read from `previous`: both
restrictions have degree at most `degreeBound` and
`current t = ∑ k, previous (nodes k) * t ^ k`. -/
def zeroPropagationLineAccepts
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (nodes : Fin h → F) (degreeBound : ℕ) (previous current : F → F) : Prop :=
  lowDegreeLineAccepts degreeBound previous ∧
    lowDegreeLineAccepts degreeBound current ∧
      ∀ t : F, current t = ∑ k : Fin h, previous (nodes k) * t ^ (k : ℕ)

/-- The Zero Propagation test of Equation (4) as a local query predicate: both line restrictions
have degree at most `degreeBound`, `current t = ∑ k, nodeValues k * t ^ k`, and each queried
node value equals `previous (nodes k)`.  The node values are a separate argument because they are
separate queries: in the binary verifier a corrupted node answer must be visible in the local
view. -/
def zeroPropagationQueryAccepts
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (degreeBound : ℕ)
    (nodes : Fin h → F)
    (previous current : F → F) (nodeValues : Fin h → F) : Prop :=
  lowDegreeLineAccepts degreeBound previous ∧
    lowDegreeLineAccepts degreeBound current ∧
      (∀ t : F, current t = ∑ k : Fin h, nodeValues k * t ^ (k : ℕ)) ∧
      ∀ k : Fin h, nodeValues k = previous (nodes k)

/-- The Edge Consistency test accepts a five-symbol view in `edgeConsistencyCode ψ₀ ψ₁ x`: its first
two symbols are `ψ₀ x` and `ψ₁ x` applied to the last three. -/
def edgeConsistencyAccepts
    {F Ω : Type*} [Zero F]
    (ψ₀ ψ₁ : Ω → F → F → F → F)
    (view : Fin 5 → F) (x : Ω) : Prop :=
  view ∈ edgeConsistencyCode ψ₀ ψ₁ x

/-- The Identity test on the fiber selected by `fiberIndex`, parametrized by the last coordinate:
every terminal pair on the fiber is `(0, 0)`. -/
def identityFiberAccepts
    {F : Type*} [OfNat F 0] {l n : ℕ}
    (terminal : Fin l → (Fin (n + 1) → F) → F × F)
    (fiberIndex : Fin n → F) : Prop :=
  ∀ (i : Fin l) (t : F), terminal i (lastCoordinateFiberPoint fiberIndex t) = (0, 0)

theorem identityFiberAccepts_of_terminal_zero
    {F : Type*} [OfNat F 0] {l n : ℕ}
    (terminal : Fin l → (Fin (n + 1) → F) → F × F)
    (fiberIndex : Fin n → F)
    (hzero : ∀ (i : Fin l) (x : Fin (n + 1) → F), terminal i x = (0, 0)) :
    identityFiberAccepts terminal fiberIndex := by
  intro i t
  exact hzero i _

/-- `identityFiberAccepts` agrees with `identityTestAccepts`, which quantifies over the fiber as
a subtype. -/
theorem identityFiberAccepts_iff_identityTestAccepts
    {F : Type*} [OfNat F 0] {l n : ℕ}
    (terminal : Fin l → (Fin (n + 1) → F) → F × F)
    (fiberIndex : Fin n → F) :
    identityFiberAccepts terminal fiberIndex ↔
      identityTestAccepts terminal fiberIndex := by
  constructor
  · intro h q
    have hpoint :
        lastCoordinateFiberPoint fiberIndex (q.2.1 (Fin.last n)) = q.2.1 := by
      exact congrArg Subtype.val
        ((lastCoordinateFiberEquiv fiberIndex).apply_symm_apply q.2)
    unfold identityTestLocalView
    rw [← hpoint]
    exact h q.1 (q.2.1 (Fin.last n))
  · intro h i t
    have hmem :
        lastCoordinateFiberPoint fiberIndex t ∈ lastCoordinateFiber fiberIndex :=
      (lastCoordinateFiberEquiv fiberIndex t).property
    exact h ⟨i, ⟨lastCoordinateFiberPoint fiberIndex t, hmem⟩⟩

end

end
end PCP.BGHSV04
