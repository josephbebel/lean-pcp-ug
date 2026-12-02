import PCP.BGHSV04.Verifier.IdentityPartition
import PCP.BGHSV04.Structured.IdentityCompleteness

/-!
# The field-valued Identity Test view

The local view of the Identity Test over the field, before the paper's binary encoding step. A
random prefix `a ∈ F^m` selects the fiber `lastCoordinateFiber a` of `|F|` points, and the view
reads the terminal pair for every layer at every point of that fiber.

The main result, `structuredASCktSatYes_identityTest_accepts`, is completeness: for a yes-instance
of `structuredASCktSatYes` the honest polynomials pass the Identity Test on every fiber.
-/

namespace PCP.BGHSV04
section

noncomputable section



/-- The Identity Test local view at the query `(i, x)`: the terminal pair `terminal i x` of
layer `i` at the point `x` of the fiber selected by `fiberIndex`. -/
def identityTestLocalView
    {F : Type*} {m l : ℕ}
    (terminal : Fin l → (Fin (m + 1) → F) → F × F)
    (fiberIndex : Fin m → F)
    (q : Fin l × lastCoordinateFiber fiberIndex) : F × F :=
  terminal q.1 q.2.1

/-- The Identity Test accepts the fiber selected by `fiberIndex` when the terminal pair is
`(0, 0)` for every layer at every point of the fiber. -/
def identityTestAccepts
    {F : Type*} [OfNat F 0] {m l : ℕ}
    (terminal : Fin l → (Fin (m + 1) → F) → F × F)
    (fiberIndex : Fin m → F) : Prop :=
  ∀ q : Fin l × lastCoordinateFiber fiberIndex,
    identityTestLocalView terminal fiberIndex q = (0, 0)

theorem identityTestAccepts_of_terminal_zero
    {F : Type*} [OfNat F 0] {m l : ℕ}
    (terminal : Fin l → (Fin (m + 1) → F) → F × F)
    (fiberIndex : Fin m → F)
    (hzero : ∀ (i : Fin l) (x : Fin (m + 1) → F), terminal i x = (0, 0)) :
    identityTestAccepts terminal fiberIndex := by
  unfold identityTestAccepts
  intro q
  exact hzero q.1 q.2.1

/-- Completeness of the Identity Test. For a yes-instance of `structuredASCktSatYes` and a prefix
`fiberIndex`, there are assignment polynomials `A i` of total degree at most `(m + 1) * 2 ^ h` and
constraint components `p₀`, `p₁` given by `structuredASConstraintValue`, vanishing on the binary
block nodes, such that the Identity Test accepts the terminal pairs
`zeroPropagationFamily … (m + 1)` of `p₀` and `p₁` on the fiber selected by `fiberIndex`. -/
theorem structuredASCktSatYes_identityTest_accepts
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (m + 1)) F)
    (hyes : structuredASCktSatYes b hh4 hhf (Nat.succ_pos m) hhh hl psi1
      gatePolynomial ((m + 1) * Fintype.card (Fin h → ZMod 2)))
    (fiberIndex : Fin m → F) :
    ∃ A : Fin l → MvPolynomial (Fin (m + 1)) F,
      ∃ p₀ p₁ : (Fin l × (Fin (m + 1) → F)) → F,
        (∀ i, (A i).totalDegree ≤ (m + 1) * Fintype.card (Fin h → ZMod 2)) ∧
        (∀ z, (p₀ z, p₁ z) =
          structuredASConstraintValue b hh4 hhf (Nat.succ_pos m) hhh hl psi1
            gatePolynomial (fun i => A i) z.1 z.2) ∧
        (∀ (i : Fin l) (u : Fin (m + 1) → Fin h → ZMod 2),
          p₀ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0 ∧
          p₁ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0) ∧
        identityTestAccepts
          (fun (i : Fin l) (x : Fin (m + 1) → F) =>
            (zeroPropagationFamily (structuredHNodes b hhf)
                (fun z => p₀ (i, z)) (m + 1) x,
              zeroPropagationFamily (structuredHNodes b hhf)
                (fun z => p₁ (i, z)) (m + 1) x))
          fiberIndex := by
  rcases structuredASCktSatYes_produces_PZero_and_identity b hh4 hhf
      (Nat.succ_pos m) hhh hl psi1 gatePolynomial hyes with
    ⟨A, p₀, p₁, hdegree, hdef, hzero, hidentity₀, hidentity₁⟩
  have hterminal :
      ∀ (i : Fin l) (x : Fin (m + 1) → F),
        (zeroPropagationFamily (structuredHNodes b hhf)
            (fun z => p₀ (i, z)) (m + 1) x,
          zeroPropagationFamily (structuredHNodes b hhf)
            (fun z => p₁ (i, z)) (m + 1) x) = (0, 0) := by
    intro i x
    have hzero₀ := hidentity₀ i x
    have hzero₁ := hidentity₁ i x
    have hzero₀' :
        zeroPropagationFamily (structuredHNodes b hhf)
            (fun z => p₀ (i, z)) (m + 1) x = 0 := by
      apply hzero₀
      intro k hk
      omega
    have hzero₁' :
        zeroPropagationFamily (structuredHNodes b hhf)
            (fun z => p₁ (i, z)) (m + 1) x = 0 := by
      apply hzero₁
      intro k hk
      omega
    rw [hzero₀', hzero₁']
  refine ⟨A, p₀, p₁, hdegree, hdef, hzero, ?_⟩
  exact identityTestAccepts_of_terminal_zero _ fiberIndex hterminal

end

end
end PCP.BGHSV04
