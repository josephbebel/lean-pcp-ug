import PCP.BGHSV04.Structured.ASCktSAT
import PCP.BGHSV04.Structured.ZeroPropagation

/-!
# Completeness of the structured identity test

The nodes of a structured AS-CktSAT instance form the binary block space `H^m`. This file
enumerates `H` (`structuredHNodes`) and shows that if a function vanishes on `H^m`, the last stage
of its Equation (4) zero-propagation family vanishes identically
(`structuredPZero_component_implies_identityFamily`). Applied to the oracles `P_{i,0}`, `P_{i,1}`
of a YES witness, this is the completeness of the final Identity Test
(`structuredASCktSatYes_produces_PZero_and_identity`). The query distribution of the verifier is
not part of this file.
-/

namespace PCP.BGHSV04
section

noncomputable section

open PCP.BGHSV04

/-- The `2^h` elements of `H`, listed in the order of `Fintype.equivFin`. -/
def structuredHNodes
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f) :
    Fin (Fintype.card (Fin h → ZMod 2)) → F :=
  fun k => structuredBinaryBlockNode b hhf
    ((Fintype.equivFin (Fin h → ZMod 2)).symm k)

theorem structuredStage_zero_of_carrier_zero
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (p : (Fin m → F) → F)
    (hzero : ∀ u : Fin m → Fin h → ZMod 2,
      p (fun q => structuredBinaryBlockNode b hhf (u q)) = 0) :
    zeroPropagationStage (structuredHNodes b hhf) 0 p := by
  classical
  intro x hx
  let u : Fin m → Fin h → ZMod 2 := fun q =>
    (Fintype.equivFin (Fin h → ZMod 2)).symm
      (Classical.choose (hx q (by omega)))
  have hblock (q : Fin m) :
      structuredBinaryBlockNode b hhf (u q) = x q := by
    have hchoose := Classical.choose_spec (hx q (by omega))
    simpa [structuredHNodes, u] using hchoose
  have hux : (fun q => structuredBinaryBlockNode b hhf (u q)) = x := by
    funext q
    exact hblock q
  have hz := hzero u
  rw [hux] at hz
  exact hz

/-- If `p(i, ·)` vanishes on `H^m` for every layer `i`, then stage `m` of its zero-propagation
family satisfies the stage-`m` zero condition, that is, vanishes on all of `F^m`. -/
theorem structuredPZero_component_implies_identityFamily
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f)
    (p : (Fin l × (Fin m → F)) → F)
    (hzero : ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      p (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0) :
    ∀ i : Fin l,
      zeroPropagationStage (structuredHNodes b hhf) m
        (zeroPropagationFamily (structuredHNodes b hhf)
          (fun x => p (i, x)) m) := by
  classical
  have hcard : Fintype.card (Fin h → ZMod 2) ≤ Fintype.card F :=
    Fintype.card_le_of_injective (structuredBinaryBlockNode b hhf)
      (structuredBinaryBlockNode_injective b hhf)
  intro i
  have hstage0 : zeroPropagationStage (structuredHNodes b hhf) 0
      (fun x => p (i, x)) := by
    apply structuredStage_zero_of_carrier_zero b hhf (fun x => p (i, x))
    intro u
    exact hzero i u
  have hfamily := zeroPropagationFamily_zero_iff_m
    (structuredHNodes b hhf) hcard (fun x => p (i, x))
  have hstage0' : zeroPropagationStage (structuredHNodes b hhf) 0
      (zeroPropagationFamily (structuredHNodes b hhf)
        (fun x => p (i, x)) 0) := by
    simpa [zeroPropagationFamily] using hstage0
  exact hfamily.mp hstage0'

/-- Completeness of the Identity Test: a YES witness of Definition 6.9 gives assignment polynomials
and oracles `p₀`, `p₁` (the two coordinates of the local constraint) that vanish on `H^m` and whose
stage-`m` zero-propagation families vanish on all of `F^m`. -/
theorem structuredASCktSatYes_produces_PZero_and_identity
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (hyes : structuredASCktSatYes b hh4 hhf hm hhh hl psi1 gatePolynomial
      (m * Fintype.card (Fin h → ZMod 2))) :
    ∃ A : Fin l → MvPolynomial (Fin m) F,
      ∃ p₀ p₁ : (Fin l × (Fin m → F)) → F,
        (∀ i, (A i).totalDegree ≤ m * Fintype.card (Fin h → ZMod 2)) ∧
        (∀ z, (p₀ z, p₁ z) =
          structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial (fun i => A i)
            z.1 z.2) ∧
        (∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
          p₀ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0 ∧
          p₁ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0) ∧
        (∀ i : Fin l,
          zeroPropagationStage (structuredHNodes b hhf) m
            (zeroPropagationFamily (structuredHNodes b hhf)
              (fun x => p₀ (i, x)) m)) ∧
        (∀ i : Fin l,
          zeroPropagationStage (structuredHNodes b hhf) m
            (zeroPropagationFamily (structuredHNodes b hhf)
              (fun x => p₁ (i, x)) m)) := by
  rcases structuredASCktSatYes_produces_PZero b hh4 hhf hm hhh hl psi1 gatePolynomial hyes with
    ⟨A, p₀, p₁, hdegree, hdef, hzero⟩
  have hidentity₀ := structuredPZero_component_implies_identityFamily b hhf p₀
    (fun i u => (hzero i u).1)
  have hidentity₁ := structuredPZero_component_implies_identityFamily b hhf p₁
    (fun i u => (hzero i u).2)
  exact ⟨A, p₀, p₁, hdegree, hdef, hzero, hidentity₀, hidentity₁⟩

end

end
end PCP.BGHSV04
