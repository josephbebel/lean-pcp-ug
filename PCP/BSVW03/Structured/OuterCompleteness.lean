import PCP.BSVW03.Structured.Outer
import PCP.BSVW03.ThreeProver.Completeness

/-!
# Perfect completeness of the structured three-prover verifier

The honest point prover evaluates the combined ambient polynomial, the line prover returns its
restriction to a canonical or projective-origin line, and the surface prover returns its
restriction to the grouped structured-constraint surface. Each prover's answer recovers the
polynomial's value at the queried point, so every random tape is accepted whenever the ambient
polynomial satisfies every structured constraint.
-/

namespace PCP.BSVW03
section

open Probability

noncomputable section

/-- Honest restriction of the ambient polynomial to a grouped structured-constraint surface. -/
def honestStructuredConstraintSurfaceOracle
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) :
    (Fin m → F) → BoundedStructuredConstraintSurfacePolynomial F
      (d * structuredConstraintSurfaceLineCount l m) := fun x =>
  ⟨structuredConstraintSurfaceRestriction
      basis hhf hm hhh hl lineTag fs P x,
    structuredConstraintSurfaceRestriction_totalDegree_le
      basis hhf hm hhh hl lineTag fs P hP x⟩

/-- Perfect completeness of the structured three-prover verifier, on every random tape: if the
ambient polynomial satisfies every structured constraint, the honest oracles are accepted. -/
theorem structuredThreeProverOuter_honest_accepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
      psi1 gatePolynomial fs P x)
    (randomness : ThreeProverOuterRandomness F m Y) :
    structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs
      (fun z => MvPolynomial.eval z P)
      (honestThreeProverLineOracle L P hP)
      (honestStructuredConstraintSurfaceOracle
        basis hhf hm hhh hl lineTag fs P hP) randomness := by
  rcases randomness with ⟨outer, inner, z, y, v⟩
  cases outer
  · cases inner
    · change lineReadback L
          (fun line => (honestLinePolynomial L P hP line).1)
          (L.through z y) z = MvPolynomial.eval z P
      exact honestLinePolynomial_readback L P hP z y
    · change
        (originPolynomialOfProjectiveOracle
          (honestProjectiveOriginOracle P hP) z).eval 1 =
            MvPolynomial.eval z P
      exact honestProjectiveOriginOracle_eval_one P hP z
  · change
      MvPolynomial.eval (Fin.cons (z 0) (fun _ : Fin 1 => v))
          (structuredConstraintSurfaceRestriction
            basis hhf hm hhh hl lineTag fs P (Fin.tail z)) =
        MvPolynomial.eval
          (structuredConstraintSurfacePoint basis hhf hm hhh hl
            lineTag fs (Fin.tail z) (z 0) v) P ∧
      structuredConstraintHolds basis hh4 hl psi1 gatePolynomial (Fin.tail z)
        (structuredConstraintSurfaceClaimedValues basis hhf lineTag fs
          (honestStructuredConstraintSurfaceOracle
            basis hhf hm hhh hl lineTag fs P hP (Fin.tail z)))
    constructor
    · exact structuredConstraintSurfaceRestriction_eval
        basis hhf hm hhh hl lineTag fs P (Fin.tail z) (z 0) v
    · have hconstraint := hall (Fin.tail z)
      unfold structuredConstraintSatisfiedBy at hconstraint
      convert hconstraint using 1
      funext q
      change MvPolynomial.eval
          (structuredConstraintSurfaceQueryCoordinates basis hhf lineTag fs q)
          (structuredConstraintSurfaceRestriction
            basis hhf hm hhh hl lineTag fs P (Fin.tail z)) =
        MvPolynomial.eval
          (structuredConstraintQueryPoint basis hhf hm hhh hl fs
            (Fin.tail z) q) P
      rw [structuredConstraintSurfaceRestriction, PCP.HarshaSudan.Variety.eval_restrict,
        structuredConstraintSurfaceQueryCoordinates,
        structuredConstraintSurfaceVariety_evalAt]
      exact congrArg (fun point => MvPolynomial.eval point P)
        (structuredConstraintSurfacePoint_at_query
          basis hhf hm hhh hl lineTag fs (Fin.tail z) q)

/-- Perfect completeness of the structured three-prover verifier, as acceptance probability
`1`. -/
theorem structuredThreeProverOuter_honest_acceptanceProb_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
      psi1 gatePolynomial fs P x) :
    eventProb (structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs
      (fun z => MvPolynomial.eval z P)
      (honestThreeProverLineOracle L P hP)
      (honestStructuredConstraintSurfaceOracle
        basis hhf hm hhh hl lineTag fs P hP)) = 1 := by
  rw [show structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs
      (fun z => MvPolynomial.eval z P)
      (honestThreeProverLineOracle L P hP)
      (honestStructuredConstraintSurfaceOracle
        basis hhf hm hhh hl lineTag fs P hP) = fun _ => True by
    funext randomness
    apply propext
    exact ⟨fun _ => trivial,
      fun _ => structuredThreeProverOuter_honest_accepts L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs P hP hall randomness⟩]
  simpa [propIndicator] using
    (eventProb_const (Ω := ThreeProverOuterRandomness F m Y) True)

end

end
end PCP.BSVW03
