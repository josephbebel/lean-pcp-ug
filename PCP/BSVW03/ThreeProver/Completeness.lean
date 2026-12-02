import PCP.BSVW03.ThreeProver.Outer

/-!
# Perfect completeness of the three-prover verifier

This file proves perfect completeness of the three-prover verifier `threeProverOuterAccepts` of
Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). The honest point prover evaluates the
ambient low-degree extension, the line prover returns its restriction to the requested canonical
or geometric origin line, and the surface prover returns its restriction to the requested clause
surface. If every algebraized constraint holds on the ambient polynomial, every random tape is
accepted.
-/

namespace PCP.BSVW03
section

open Probability

noncomputable section

/-- One honest line strategy supplies both the canonical small-bias restrictions and the
geometric origin-line restrictions. -/
def honestThreeProverLineOracle
    {F : Type*} [Field F] {m d : ℕ} {Y : Type*}
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) :
    ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d
  | Sum.inl ℓ => honestLinePolynomial L P hP ℓ
  | Sum.inr q => honestProjectiveOriginOracle P hP q

/-- The honest surface strategy restricts the ambient polynomial to the selected clause
surface. -/
def honestClauseSurfaceOracle
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d) :
    (Fin m → F) → BoundedClauseSurfacePolynomial F (d * (m + 7)) := fun x =>
  ⟨clauseSurfaceRestriction lineTag fs rhoHat P x,
    clauseSurfaceRestriction_totalDegree_le lineTag fs rhoHat P hP x⟩

/-- **Perfect completeness, pointwise form.** If a polynomial of total degree at most `d`
satisfies every algebraized constraint, the verifier accepts its honest oracles on every random
tape. -/
theorem threeProverOuter_honest_accepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, clauseConstraintSatisfiedBy fs hs rhoHat constraint P x)
    (randomness : ThreeProverOuterRandomness F m Y) :
    threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      (fun z => MvPolynomial.eval z P) (honestThreeProverLineOracle L P hP)
      (honestClauseSurfaceOracle lineTag fs rhoHat P hP) randomness := by
  rcases randomness with ⟨outer, inner, z, y, v⟩
  cases outer
  · cases inner
    · change lineReadback L
          (fun ℓ => (honestLinePolynomial L P hP ℓ).1) (L.through z y) z =
        MvPolynomial.eval z P
      exact honestLinePolynomial_readback L P hP z y
    · change
        (originPolynomialOfProjectiveOracle
          (honestProjectiveOriginOracle P hP) z).eval 1 = MvPolynomial.eval z P
      exact honestProjectiveOriginOracle_eval_one P hP z
  · change
      MvPolynomial.eval (Fin.cons (z 0) (fun _ : Fin 1 => v))
          (clauseSurfaceRestriction lineTag fs rhoHat P (Fin.tail z)) =
          MvPolynomial.eval
            (clauseSurfacePoint lineTag fs rhoHat (Fin.tail z) (z 0) v) P ∧
        constraint (Fin.tail z)
          (clauseSurfaceClaimedValues lineTag fs hs (Fin.tail z)
            (honestClauseSurfaceOracle lineTag fs rhoHat P hP (Fin.tail z)))
    constructor
    · exact clauseSurfaceRestriction_eval lineTag fs rhoHat P (Fin.tail z) (z 0) v
    · have hconstraint := hall (Fin.tail z)
      unfold clauseConstraintSatisfiedBy at hconstraint
      convert hconstraint using 1
      funext a
      change
        MvPolynomial.eval (clauseSurfaceQueryCoordinates lineTag fs hs (Fin.tail z) a)
            (clauseSurfaceRestriction lineTag fs rhoHat P (Fin.tail z)) =
          MvPolynomial.eval (PCP.HarshaSudan.queryPoint m h fs hs rhoHat (Fin.tail z) a) P
      rw [clauseSurfaceRestriction, PCP.HarshaSudan.Variety.eval_restrict,
        clauseSurfaceVariety_evalAt_query]

/-- Perfect completeness of the honest oracles as acceptance probability `1`. -/
theorem threeProverOuter_honest_acceptanceProb_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, clauseConstraintSatisfiedBy fs hs rhoHat constraint P x) :
    eventProb (threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      (fun z => MvPolynomial.eval z P) (honestThreeProverLineOracle L P hP)
      (honestClauseSurfaceOracle lineTag fs rhoHat P hP)) = 1 := by
  rw [show threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      (fun z => MvPolynomial.eval z P) (honestThreeProverLineOracle L P hP)
      (honestClauseSurfaceOracle lineTag fs rhoHat P hP) = fun _ => True by
    funext randomness
    apply propext
    exact ⟨fun _ => trivial,
      fun _ => threeProverOuter_honest_accepts L lineTag fs hs rhoHat constraint
        P hP hall randomness⟩]
  simpa [propIndicator] using
    (eventProb_const (Ω := ThreeProverOuterRandomness F m Y) True)

end

end
end PCP.BSVW03
