import PCP.BSVW03.ThreeProver.ClauseVerifier
import PCP.BSVW03.LowDegree.OriginLineOracle
import PCP.Composition.Soundness

/-!
# The three-prover verifier of BSVW03 Section 6.1

This file defines the three-prover one-round verifier `threeProverOuterAccepts` sketched in
Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03). It combines the augmented low-degree
test and the clause-surface test on one random tape. Its three oracle arguments are separate
functions: a point prover, a line prover, and a surface prover. A line question is tagged as
either a canonical small-bias line or a geometric line through the origin, so one line strategy
answers both halves of the augmented test, and the rescaling law for origin lines holds by
construction. The main result is the soundness bound
`threeProverOuter_acceptanceProb_le_one_sub_half`.
-/

namespace PCP.BSVW03
section

open Probability

noncomputable section

/-- The line prover is asked either for a canonical small-bias line or for a geometric line
through the origin. -/
abbrev ThreeProverLineQuestion
    {F : Type*} [Field F] {m : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction) :=
  L.Line ⊕ OriginLineQuestion F (m + 1)

/-- The verifier's public random tape: two test-selection bits, one ambient point, one
small-bias seed, and one extra surface coordinate. -/
abbrev ThreeProverOuterRandomness (F : Type*) (m : ℕ) (Y : Type*) :=
  Bool × (Bool × ((Fin (m + 1) → F) × (Y × F)))

/-- The reindexing of the random tape used by the clause test: split the ambient point into its
first coordinate and tail, move the extra field element beside them, and keep the small-bias seed
(unused by this test) as a final independent coordinate. -/
def threeProverClauseRandomnessEquiv (F : Type*) (m : ℕ) (Y : Type*) :
    ((Fin (m + 1) → F) × (Y × F)) ≃
      (F × (F × (Fin m → F))) × Y where
  toFun sample := ((sample.1 0, (sample.2.2, Fin.tail sample.1)), sample.2.1)
  invFun sample := (Fin.cons sample.1.1 sample.1.2.2, (sample.2, sample.1.2.1))
  left_inv sample := by
    rcases sample with ⟨z, y, v⟩
    simp only
    congr 2
    exact (Fin.consEquiv (fun _ : Fin (m + 1) => F)).apply_symm_apply z
  right_inv sample := by
    rcases sample with ⟨⟨u, v, x⟩, y⟩
    rfl

/-- The canonical-line part of a tagged line strategy. -/
def biasedLinePolynomial
    {F : Type*} [Field F] {m d : ℕ} {Y : Type*}
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d) :
    L.Line → Polynomial F := fun ℓ => (lineOracle (Sum.inl ℓ)).1

/-- The raw-direction polynomial induced by the geometric-origin part of the same tagged line
strategy. -/
def geometricOriginPolynomial
    {F : Type*} [Field F] [DecidableEq F] {m d : ℕ} {Y : Type*}
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d) :
    (Fin (m + 1) → F) → Polynomial F :=
  originPolynomialOfProjectiveOracle (fun q => lineOracle (Sum.inr q))

/-- The three-prover one-round verifier's acceptance predicate on one random tape.

`outer = false` runs the augmented low-degree test, with `inner` choosing its two halves.
`outer = true` runs the clause-surface test. In that case the sampled ambient point `z` is split
as `Fin.cons (z 0) (Fin.tail z)`, so no second ambient point is sampled. -/
def threeProverOuterAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (randomness : ThreeProverOuterRandomness F m Y) : Prop :=
  let outer := randomness.1
  let inner := randomness.2.1
  let z := randomness.2.2.1
  let y := randomness.2.2.2.1
  let v := randomness.2.2.2.2
  match outer, inner with
  | false, false =>
      lineReadback L (biasedLinePolynomial L lineOracle) (L.through z y) z = pointOracle z
  | false, true =>
      (geometricOriginPolynomial L lineOracle z).eval 1 = pointOracle z
  | true, _ =>
      clauseSurfaceAccepts lineTag fs hs rhoHat constraint pointOracle surfaceOracle
        (z 0, (v, Fin.tail z))

/-- The acceptance probability of the verifier is the average of two terms: one minus the
rejection probability of the augmented test, and the acceptance probability of the clause-surface
test. -/
theorem threeProverOuter_acceptanceProb_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D) :
    eventProb (threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      pointOracle lineOracle surfaceOracle) =
      ((1 - augRejectionProb L pointOracle
          (biasedLinePolynomial L lineOracle)
          (geometricOriginPolynomial L lineOracle)) +
        eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
          pointOracle surfaceOracle)) / 2 := by
  classical
  let lineAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    lineReadback L (biasedLinePolynomial L lineOracle)
      (L.through sample.1 sample.2.1) sample.1 = pointOracle sample.1
  let originAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    (geometricOriginPolynomial L lineOracle sample.1).eval 1 = pointOracle sample.1
  let clauseAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    clauseSurfaceAccepts lineTag fs hs rhoHat constraint pointOracle surfaceOracle
      (sample.1 0, (sample.2.2, Fin.tail sample.1))
  have hline :
      eventProb lineAccept =
        1 - ldTestRejectionProb L pointOracle (biasedLinePolynomial L lineOracle) := by
    calc
      eventProb lineAccept =
          eventProb (fun sample : (((Fin (m + 1) → F) × Y) × F) =>
            lineReadback L (biasedLinePolynomial L lineOracle)
                (L.through sample.1.1 sample.1.2) sample.1.1 =
              pointOracle sample.1.1) := by
            refine Probability.eventProb_equiv
              (Equiv.prodAssoc (Fin (m + 1) → F) Y F).symm _ _ ?_
            intro sample
            rfl
      _ = eventProb (fun sample : (Fin (m + 1) → F) × Y =>
            lineReadback L (biasedLinePolynomial L lineOracle)
                (L.through sample.1 sample.2) sample.1 =
              pointOracle sample.1) := by
            rw [Probability.eventProb_prod_eq_avg_right]
            change Probability.avg (fun sample : (Fin (m + 1) → F) × Y =>
              eventProb (fun _ : F =>
                lineReadback L (biasedLinePolynomial L lineOracle)
                    (L.through sample.1 sample.2) sample.1 =
                  pointOracle sample.1)) = _
            simp_rw [eventProb_const]
            rfl
      _ = 1 - ldTestRejectionProb L pointOracle
            (biasedLinePolynomial L lineOracle) := by
            simpa only [ldTestRejectionProb, not_ne_iff] using
              eventProb_not_eq_one_sub
                (fun sample : (Fin (m + 1) → F) × Y =>
                  lineReadback L (biasedLinePolynomial L lineOracle)
                      (L.through sample.1 sample.2) sample.1 ≠
                    pointOracle sample.1)
  have horigin :
      eventProb originAccept =
        1 - originRejectionProb (geometricOriginPolynomial L lineOracle) pointOracle := by
    calc
      eventProb originAccept =
          eventProb (fun z : Fin (m + 1) → F =>
            (geometricOriginPolynomial L lineOracle z).eval 1 = pointOracle z) := by
            rw [Probability.eventProb_prod_eq_avg_right]
            change Probability.avg (fun z : Fin (m + 1) → F =>
              eventProb (fun _ : Y × F =>
                (geometricOriginPolynomial L lineOracle z).eval 1 = pointOracle z)) = _
            simp_rw [eventProb_const]
            rfl
      _ = 1 - originRejectionProb
            (geometricOriginPolynomial L lineOracle) pointOracle := by
            simpa only [originRejectionProb, not_ne_iff] using
              eventProb_not_eq_one_sub
                (fun z : Fin (m + 1) → F =>
                  (geometricOriginPolynomial L lineOracle z).eval 1 ≠ pointOracle z)
  have hclause :
      eventProb clauseAccept =
        eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
          pointOracle surfaceOracle) := by
    calc
      eventProb clauseAccept =
          eventProb (fun sample : (F × (F × (Fin m → F))) × Y =>
            clauseSurfaceAccepts lineTag fs hs rhoHat constraint pointOracle surfaceOracle
              sample.1) := by
            refine Probability.eventProb_equiv
              (threeProverClauseRandomnessEquiv F m Y) _ _ ?_
            intro sample
            rfl
      _ = eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
            pointOracle surfaceOracle) := by
            rw [Probability.eventProb_prod_eq_avg_right]
            change Probability.avg (fun sample : F × (F × (Fin m → F)) =>
              eventProb (fun _ : Y =>
                clauseSurfaceAccepts lineTag fs hs rhoHat constraint
                  pointOracle surfaceOracle sample)) = _
            simp_rw [eventProb_const]
            rfl
  have haug :
      eventProb (fun sample : Bool × ((Fin (m + 1) → F) × (Y × F)) =>
        match sample.1 with
        | false => lineAccept sample.2
        | true => originAccept sample.2) =
        1 - augRejectionProb L pointOracle
          (biasedLinePolynomial L lineOracle)
          (geometricOriginPolynomial L lineOracle) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    unfold Probability.avg
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    rw [hline, horigin]
    unfold augRejectionProb
    ring
  have hclauseOuter :
      eventProb (fun sample : Bool × ((Fin (m + 1) → F) × (Y × F)) =>
        clauseAccept sample.2) =
        eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
          pointOracle surfaceOracle) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    change Probability.avg (fun _ : Bool => eventProb clauseAccept) = _
    rw [hclause]
    exact Probability.avg_const _
  have houterFalse :
      eventProb (fun sample : Bool × ((Fin (m + 1) → F) × (Y × F)) =>
        match false, sample.1 with
        | false, false => lineAccept sample.2
        | false, true => originAccept sample.2
        | true, _ => clauseAccept sample.2) =
        1 - augRejectionProb L pointOracle
          (biasedLinePolynomial L lineOracle)
          (geometricOriginPolynomial L lineOracle) := by
    rw [← haug]
    congr 1
    funext sample
    cases sample.1 <;> rfl
  change eventProb (fun randomness :
      Bool × (Bool × ((Fin (m + 1) → F) × (Y × F))) =>
    match randomness.1, randomness.2.1 with
    | false, false => lineAccept randomness.2.2
    | false, true => originAccept randomness.2.2
    | true, _ => clauseAccept randomness.2.2) = _
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  rw [Fintype.sum_bool]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  rw [houterFalse, hclauseOuter]
  ring

/-- **Soundness of the three-prover verifier (BSVW03 Section 6.1).** If every polynomial of
total degree at most `d` satisfies at most an `epsilon` fraction of the algebraized constraints,
and the displayed numeric condition on the sampler and collision terms leaves `delta` slack, then
every three-prover strategy is accepted with probability at most `1 - delta / 2`.

The proof splits into two cases. If the augmented test rejects with large probability, this gives
the bound directly. Otherwise the analysis of the augmented test
(`exists_augmentedLowDegreeAnalysis`, Theorem A.6 of Guruswami–Lin–Ren–Sun–Wu) gives a
polynomial of degree at most `d` close to the point prover, and the four-term bound
`clauseSurfaceAccepts_eventProb_le` gives the same bound. -/
theorem threeProverOuter_acceptanceProb_le_one_sub_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    {lambda delta epsilon : ℝ}
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((m + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * (((m + 1 : ℕ) : ℝ) * fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * (((m + 1 : ℕ) : ℝ) * fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (m + 1))
    (hdelta : 0 < delta)
    (hgap : ∀ P : MvPolynomial (Fin (m + 1)) F, P.totalDegree ≤ d →
      eventProb (clauseConstraintSatisfiedBy fs hs rhoHat constraint P) ≤ epsilon)
    (hbudget :
      2 ^ 40 * delta +
          (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ) + epsilon +
          ((D + d * (m + 7) : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        1 - delta) :
    eventProb (threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      pointOracle lineOracle surfaceOracle) ≤ 1 - delta / 2 := by
  classical
  let g : L.Line → Polynomial F := biasedLinePolynomial L lineOracle
  let originPoly : (Fin (m + 1) → F) → Polynomial F :=
    geometricOriginPolynomial L lineOracle
  let clauseProb : ℝ := eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
    pointOracle surfaceOracle)
  have haccept := threeProverOuter_acceptanceProb_eq L lineTag fs hs rhoHat constraint
    pointOracle lineOracle surfaceOracle
  change eventProb (threeProverOuterAccepts L lineTag fs hs rhoHat constraint
      pointOracle lineOracle surfaceOracle) =
    ((1 - augRejectionProb L pointOracle g originPoly) + clauseProb) / 2 at haccept
  by_cases hrej : augRejectionProb L pointOracle g originPoly ≤ delta
  · have hgdeg : ∀ ℓ, (g ℓ).natDegree ≤ d := by
      intro ℓ
      exact (lineOracle (Sum.inl ℓ)).2
    have hodeg : ∀ z, (originPoly z).natDegree ≤ d := by
      intro z
      exact originPolynomialOfProjectiveOracle_natDegree_le
        (fun q => lineOracle (Sum.inr q)) z
    have hres : IsOriginRescaling originPoly := by
      exact originPolynomialOfProjectiveOracle_isOriginRescaling
        (fun q => lineOracle (Sum.inr q))
    obtain ⟨P, hPdeg, hPclose⟩ := exists_augmentedLowDegreeAnalysis
      L pointOracle g originPoly hL hdir (by omega) hd hgdeg hodeg hres hmd hFbig
        hlambda hbias hlam hcardY hdelta hrej
    have hclause := clauseSurfaceAccepts_eventProb_le lineTag fs hs rhoHat constraint
      pointOracle surfaceOracle P hPdeg epsilon (hgap P hPdeg)
    have hclauseBudget : clauseProb ≤ 1 - delta := by
      change eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
        pointOracle surfaceOracle) ≤ 1 - delta
      calc
        eventProb (clauseSurfaceAccepts lineTag fs hs rhoHat constraint
            pointOracle surfaceOracle) ≤
            (eventProb (fun y : Fin (m + 1) → F =>
                pointOracle y ≠ MvPolynomial.eval y P) +
              (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
            epsilon + ((D + d * (m + 7) : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
          hclause
        _ ≤ 2 ^ 40 * delta +
              (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            epsilon + ((D + d * (m + 7) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
          linarith
        _ ≤ 1 - delta := hbudget
    have haugNonneg : 0 ≤ augRejectionProb L pointOracle g originPoly := by
      unfold augRejectionProb
      have hld := ldTestRejectionProb_nonneg L pointOracle g
      have horigin := originRejectionProb_nonneg originPoly pointOracle
      linarith
    rw [haccept]
    linarith
  · have hrej' : delta < augRejectionProb L pointOracle g originPoly := lt_of_not_ge hrej
    have hclauseOne : clauseProb ≤ 1 := by
      exact eventProb_le_one _
    rw [haccept]
    linarith

end

end
end PCP.BSVW03
