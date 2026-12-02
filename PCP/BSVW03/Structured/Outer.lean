import PCP.BSVW03.ThreeProver.Outer
import PCP.BSVW03.Structured.SurfaceVerifier

/-!
# The structured three-prover verifier

This is the three-prover verifier of Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03),
with the local test on grouped structured-circuit surfaces. The first two tests are the same
canonical-line and projective-origin low-degree tests as in `threeProverOuterAccepts`; the third
evaluates the structured local constraint. The file proves the acceptance-probability formula
`structuredThreeProverOuter_acceptanceProb_eq` and the soundness bound
`structuredThreeProverOuter_acceptanceProb_le_one_sub_half`.
-/

namespace PCP.BSVW03
section

open Probability

noncomputable section

/-- The structured three-prover verifier's acceptance predicate on one random tape. Two random
bits select the test: the line-versus-point test, the origin-line test, or the structured local
constraint at the grouped surface `(z 0, v, Fin.tail z)`. -/
def structuredThreeProverOuterAccepts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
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
      structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs pointOracle surfaceOracle
        (z 0, (v, Fin.tail z))

/-- The acceptance probability of the structured verifier is the average of the acceptance
probability of the augmented low-degree test and that of the structured surface test. -/
theorem structuredThreeProverOuter_acceptanceProb_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D) :
    eventProb (structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle lineOracle surfaceOracle) =
      ((1 - augRejectionProb L pointOracle
          (biasedLinePolynomial L lineOracle)
          (geometricOriginPolynomial L lineOracle)) +
        eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
          psi1 gatePolynomial lineTag fs pointOracle surfaceOracle)) / 2 := by
  classical
  let lineAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    lineReadback L (biasedLinePolynomial L lineOracle)
      (L.through sample.1 sample.2.1) sample.1 = pointOracle sample.1
  let originAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    (geometricOriginPolynomial L lineOracle sample.1).eval 1 = pointOracle sample.1
  let localAccept : ((Fin (m + 1) → F) × (Y × F)) → Prop := fun sample =>
    structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle surfaceOracle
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
                      (L.through sample.1 sample.2) sample.1 ≠ pointOracle sample.1)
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
  have hlocal :
      eventProb localAccept =
        eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
          psi1 gatePolynomial lineTag fs pointOracle surfaceOracle) := by
    calc
      eventProb localAccept =
          eventProb (fun sample : (F × (F × (Fin m → F))) × Y =>
            structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
              psi1 gatePolynomial lineTag fs pointOracle surfaceOracle sample.1) := by
            refine Probability.eventProb_equiv
              (threeProverClauseRandomnessEquiv F m Y) _ _ ?_
            intro sample
            rfl
      _ = eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
            psi1 gatePolynomial lineTag fs pointOracle surfaceOracle) := by
            rw [Probability.eventProb_prod_eq_avg_right]
            change Probability.avg (fun sample : F × (F × (Fin m → F)) =>
              eventProb (fun _ : Y =>
                structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
                  psi1 gatePolynomial lineTag fs pointOracle surfaceOracle sample)) = _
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
  have hlocalOuter :
      eventProb (fun sample : Bool × ((Fin (m + 1) → F) × (Y × F)) =>
        localAccept sample.2) =
        eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
          psi1 gatePolynomial lineTag fs pointOracle surfaceOracle) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    change Probability.avg (fun _ : Bool => eventProb localAccept) = _
    rw [hlocal]
    exact Probability.avg_const _
  have houterFalse :
      eventProb (fun sample : Bool × ((Fin (m + 1) → F) × (Y × F)) =>
        match false, sample.1 with
        | false, false => lineAccept sample.2
        | false, true => originAccept sample.2
        | true, _ => localAccept sample.2) =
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
    | true, _ => localAccept randomness.2.2) = _
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  rw [Fintype.sum_bool]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  rw [houterFalse, hlocalOuter]
  ring

/-- **Soundness of the structured verifier (BSVW03 Section 6.1).** If every polynomial of total
degree at most `d` satisfies the structured local constraint with probability at most `epsilon`
(`hgap`), the directions form a `lambda`-biased set with `lambda` small, and `hbudget` holds
(`2^40 delta` plus the surface-sampler error, `epsilon` and the collision term `(D + d L)/|F|` is
at most `1 - delta`, with `L` the line count), then every three-prover strategy is accepted with
probability at most `1 - delta / 2`. -/
theorem structuredThreeProverOuter_acceptanceProb_le_one_sub_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) →
      BoundedStructuredConstraintSurfacePolynomial F D)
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
      eventProb (structuredConstraintSatisfiedBy
        basis hh4 hhf hm hhh hl psi1 gatePolynomial fs P) ≤ epsilon)
    (hbudget :
      2 ^ 40 * delta +
          (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) + epsilon +
          ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ≤
        1 - delta) :
    eventProb (structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle lineOracle surfaceOracle) ≤
        1 - delta / 2 := by
  classical
  let g : L.Line → Polynomial F := biasedLinePolynomial L lineOracle
  let originPoly : (Fin (m + 1) → F) → Polynomial F :=
    geometricOriginPolynomial L lineOracle
  let localProb : ℝ := eventProb
    (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle surfaceOracle)
  have haccept := structuredThreeProverOuter_acceptanceProb_eq L
    basis hh4 hhf hm hhh hl psi1 gatePolynomial lineTag fs
    pointOracle lineOracle surfaceOracle
  change eventProb (structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 gatePolynomial lineTag fs pointOracle lineOracle surfaceOracle) =
    ((1 - augRejectionProb L pointOracle g originPoly) + localProb) / 2 at haccept
  by_cases hrej : augRejectionProb L pointOracle g originPoly ≤ delta
  · have hgdeg : ∀ line, (g line).natDegree ≤ d := by
      intro line
      exact (lineOracle (Sum.inl line)).2
    have hodeg : ∀ z, (originPoly z).natDegree ≤ d := by
      intro z
      exact originPolynomialOfProjectiveOracle_natDegree_le
        (fun q => lineOracle (Sum.inr q)) z
    have hres : IsOriginRescaling originPoly :=
      originPolynomialOfProjectiveOracle_isOriginRescaling
        (fun q => lineOracle (Sum.inr q))
    obtain ⟨P, hPdeg, hPclose⟩ := exists_augmentedLowDegreeAnalysis
      L pointOracle g originPoly hL hdir (by omega) hd hgdeg hodeg hres hmd hFbig
        hlambda hbias hlam hcardY hdelta hrej
    have hlocal := structuredConstraintSurfaceAccepts_eventProb_le
      basis hh4 hhf hm hhh hl psi1 gatePolynomial lineTag fs
      pointOracle surfaceOracle P hPdeg epsilon (hgap P hPdeg)
    have hlocalBudget : localProb ≤ 1 - delta := by
      change eventProb (structuredConstraintSurfaceAccepts basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs pointOracle surfaceOracle) ≤ 1 - delta
      calc
        _ ≤ (eventProb (fun y : Fin (m + 1) → F =>
              pointOracle y ≠ MvPolynomial.eval y P) +
            (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
              (Fintype.card F : ℝ)) + epsilon +
            ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
              (Fintype.card F : ℝ) := hlocal
        _ ≤ 2 ^ 40 * delta +
            (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
              (Fintype.card F : ℝ) + epsilon +
            ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
              (Fintype.card F : ℝ) := by linarith
        _ ≤ 1 - delta := hbudget
    have haugNonneg : 0 ≤ augRejectionProb L pointOracle g originPoly := by
      unfold augRejectionProb
      have hld := ldTestRejectionProb_nonneg L pointOracle g
      have horigin := originRejectionProb_nonneg originPoly pointOracle
      linarith
    rw [haccept]
    linarith
  · have hrej' : delta < augRejectionProb L pointOracle g originPoly :=
      lt_of_not_ge hrej
    have hlocalOne : localProb ≤ 1 := Probability.eventProb_le_one _
    rw [haccept]
    linarith

end

end
end PCP.BSVW03
