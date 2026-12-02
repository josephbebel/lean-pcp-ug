import PCP.BGHSV05.FieldCSP.LocalPredicate
import PCP.BGHSV05.FieldCSP.AcceptNonempty
import PCP.BenSassonSudan.AcceptNonempty
import PCP.BGHSV05.FieldCSP.AssignmentVerifier
import PCP.BGHSV05.FieldCSP.Carrier
import PCP.BGHSV05.CSP.Universality
import PCP.BGHSV05.FieldCSP.SharedSeed

/-!
# Completeness and soundness of the §6.1 field verifier

This file assembles the PCPP verifier for a univariate algebraic CSP (§6.1 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*) from two
field-valued child PCPPs: a Reed–Solomon proximity verifier `VA` for the assignment table `A` and a
vanishing-Reed–Solomon proximity verifier `VB` for the constraint table `B`. They are combined by
the seven-block query map of `fieldCSPMixedQueryVerifier_withInputProbe`. The common random string
carries the two child seeds, a sampled field-carrier point for the constraint equation, and a
second point for the input test. The constraint equation keeps the raw sampled field value separate
from the assignment-table value, matching `UniAlgCSP.evalArgs` and the §6.1 equation.

## Main results

* `fieldCSPMixedQueryVerifier_accepts_of_children`: perfect completeness.
* `fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate`: soundness, as the minimum of four
  rejection bounds (assignment child, constraint child, input test, constraint equation).
* `mixedPCPPVerifier_of_children`: the resulting `MixedPCPPVerifier`, together with nonemptiness of
  its accepting and query-compatible local views.
* `mixedPCPPVerifier_of_children_sharedRandom`: the same, with the four random sources derived from
  one shared seed by balanced maps.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FieldCSP

open PCP.BenSassonSudan

/-- The input position probed at a field-carrier point `x`: the `i < K` whose input
location `P.I i` is `x`, if there is one, and `0` otherwise. -/
def fullFieldInputIndex
    {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (x : P.fieldCarrier) : Fin K := by
  classical
  exact if h : ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽) then
    Classical.choose h
  else
    ⟨0, hKpos⟩

/-- The input test at the point `x` (the corrected condition (2) of Definition 6.1, ERRATA.md E7).
If `x` is the location `P.I i` of an input position `i < K`, the field value `value` must extract to
`some bit`; if `x` is the location of any other position of the input region `Fin (2 ^ t)`, it must
extract to `none`; at every other point there is no constraint. -/
def fullFieldInputCondition
    {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t)
    (x : P.fieldCarrier) (value : P.𝔽) (bit : Bool) : Prop := by
  classical
  exact if h : ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽) then
    P.extract value = some bit
  else if h : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽) then
    P.extract value = none
  else
    True

/-- The input test for an empty input (`K = 0`): at every location of the input region
the field value must extract to `none`. -/
def fullFieldInputConditionZero
    {t d : ℕ} (P : UniAlgCSP t d) (x : P.fieldCarrier) (value : P.𝔽) : Prop := by
  classical
  exact if h : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽) then
    P.extract value = none
  else
    True

/-- **The corrected input test (ERRATA.md E7) is satisfiable in its two arguments**, given
that the CSP's extraction map attains both a `some` value and `none`.

Both hypotheses are properties of the CSP's extraction map. `UniAlgCSP.extract` is an
*unconstrained* structure field, so neither is derivable, and both are needed: the first branch of
`fullFieldInputCondition` demands `P.extract value = some bit`, so an `extract` that is constantly
`none` falsifies it; the second branch demands `P.extract value = none`, so an `extract` that is
never `none` falsifies that one. Hence the pair is taken as hypotheses rather than added to
`UniAlgCSP`, which has other instantiations. -/
theorem fullFieldInputCondition_satisfiable
    {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t)
    (hsome : ∃ (v : P.𝔽) (b : Bool), P.extract v = some b)
    (hnone : ∃ v : P.𝔽, P.extract v = none)
    (x : P.fieldCarrier) :
    ∃ (value : P.𝔽) (bit : Bool), fullFieldInputCondition P hK x value bit := by
  classical
  unfold fullFieldInputCondition
  by_cases hprefix : ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)
  · obtain ⟨v, b, hv⟩ := hsome
    refine ⟨v, b, ?_⟩
    simp only [dite_eq_left hprefix]
    exact hv
  · obtain ⟨v, hv⟩ := hnone
    refine ⟨v, false, ?_⟩
    simp only [dite_eq_right hprefix]
    by_cases hsuffix : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)
    · simp only [dite_eq_left hsuffix]
      exact hv
    · simp only [dite_eq_right hsuffix]

/-- **A target-aware form of `fullFieldInputCondition_satisfiable`.**

Where `fullFieldInputCondition_satisfiable` only shows that *some* bit is attainable at a prefix
position, this gives a *prescribed* one: given a target function `target : Fin K → Bool` on
explicit-input positions, the bit produced at any `x` is `target` evaluated at the
`fullFieldInputIndex` of `x`. This is the hypothesis `hinTarget` of
`fieldCSPAcceptLocal_queryCompatible_nonemptyRel`.
It holds for every `x`, not only at indices in some caller-chosen set `SI`, since the other two
branches of `fullFieldInputCondition` (`none`, `True`) do not constrain `bit` at all.

The proof needs the two facts `hsomeTrue`/`hsomeFalse` separately, rather than the combined `hsome`,
because the target bit is prescribed rather than chosen freely.
`exists_inputGuardedUniAlgCSP_width_extractTarget` supplies both from the antecedent
`Nonempty P.Color`, the same one `exists_inputGuardedUniAlgCSP_width` uses for `hsome`. -/
theorem fullFieldInputCondition_satisfiable_target
    {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hsomeTrue : ∃ v : P.𝔽, P.extract v = some true)
    (hsomeFalse : ∃ v : P.𝔽, P.extract v = some false)
    (hnone : ∃ v : P.𝔽, P.extract v = none)
    (target : Fin K → Bool)
    (x : P.fieldCarrier) :
    ∃ value : P.𝔽,
      fullFieldInputCondition P hK x value (target (fullFieldInputIndex P hK hKpos x)) := by
  classical
  unfold fullFieldInputCondition fullFieldInputIndex
  by_cases hprefix : ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)
  · simp only [dite_eq_left hprefix]
    cases hb : target (Classical.choose hprefix) with
    | false => obtain ⟨v, hv⟩ := hsomeFalse; exact ⟨v, hv⟩
    | true => obtain ⟨v, hv⟩ := hsomeTrue; exact ⟨v, hv⟩
  · obtain ⟨v, hv⟩ := hnone
    refine ⟨v, ?_⟩
    simp only [dite_eq_right hprefix]
    by_cases hsuffix : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)
    · simp only [dite_eq_left hsuffix]
      exact hv
    · simp only [dite_eq_right hsuffix]

/-- An assignment polynomial `A` consistent with the input `y` passes the input test at every
point, with the bit of `y` at the probed position. -/
theorem fullFieldInputCondition_honest
    {t d K : ℕ} (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (y : Fin K → Bool) (A : Polynomial P.𝔽)
    (hinput : P.inputConsistency K hK y (fun z => A.eval z))
    (x : P.fieldCarrier) :
    fullFieldInputCondition P hK x (A.eval (x : P.𝔽))
      (y (fullFieldInputIndex P hK hKpos x)) := by
  classical
  unfold fullFieldInputCondition fullFieldInputIndex
  by_cases hprefix :
      ∃ i : Fin K, (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1 = (x : P.𝔽)
  · simp only [dite_eq_left hprefix]
    have hi := hinput.1 (Classical.choose hprefix)
    simpa [Classical.choose_spec hprefix] using hi
  · simp only [dite_eq_right hprefix]
    by_cases hsuffix : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)
    · simp only [dite_eq_left hsuffix]
      have hloc := Classical.choose_spec hsuffix
      rw [← hloc]
      apply hinput.2 (Classical.choose hsuffix)
      by_contra hnot
      have hklt : (Classical.choose hsuffix).val < K := Nat.lt_of_not_ge hnot
      apply hprefix
      refine ⟨⟨(Classical.choose hsuffix).val, hklt⟩, ?_⟩
      exact hloc
    · simp only [dite_eq_right hsuffix]

/-- The `K = 0` form of `fullFieldInputCondition_honest`. -/
theorem fullFieldInputConditionZero_honest
    {t d : ℕ} (P : UniAlgCSP t d) (y : Fin 0 → Bool) (A : Polynomial P.𝔽)
    (hinput : P.inputConsistency 0 (Nat.zero_le _) y (fun z => A.eval z))
    (x : P.fieldCarrier) :
    fullFieldInputConditionZero P x (A.eval (x : P.𝔽)) := by
  classical
  unfold fullFieldInputConditionZero
  by_cases h : ∃ k : Fin (2 ^ t), (P.I k).1 = (x : P.𝔽)
  · simp only [dite_eq_left h]
    have hi := hinput.2 (Classical.choose h) (Nat.zero_le _)
    simpa [Classical.choose_spec h] using hi
  · simp only [dite_eq_right h]

/-- **Perfect completeness of the §6.1 field verifier.** If `A` has degree at most `2 ^ h`, is
consistent with the input `y`, and its constraint table lies in the vanishing
Reed–Solomon code, then some proof is accepted at every random string: the evaluation tables of `A`
and of its constraint polynomial, followed by the child proofs supplied by the completeness of `VA`
and `VB`. -/
theorem fieldCSPMixedQueryVerifier_accepts_of_children
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (y : Fin K → Bool) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hinput : P.inputConsistency K hK y (fun z => A.eval z))
    (hBcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A) ∈
        PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
    (x : X) :
    ∃ π : Fin (Fintype.card (fieldProofSlot
        P.fieldCarrier PA PB)) → Fin answerBits → Bool,
      ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
        (fieldCSPMixedQueryVerifier_withInputProbe
          P
          (fun _ r i => VA.query r i)
          (fun _ r i => VB.query r i)
          (fun r => r.1)
          (fun r => r.2.1)
          (fun r => r.2.2.1)
          (fun r => (r.2.2.1 : P.𝔽))
          (fun i r =>
            ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
          (fun r => r.2.2.2)
          (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
          (fun r => fullFieldInputCondition P hK r.2.2.2)
          (fun r => VA.accept r)
          (fun r => VB.accept r)).accepts x y π r := by
  have hAcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier A ∈
        PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1) :=
    P.assignmentPolynomial_mem_reedSolomonCode A (2 ^ P.h) hAdeg
  rcases VA.completeness (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) hAcode with
    ⟨πA, hπA⟩
  rcases VB.completeness
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) hBcode with
    ⟨πB, hπB⟩
  refine ⟨fun i => assembleFieldProof
      (F := P.𝔽) (S := P.fieldCarrier) (PA := PA) (PB := PB)
      hcard (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) πA
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) πB i, ?_⟩
  intro r
  apply fieldCSPMixedQueryVerifier_withInputProbe_accepts_of_honest
  · exact hπA (r.1)
  · exact hπB (r.2.1)
  · simpa [UniAlgCSP.constraintConsistency, UniAlgCSP.constraintOracleValue,
      PCP.BenSassonSudan.evaluationTable, UniAlgCSP.neighborhood] using
      (P.honest_constraintConsistency A (r.2.2.1 : P.𝔽))
  · exact fullFieldInputCondition_honest P hK hKpos y A hinput r.2.2.2

/-- **The constraint equation catches an inconsistent constraint table.** If the tables `pA`, `pB`
are `η`-close to polynomials `A`, `B` of degree at most `D` and `B` is not the constraint
polynomial of `A`, then the constraint equation holds at a uniformly random point with probability
at most `(d + 1) η + D / |𝔽|`: a union bound over the `d + 1` table reads and the at most `D` roots
of `B - C(A)`. -/
theorem constraintConsistency_eventProb_le
    {t d : ℕ} (P : UniAlgCSP t d) [DecidableEq P.𝔽]
    (A B : Polynomial P.𝔽) (pA pB : P.𝔽 → P.𝔽) (η : ℝ) (D : ℕ)
    (hAclose : PCP.BenSassonSudan.relativeDistance pA (fun x => A.eval x) ≤ η)
    (hBclose : PCP.BenSassonSudan.relativeDistance pB (fun x => B.eval x) ≤ η)
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A) :
    Probability.eventProb (fun x : P.𝔽 => P.constraintConsistency pA pB x) ≤
      ((d + 1 : ℕ) : ℝ) * η + (D : ℝ) / (Fintype.card P.𝔽 : ℝ) := by
  classical
  let badB : P.𝔽 → Prop := fun x => pB x ≠ B.eval x
  let badA : Fin d → P.𝔽 → Prop := fun i x =>
    pA (P.neighborhood i x) ≠ A.eval (P.neighborhood i x)
  let badRoot : P.𝔽 → Prop := fun x =>
    B.eval x = (P.constraintPolynomial A).eval x
  have hbadB : Probability.eventProb badB ≤ η := by
    calc
      Probability.eventProb badB =
          PCP.BenSassonSudan.relativeDistance pB (fun x => B.eval x) := by
        simpa [badB] using
          (PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance pB (fun x => B.eval x))
      _ ≤ η := hBclose
  have hbadA : ∀ i : Fin d, Probability.eventProb (badA i) ≤ η := by
    intro i
    let a : AffineMap P.𝔽 :=
      { slope := P.slope i
        offset := P.offset i }
    calc
      Probability.eventProb (badA i) =
          Probability.eventProb (fun x : P.𝔽 =>
            pA (a.eval x) ≠ A.eval (a.eval x)) := by
        simp [badA, a, UniAlgCSP.neighborhood, AffineMap.eval]
      _ = Probability.eventProb (fun x : P.𝔽 => pA x ≠ A.eval x) :=
        PCP.BenSassonSudan.AffineMap.eventProb_affine_mismatch_eq a (haff i) pA
          (fun x => A.eval x)
      _ = PCP.BenSassonSudan.relativeDistance pA (fun x => A.eval x) :=
        PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance pA (fun x => A.eval x)
      _ ≤ η := hAclose
  have hbadA_union :
      Probability.eventProb (fun x : P.𝔽 => ∃ i : Fin d, badA i x) ≤
        (d : ℝ) * η := by
    calc
      Probability.eventProb (fun x : P.𝔽 => ∃ i : Fin d, badA i x) ≤
          ∑ i : Fin d, Probability.eventProb (badA i) :=
        Probability.eventProb_exists_le_sum badA
      _ ≤ ∑ _i : Fin d, η := by
        exact Finset.sum_le_sum (fun i _hi => hbadA i)
      _ = (d : ℝ) * η := by simp
  have hdiff : B - P.constraintPolynomial A ≠ 0 :=
    sub_ne_zero.mpr hneq
  have hdiffdeg : (B - P.constraintPolynomial A).natDegree ≤ D := by
    simpa using (Polynomial.natDegree_sub_le_of_le hBdeg hCdeg)
  have hroot : Probability.eventProb badRoot ≤
      (D : ℝ) / (Fintype.card P.𝔽 : ℝ) := by
    have hroot0 :=
      PCP.polynomial_zero_eventProb_le_natDegree_div_card
        (B - P.constraintPolynomial A) hdiff
    have hrootdegree :
        ((B - P.constraintPolynomial A).natDegree : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hdiffdeg
    calc
      Probability.eventProb badRoot =
          Probability.eventProb (fun x : P.𝔽 =>
            (B - P.constraintPolynomial A).eval x = 0) := by
        apply congrArg (fun E : P.𝔽 → Prop => Probability.eventProb E)
        funext x
        apply propext
        simp [badRoot, Polynomial.eval_sub, sub_eq_zero]
      _ ≤ ((B - P.constraintPolynomial A).natDegree : ℝ) /
          (Fintype.card P.𝔽 : ℝ) := hroot0
      _ ≤ (D : ℝ) / (Fintype.card P.𝔽 : ℝ) := by
        exact div_le_div_of_nonneg_right hrootdegree (Nat.cast_nonneg _)
  have hsplit : ∀ x : P.𝔽,
      P.constraintConsistency pA pB x →
        badB x ∨ (∃ i : Fin d, badA i x) ∨ badRoot x := by
    intro x hx
    by_cases hBbad : badB x
    · exact Or.inl hBbad
    · by_cases hAgood : ∀ i : Fin d, ¬ badA i x
      · have hBval : pB x = B.eval x := by
          by_contra h
          exact hBbad (by simpa [badB] using h)
        have hAvals : ∀ i : Fin d,
            pA (P.neighborhood i x) = A.eval (P.neighborhood i x) := by
          intro i
          by_contra h
          exact hAgood i (by simpa [badA] using h)
        have hcons : pB x = (P.constraintPolynomial A).eval x := by
          calc
            pB x = P.constraintOracleValue pA x := hx
            _ = (P.constraintPolynomial A).eval x := by
              rw [P.eval_constraintPolynomial]
              unfold UniAlgCSP.constraintOracleValue
              apply congrArg (fun v : Fin (d + 1) → P.𝔽 =>
                MvPolynomial.eval v P.C.poly)
              funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · rfl
              · exact hAvals j
        exact Or.inr (Or.inr (by
          simpa [badRoot] using hBval.symm.trans hcons))
      · have hAbad : ∃ i : Fin d, badA i x := by
          by_contra hnone
          apply hAgood
          intro i hi
          exact hnone ⟨i, hi⟩
        exact Or.inr (Or.inl hAbad)
  have hunion := Probability.eventProb_union3_le
    (Bad := fun x : P.𝔽 => P.constraintConsistency pA pB x)
    (A := badB)
    (B := fun x : P.𝔽 => ∃ i : Fin d, badA i x)
    (C := badRoot) hsplit
  calc
    Probability.eventProb (fun x : P.𝔽 => P.constraintConsistency pA pB x) ≤
        Probability.eventProb badB +
          Probability.eventProb (fun x : P.𝔽 => ∃ i : Fin d, badA i x) +
            Probability.eventProb badRoot := hunion
    _ ≤ η + (d : ℝ) * η + (D : ℝ) / (Fintype.card P.𝔽 : ℝ) := by
      linarith
    _ = ((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ) := by
      norm_num
      ring

/-- A local view accepted by the §6.1 predicate satisfies the constraint equation at the sampled
point, read off the decoded assignment and constraint tables of the proof. -/
theorem fieldCSPAcceptLocal_withInputProbe_implies_constraintConsistency
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} [Fintype Rand]
    [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (queryA : X → RA → Fin qA → P.fieldCarrier ⊕ PA)
    (queryB : X → RB → Fin qB → P.fieldCarrier ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → P.fieldCarrier)
    (inputPoint : Rand → P.fieldCarrier) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (x : X) (y : Fin K → Bool) (r : Rand)
    (hacc : fieldCSPAcceptLocal P randA randB inputCondition
      (fun r => (samplePoint r : P.𝔽)) acceptA acceptB r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery queryA queryB randA randB samplePoint
            (fun i r =>
              ⟨P.neighborhood i (samplePoint r : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            inputPoint inputIndex x r j))) :
    P.constraintConsistency
      (fun z : P.𝔽 =>
        decodeAssignmentTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (fun z : P.𝔽 =>
        decodeConstraintTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (samplePoint r : P.𝔽) := by
  rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
      P queryA queryB randA randB samplePoint
      (fun r => (samplePoint r : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (samplePoint r : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      inputPoint inputIndex inputCondition acceptA acceptB π x y r hacc with
    ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB, hneighbor,
      hinputTable, hconstraint, hguard⟩
  let pA : P.𝔽 → P.𝔽 := fun z =>
    decodeAssignmentTable π ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  let pB : P.𝔽 → P.𝔽 := fun z =>
    decodeConstraintTable π ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  have hsampleB' : pB (samplePoint r : P.𝔽) = b₀ := by
    simpa [pB] using hsampleB
  have hneighbor' : ∀ i : Fin d,
      pA (P.neighborhood i (samplePoint r : P.𝔽)) = a i := by
    intro i
    simpa [pA] using hneighbor i
  change pB (samplePoint r : P.𝔽) = P.constraintOracleValue pA (samplePoint r : P.𝔽)
  rw [hsampleB']
  unfold UniAlgCSP.constraintOracleValue
  rw [hconstraint]
  apply congrArg (fun v : Fin (d + 1) → P.𝔽 => MvPolynomial.eval v P.C.poly)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simpa using (hneighbor' j).symm

/-- At a point where the sampled input check fails, the input test rejects the assignment table's
value. -/
theorem fullFieldInputCondition_not_of_sampledInputFailure
    {t d K : ℕ} (P : UniAlgCSP t d)
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K) (y : Fin K → Bool)
    (pA : P.fieldCarrier → P.𝔽) (x : P.fieldCarrier)
    (hfail : sampledInputFailure
      (fun i : Fin K =>
        ⟨(P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1, by
          simp [UniAlgCSP.fieldCarrier]⟩)
      P.extract pA y x) :
    ¬ fullFieldInputCondition P hK x (pA x)
      (y (fullFieldInputIndex P hK hKpos x)) := by
  classical
  rcases hfail with ⟨i, hix, hne⟩
  intro hcondition
  let ι : Fin K → Fin (2 ^ t) := fun j =>
    ⟨j.1, lt_of_lt_of_le j.isLt hK⟩
  have hprefix :
      ∃ j : Fin K, (P.I (ι j)).1 = (x : P.𝔽) := by
    refine ⟨i, ?_⟩
    exact congrArg Subtype.val hix
  dsimp [ι] at hprefix
  unfold fullFieldInputCondition fullFieldInputIndex at hcondition
  rw [dite_eq_left hprefix, dite_eq_left hprefix] at hcondition
  have hchoose :
      P.I (ι (Classical.choose hprefix)) = P.I (ι i) := by
    apply Subtype.ext
    calc
      (P.I (ι (Classical.choose hprefix))).1 = (x : P.𝔽) :=
        Classical.choose_spec hprefix
      _ = (P.I (ι i)).1 := (congrArg Subtype.val hix).symm
  have hindex' : ι (Classical.choose hprefix) = ι i :=
    P.I.injective hchoose
  have hindex : Classical.choose hprefix = i := by
    apply Fin.ext
    simpa [ι] using
      congrArg (fun j : Fin (2 ^ t) => j.val) hindex'
  apply hne
  simpa [ι, hindex] using hcondition

/-- **Soundness, assignment-child case.** If the decoded assignment table is `η`-far from the
Reed–Solomon code, the field verifier rejects with probability at least `sA η`. -/
theorem fieldCSPMixedQueryVerifier_rejectionProb_ge_assignmentChild
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ)
    (hfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
      (decodeAssignmentTable π)) :
    sA η ≤ Probability.eventProb (fun r : RA × RB × P.fieldCarrier × P.fieldCarrier =>
      ¬ (fieldCSPMixedQueryVerifier_withInputProbe
          P
          (fun _ r i => VA.query r i)
          (fun _ r i => VB.query r i)
          (fun r => r.1)
          (fun r => r.2.1)
          (fun r => r.2.2.1)
          (fun r => (r.2.2.1 : P.𝔽))
          (fun i r =>
            ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
              simp [UniAlgCSP.fieldCarrier]⟩)
          (fun r => r.2.2.2)
          (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
          (fun r => fullFieldInputCondition P hK r.2.2.2)
          (fun r => VA.accept r)
          (fun r => VB.accept r)).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let V : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  have hchild := VA.soundness η (decodeAssignmentTable π) hfar
    (decodeAssignmentProof π)
  have hsubset : ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
      (¬ VA.accept r.1
        (fun i => Sum.elim (decodeAssignmentTable π)
          (decodeAssignmentProof π) (VA.query r.1 i))) →
      ¬ V.accepts x y π r := by
    intro r hreject haccept
    change fieldCSPAcceptLocal P
      (fun r => r.1) (fun r => r.2.1)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun r => VA.accept r) (fun r => VB.accept r) r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1) (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            x r j))
      at haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := RA × RB × P.fieldCarrier × P.fieldCarrier)
        (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        (fun r => r.1) (fun r => r.2.1)
        (fun r => r.2.2.1)
        (fun r => (r.2.2.1 : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        (fun r => r.2.2.2)
        (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
        (fun r => fullFieldInputCondition P hK r.2.2.2)
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    apply hreject
    simpa using hA
  have hchild' :
      sA η ≤ Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
        ¬ VA.accept r.1
          (fun i => Sum.elim (decodeAssignmentTable π)
            (decodeAssignmentProof π) (VA.query r.1 i))) := by
    calc
      sA η ≤ Probability.eventProb (fun r : RA =>
          ¬ VA.accept r
            (fun i => Sum.elim (decodeAssignmentTable π)
              (decodeAssignmentProof π) (VA.query r i))) := hchild
      _ = Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
        ¬ VA.accept r.1
          (fun i => Sum.elim (decodeAssignmentTable π)
            (decodeAssignmentProof π) (VA.query r.1 i))) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_fst
          (A := RA) (B := RB × (P.fieldCarrier × P.fieldCarrier))
          (fun r : RA => ¬ VA.accept r
            (fun i => Sum.elim (decodeAssignmentTable π)
              (decodeAssignmentProof π) (VA.query r i)))
  exact hchild'.trans (Probability.eventProb_mono hsubset)

/-- **Soundness, constraint-child case.** If the decoded constraint table is `η`-far from the
vanishing Reed–Solomon code, the field verifier rejects with probability at least `sB η`. -/
theorem fieldCSPMixedQueryVerifier_rejectionProb_ge_constraintChild
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ)
    (hfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
        (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
      (decodeConstraintTable π)) :
    sB η ≤ Probability.eventProb (fun r : RA × RB × P.fieldCarrier × P.fieldCarrier =>
      ¬ (fieldCSPMixedQueryVerifier_withInputProbe
          P
          (fun _ r i => VA.query r i)
          (fun _ r i => VB.query r i)
          (fun r => r.1)
          (fun r => r.2.1)
          (fun r => r.2.2.1)
          (fun r => (r.2.2.1 : P.𝔽))
          (fun i r =>
            ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
              simp [UniAlgCSP.fieldCarrier]⟩)
          (fun r => r.2.2.2)
          (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
          (fun r => fullFieldInputCondition P hK r.2.2.2)
          (fun r => VA.accept r)
          (fun r => VB.accept r)).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let V : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  have hchild := VB.soundness η (decodeConstraintTable π) hfar
    (decodeConstraintProof π)
  have hsubset : ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
      (¬ VB.accept r.2.1
        (fun i => Sum.elim (decodeConstraintTable π)
          (decodeConstraintProof π) (VB.query r.2.1 i))) →
      ¬ V.accepts x y π r := by
    intro r hreject haccept
    change fieldCSPAcceptLocal P
      (fun r => r.1) (fun r => r.2.1)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun r => VA.accept r) (fun r => VB.accept r) r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1) (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            x r j))
      at haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := RA × RB × P.fieldCarrier × P.fieldCarrier)
        (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        (fun r => r.1) (fun r => r.2.1)
        (fun r => r.2.2.1)
        (fun r => (r.2.2.1 : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        (fun r => r.2.2.2)
        (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
        (fun r => fullFieldInputCondition P hK r.2.2.2)
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    apply hreject
    simpa using hB
  have hchild' :
      sB η ≤ Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
        ¬ VB.accept r.2.1
          (fun i => Sum.elim (decodeConstraintTable π)
            (decodeConstraintProof π) (VB.query r.2.1 i))) := by
    calc
      sB η ≤ Probability.eventProb (fun r : RB =>
          ¬ VB.accept r
            (fun i => Sum.elim (decodeConstraintTable π)
              (decodeConstraintProof π) (VB.query r i))) := hchild
      _ = Probability.eventProb (fun r : RB ×
          (P.fieldCarrier × P.fieldCarrier) =>
        ¬ VB.accept r.1
          (fun i => Sum.elim (decodeConstraintTable π)
            (decodeConstraintProof π) (VB.query r.1 i))) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_fst
          (A := RB) (B := P.fieldCarrier × P.fieldCarrier)
          (fun r : RB => ¬ VB.accept r
            (fun i => Sum.elim (decodeConstraintTable π)
              (decodeConstraintProof π) (VB.query r i)))
      _ = Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
        ¬ VB.accept r.2.1
          (fun i => Sum.elim (decodeConstraintTable π)
            (decodeConstraintProof π) (VB.query r.2.1 i))) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := RA) (B := RB × (P.fieldCarrier × P.fieldCarrier))
          (fun r : RB × (P.fieldCarrier × P.fieldCarrier) =>
            ¬ VB.accept r.1
              (fun i => Sum.elim (decodeConstraintTable π)
                (decodeConstraintProof π) (VB.query r.1 i)))
  exact hchild'.trans (Probability.eventProb_mono hsubset)

/-- **Soundness, input case.** If the input `y` is `δ`-far from `z`, the decoded
assignment table is `η`-close to `A`, and `A` extracts to `z` at the input locations, then the field
verifier rejects with probability at least `(K / |S|) δ - η`, where `S` is the field carrier. -/
theorem fieldCSPMixedQueryVerifier_rejectionProb_ge_sampledInputFailure
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (x : X) (y z : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (δ η : ℝ) (A : Polynomial P.𝔽)
    (hfar : δ ≤ PCP.BenSassonSudan.relativeDistance y z)
    (hclose : PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
      (fun u : P.fieldCarrier => A.eval (u : P.𝔽)) ≤ η)
    (hconsistent : ∀ i : Fin K,
      P.extract (A.eval
        (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1) = some (z i)) :
    ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η ≤
      Probability.eventProb (fun r : RA × RB × P.fieldCarrier × P.fieldCarrier =>
        ¬ (fieldCSPMixedQueryVerifier_withInputProbe
            P
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1)
            (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun r => (r.2.2.1 : P.𝔽))
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            (fun r => fullFieldInputCondition P hK r.2.2.2)
            (fun r => VA.accept r)
            (fun r => VB.accept r)).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let point : Fin K → P.fieldCarrier := fun i =>
    ⟨(P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1, by
      simp [UniAlgCSP.fieldCarrier]⟩
  have hpoint : Function.Injective point := by
    intro i j hij
    have hI : P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩ =
        P.I ⟨j.1, lt_of_lt_of_le j.isLt hK⟩ := by
      apply Subtype.ext
      exact congrArg (fun u : P.fieldCarrier => (u : P.𝔽)) hij
    have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hK⟩ : Fin (2 ^ t)) =
        ⟨j.1, lt_of_lt_of_le j.isLt hK⟩ :=
      P.I.injective hI
    apply Fin.ext
    exact congrArg (fun k : Fin (2 ^ t) => k.val) hfin
  let V : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  have hinput :=
    sampledInputFailure_lower_of_far_close
      point hpoint P.extract
      (decodeAssignmentTable π)
      (fun u : P.fieldCarrier => A.eval (u : P.𝔽))
      y z hfar hclose (by
        intro i
        simpa [point] using hconsistent i)
  have hsubset : ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
      sampledInputFailure point P.extract (decodeAssignmentTable π) y r.2.2.2 →
      ¬ V.accepts x y π r := by
    intro r hfail haccept
    change fieldCSPAcceptLocal P
      (fun r => r.1) (fun r => r.2.1)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun r => VA.accept r) (fun r => VB.accept r) r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1) (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            x r j))
      at haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := RA × RB × P.fieldCarrier × P.fieldCarrier)
        (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        (fun r => r.1) (fun r => r.2.1)
        (fun r => r.2.2.1)
        (fun r => (r.2.2.1 : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        (fun r => r.2.2.2)
        (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
        (fun r => fullFieldInputCondition P hK r.2.2.2)
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    have hnot := fullFieldInputCondition_not_of_sampledInputFailure
      P hK hKpos y (decodeAssignmentTable π) r.2.2.2 hfail
    apply hnot
    rw [hinputTable]
    exact hguard
  have hinput' :
      ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η ≤
        Probability.eventProb (fun r : RA × (RB ×
            (P.fieldCarrier × P.fieldCarrier)) =>
          sampledInputFailure point P.extract
            (decodeAssignmentTable π) y r.2.2.2) := by
    calc
      ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η ≤
          Probability.eventProb (fun u : P.fieldCarrier =>
            sampledInputFailure point P.extract
              (decodeAssignmentTable π) y u) := hinput
      _ = Probability.eventProb (fun r : P.fieldCarrier × P.fieldCarrier =>
          sampledInputFailure point P.extract
            (decodeAssignmentTable π) y r.2) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := P.fieldCarrier) (B := P.fieldCarrier)
          (fun u : P.fieldCarrier =>
            sampledInputFailure point P.extract
              (decodeAssignmentTable π) y u)
      _ = Probability.eventProb (fun r : RB ×
          (P.fieldCarrier × P.fieldCarrier) =>
          sampledInputFailure point P.extract
            (decodeAssignmentTable π) y r.2.2) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := RB) (B := P.fieldCarrier × P.fieldCarrier)
          (fun u : P.fieldCarrier × P.fieldCarrier =>
            sampledInputFailure point P.extract
              (decodeAssignmentTable π) y u.2)
      _ = Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
          sampledInputFailure point P.extract
            (decodeAssignmentTable π) y r.2.2.2) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := RA) (B := RB × (P.fieldCarrier × P.fieldCarrier))
          (fun u : RB × (P.fieldCarrier × P.fieldCarrier) =>
            sampledInputFailure point P.extract
              (decodeAssignmentTable π) y u.2.2)
  exact hinput'.trans (Probability.eventProb_mono hsubset)

/-- **Soundness, constraint-equation case.** If both decoded tables are `η`-close to polynomials
`A`, `B` of degree at most `D` and `B` is not the constraint polynomial of `A`, the field verifier
rejects with probability at least `1 - ((d + 1) η + D / |𝔽|)`
(`constraintConsistency_eventProb_le`). -/
theorem fieldCSPMixedQueryVerifier_rejectionProb_ge_inconsistentConstraint
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ) (D : ℕ) (A B : Polynomial P.𝔽)
    (hAclose : PCP.BenSassonSudan.relativeDistance
      (fun z : P.𝔽 =>
        decodeAssignmentTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (fun z => A.eval z) ≤ η)
    (hBclose : PCP.BenSassonSudan.relativeDistance
      (fun z : P.𝔽 =>
        decodeConstraintTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (fun z => B.eval z) ≤ η)
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A) :
    1 - (((d + 1 : ℕ) : ℝ) * η +
      (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
      Probability.eventProb (fun r : RA × RB × P.fieldCarrier × P.fieldCarrier =>
        ¬ (fieldCSPMixedQueryVerifier_withInputProbe
            P
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1)
            (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun r => (r.2.2.1 : P.𝔽))
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            (fun r => fullFieldInputCondition P hK r.2.2.2)
            (fun r => VA.accept r)
            (fun r => VB.accept r)).accepts x y π r) := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let pA : P.𝔽 → P.𝔽 := fun z =>
    decodeAssignmentTable π
      ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  let pB : P.𝔽 → P.𝔽 := fun z =>
    decodeConstraintTable π
      ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  let e : P.fieldCarrier ≃ P.𝔽 :=
    { toFun := fun z => z.1
      invFun := fun z => ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  let V : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  have hcons :
      Probability.eventProb (fun u : P.𝔽 =>
        P.constraintConsistency pA pB u) ≤
        ((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ) :=
    constraintConsistency_eventProb_le P A B pA pB η D
      (by simpa [pA] using hAclose)
      (by simpa [pB] using hBclose)
      haff hBdeg hCdeg hneq
  have hnotCarrier :
      1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
        Probability.eventProb (fun u : P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (u : P.𝔽)) := by
    calc
      1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
          1 - Probability.eventProb (fun u : P.𝔽 =>
            P.constraintConsistency pA pB u) := sub_le_sub_left hcons 1
      _ = Probability.eventProb (fun u : P.𝔽 =>
          ¬ P.constraintConsistency pA pB u) := by
        symm
        exact Probability.eventProb_not_eq_one_sub
          (fun u : P.𝔽 => P.constraintConsistency pA pB u)
      _ = Probability.eventProb (fun u : P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (u : P.𝔽)) := by
        symm
        exact Probability.eventProb_equiv e
          (fun u : P.fieldCarrier =>
            ¬ P.constraintConsistency pA pB (u : P.𝔽))
          (fun u : P.𝔽 => ¬ P.constraintConsistency pA pB u)
          (by
            intro u
            simp [e])
  have hsubset : ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
      ¬ P.constraintConsistency pA pB (r.2.2.1 : P.𝔽) →
      ¬ V.accepts x y π r := by
    intro r hbad haccept
    change fieldCSPAcceptLocal P
      (fun r => r.1) (fun r => r.2.1)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun r => VA.accept r) (fun r => VB.accept r) r
      (fun j =>
        Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
          (fieldCSPQuery
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1) (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            x r j))
      at haccept
    have hfixed :=
      fieldCSPAcceptLocal_withInputProbe_implies_constraintConsistency
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := RA × RB × P.fieldCarrier × P.fieldCarrier)
        P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        (fun r => r.1) (fun r => r.2.1)
        (fun r => r.2.2.1)
        (fun r => r.2.2.2)
        (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
        (fun r => fullFieldInputCondition P hK r.2.2.2)
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept
    have hfixed' : P.constraintConsistency pA pB (r.2.2.1 : P.𝔽) := by
      simpa [pA, pB] using hfixed
    exact hbad hfixed'
  have hlift :
      1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
        Probability.eventProb (fun r : RA × RB ×
            P.fieldCarrier × P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (r.2.2.1 : P.𝔽)) := by
    calc
      1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
          Probability.eventProb (fun u : P.fieldCarrier =>
            ¬ P.constraintConsistency pA pB (u : P.𝔽)) := hnotCarrier
      _ = Probability.eventProb (fun r : P.fieldCarrier × P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (r.1 : P.𝔽)) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_fst
          (A := P.fieldCarrier) (B := P.fieldCarrier)
          (fun u : P.fieldCarrier =>
            ¬ P.constraintConsistency pA pB (u : P.𝔽))
      _ = Probability.eventProb (fun r : RB ×
          (P.fieldCarrier × P.fieldCarrier) =>
          ¬ P.constraintConsistency pA pB (r.2.1 : P.𝔽)) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := RB) (B := P.fieldCarrier × P.fieldCarrier)
          (fun u : P.fieldCarrier × P.fieldCarrier =>
            ¬ P.constraintConsistency pA pB (u.1 : P.𝔽))
      _ = Probability.eventProb (fun r : RA × (RB ×
          (P.fieldCarrier × P.fieldCarrier)) =>
          ¬ P.constraintConsistency pA pB (r.2.2.1 : P.𝔽)) := by
        symm
        exact PCP.BenSassonSudan.eventProb_prod_snd
          (A := RA) (B := RB × (P.fieldCarrier × P.fieldCarrier))
          (fun u : RB × (P.fieldCarrier × P.fieldCarrier) =>
            ¬ P.constraintConsistency pA pB (u.2.1 : P.𝔽))
  exact hlift.trans (Probability.eventProb_mono hsubset)

/-- **Soundness of the §6.1 field verifier.** If the input `y` is `δ`-far from every
input the CSP accepts, every proof is rejected with probability at least the minimum of the four
case bounds: `sA η`, `sB η`, `(K / |S|) δ - η` and `1 - ((d + 1) η + D / |𝔽|)`. Either one of the
decoded tables is `η`-far from its code, or both are `η`-close to polynomials `A`, `B`; then either
`B` is not the constraint polynomial of `A`, or `A` satisfies the CSP and, by `hinput`, extracts to
some accepted input `z`, which `y` is `δ`-far from. -/
theorem fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (δ η : ℝ) (D : ℕ)
    (hfar : ∀ z : Fin K → Bool, P.Accepts' K hK z →
      δ ≤ PCP.BenSassonSudan.relativeDistance y z)
    (hinput : ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
      P.SatisfiesConstraint A →
      ∃ z : Fin K → Bool,
        P.inputConsistency K hK z (fun u => A.eval u))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hDvanish : P.vanishingCarrier.card + P.fieldCarrier.card / 8 ≤ D)
    (hdegree : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ D) :
    min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
      Probability.eventProb (fun r : RA × RB × P.fieldCarrier × P.fieldCarrier =>
        ¬ (fieldCSPMixedQueryVerifier_withInputProbe
            P
            (fun _ r i => VA.query r i)
            (fun _ r i => VB.query r i)
            (fun r => r.1)
            (fun r => r.2.1)
            (fun r => r.2.2.1)
            (fun r => (r.2.2.1 : P.𝔽))
            (fun i r =>
              ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
                simp [UniAlgCSP.fieldCarrier]⟩)
            (fun r => r.2.2.2)
            (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
            (fun r => fullFieldInputCondition P hK r.2.2.2)
            (fun r => VA.accept r)
            (fun r => VB.accept r)).accepts x y π r) := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let e : P.fieldCarrier ≃ P.𝔽 :=
    { toFun := fun z => z.1
      invFun := fun z => ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hrel_transport : ∀ (f g : P.fieldCarrier → P.𝔽),
      PCP.BenSassonSudan.relativeDistance f g =
        PCP.BenSassonSudan.relativeDistance
          (fun z : P.𝔽 => f ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
          (fun z : P.𝔽 => g ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩) := by
    intro f g
    rw [← PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance,
      ← PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance]
    apply Probability.eventProb_equiv e
    intro z
    simp [e]
  let V : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  have hlowA :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤ sA η := by
    exact min_le_left _ _
  have hlowB :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤ sB η := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlowInput :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
        ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlowConsistency :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
        1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hAfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
      (decodeAssignmentTable π)
  · have hbranch := fieldCSPMixedQueryVerifier_rejectionProb_ge_assignmentChild
      (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
      (answerBits := answerBits) P hK hKpos VA VB x y π η hAfar
    exact hlowA.trans (by simpa [V] using hbranch)
  · have hAcode :
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)).Nonempty := by
      exact ⟨fun _ => 0, PCP.BenSassonSudan.zero_mem_reedSolomonCode P.fieldCarrier
        (2 ^ P.h + 1)⟩
    obtain ⟨a, ha, hAeq⟩ := PCP.BenSassonSudan.ps_exists_closest_word hAcode
      (decodeAssignmentTable π)
    rcases (PCP.BenSassonSudan.mem_reedSolomonCode_iff P.fieldCarrier (2 ^ P.h + 1) a).mp ha with
      ⟨A, hAdegLt, hAtable⟩
    have hAeq' :
        PCP.BenSassonSudan.distanceFromCode
            (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
            (decodeAssignmentTable π) =
          PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) := by
      simpa [hAtable] using hAeq
    have hAcloseField :
        PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) < η := by
      rw [← hAeq']
      exact lt_of_not_ge hAfar
    have hAdeg : A.natDegree ≤ 2 ^ P.h := by
      by_cases hzero : A = 0
      · simp [hzero]
      · have hlt : A.natDegree < 2 ^ P.h + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hAdegLt
        omega
    have hAclose :
        PCP.BenSassonSudan.relativeDistance
            (fun z : P.𝔽 => decodeAssignmentTable π
              ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
            (fun z => A.eval z) ≤ η := by
      have htransport := hrel_transport
        (decodeAssignmentTable π)
        (fun z : P.fieldCarrier => A.eval (z : P.𝔽))
      calc
        PCP.BenSassonSudan.relativeDistance
              (fun z : P.𝔽 => decodeAssignmentTable π
                ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
              (fun z => A.eval z) =
            PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
              (fun z : P.fieldCarrier => A.eval (z : P.𝔽)) := htransport.symm
        _ ≤ η := by
          change PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) ≤ η
          exact le_of_lt hAcloseField
    have hAcloseCarrier :
        PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (fun z : P.fieldCarrier => A.eval (z : P.𝔽)) ≤ η := by
      change PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
        (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) ≤ η
      exact le_of_lt hAcloseField
    by_cases hBfar : η ≤ PCP.BenSassonSudan.distanceFromCode
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (decodeConstraintTable π)
    · have hbranch := fieldCSPMixedQueryVerifier_rejectionProb_ge_constraintChild
        (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
        (answerBits := answerBits) P hK hKpos VA VB x y π η hBfar
      exact hlowB.trans (by simpa [V] using hbranch)
    · have hBnonempty :
          (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
            (P.vanishingCarrier.card + P.fieldCarrier.card / 8)).Nonempty := by
        refine ⟨fun _ => 0, ?_⟩
        refine ⟨0, ?_, ?_, ?_⟩
        · change (⊥ : WithBot ℕ) <
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : WithBot ℕ)
          exact WithBot.bot_lt_coe _
        · intro h hh
          simp
        · funext s
          simp [PCP.BenSassonSudan.evaluationTable]
      obtain ⟨b, hbmem, hBeq⟩ := PCP.BenSassonSudan.ps_exists_closest_word hBnonempty
        (decodeConstraintTable π)
      rcases (PCP.BenSassonSudan.mem_vanishingReedSolomonCode_iff P.fieldCarrier
        P.vanishingCarrier (P.vanishingCarrier.card + P.fieldCarrier.card / 8) b).mp hbmem with
        ⟨B, hBdegLt, hBzero, hBtable⟩
      have hBcloseField :
          PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
              (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) < η := by
        have hBeq' :
            PCP.BenSassonSudan.distanceFromCode
                (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
                  (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
                (decodeConstraintTable π) =
              PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
                (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) := by
          simpa [hBtable] using hBeq
        rw [← hBeq']
        exact lt_of_not_ge hBfar
      have hBdeg : B.natDegree ≤ D := by
        by_cases hzero : B = 0
        · simp [hzero]
        · have hlt : B.natDegree <
              P.vanishingCarrier.card + P.fieldCarrier.card / 8 :=
            (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hBdegLt
          omega
      have hBclose :
          PCP.BenSassonSudan.relativeDistance
              (fun z : P.𝔽 => decodeConstraintTable π
                ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
              (fun z => B.eval z) ≤ η := by
        have htransport := hrel_transport
          (decodeConstraintTable π)
          (fun z : P.fieldCarrier => B.eval (z : P.𝔽))
        calc
          PCP.BenSassonSudan.relativeDistance
                (fun z : P.𝔽 => decodeConstraintTable π
                  ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
                (fun z => B.eval z) =
              PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
                (fun z : P.fieldCarrier => B.eval (z : P.𝔽)) := htransport.symm
          _ ≤ η := by
            change PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
              (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) ≤ η
            exact le_of_lt hBcloseField
      have hCdeg := hdegree A hAdeg
      by_cases hAsat : P.SatisfiesConstraint A
      · obtain ⟨z, hz⟩ := hinput A hAdeg hAsat
        have hzaccept : P.Accepts' K hK z := by
          refine ⟨A, hAdeg, hAsat, ?_⟩
          simpa [UniAlgCSP.ConsistentWithInput', UniAlgCSP.ConsistentWithInput,
            UniAlgCSP.inputConsistency] using hz
        have hfarz := hfar z hzaccept
        have hbranch := fieldCSPMixedQueryVerifier_rejectionProb_ge_sampledInputFailure
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB x y z π δ η A hfarz
          hAcloseCarrier hz.1
        exact hlowInput.trans (by simpa [V] using hbranch)
      · have hneq : B ≠ P.constraintPolynomial A := by
          intro heq
          apply hAsat
          apply (P.satisfiesConstraint_iff_poly A).2
          intro u hu
          calc
            MvPolynomial.eval (P.evalArgs A u) P.C.poly =
                (P.constraintPolynomial A).eval u :=
              (P.eval_constraintPolynomial A u).symm
            _ = B.eval u := by rw [heq]
            _ = 0 := hBzero u ((P.mem_vanishingCarrier u).mpr hu)
        have hbranch := fieldCSPMixedQueryVerifier_rejectionProb_ge_inconsistentConstraint
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB x y π η D A B
          hAclose hBclose haff hBdeg hCdeg hneq
        exact hlowConsistency.trans (by simpa [V] using hbranch)

/-- **The §6.1 PCPP verifier for a univariate algebraic CSP.** From a Reed–Solomon child `VA` and
a vanishing-Reed–Solomon child `VB`, there is a `MixedPCPPVerifier` for the language
`P.Accepts' K hK` with proximity `δ` and soundness error `1 - lower`, where `lower` is the minimum
of the four bounds of `fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate`. Moreover, whenever
`P.extract` attains both a `some` value and `none`, at every explicit input and random string some
local view is both accepted and query-compatible. -/
theorem mixedPCPPVerifier_of_children
    {X : Type*} {t d K qA qB cBits answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t)
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (δ η : ℝ)
    (hinput : ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
      P.SatisfiesConstraint A →
      ∃ z : Fin K → Bool,
        P.inputConsistency K hK z (fun u => A.eval u))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
        (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
        (fieldCSPQueryCount qA qB d)
        (RA × RB × P.fieldCarrier × P.fieldCarrier) L δ (1 - lower),
      (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
      (∃ v : P.𝔽, P.extract v = none) →
      ∀ (x : X) (r : RA × RB × P.fieldCarrier × P.fieldCarrier),
        Set.Nonempty {w | V.toQueryVerifier.acceptLocal x r w ∧
          V.toQueryVerifier.queryCompatible x r w} := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
  let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
  let lower : ℝ := min (sA η) (min (sB η)
    (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
      (1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
  change ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) L δ (1 - lower),
    (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
    (∃ v : P.𝔽, P.extract v = none) →
    ∀ (x : X) (r : RA × RB × P.fieldCarrier × P.fieldCarrier),
      Set.Nonempty {w | V.toQueryVerifier.acceptLocal x r w ∧
        V.toQueryVerifier.queryCompatible x r w}
  have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
  have hdegree : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ D := by
    intro A hAdeg
    calc
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6) :=
        hdegreeSmall A hAdeg
      _ ≤ P.fieldCarrier.card / 8 := hend.2.1
      _ ≤ D := by
        dsimp [D]
        omega
  let W : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d)
      (RA × RB × P.fieldCarrier × P.fieldCarrier) :=
    fieldCSPMixedQueryVerifier_withInputProbe
      P
      (fun _ r i => VA.query r i)
      (fun _ r i => VB.query r i)
      (fun r => r.1)
      (fun r => r.2.1)
      (fun r => r.2.2.1)
      (fun r => (r.2.2.1 : P.𝔽))
      (fun i r =>
        ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by
          simp [UniAlgCSP.fieldCarrier]⟩)
      (fun r => r.2.2.2)
      (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
      (fun r => fullFieldInputCondition P hK r.2.2.2)
      (fun r => VA.accept r)
      (fun r => VB.accept r)
  refine ⟨
    { toQueryVerifier := W
      completeness := by
        intro x y hy
        change P.Accepts' K hK y at hy
        rcases hy with ⟨A, hAdeg, hAsat, hcons⟩
        have hinputA := P.inputConsistency_of_consistentWithInput'
          hK y A hcons
        have hBcode := (P.honest_field_tables_mem_fixed_codes_of_pos
          cBits hcBits hslack ht A hAdeg (hdegreeSmall A hAdeg) hAsat).2
        obtain ⟨π, hπ⟩ := fieldCSPMixedQueryVerifier_accepts_of_children
          (X := X) P hK hKpos hcard VA VB y A hAdeg hinputA hBcode x
        refine ⟨π, ?_⟩
        intro r
        simpa [W] using hπ r
      soundness := by
        intro x y hfar π
        have hfar' : ∀ z : Fin K → Bool, P.Accepts' K hK z →
            δ ≤ PCP.BenSassonSudan.relativeDistance y z := by
          intro z hz
          apply hfar z
          simpa [L] using hz
        have hDvanish : P.vanishingCarrier.card + P.fieldCarrier.card / 8 ≤ D := by
          dsimp [D]
          exact le_rfl
        have hreject := fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB x y π δ η D hfar'
          hinput haff hDvanish hdegree
        have hreject' : lower ≤ Probability.eventProb (fun r => ¬ W.accepts x y π r) := by
          simpa [W, lower] using hreject
        rw [Probability.eventProb_not_eq_one_sub] at hreject'
        change lower ≤ 1 - W.acceptanceProb x y π at hreject'
        change W.acceptanceProb x y π ≤ 1 - lower
        linarith }, ?_⟩
  -- The accepting-and-compatible view set is nonempty, which gives robust soundness in §6.2.
  -- The two `extract` antecedents are needed: `UniAlgCSP.extract` is an unconstrained structure
  -- field, so at this generality the clause fails without them (see
  -- `fullFieldInputCondition_satisfiable`). They are antecedents of the clause rather than
  -- hypotheses of the theorem, so the other conclusions do not depend on them.
  intro hsome hnone x r
  exact FieldCSP.fieldCSPAcceptLocal_queryCompatible_nonempty (K := K) P hcard
    (fun _ r i => VA.query r i) (fun _ r i => VB.query r i)
    (fun r => r.1) (fun r => r.2.1) (fun r => r.2.2.1) (fun r => (r.2.2.1 : P.𝔽))
    (fun i r => ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
    (fun r => r.2.2.2) (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
    (fun r => fullFieldInputCondition P hK r.2.2.2)
    (fun r => VA.accept r) (fun r => VB.accept r)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VA
      (PCP.BenSassonSudan.reedSolomonCode_nonempty P.fieldCarrier (2 ^ P.h + 1)) R)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VB
      (PCP.BenSassonSudan.vanishingReedSolomonCode_nonempty P.fieldCarrier P.vanishingCarrier
        (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) R)
    (fun r => fullFieldInputCondition_satisfiable P hK hsome hnone r.2.2.2)
    x r

/-- **Completeness at the concrete Reed–Solomon children.** Given an assignment polynomial `A` of
degree at most `2 ^ h` that satisfies the CSP and is consistent with `y`, and whose constraint
polynomial has degree at most `2 ^ (h + cBits + 6)`, there are subgroup data (`L1` complementary to
`H`, `L00 = H + ⟨u⟩ + ⟨v⟩`, `extra ∉ L00`, row index types), a pair of child verifiers (the
structured recursive Reed–Solomon verifier and the Reed–Solomon family verifier for the vanishing
code), and a proof that the field verifier built from them accepts at every random string. -/
theorem exists_fieldCSP_honest_proof_of_pos
    {X : Type*} {t d K cBits answerBits : ℕ}
    (P : UniAlgCSP t d)
    (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t)
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (y : Fin K → Bool) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hBdeg : (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6))
    (hAsat : P.SatisfiesConstraint A)
    (hinput : P.inputConsistency K hK y (fun z => A.eval z))
    (x : X) :
    letI : CharP P.𝔽 2 := P.charP_field_of_pos ht
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
    letI : DecidableEq P.𝔽 := Classical.decEq P.𝔽
    letI : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite (↥P.H.toAddSubgroup)
    let L : AddSubgroup P.𝔽 := ⊤
    letI : Fintype L := Fintype.ofFinite L
    let f := Module.finrank P.𝔹 P.𝔽
    have hLcard : Fintype.card L = 2 ^ f := by
      classical
      let e : L ≃ P.𝔽 :=
        { toFun := fun z => z.1
          invFun := fun z => ⟨z, by simp [L]⟩
          left_inv := by
            intro z
            rfl
          right_inv := by
            intro z
            rfl }
      calc
        Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
        _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
          P.card_field_eq_pow_finrank
        _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
          rw [P.card_base_eq_two_of_pos ht]
    let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
    letI : Fintype F.ProofIndex := F.proofFintype
    letI : DecidableEq F.ProofIndex := F.proofDecidableEq
    ∃ (L1 L00 : AddSubgroup P.𝔽) (u v extra : P.𝔽),
      P.H.toAddSubgroup ⊔ L1 = ⊤ ∧
      P.H.toAddSubgroup ⊓ L1 = ⊥ ∧
      Nat.card P.H.toAddSubgroup = 2 ^ P.h ∧
      8 ∣ Nat.card L1 ∧
      L00 = P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ⊔
        AddSubgroup.closure ({v} : Set P.𝔽) ∧
      u ∉ P.H.toAddSubgroup ∧
      v ∉ P.H.toAddSubgroup ⊔ AddSubgroup.closure ({u} : Set P.𝔽) ∧
      extra ∉ L00 ∧
      letI : Fintype (↥L1) := Fintype.ofFinite (↥L1)
      letI : Fintype (↥L00) := Fintype.ofFinite (↥L00)
      letI : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) :=
        Fintype.ofFinite (↥(P.H.toAddSubgroup ⊔ L1))
      ∃ (RowIndex : L1 → Type)
        (rowFintype : ∀ β : L1, Fintype (RowIndex β))
        (rowDecidableEq : ∀ β : L1, DecidableEq (RowIndex β)),
        letI : ∀ β : L1, Fintype (RowIndex β) := rowFintype
        letI : ∀ β : L1, DecidableEq (RowIndex β) := rowDecidableEq
        letI : L00 → Fintype Empty := fun _ => inferInstance
        letI : L00 → DecidableEq Empty := fun _ => inferInstance
        let Child :=
          (@PCP.BenSassonSudan.PCPPVerifier
              P.fieldCarrier
              (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
                (fun _ : L00 => Empty) ⊕ Unit)
              P.𝔽
              inferInstance inferInstance inferInstance inferInstance inferInstance
              65
              (PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
                (PCP.BenSassonSudan.structuredRecursiveBitTape
                  (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3)) ×
                  PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1))
              inferInstance
              (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
              (fun δ : ℝ =>
                δ / (704 * (704 : ℝ) ^ PCP.BenSassonSudan.rsRecursionDepth (P.h + 3)))) ×
            (@PCP.BenSassonSudan.PCPPVerifier
              P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
              inferInstance inferInstance inferInstance inferInstance inferInstance
              66
              (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
                P.fieldCarrier)
              inferInstance
              (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
                (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
              (fun δ : ℝ =>
                min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)))
        let Accept (V : Child)
            (π : Fin (Fintype.card (fieldProofSlot
                P.fieldCarrier
                (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
                  (fun _ : L00 => Empty) ⊕ Unit)
                (P.fieldCarrier ⊕ F.ProofIndex))) → Fin answerBits → Bool) : Prop :=
          match V with
          | (VA, VB) =>
              ∀ r :
                  PCP.BenSassonSudan.structuredRecursiveRandom L1 L00
                      (PCP.BenSassonSudan.structuredRecursiveBitTape
                        (PCP.BenSassonSudan.rsRandomnessBitsBound (P.h + 3)) ×
                        PCP.BenSassonSudan.structuredColumnCoordinates P.H.toAddSubgroup L1) ×
                    (PCP.BenSassonSudan.structuredRecursiveBitTape
                        (PCP.BenSassonSudan.rsRandomnessBitsBound f) × P.fieldCarrier) ×
                    P.fieldCarrier × P.fieldCarrier,
                (fieldCSPMixedQueryVerifier_withInputProbe
                  P
                  (fun _ r i => VA.query r i)
                  (fun _ r i => VB.query r i)
                  (fun r => r.1)
                  (fun r => r.2.1)
                  (fun r => r.2.2.1)
                  (fun r => (r.2.2.1 : P.𝔽))
                  (fun i r =>
                    ⟨P.neighborhood i (r.2.2.1 : P.𝔽),
                      by simp [UniAlgCSP.fieldCarrier]⟩)
                  (fun r => r.2.2.2)
                  (fun r => fullFieldInputIndex P hK hKpos r.2.2.2)
                  (fun r => fullFieldInputCondition P hK r.2.2.2)
                  (fun r => VA.accept r)
                  (fun r => VB.accept r)).accepts x y π r
        ∃ V : Child,
          ∃ π : Fin (Fintype.card (fieldProofSlot
              P.fieldCarrier
              (PCP.BenSassonSudan.structuredProofIndex P.H.toAddSubgroup L1 L00 extra RowIndex
                (fun _ : L00 => Empty) ⊕ Unit)
              (P.fieldCarrier ⊕ F.ProofIndex))) → Fin answerBits → Bool,
            Accept V π := by
  classical
  let : CharP P.𝔽 2 := P.charP_field_of_pos ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) P.𝔽 := ZMod.algebra (R := P.𝔽) 2
  let : DecidableEq P.𝔽 := Classical.decEq P.𝔽
  let : Fintype (↥P.H.toAddSubgroup) := Fintype.ofFinite _
  dsimp
  let L : AddSubgroup P.𝔽 := ⊤
  let : Fintype L := Fintype.ofFinite L
  let f := Module.finrank P.𝔹 P.𝔽
  let H := P.vanishingCarrier
  let d₀ := H.card + Fintype.card L / 8
  have hLcard : Fintype.card L = 2 ^ f := by
    let e : L ≃ P.𝔽 :=
      { toFun := fun z => z.1
        invFun := fun z => ⟨z, by simp [L]⟩
        left_inv := by
          intro z
          rfl
        right_inv := by
          intro z
          rfl }
    calc
      Fintype.card L = Fintype.card P.𝔽 := Fintype.card_congr e
      _ = Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 :=
        P.card_field_eq_pow_finrank
      _ = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
        rw [P.card_base_eq_two_of_pos ht]
  let F := PCP.BenSassonSudan.rsVerifierFamily f L hLcard
  let : Fintype F.ProofIndex := F.proofFintype
  let : DecidableEq F.ProofIndex := F.proofDecidableEq
  obtain ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, _hL1card, _hL00card, hdiv, hL00, hu, hv,
      hextra, hchildren⟩ := P.exists_assignment_top_verifier cBits hslack ht
  let : Fintype (↥L1) := Fintype.ofFinite _
  let : Fintype (↥L00) := Fintype.ofFinite _
  let : Fintype (↥(P.H.toAddSubgroup ⊔ L1)) := Fintype.ofFinite _
  rcases hchildren with ⟨RowIndex, rowFintype, rowDecidableEq, hchildren⟩
  let : ∀ β, Fintype (RowIndex β) := rowFintype
  let : ∀ β, DecidableEq (RowIndex β) := rowDecidableEq
  let : ∀ α : L00, Fintype Empty := fun _ => inferInstance
  let : ∀ α : L00, DecidableEq Empty := fun _ => inferInstance
  rcases hchildren with ⟨hchildren, _hrowBound⟩
  rcases hchildren with ⟨VA⟩
  obtain ⟨VB0⟩ :=
    P.exists_field_vanishingVerifier_fieldCarrier cBits hcBits hslack ht
  have hfieldcard : Fintype.card P.𝔽 = P.fieldCarrier.card :=
    P.fieldCarrier_card.symm
  have hVB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier H d₀)
        (fun δ : ℝ =>
          min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) := by
    simpa [L, f, H, d₀, F] using VB0
  have hVB' :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier (P.fieldCarrier ⊕ F.ProofIndex) P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        66
        (PCP.BenSassonSudan.structuredRecursiveBitTape (PCP.BenSassonSudan.rsRandomnessBitsBound f) ×
          P.fieldCarrier)
        inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (fun δ : ℝ =>
          min (PCP.BenSassonSudan.rsFamilySoundness f (δ / 2)) (δ / 2)) := by
    simpa [L, f, H, d₀, F, hfieldcard] using hVB
  have hBcode := P.honest_field_tables_mem_fixed_codes_of_pos
    cBits hcBits hslack ht A hAdeg hBdeg hAsat
  have hproof :=
    fieldCSPMixedQueryVerifier_accepts_of_children
      (X := X) (answerBits := answerBits) P hK hKpos hcard VA hVB'
      y A hAdeg hinput hBcode.2 x
  refine ⟨L1, L00, u, v, extra, hsup, hinf, hcardNat, hdiv, hL00, hu, hv,
    hextra, ?_⟩
  refine ⟨RowIndex, rowFintype, rowDecidableEq, ?_⟩
  refine ⟨(VA, hVB'), ?_⟩
  exact hproof

/-- Perfect completeness of the field verifier for an empty input (`K = 0`), the
counterpart of `fieldCSPMixedQueryVerifier_accepts_of_children`. -/
theorem fieldCSPMixedQueryVerifier_zero_accepts_of_children
    {X : Type*} {t d qA qB answerBits : ℕ}
    {RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (y : Fin 0 → Bool) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hinput : P.inputConsistency 0 (Nat.zero_le _) y (fun z => A.eval z))
    (hBcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A) ∈
        PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
    (x : X) :
    ∃ π : Fin (Fintype.card (fieldProofSlot
        P.fieldCarrier PA PB)) → Fin answerBits → Bool,
      ∀ r : RA × RB × P.fieldCarrier × P.fieldCarrier,
        (fieldCSPMixedQueryVerifier_zero
          P
          (fun _ r i => VA.query r i)
          (fun _ r i => VB.query r i)
          (fun r => r.1)
          (fun r => r.2.1)
          (fun r => r.2.2.1)
          (fun r => (r.2.2.1 : P.𝔽))
          (fun i r =>
            ⟨P.neighborhood i (r.2.2.1 : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
          (fun r => r.2.2.2)
          (fun r => fullFieldInputConditionZero P r.2.2.2)
          (fun r => VA.accept r)
          (fun r => VB.accept r)).accepts x y π r := by
  have hAcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier A ∈
        PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1) :=
    P.assignmentPolynomial_mem_reedSolomonCode A (2 ^ P.h) hAdeg
  rcases VA.completeness (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) hAcode with
    ⟨πA, hπA⟩
  rcases VB.completeness
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) hBcode with
    ⟨πB, hπB⟩
  refine ⟨fun i => assembleFieldProof
      (F := P.𝔽) (S := P.fieldCarrier) (PA := PA) (PB := PB)
      hcard (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) πA
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) πB i, ?_⟩
  intro r
  apply fieldCSPMixedQueryVerifier_zero_accepts_of_honest
  · exact hπA (r.1)
  · exact hπB (r.2.1)
  · simpa [UniAlgCSP.constraintConsistency, UniAlgCSP.constraintOracleValue,
      PCP.BenSassonSudan.evaluationTable, UniAlgCSP.neighborhood] using
      (P.honest_constraintConsistency A (r.2.2.1 : P.𝔽))
  · exact fullFieldInputConditionZero_honest P y A hinput r.2.2.2

/-! ## The assembly over a shared random seed

The product carrier `RA × RB × S × S` used above makes the randomness
complexity of the assembly the *sum* of the four source complexities.  The
soundness aggregate `fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate` is a
four-way case split, and each branch bounds the rejection probability by the
probability of an event depending on exactly **one** of the four sources.  No
independence is used, so the sources may be derived from a single shared seed as
long as each derived source is uniformly distributed, i.e. as long as the
deriving map is `PCP.BGHSV05.IsBalanced`.

The declarations below repeat the assembly over an arbitrary seed type together
with four balanced deriving maps.  The product assembly above is the special
case where the seed is the product and the maps are the projections. -/

/-- The §6.1 field query verifier over an arbitrary random seed `Rand`: the two child seeds
(`randA`, `randB`), the constraint sample point and the input-test point are all derived from one
`r : Rand`. -/
def sharedFieldCSPVerifier
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} [Fintype Rand] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d) (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (queryA : RA → Fin qA → P.fieldCarrier ⊕ PA)
    (queryB : RB → Fin qB → P.fieldCarrier ⊕ PB)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier) :
    PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand :=
  fieldCSPMixedQueryVerifier_withInputProbe (X := X) (answerBits := answerBits) P
    (fun _ r i => queryA r i) (fun _ r i => queryB r i)
    randA randB samplePoint (fun r => (samplePoint r : P.𝔽))
    (fun i r =>
      ⟨P.neighborhood i (samplePoint r : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
    inputPoint (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
    (fun r => fullFieldInputCondition P hK (inputPoint r))
    acceptA acceptB

/-- Perfect completeness of `sharedFieldCSPVerifier`, as in
`fieldCSPMixedQueryVerifier_accepts_of_children`. -/
theorem sharedFieldCSPVerifier_accepts_of_children
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (y : Fin K → Bool) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hinput : P.inputConsistency K hK y (fun z => A.eval z))
    (hBcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A) ∈
        PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
    (x : X) :
    ∃ π : Fin (Fintype.card (fieldProofSlot
        P.fieldCarrier PA PB)) → Fin answerBits → Bool,
      ∀ r : Rand,
        (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r := by
  have hAcode :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier A ∈
        PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1) :=
    P.assignmentPolynomial_mem_reedSolomonCode A (2 ^ P.h) hAdeg
  rcases VA.completeness (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) hAcode with
    ⟨πA, hπA⟩
  rcases VB.completeness
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) hBcode with
    ⟨πB, hπB⟩
  refine ⟨fun i => assembleFieldProof
      (F := P.𝔽) (S := P.fieldCarrier) (PA := PA) (PB := PB)
      hcard (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) πA
      (PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A)) πB i, ?_⟩
  intro r
  apply fieldCSPMixedQueryVerifier_withInputProbe_accepts_of_honest
  · exact hπA (randA r)
  · exact hπB (randB r)
  · simpa [UniAlgCSP.constraintConsistency, UniAlgCSP.constraintOracleValue,
      PCP.BenSassonSudan.evaluationTable, UniAlgCSP.neighborhood] using
      (P.honest_constraintConsistency A (samplePoint r : P.𝔽))
  · exact fullFieldInputCondition_honest P hK hKpos y A hinput (inputPoint r)

/-- The assignment-child soundness case for `sharedFieldCSPVerifier`, with `randA` balanced. -/
theorem sharedFieldCSPVerifier_rejectionProb_ge_assignmentChild
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbal : PCP.BGHSV05.IsBalanced randA)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ)
    (hfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
      (decodeAssignmentTable π)) :
    sA η ≤ Probability.eventProb (fun r : Rand =>
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  have hchild := VA.soundness η (decodeAssignmentTable π) hfar
    (decodeAssignmentProof π)
  have hsubset : ∀ r : Rand,
      (¬ VA.accept (randA r)
        (fun i => Sum.elim (decodeAssignmentTable π)
          (decodeAssignmentProof π) (VA.query (randA r) i))) →
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r := by
    intro r hreject haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := Rand) (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        randA randB samplePoint
        (fun r => (samplePoint r : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (samplePoint r : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        inputPoint
        (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
        (fun r => fullFieldInputCondition P hK (inputPoint r))
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    apply hreject
    simpa using hA
  have hlift :
      sA η ≤ Probability.eventProb (fun r : Rand =>
        ¬ VA.accept (randA r)
          (fun i => Sum.elim (decodeAssignmentTable π)
            (decodeAssignmentProof π) (VA.query (randA r) i))) := by
    rw [PCP.BGHSV05.eventProb_comp_of_isBalanced hbal
      (fun z : RA => ¬ VA.accept z
        (fun i => Sum.elim (decodeAssignmentTable π)
          (decodeAssignmentProof π) (VA.query z i)))]
    exact hchild
  exact hlift.trans (Probability.eventProb_mono hsubset)

/-- The constraint-child soundness case for `sharedFieldCSPVerifier`, with `randB` balanced. -/
theorem sharedFieldCSPVerifier_rejectionProb_ge_constraintChild
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbal : PCP.BGHSV05.IsBalanced randB)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ)
    (hfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
        (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
      (decodeConstraintTable π)) :
    sB η ≤ Probability.eventProb (fun r : Rand =>
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  have hchild := VB.soundness η (decodeConstraintTable π) hfar
    (decodeConstraintProof π)
  have hsubset : ∀ r : Rand,
      (¬ VB.accept (randB r)
        (fun i => Sum.elim (decodeConstraintTable π)
          (decodeConstraintProof π) (VB.query (randB r) i))) →
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r := by
    intro r hreject haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := Rand) (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        randA randB samplePoint
        (fun r => (samplePoint r : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (samplePoint r : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        inputPoint
        (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
        (fun r => fullFieldInputCondition P hK (inputPoint r))
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    apply hreject
    simpa using hB
  have hlift :
      sB η ≤ Probability.eventProb (fun r : Rand =>
        ¬ VB.accept (randB r)
          (fun i => Sum.elim (decodeConstraintTable π)
            (decodeConstraintProof π) (VB.query (randB r) i))) := by
    rw [PCP.BGHSV05.eventProb_comp_of_isBalanced hbal
      (fun z : RB => ¬ VB.accept z
        (fun i => Sum.elim (decodeConstraintTable π)
          (decodeConstraintProof π) (VB.query z i)))]
    exact hchild
  exact hlift.trans (Probability.eventProb_mono hsubset)

/-- The input soundness case for `sharedFieldCSPVerifier`, with `inputPoint` balanced. -/
theorem sharedFieldCSPVerifier_rejectionProb_ge_sampledInputFailure
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbal : PCP.BGHSV05.IsBalanced inputPoint)
    (x : X) (y z : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (δ η : ℝ) (A : Polynomial P.𝔽)
    (hfar : δ ≤ PCP.BenSassonSudan.relativeDistance y z)
    (hclose : PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
      (fun u : P.fieldCarrier => A.eval (u : P.𝔽)) ≤ η)
    (hconsistent : ∀ i : Fin K,
      P.extract (A.eval
        (P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1) = some (z i)) :
    ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η ≤
      Probability.eventProb (fun r : Rand =>
        ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
            (fun r i => VA.query r i) (fun r i => VB.query r i)
            (fun r => VA.accept r) (fun r => VB.accept r)
            randA randB samplePoint inputPoint).accepts x y π r) := by
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let point : Fin K → P.fieldCarrier := fun i =>
    ⟨(P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩).1, by
      simp [UniAlgCSP.fieldCarrier]⟩
  have hpoint : Function.Injective point := by
    intro i j hij
    have hI : P.I ⟨i.1, lt_of_lt_of_le i.isLt hK⟩ =
        P.I ⟨j.1, lt_of_lt_of_le j.isLt hK⟩ := by
      apply Subtype.ext
      exact congrArg (fun u : P.fieldCarrier => (u : P.𝔽)) hij
    have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hK⟩ : Fin (2 ^ t)) =
        ⟨j.1, lt_of_lt_of_le j.isLt hK⟩ :=
      P.I.injective hI
    apply Fin.ext
    exact congrArg (fun k : Fin (2 ^ t) => k.val) hfin
  have hinput :=
    sampledInputFailure_lower_of_far_close
      point hpoint P.extract
      (decodeAssignmentTable π)
      (fun u : P.fieldCarrier => A.eval (u : P.𝔽))
      y z hfar hclose (by
        intro i
        simpa [point] using hconsistent i)
  have hsubset : ∀ r : Rand,
      sampledInputFailure point P.extract
          (decodeAssignmentTable π) y (inputPoint r) →
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r := by
    intro r hfail haccept
    rcases fieldCSPAcceptLocal_withInputProbe_implies_decoded
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := Rand) (S := P.fieldCarrier) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        randA randB samplePoint
        (fun r => (samplePoint r : P.𝔽))
        (fun i r =>
          ⟨P.neighborhood i (samplePoint r : P.𝔽), by
            simp [UniAlgCSP.fieldCarrier]⟩)
        inputPoint
        (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
        (fun r => fullFieldInputCondition P hK (inputPoint r))
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept with
      ⟨a₀, b₀, a, inputValue, hA, hB, hsampleA, hsampleB,
        hneighbor, hinputTable, hconstraint, hguard⟩
    have hnot := fullFieldInputCondition_not_of_sampledInputFailure
      P hK hKpos y (decodeAssignmentTable π) (inputPoint r) hfail
    apply hnot
    rw [hinputTable]
    exact hguard
  have hlift :
      ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η ≤
        Probability.eventProb (fun r : Rand =>
          sampledInputFailure point P.extract
            (decodeAssignmentTable π) y (inputPoint r)) := by
    rw [PCP.BGHSV05.eventProb_comp_of_isBalanced hbal
      (fun u : P.fieldCarrier =>
        sampledInputFailure point P.extract
          (decodeAssignmentTable π) y u)]
    exact hinput
  exact hlift.trans (Probability.eventProb_mono hsubset)

/-- The constraint-equation soundness case for `sharedFieldCSPVerifier`, with `samplePoint`
balanced. -/
theorem sharedFieldCSPVerifier_rejectionProb_ge_inconsistentConstraint
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbal : PCP.BGHSV05.IsBalanced samplePoint)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (η : ℝ) (D : ℕ) (A B : Polynomial P.𝔽)
    (hAclose : PCP.BenSassonSudan.relativeDistance
      (fun z : P.𝔽 =>
        decodeAssignmentTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (fun z => A.eval z) ≤ η)
    (hBclose : PCP.BenSassonSudan.relativeDistance
      (fun z : P.𝔽 =>
        decodeConstraintTable π
          ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
      (fun z => B.eval z) ≤ η)
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A) :
    1 - (((d + 1 : ℕ) : ℝ) * η +
      (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
      Probability.eventProb (fun r : Rand =>
        ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
            (fun r i => VA.query r i) (fun r i => VB.query r i)
            (fun r => VA.accept r) (fun r => VB.accept r)
            randA randB samplePoint inputPoint).accepts x y π r) := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let pA : P.𝔽 → P.𝔽 := fun z =>
    decodeAssignmentTable π
      ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  let pB : P.𝔽 → P.𝔽 := fun z =>
    decodeConstraintTable π
      ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
  let e : P.fieldCarrier ≃ P.𝔽 :=
    { toFun := fun z => z.1
      invFun := fun z => ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hcons :
      Probability.eventProb (fun u : P.𝔽 =>
        P.constraintConsistency pA pB u) ≤
        ((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ) :=
    constraintConsistency_eventProb_le P A B pA pB η D
      (by simpa [pA] using hAclose)
      (by simpa [pB] using hBclose)
      haff hBdeg hCdeg hneq
  have hnotCarrier :
      1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
        Probability.eventProb (fun u : P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (u : P.𝔽)) := by
    calc
      1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
          1 - Probability.eventProb (fun u : P.𝔽 =>
            P.constraintConsistency pA pB u) := sub_le_sub_left hcons 1
      _ = Probability.eventProb (fun u : P.𝔽 =>
          ¬ P.constraintConsistency pA pB u) := by
        symm
        exact Probability.eventProb_not_eq_one_sub
          (fun u : P.𝔽 => P.constraintConsistency pA pB u)
      _ = Probability.eventProb (fun u : P.fieldCarrier =>
          ¬ P.constraintConsistency pA pB (u : P.𝔽)) := by
        symm
        exact Probability.eventProb_equiv e
          (fun u : P.fieldCarrier =>
            ¬ P.constraintConsistency pA pB (u : P.𝔽))
          (fun u : P.𝔽 => ¬ P.constraintConsistency pA pB u)
          (by
            intro u
            simp [e])
  have hsubset : ∀ r : Rand,
      ¬ P.constraintConsistency pA pB (samplePoint r : P.𝔽) →
      ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
          (fun r i => VA.query r i) (fun r i => VB.query r i)
          (fun r => VA.accept r) (fun r => VB.accept r)
          randA randB samplePoint inputPoint).accepts x y π r := by
    intro r hbad haccept
    have hfixed :=
      fieldCSPAcceptLocal_withInputProbe_implies_constraintConsistency
        (X := X) (t := t) (d := d) (K := K)
        (qA := qA) (qB := qB) (answerBits := answerBits)
        (Rand := Rand) P
        (fun _ r i => VA.query r i)
        (fun _ r i => VB.query r i)
        randA randB samplePoint
        inputPoint
        (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
        (fun r => fullFieldInputCondition P hK (inputPoint r))
        (fun r => VA.accept r) (fun r => VB.accept r)
        π x y r haccept
    have hfixed' : P.constraintConsistency pA pB (samplePoint r : P.𝔽) := by
      simpa [pA, pB] using hfixed
    exact hbad hfixed'
  have hlift :
      1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) ≤
        Probability.eventProb (fun r : Rand =>
          ¬ P.constraintConsistency pA pB (samplePoint r : P.𝔽)) := by
    rw [PCP.BGHSV05.eventProb_comp_of_isBalanced hbal
      (fun u : P.fieldCarrier => ¬ P.constraintConsistency pA pB (u : P.𝔽))]
    exact hnotCarrier
  exact hlift.trans (Probability.eventProb_mono hsubset)

/-- The four-way soundness aggregate over a shared random seed.  The proof is
the same case split as `fieldCSPMixedQueryVerifier_rejectionProb_ge_aggregate`;
only the lifting of each single-source bound to the full seed changes, and that
lifting is now the balanced-map transport instead of a product marginal. -/
theorem sharedFieldCSPVerifier_rejectionProb_ge_aggregate
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbalA : PCP.BGHSV05.IsBalanced randA) (hbalB : PCP.BGHSV05.IsBalanced randB)
    (hbalS : PCP.BGHSV05.IsBalanced samplePoint) (hbalI : PCP.BGHSV05.IsBalanced inputPoint)
    (x : X) (y : Fin K → Bool)
    (π : Fin (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) →
      Fin answerBits → Bool)
    (δ η : ℝ) (D : ℕ)
    (hfar : ∀ z : Fin K → Bool, P.Accepts' K hK z →
      δ ≤ PCP.BenSassonSudan.relativeDistance y z)
    (hinput : ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
      P.SatisfiesConstraint A →
      ∃ z : Fin K → Bool,
        P.inputConsistency K hK z (fun u => A.eval u))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hDvanish : P.vanishingCarrier.card + P.fieldCarrier.card / 8 ≤ D)
    (hdegree : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ D) :
    min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
      Probability.eventProb (fun r : Rand =>
        ¬ (sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
            (fun r i => VA.query r i) (fun r i => VB.query r i)
            (fun r => VA.accept r) (fun r => VB.accept r)
            randA randB samplePoint inputPoint).accepts x y π r) := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let e : P.fieldCarrier ≃ P.𝔽 :=
    { toFun := fun z => z.1
      invFun := fun z => ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hrel_transport : ∀ (F G : P.fieldCarrier → P.𝔽),
      PCP.BenSassonSudan.relativeDistance F G =
        PCP.BenSassonSudan.relativeDistance
          (fun z : P.𝔽 => F ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
          (fun z : P.𝔽 => G ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩) := by
    intro F G
    rw [← PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance,
      ← PCP.BenSassonSudan.eventProb_mismatch_eq_relativeDistance]
    apply Probability.eventProb_equiv e
    intro z
    simp [e]
  have hlowA :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤ sA η := min_le_left _ _
  have hlowB :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤ sB η :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlowInput :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
        ((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlowConsistency :
      min (sA η) (min (sB η)
        (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
          (1 - (((d + 1 : ℕ) : ℝ) * η +
            (D : ℝ) / (Fintype.card P.𝔽 : ℝ))))) ≤
        1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hAfar : η ≤ PCP.BenSassonSudan.distanceFromCode
      (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
      (decodeAssignmentTable π)
  · exact hlowA.trans
      (sharedFieldCSPVerifier_rejectionProb_ge_assignmentChild
        (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
        (answerBits := answerBits) P hK hKpos VA VB
        randA randB samplePoint inputPoint hbalA x y π η hAfar)
  · have hAcode :
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)).Nonempty :=
      ⟨fun _ => 0, PCP.BenSassonSudan.zero_mem_reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)⟩
    obtain ⟨a, ha, hAeq⟩ := PCP.BenSassonSudan.ps_exists_closest_word hAcode
      (decodeAssignmentTable π)
    rcases (PCP.BenSassonSudan.mem_reedSolomonCode_iff P.fieldCarrier (2 ^ P.h + 1) a).mp ha with
      ⟨A, hAdegLt, hAtable⟩
    have hAeq' :
        PCP.BenSassonSudan.distanceFromCode
            (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1))
            (decodeAssignmentTable π) =
          PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) := by
      simpa [hAtable] using hAeq
    have hAcloseField :
        PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) < η := by
      rw [← hAeq']
      exact lt_of_not_ge hAfar
    have hAdeg : A.natDegree ≤ 2 ^ P.h := by
      by_cases hzero : A = 0
      · simp [hzero]
      · have hlt : A.natDegree < 2 ^ P.h + 1 :=
          (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hAdegLt
        omega
    have hAclose :
        PCP.BenSassonSudan.relativeDistance
            (fun z : P.𝔽 => decodeAssignmentTable π
              ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
            (fun z => A.eval z) ≤ η := by
      have htransport := hrel_transport
        (decodeAssignmentTable π)
        (fun z : P.fieldCarrier => A.eval (z : P.𝔽))
      calc
        PCP.BenSassonSudan.relativeDistance
              (fun z : P.𝔽 => decodeAssignmentTable π
                ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
              (fun z => A.eval z) =
            PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
              (fun z : P.fieldCarrier => A.eval (z : P.𝔽)) := htransport.symm
        _ ≤ η := by
          change PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) ≤ η
          exact le_of_lt hAcloseField
    have hAcloseCarrier :
        PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
            (fun z : P.fieldCarrier => A.eval (z : P.𝔽)) ≤ η := by
      change PCP.BenSassonSudan.relativeDistance (decodeAssignmentTable π)
        (PCP.BenSassonSudan.evaluationTable P.fieldCarrier A) ≤ η
      exact le_of_lt hAcloseField
    by_cases hBfar : η ≤ PCP.BenSassonSudan.distanceFromCode
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
        (decodeConstraintTable π)
    · exact hlowB.trans
        (sharedFieldCSPVerifier_rejectionProb_ge_constraintChild
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB
          randA randB samplePoint inputPoint hbalB x y π η hBfar)
    · have hBnonempty :
          (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
            (P.vanishingCarrier.card + P.fieldCarrier.card / 8)).Nonempty := by
        refine ⟨fun _ => 0, ?_⟩
        refine ⟨0, ?_, ?_, ?_⟩
        · change (⊥ : WithBot ℕ) <
            ((P.vanishingCarrier.card + P.fieldCarrier.card / 8 : ℕ) : WithBot ℕ)
          exact WithBot.bot_lt_coe _
        · intro h hh
          simp
        · funext s
          simp [PCP.BenSassonSudan.evaluationTable]
      obtain ⟨b, hbmem, hBeq⟩ := PCP.BenSassonSudan.ps_exists_closest_word hBnonempty
        (decodeConstraintTable π)
      rcases (PCP.BenSassonSudan.mem_vanishingReedSolomonCode_iff P.fieldCarrier
        P.vanishingCarrier (P.vanishingCarrier.card + P.fieldCarrier.card / 8) b).mp
          hbmem with ⟨B, hBdegLt, hBzero, hBtable⟩
      have hBcloseField :
          PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
              (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) < η := by
        have hBeq' :
            PCP.BenSassonSudan.distanceFromCode
                (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
                  (P.vanishingCarrier.card + P.fieldCarrier.card / 8))
                (decodeConstraintTable π) =
              PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
                (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) := by
          simpa [hBtable] using hBeq
        rw [← hBeq']
        exact lt_of_not_ge hBfar
      have hBdeg : B.natDegree ≤ D := by
        by_cases hzero : B = 0
        · simp [hzero]
        · have hlt : B.natDegree <
              P.vanishingCarrier.card + P.fieldCarrier.card / 8 :=
            (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hBdegLt
          omega
      have hBclose :
          PCP.BenSassonSudan.relativeDistance
              (fun z : P.𝔽 => decodeConstraintTable π
                ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
              (fun z => B.eval z) ≤ η := by
        have htransport := hrel_transport
          (decodeConstraintTable π)
          (fun z : P.fieldCarrier => B.eval (z : P.𝔽))
        calc
          PCP.BenSassonSudan.relativeDistance
                (fun z : P.𝔽 => decodeConstraintTable π
                  ⟨z, by simp [UniAlgCSP.fieldCarrier]⟩)
                (fun z => B.eval z) =
              PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
                (fun z : P.fieldCarrier => B.eval (z : P.𝔽)) := htransport.symm
          _ ≤ η := by
            change PCP.BenSassonSudan.relativeDistance (decodeConstraintTable π)
              (PCP.BenSassonSudan.evaluationTable P.fieldCarrier B) ≤ η
            exact le_of_lt hBcloseField
      have hCdeg := hdegree A hAdeg
      by_cases hAsat : P.SatisfiesConstraint A
      · obtain ⟨z, hz⟩ := hinput A hAdeg hAsat
        have hzaccept : P.Accepts' K hK z := by
          refine ⟨A, hAdeg, hAsat, ?_⟩
          simpa [UniAlgCSP.ConsistentWithInput', UniAlgCSP.ConsistentWithInput,
            UniAlgCSP.inputConsistency] using hz
        exact hlowInput.trans
          (sharedFieldCSPVerifier_rejectionProb_ge_sampledInputFailure
            (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
            (answerBits := answerBits) P hK hKpos VA VB
            randA randB samplePoint inputPoint hbalI x y z π δ η A
            (hfar z hzaccept) hAcloseCarrier hz.1)
      · have hneq : B ≠ P.constraintPolynomial A := by
          intro heq
          apply hAsat
          apply (P.satisfiesConstraint_iff_poly A).2
          intro u hu
          calc
            MvPolynomial.eval (P.evalArgs A u) P.C.poly =
                (P.constraintPolynomial A).eval u :=
              (P.eval_constraintPolynomial A u).symm
            _ = B.eval u := by rw [heq]
            _ = 0 := hBzero u ((P.mem_vanishingCarrier u).mpr hu)
        exact hlowConsistency.trans
          (sharedFieldCSPVerifier_rejectionProb_ge_inconsistentConstraint
            (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
            (answerBits := answerBits) P hK hKpos VA VB
            randA randB samplePoint inputPoint hbalS x y π η D A B
            hAclose hBclose haff hBdeg hCdeg hneq)

/-- The §6.1 assembly over a shared random seed.  Same statement as
`mixedPCPPVerifier_of_children`, except that the random carrier is an arbitrary
seed type together with four balanced deriving maps instead of the product of
the four sources.  The soundness bound is *identical*: no independence between
the sources is used anywhere in the aggregate. -/
theorem mixedPCPPVerifier_of_children_sharedRandom
    {X : Type*} {t d K qA qB cBits answerBits : ℕ}
    {Rand RA RB PA PB : Type*} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t)
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbalA : PCP.BGHSV05.IsBalanced randA) (hbalB : PCP.BGHSV05.IsBalanced randB)
    (hbalS : PCP.BGHSV05.IsBalanced samplePoint) (hbalI : PCP.BGHSV05.IsBalanced inputPoint)
    (δ η : ℝ)
    (hinput : ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
      P.SatisfiesConstraint A →
      ∃ z : Fin K → Bool,
        P.inputConsistency K hK z (fun u => A.eval u))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
        (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
        (fieldCSPQueryCount qA qB d) Rand L δ (1 - lower),
      (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
      (∃ v : P.𝔽, P.extract v = none) →
      ∀ (x : X) (r : Rand),
        Set.Nonempty {w | V.toQueryVerifier.acceptLocal x r w ∧
          V.toQueryVerifier.queryCompatible x r w} := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
  let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
  let lower : ℝ := min (sA η) (min (sB η)
    (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
      (1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
  change ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand L δ (1 - lower),
    (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
    (∃ v : P.𝔽, P.extract v = none) →
    ∀ (x : X) (r : Rand),
      Set.Nonempty {w | V.toQueryVerifier.acceptLocal x r w ∧
        V.toQueryVerifier.queryCompatible x r w}
  have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
  have hdegree : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ D := by
    intro A hAdeg
    calc
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6) :=
        hdegreeSmall A hAdeg
      _ ≤ P.fieldCarrier.card / 8 := hend.2.1
      _ ≤ D := by
        dsimp [D]
        omega
  let W : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand :=
    sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
      (fun r i => VA.query r i) (fun r i => VB.query r i)
      (fun r => VA.accept r) (fun r => VB.accept r)
      randA randB samplePoint inputPoint
  refine ⟨
    { toQueryVerifier := W
      completeness := by
        intro x y hy
        change P.Accepts' K hK y at hy
        rcases hy with ⟨A, hAdeg, hAsat, hcons⟩
        have hinputA := P.inputConsistency_of_consistentWithInput'
          hK y A hcons
        have hBcode := (P.honest_field_tables_mem_fixed_codes_of_pos
          cBits hcBits hslack ht A hAdeg (hdegreeSmall A hAdeg) hAsat).2
        obtain ⟨π, hπ⟩ := sharedFieldCSPVerifier_accepts_of_children
          (X := X) (answerBits := answerBits) P hK hKpos hcard VA VB
          randA randB samplePoint inputPoint y A hAdeg hinputA hBcode x
        exact ⟨π, hπ⟩
      soundness := by
        intro x y hfar π
        have hfar' : ∀ z : Fin K → Bool, P.Accepts' K hK z →
            δ ≤ PCP.BenSassonSudan.relativeDistance y z := by
          intro z hz
          apply hfar z
          simpa [L] using hz
        have hDvanish : P.vanishingCarrier.card + P.fieldCarrier.card / 8 ≤ D :=
          le_rfl
        have hreject := sharedFieldCSPVerifier_rejectionProb_ge_aggregate
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB
          randA randB samplePoint inputPoint hbalA hbalB hbalS hbalI
          x y π δ η D hfar' hinput haff hDvanish hdegree
        have hreject' : lower ≤ Probability.eventProb (fun r => ¬ W.accepts x y π r) := by
          simpa [W, lower] using hreject
        rw [Probability.eventProb_not_eq_one_sub] at hreject'
        change lower ≤ 1 - W.acceptanceProb x y π at hreject'
        change W.acceptanceProb x y π ≤ 1 - lower
        linarith }, ?_⟩
  -- The shared-seed verifier is the same `fieldCSPMixedQueryVerifier_withInputProbe` as in
  -- `mixedPCPPVerifier_of_children` (see `sharedFieldCSPVerifier`), so the accepting-and-compatible
  -- clause is discharged identically.
  intro hsome hnone x r
  exact fieldCSPAcceptLocal_queryCompatible_nonempty (K := K) P hcard
    (fun _ r i => VA.query r i) (fun _ r i => VB.query r i)
    randA randB samplePoint (fun r => (samplePoint r : P.𝔽))
    (fun i r => ⟨P.neighborhood i (samplePoint r : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
    inputPoint (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
    (fun r => fullFieldInputCondition P hK (inputPoint r))
    (fun r => VA.accept r) (fun r => VB.accept r)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VA
      (PCP.BenSassonSudan.reedSolomonCode_nonempty P.fieldCarrier (2 ^ P.h + 1)) R)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VB
      (PCP.BenSassonSudan.vanishingReedSolomonCode_nonempty P.fieldCarrier P.vanishingCarrier
        (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) R)
    (fun r => fullFieldInputCondition_satisfiable P hK hsome hnone (inputPoint r))
    x r

set_option maxHeartbeats 1000000 in
/-- **`MixedLangInhabitedRel` for the shared-seed assembly.** The verifier built by
`sharedFieldCSPVerifier` has as `V.toQueryVerifier` definitionally
`fieldCSPMixedQueryVerifier_withInputProbe` applied to `randA, randB, samplePoint, inputPoint`
(whatever balanced maps the caller supplies), with
`inputIndex := fullFieldInputIndex P hK hKpos ∘ inputPoint` and
`inputCondition := fun r => fullFieldInputCondition P hK (inputPoint r)`. This is the shape for
which `fieldCSPAcceptLocal_queryCompatible_nonemptyRel` proves `MixedLangInhabitedRel`: deriving
the random sources from a shared seed changes which random string a query reads from, not the query
map or the input-probe wiring. So `fullFieldInputCondition_satisfiable_target`, through
`fieldCSPAcceptLocal_queryCompatible_nonemptyRel`, applies unchanged.

The `completeness`/`soundness` clauses are those of `mixedPCPPVerifier_of_children_sharedRandom`;
`MixedLangInhabitedRel` concerns `V.toQueryVerifier` alone. `SI`/`targetI` are quantified inside the
conclusion rather than fixed as parameters, so the result applies to any later choice of target
set. -/
theorem mixedPCPPVerifier_of_children_sharedRandom_langInhabitedRel
    {X : Type} {t d K qA qB cBits answerBits : ℕ}
    {Rand RA RB PA PB : Type} {sA sB : ℝ → ℝ}
    [Fintype Rand] [Nonempty Rand]
    [Fintype RA] [Fintype RB] [Fintype PA] [Fintype PB]
    [Nonempty RA] [Nonempty RB]
    (P : UniAlgCSP t d)
    [DecidableEq P.𝔽] [DecidableEq P.fieldCarrier]
    (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t)
    (hK : K ≤ 2 ^ t) (hKpos : 0 < K)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (VA :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PA P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qA RA inferInstance
        (PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (2 ^ P.h + 1)) sA)
    (VB :
      @PCP.BenSassonSudan.PCPPVerifier
        P.fieldCarrier PB P.𝔽
        inferInstance inferInstance inferInstance inferInstance inferInstance
        qB RB inferInstance
        (PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) sB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint inputPoint : Rand → P.fieldCarrier)
    (hbalA : PCP.BGHSV05.IsBalanced randA) (hbalB : PCP.BGHSV05.IsBalanced randB)
    (hbalS : PCP.BGHSV05.IsBalanced samplePoint) (hbalI : PCP.BGHSV05.IsBalanced inputPoint)
    (δ η : ℝ)
    (hinput : ∀ (A : Polynomial P.𝔽), A.natDegree ≤ 2 ^ P.h →
      P.SatisfiesConstraint A →
      ∃ z : Fin K → Bool,
        P.inputConsistency K hK z (fun u => A.eval u))
    (haff : ∀ i : Fin d, P.slope i ≠ 0)
    (hdegreeSmall : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) :
    let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
    let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
    let lower : ℝ := min (sA η) (min (sB η)
      (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
        (1 - (((d + 1 : ℕ) : ℝ) * η +
          (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
    ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
        (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
        (fieldCSPQueryCount qA qB d) Rand L δ (1 - lower),
      ∀ (SI : Set (Fin K)) (targetI : Fin K → Bool),
        (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        (∀ r : Rand, fullFieldInputIndex P hK hKpos (inputPoint r) ∈ SI →
          ∃ val : P.𝔽, fullFieldInputCondition P hK (inputPoint r) val
            (targetI (fullFieldInputIndex P hK hKpos (inputPoint r)))) →
        PCP.BGHSV05.MixedLangInhabitedRel V.toQueryVerifier SI targetI := by
  classical
  let : Nonempty P.fieldCarrier := ⟨⟨0, by simp [UniAlgCSP.fieldCarrier]⟩⟩
  let D : ℕ := P.vanishingCarrier.card + P.fieldCarrier.card / 8
  let L : PCP.BGHSV04.BinaryPairLanguage X K := fun _ y => P.Accepts' K hK y
  let lower : ℝ := min (sA η) (min (sB η)
    (min (((K : ℝ) / (Fintype.card P.fieldCarrier : ℝ)) * δ - η)
      (1 - (((d + 1 : ℕ) : ℝ) * η +
        (D : ℝ) / (Fintype.card P.𝔽 : ℝ)))))
  change ∃ V : PCP.BGHSV04.MixedPCPPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand L δ (1 - lower),
    ∀ (SI : Set (Fin K)) (targetI : Fin K → Bool),
      (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
      (∃ v : P.𝔽, P.extract v = none) →
      (∀ r : Rand, fullFieldInputIndex P hK hKpos (inputPoint r) ∈ SI →
        ∃ val : P.𝔽, fullFieldInputCondition P hK (inputPoint r) val
          (targetI (fullFieldInputIndex P hK hKpos (inputPoint r)))) →
      PCP.BGHSV05.MixedLangInhabitedRel V.toQueryVerifier SI targetI
  have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
  have hdegree : ∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
      (P.constraintPolynomial A).natDegree ≤ D := by
    intro A hAdeg
    calc
      (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6) :=
        hdegreeSmall A hAdeg
      _ ≤ P.fieldCarrier.card / 8 := hend.2.1
      _ ≤ D := by
        dsimp [D]
        omega
  let W : PCP.BGHSV04.MixedQueryPCPVerifier X K
      (Fintype.card (fieldProofSlot P.fieldCarrier PA PB)) answerBits
      (fieldCSPQueryCount qA qB d) Rand :=
    sharedFieldCSPVerifier (X := X) (answerBits := answerBits) P hK hKpos
      (fun r i => VA.query r i) (fun r i => VB.query r i)
      (fun r => VA.accept r) (fun r => VB.accept r)
      randA randB samplePoint inputPoint
  refine ⟨
    { toQueryVerifier := W
      completeness := by
        intro x y hy
        change P.Accepts' K hK y at hy
        rcases hy with ⟨A, hAdeg, hAsat, hcons⟩
        have hinputA := P.inputConsistency_of_consistentWithInput'
          hK y A hcons
        have hBcode := (P.honest_field_tables_mem_fixed_codes_of_pos
          cBits hcBits hslack ht A hAdeg (hdegreeSmall A hAdeg) hAsat).2
        obtain ⟨π, hπ⟩ := sharedFieldCSPVerifier_accepts_of_children
          (X := X) (answerBits := answerBits) P hK hKpos hcard VA VB
          randA randB samplePoint inputPoint y A hAdeg hinputA hBcode x
        exact ⟨π, hπ⟩
      soundness := by
        intro x y hfar π
        have hfar' : ∀ z : Fin K → Bool, P.Accepts' K hK z →
            δ ≤ PCP.BenSassonSudan.relativeDistance y z := by
          intro z hz
          apply hfar z
          simpa [L] using hz
        have hDvanish : P.vanishingCarrier.card + P.fieldCarrier.card / 8 ≤ D :=
          le_rfl
        have hreject := sharedFieldCSPVerifier_rejectionProb_ge_aggregate
          (X := X) (t := t) (d := d) (K := K) (qA := qA) (qB := qB)
          (answerBits := answerBits) P hK hKpos VA VB
          randA randB samplePoint inputPoint hbalA hbalB hbalS hbalI
          x y π δ η D hfar' hinput haff hDvanish hdegree
        have hreject' : lower ≤ Probability.eventProb (fun r => ¬ W.accepts x y π r) := by
          simpa [W, lower] using hreject
        rw [Probability.eventProb_not_eq_one_sub] at hreject'
        change lower ≤ 1 - W.acceptanceProb x y π at hreject'
        change W.acceptanceProb x y π ≤ 1 - lower
        linarith }, ?_⟩
  -- By definition `V.toQueryVerifier` is `W = sharedFieldCSPVerifier ...`
  -- `= fieldCSPMixedQueryVerifier_withInputProbe ...`, so the target-aware statement applies.
  intro SI targetI hsome hnone hinTarget
  show PCP.BGHSV05.MixedLangInhabitedRel
      (fieldCSPMixedQueryVerifier_withInputProbe (X := X) (K := K) (answerBits := answerBits) P
        (fun _ r i => VA.query r i) (fun _ r i => VB.query r i)
        randA randB samplePoint (fun r => (samplePoint r : P.𝔽))
        (fun i r => ⟨P.neighborhood i (samplePoint r : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
        inputPoint (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
        (fun r => fullFieldInputCondition P hK (inputPoint r))
        (fun r => VA.accept r) (fun r => VB.accept r))
      SI targetI
  exact fieldCSPAcceptLocal_queryCompatible_nonemptyRel
    (X := X) (K := K) (RA := RA) (RB := RB) (S := P.fieldCarrier) (PA := PA) (PB := PB)
    (Rand := Rand) P hcard
    (fun _ r i => VA.query r i) (fun _ r i => VB.query r i)
    randA randB samplePoint (fun r => (samplePoint r : P.𝔽))
    (fun i r => ⟨P.neighborhood i (samplePoint r : P.𝔽), by simp [UniAlgCSP.fieldCarrier]⟩)
    inputPoint (fun r => fullFieldInputIndex P hK hKpos (inputPoint r))
    (fun r => fullFieldInputCondition P hK (inputPoint r))
    (fun r => VA.accept r) (fun r => VB.accept r)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VA
      (PCP.BenSassonSudan.reedSolomonCode_nonempty P.fieldCarrier (2 ^ P.h + 1)) R)
    (fun R => PCP.BenSassonSudan.PCPPVerifier.exists_accept VB
      (PCP.BenSassonSudan.vanishingReedSolomonCode_nonempty P.fieldCarrier P.vanishingCarrier
        (P.vanishingCarrier.card + P.fieldCarrier.card / 8)) R)
    (fun r => fullFieldInputCondition_satisfiable P hK hsome hnone (inputPoint r))
    SI targetI hinTarget

end FieldCSP

end
end
end PCP.BGHSV05
