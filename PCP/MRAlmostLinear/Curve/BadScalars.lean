import Codes.ReedMuller.Distance
import PCP.MRAlmostLinear.Curve.RandomAnchor

/-!
# Bad scalar bounds for curve aggregation in the Moshkovitz–Raz reader

In Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error probabilistically checkable proof of
almost-linear size*, once a curve is fixed, a curve-list candidate that is not the
restriction of any global candidate can agree with the global restriction list at only few
scalar parameters.  This file proves that union bound for univariate polynomials, with the
scalar parameter uniform over `K` minus a finite forbidden set.

## Main results

* `eventProb_subtype_preimage_le_card_div_card_subtype_mul`: conditioning a uniform sample on a
  subset inflates probabilities by at most the ratio of the cardinalities.
* `curvePairAgreement_notMem_prob_le_degree_div_card_sub_card`: Schwartz–Zippel for two
  distinct univariate polynomials of degree `≤ D` over the non-forbidden scalars.
* `badCurveCollision_prob_le_card_mul_degree_div_card_sub_card`: the union bound over all pairs
  of a curve list and a global restriction list.
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree
open DHK

noncomputable section

open scoped BigOperators
open Probability Codes.ReedMuller

namespace PpcptoCurveBadScalars

/--
Conditioning a uniform finite sample on a predicate `p` with nonempty support inflates the
probability of any event `E` by at most the factor `|Ω| / |{x // p x}|`.
-/
theorem eventProb_subtype_preimage_le_card_div_card_subtype_mul
    {Ω : Type*} [Fintype Ω]
    (p E : Ω → Prop) [DecidablePred p] [Fintype {x : Ω // p x}]
    (hΩ_pos : 0 < Fintype.card Ω)
    (hsub_pos : 0 < Fintype.card {x : Ω // p x}) :
    eventProb (fun x : {x : Ω // p x} => E x.1) ≤
      (Fintype.card Ω : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) *
        eventProb E := by
  classical
  let subRoot : Finset {x : Ω // p x} :=
    Finset.univ.filter fun x : {x : Ω // p x} => E x.1
  let fullRoot : Finset Ω := Finset.univ.filter E
  have hsub_event :
      eventProb (fun x : {x : Ω // p x} => E x.1) =
        (subRoot.card : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) := by
    rw [show (fun x : {x : Ω // p x} => E x.1) =
        (fun x : {x : Ω // p x} => x ∈ subRoot) by
          funext x
          simp [subRoot]]
    exact eventProb_mem_finset subRoot
  have hfull_event :
      eventProb E = (fullRoot.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [show E = (fun x : Ω => x ∈ fullRoot) by
          funext x
          simp [fullRoot]]
    exact eventProb_mem_finset fullRoot
  have hcard : subRoot.card ≤ fullRoot.card := by
    let toFull :
        {x : {x : Ω // p x} // x ∈ subRoot} →
          {x : Ω // x ∈ fullRoot} :=
      fun x => ⟨x.1.1, by
        have hx : E x.1.1 := by
          have hxmem :
              x.1 ∈ Finset.univ.filter (fun x : {x : Ω // p x} => E x.1) := by
            change x.1 ∈ subRoot
            exact x.2
          exact (Finset.mem_filter.mp hxmem).2
        simp [fullRoot, hx]⟩
    have hinj : Function.Injective toFull := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {x : Ω // x ∈ fullRoot} => z.1) hxy
    have hle := Fintype.card_le_of_injective toFull hinj
    simpa using hle
  have hcard_real : (subRoot.card : ℝ) ≤ fullRoot.card := by
    exact_mod_cast hcard
  have hsub_denom : (0 : ℝ) < Fintype.card {x : Ω // p x} := by
    exact_mod_cast hsub_pos
  have hΩ_denom : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hΩ_pos
  calc
    eventProb (fun x : {x : Ω // p x} => E x.1)
        = (subRoot.card : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) := hsub_event
    _ ≤ (fullRoot.card : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) := by
          exact div_le_div_of_nonneg_right hcard_real hsub_denom.le
    _ =
        (Fintype.card Ω : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) *
          ((fullRoot.card : ℝ) / (Fintype.card Ω : ℝ)) := by
          field_simp [hsub_denom.ne', hΩ_denom.ne']
    _ =
        (Fintype.card Ω : ℝ) / (Fintype.card {x : Ω // p x} : ℝ) *
          eventProb E := by
          rw [hfull_event]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The scalar parameters `x : Fin 1 → K` of a curve whose value `x 0` avoids the finite set
`forbidden`. -/
abbrev NonForcedScalar (forbidden : Finset K) : Type _ :=
  {x : Fin 1 → K // x 0 ∉ forbidden}

instance (forbidden : Finset K) : Fintype (NonForcedScalar (K := K) forbidden) :=
  inferInstance

omit [Field K] in
/-- The non-forced scalar parameter type has cardinality `|K| - |forbidden|`. -/
theorem card_nonForcedScalar (forbidden : Finset K) :
    Fintype.card (NonForcedScalar (K := K) forbidden) =
      Fintype.card K - forbidden.card := by
  classical
  let e : NonForcedScalar (K := K) forbidden ≃ {x : K // x ∉ forbidden} :=
  {
    toFun x := ⟨x.1 0, x.2⟩
    invFun x := ⟨fun _ : Fin 1 => x.1, x.2⟩
    left_inv x := by
      apply Subtype.ext
      funext i
      fin_cases i
      rfl
    right_inv x := by
      rfl
  }
  calc
    Fintype.card (NonForcedScalar (K := K) forbidden)
        = Fintype.card {x : K // x ∉ forbidden} := Fintype.card_congr e
    _ = (forbiddenᶜ).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext x
          simp [Finset.mem_compl]
    _ = Fintype.card K - forbidden.card := Finset.card_compl forbidden

/--
Schwartz–Zippel over the non-forbidden scalars: two distinct univariate polynomials of total
degree at most `D` agree at a uniform scalar outside `forbidden` with probability at most
`D / (|K| - |forbidden|)`, provided `|forbidden| < |K|`.
-/
theorem curvePairAgreement_notMem_prob_le_degree_div_card_sub_card
    (forbidden : Finset K) {D : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (P Q : MvPolynomial (Fin 1) K)
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ D) (hQdeg : Q.totalDegree ≤ D) :
    eventProb (fun x : NonForcedScalar (K := K) forbidden =>
      MvPolynomial.eval x.1 P = MvPolynomial.eval x.1 Q) ≤
      (D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
  classical
  have hsub_pos :
      0 < Fintype.card (NonForcedScalar (K := K) forbidden) := by
    rw [card_nonForcedScalar]
    exact Nat.sub_pos_of_lt hforbidden
  have hfull_pos : 0 < Fintype.card (Fin 1 → K) := Fintype.card_pos
  have hconditioned :=
    eventProb_subtype_preimage_le_card_div_card_subtype_mul
      (Ω := Fin 1 → K)
      (p := fun x : Fin 1 → K => x 0 ∉ forbidden)
      (E := fun x : Fin 1 → K => MvPolynomial.eval x P = MvPolynomial.eval x Q)
      hfull_pos hsub_pos
  have hdist :
      eventProb (fun x : Fin 1 → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
        (D : ℝ) / (Fintype.card K : ℝ) :=
    distance_eventProb_le
      (K := K) (n := 1) (d := D) (P := P) (Q := Q) hne hPdeg hQdeg
  have hratio_nonneg :
      0 ≤
        (Fintype.card (Fin 1 → K) : ℝ) /
          (Fintype.card (NonForcedScalar (K := K) forbidden) : ℝ) := by
    positivity
  have hle := hconditioned.trans
    (mul_le_mul_of_nonneg_left hdist hratio_nonneg)
  have hsub_real :
      (Fintype.card (NonForcedScalar (K := K) forbidden) : ℝ) =
        ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
    rw [card_nonForcedScalar]
  have hcard_fun :
      (Fintype.card (Fin 1 → K) : ℝ) = (Fintype.card K : ℝ) := by
    simp
  have hK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hsub_den_pos :
      (0 : ℝ) < ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hforbidden
  calc
    eventProb (fun x : NonForcedScalar (K := K) forbidden =>
      MvPolynomial.eval x.1 P = MvPolynomial.eval x.1 Q)
        ≤
          (Fintype.card (Fin 1 → K) : ℝ) /
              (Fintype.card (NonForcedScalar (K := K) forbidden) : ℝ) *
            ((D : ℝ) / (Fintype.card K : ℝ)) := hle
    _ =
        (D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
          rw [hcard_fun, hsub_real]
          field_simp [hK_pos.ne', hsub_den_pos.ne']

/--
For finite lists of univariate polynomials of degree at most `D`, the probability that a uniform
non-forbidden scalar is a point where some curve candidate `C` agrees with a different global
restriction `R` is at most `|curveCandidates| · |globalRestrictions| · D / (|K| - |forbidden|)`.

This is the union bound over the bad curve candidates against the global restriction list in
Lemma 7.3 of the paper.
-/
theorem badCurveCollision_prob_le_card_mul_degree_div_card_sub_card
    (forbidden : Finset K) {D : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (curveCandidates globalRestrictions : Finset (MvPolynomial (Fin 1) K))
    (hcurveDeg :
      ∀ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates → C.totalDegree ≤ D)
    (hglobalDeg :
      ∀ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions → R.totalDegree ≤ D) :
    eventProb (fun x : NonForcedScalar (K := K) forbidden =>
      ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
        ∃ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions ∧
          C ≠ R ∧ MvPolynomial.eval x.1 C = MvPolynomial.eval x.1 R) ≤
      ((curveCandidates.card * globalRestrictions.card : ℕ) : ℝ) *
        ((D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
  classical
  let Pair : Type _ := curveCandidates × globalRestrictions
  let pairEvent : Pair → NonForcedScalar (K := K) forbidden → Prop :=
    fun pair x =>
      pair.1.1 ≠ pair.2.1 ∧
        MvPolynomial.eval x.1 pair.1.1 = MvPolynomial.eval x.1 pair.2.1
  have hsubset :
      ∀ x : NonForcedScalar (K := K) forbidden,
        (∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
          ∃ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions ∧
            C ≠ R ∧ MvPolynomial.eval x.1 C = MvPolynomial.eval x.1 R) →
          ∃ pair : Pair, pairEvent pair x := by
    intro x hx
    rcases hx with ⟨C, hC, R, hR, hne, heq⟩
    exact ⟨(⟨C, hC⟩, ⟨R, hR⟩), hne, heq⟩
  have hunion := eventProb_exists_le_sum pairEvent
  have hmono := eventProb_mono hsubset
  let μ : ℝ := (D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)
  have hμ_nonneg : 0 ≤ μ := by
    dsimp [μ]
    positivity
  have hpair :
      ∀ pair : Pair, eventProb (pairEvent pair) ≤ μ := by
    intro pair
    by_cases hne : pair.1.1 ≠ pair.2.1
    · have hpair_bound :=
        curvePairAgreement_notMem_prob_le_degree_div_card_sub_card
          (K := K) forbidden hforbidden pair.1.1 pair.2.1 hne
          (hcurveDeg pair.1.1 pair.1.2)
          (hglobalDeg pair.2.1 pair.2.2)
      exact (eventProb_mono (fun x hx => hx.2)).trans hpair_bound
    · have hfalse : pairEvent pair = fun _ : NonForcedScalar (K := K) forbidden => False := by
        funext x
        apply propext
        constructor
        · intro hx
          exact hne hx.1
        · intro h
          exact False.elim h
      rw [hfalse, eventProb_false]
      exact hμ_nonneg
  calc
    eventProb (fun x : NonForcedScalar (K := K) forbidden =>
      ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
        ∃ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions ∧
          C ≠ R ∧ MvPolynomial.eval x.1 C = MvPolynomial.eval x.1 R)
        ≤ eventProb (fun x : NonForcedScalar (K := K) forbidden =>
            ∃ pair : Pair, pairEvent pair x) := hmono
    _ ≤ ∑ pair : Pair, eventProb (pairEvent pair) := hunion
    _ ≤ ∑ _pair : Pair, μ := by
          exact Finset.sum_le_sum fun pair _ => hpair pair
    _ =
        ((curveCandidates.card * globalRestrictions.card : ℕ) : ℝ) *
          ((D : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
          simp [Pair, μ, Fintype.card_prod, nsmul_eq_mul, mul_comm]

end PpcptoCurveBadScalars

end

end
end PCP.MRAlmostLinear
