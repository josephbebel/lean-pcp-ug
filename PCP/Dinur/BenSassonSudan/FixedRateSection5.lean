import PCP.BenSassonSudan.Coloring.CSP
import PCP.BenSassonSudan.Section5

/-!
# Section 5 of Ben-Sasson–Sudan with fixed-rate Reed–Solomon tests

This file proves the soundness step of Section 5 of Ben-Sasson–Sudan (*Simple PCPs with
poly-log rate and query complexity*) for the de Bruijn coloring CSP `deBruijnColoringCSP`,
with Reed–Solomon degree cutoffs `|F|/8` (for the assignment `A`) and `|H| + |F|/8` (for the
constraint polynomial `B`, vanishing on `H`). For this CSP, a polynomial whose constraint
polynomial vanishes on `H` already yields a legal coloring, whatever its degree
(`deBruijnColoringCSP_accepts_of_vanishing`); this is what allows these cutoffs. The
far/far/close case analysis of the paper then gives rejection probability at least `1/2`
(`deBruijnColoringCSP_half_le_reject_fixedRate`); in the close case the acceptance probability
is at most `11/100 + 1/100 + 3/8 = 99/200`. Completeness for honest oracles at both cutoffs is
`UnivariateAlgebraicCSP.satisfies_fixedRate_codewords`.

The soundness theorem takes the rejection bounds of the two Reed–Solomon tests as hypotheses;
`deBruijnColoringCSP_section5Joined_correct` derives them from the soundness of the two
Reed–Solomon verifiers.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section
open scoped BigOperators
variable {s k : ℕ} {S q : Polynomial (ZMod 2)}
  [NeZero k] [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
  [Fintype (AdjoinRoot q)]

/-- For the de Bruijn coloring CSP, if the constraint polynomial of `A` vanishes on `H`, the
CSP accepts (it has a legal coloring); no degree bound on `A` is needed. -/
theorem _root_.PCP.BenSassonSudan.deBruijnColoringCSP_accepts_of_vanishing
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop)
    (A : Polynomial (AdjoinRoot q)) :
    let P := deBruijnColoringCSP (s := s) (k := k) S q allowed
    (∀ x ∈ P.H, MvPolynomial.eval (P.evalArgs A x) P.C = 0) → P.Accepts := by
  intro P hvanish
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  apply (deBruijnColoringCSP_accepts_iff hprimitive hs hq hqdeg allowed).2
  apply exists_coloring_of_vertexColoringPolynomial
    (coloringEmbed (s := s) (k := k) S q)
    (coloringTranslate (s := s) (k := k) q)
    (deBruijnColoringSelectorZero S) (deBruijnColoringSelectorOne S)
    (deBruijnAffineMaps (s := s) (k := k) S q)
    (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true)
    allowed (booleanColorSet q)
    (coloringEmbed_injective hprimitive hs hq hqdeg)
    (deBruijnColoring_translate_disjoint hprimitive hs hq hqdeg)
    (coloringEmbed_affine_zero (q := q) hprimitive hs)
    (coloringEmbed_affine_one (q := q) hprimitive hs) A
  intro x hx
  have h := hvanish x hx
  rw [deBruijnColoringCSP_evalArgs] at h
  exact h

/-- **Section 5 soundness with fixed-rate cutoffs.** Suppose the CSP does not accept, the ten
affine maps have nonzero slope, `|H|/|F| ≤ 1/100`, the point sampler `point` does not increase
the probability of any event, and the two tests `testA`, `testB` reject with probability at
least `1/2` whenever `pA` is `1/100`-far from degree-`|F|/8` polynomials, respectively `pB` is
`1/100`-far from degree-`(|H|+|F|/8)` polynomials vanishing on `H`. Then the combined test
(`testA`, `testB` and the Section 5 consistency check at `point r`) rejects with probability at
least `1/2`. -/
theorem _root_.PCP.BenSassonSudan.deBruijnColoringCSP_half_le_reject_fixedRate
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k + 1 < q.natDegree)
    (allowed : DeBruijnColoringVertex s k → (Fin 3 → AdjoinRoot q) → Prop) :
    let P := deBruijnColoringCSP (s := s) (k := k) S q allowed
    ∀ {Rand : Type*} [Fintype Rand] [Nonempty Rand]
      (pA pB : P.F → P.F) (testA testB : Rand → Prop) (point : Rand → P.F),
      (∀ i : Fin 10, (P.affine i).slope ≠ 0) →
      (P.H.card : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 100 →
      (∀ E : P.F → Prop,
        Probability.eventProb (fun r => E (point r)) ≤ Probability.eventProb E) →
      ¬ P.Accepts →
      ((¬ ∃ A : Polynomial P.F, A.natDegree ≤ Fintype.card P.F / 8 ∧
          relativeDistance pA (fun x => A.eval x) ≤ 1 / 100) →
        (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testA r)) →
      ((¬ ∃ B : Polynomial P.F, B.natDegree ≤ P.H.card + Fintype.card P.F / 8 ∧
          (∀ x ∈ P.H, B.eval x = 0) ∧
          relativeDistance pB (fun x => B.eval x) ≤ 1 / 100) →
        (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testB r)) →
      (1 : ℝ) / 2 ≤ Probability.eventProb (fun r =>
        ¬ (testA r ∧ testB r ∧ P.section5Consistency pA pB (point r))) := by
  intro P Rand _ _ pA pB testA testB point haff hcard hpoint hunsat hA hB
  classical
  by_cases hAfar : ¬ ∃ A : Polynomial P.F, A.natDegree ≤ Fintype.card P.F / 8 ∧
      relativeDistance pA (fun x => A.eval x) ≤ 1 / 100
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inl (hA hAfar))
  by_cases hBfar : ¬ ∃ B : Polynomial P.F,
      B.natDegree ≤ P.H.card + Fintype.card P.F / 8 ∧
      (∀ x ∈ P.H, B.eval x = 0) ∧ relativeDistance pB (fun x => B.eval x) ≤ 1 / 100
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inl (hB hBfar)))
  obtain ⟨A, hAdeg, hAclose⟩ := not_not.mp hAfar
  obtain ⟨B, hBdeg, hBvanish, hBclose⟩ := not_not.mp hBfar
  have hneq : B ≠ P.constraintPolynomial A := by
    intro heq
    apply hunsat
    apply deBruijnColoringCSP_accepts_of_vanishing hprimitive hs hq hqdeg allowed A
    intro x hx
    rw [← P.eval_constraintPolynomial A x, ← heq]
    exact hBvanish x hx
  let M := Fintype.card P.F
  let D := P.H.card + 3 * (M / 8)
  have hCdeg : (P.constraintPolynomial A).natDegree ≤ D :=
    (P.natDegree_constraintPolynomial_le A).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hAdeg) _)
  have hBdeg' : B.natDegree ≤ D := by dsimp [D, M]; omega
  have hM : (0 : ℝ) < M := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card P.F)
  have hdiv : ((M / 8 : ℕ) : ℝ) * 8 ≤ M := by
    exact_mod_cast Nat.div_mul_le_self M 8
  have hH : (P.H.card : ℝ) ≤ (1 / 100 : ℝ) * M :=
    (div_le_iff₀ hM).mp hcard
  have hD : (D : ℝ) / M ≤ (1 / 100 : ℝ) + 3 / 8 := by
    apply (div_le_iff₀ hM).2
    dsimp [D]
    push_cast
    nlinarith
  have hsmall : ((10 + 1 : ℕ) : ℝ) * (1 / 100) +
      (D : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 2 := by
    change (11 : ℝ) * (1 / 100) + (D : ℝ) / M ≤ 1 / 2
    linarith
  have hthird := P.half_le_eventProb_not_section5Consistency A B pA pB (1 / 100) D
    hAclose hBclose haff hBdeg' hCdeg hneq hsmall
  refine le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inr ?_))
  have hcons := hpoint (P.section5Consistency pA pB)
  have hfield := Probability.eventProb_not_eq_one_sub
    (fun x : P.F => P.section5Consistency pA pB x)
  rw [Probability.eventProb_not_eq_one_sub]
  linarith

/-- **Completeness at the fixed-rate cutoffs.** If `A` satisfies the CSP, `|F| ≥ 8` and
`100 |H| ≤ |F|`, then the table of `A` lies in the Reed–Solomon code of degree `< |F|/8` and the
table of its constraint polynomial lies in the code of degree `< |H| + |F|/8` vanishing on `H`. -/
theorem _root_.PCP.BenSassonSudan.UnivariateAlgebraicCSP.satisfies_fixedRate_codewords
    (P : UnivariateAlgebraicCSP 10) (A : Polynomial P.F) (hA : P.Satisfies A)
    (hM : 8 ≤ Fintype.card P.F) (hH : 100 * P.H.card ≤ Fintype.card P.F) :
    evaluationTable Finset.univ A ∈
        reedSolomonCode Finset.univ (Fintype.card P.F / 8) ∧
      evaluationTable Finset.univ (P.constraintPolynomial A) ∈
        vanishingReedSolomonCode Finset.univ P.H (P.H.card + Fintype.card P.F / 8) := by
  have hcutA : P.H.card < Fintype.card P.F / 8 := by omega
  have hcutB : 4 * P.H.card < P.H.card + Fintype.card P.F / 8 := by omega
  constructor
  · refine ⟨A, ?_, rfl⟩
    apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
    exact_mod_cast hA.1.trans_lt hcutA
  · refine ⟨P.constraintPolynomial A, ?_, ?_, rfl⟩
    · apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
      exact_mod_cast (P.natDegree_constraintPolynomial_le_four_mul_card A hA.1).trans_lt hcutB
    · intro x hx
      exact P.constraintPolynomial_eval_eq_zero_of_satisfies A x hx hA

end
end
end PCP.Dinur

