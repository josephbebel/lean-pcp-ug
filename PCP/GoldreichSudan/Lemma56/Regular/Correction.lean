import PCP.GoldreichSudan.Lemma56.Construction
import PCP.Polynomial.SchwartzZippelGrid

namespace PCP.GoldreichSudan
section

open Probability

noncomputable section

/-!
# Goldreich–Sudan Lemma 5.6: curve correction for the regular verifier

Curve-correction bounds for the ALMSS (Arora–Lund–Motwani–Sudan–Szegedy) inner verifier of
Lemma 5.6 when the random tape is the regular one, `AlmssRegularVerifierRandomness`, whose fresh
curve parameter is sampled from a finite subset of the field avoiding the forced interpolation
scalars. The file proves a Schwartz–Zippel bound for one-variable polynomials sampled from a
finite subset, the resulting curve-correction error bound, and the event decomposition of
condition (2) of the verifier.
-/

/-- Schwartz–Zippel in one variable on a finite subset: a nonzero polynomial `p` vanishes at a
uniform point of `S` with probability at most `p.natDegree / S.card`. -/
theorem finiteSubset_polynomial_zero_eventProb_le_natDegree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset K} (hS : S.Nonempty) (p : Polynomial K) (hp : p ≠ 0) :
    Probability.eventProb (fun t : S => Polynomial.eval (t : K) p = 0) ≤
      (p.natDegree : ℝ) / (S.card : ℝ) := by
  let P : MvPolynomial (Fin 1) K := Polynomial.toMvPolynomial (0 : Fin 1) p
  have hP : P ≠ 0 := by
    intro h
    apply hp
    apply (Polynomial.toMvPolynomial_injective (0 : Fin 1))
    simpa [P] using h
  have hbound := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card_grid
    (n := 1) S hS P hP
  have hdegree : P.totalDegree ≤ p.natDegree := by
    dsimp [P]
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, map_pow]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    calc
      (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 1) ^ i).totalDegree ≤
          (MvPolynomial.C (p.coeff i)).totalDegree +
            (MvPolynomial.X (0 : Fin 1) ^ i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = i := by simp
      _ ≤ p.natDegree := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hdegreeR : (P.totalDegree : ℝ) ≤ (p.natDegree : ℝ) := by
    exact_mod_cast hdegree
  have hbound' :
      Probability.eventProb (fun x : Fin 1 → S =>
        MvPolynomial.eval (fun i => (x i : K)) P = 0) ≤
        (p.natDegree : ℝ) / (S.card : ℝ) := by
    exact hbound.trans (div_le_div_of_nonneg_right hdegreeR (by positivity))
  have hequiv :
      Probability.eventProb (fun t : S => Polynomial.eval (t : K) p = 0) =
        Probability.eventProb (fun x : Fin 1 → S =>
          MvPolynomial.eval (fun i => (x i : K)) P = 0) := by
    apply Probability.eventProb_equiv (Equiv.funUnique (Fin 1) S).symm
    intro t
    simp [P]
  rw [hequiv]
  exact hbound'

/-- Schwartz–Zippel in one variable on a finite subset: two distinct polynomials of total degree at
most `d` agree at a uniform point of `S` with probability at most `d / S.card`. -/
theorem finiteSubset_mvPolynomial_agree_eventProb_le_degree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset K} (hS : S.Nonempty) {d : ℕ}
    (p q : MvPolynomial (Fin 1) K) (hpq : p ≠ q)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin 1 → S =>
      MvPolynomial.eval (fun i => (x i : K)) p =
        MvPolynomial.eval (fun i => (x i : K)) q) ≤
      (d : ℝ) / (S.card : ℝ) := by
  exact PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid S hS p q hpq hp hq

/-- The same agreement bound for a uniform point of a finite type `T` injected into the field:
the probability is at most `d / |T|`. -/
theorem finiteType_mvPolynomial_agree_eventProb_le_degree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {T : Type*} [Fintype T] [Nonempty T]
    (ι : T → K) (hι : Function.Injective ι) {d : ℕ}
    (p q : MvPolynomial (Fin 1) K) (hpq : p ≠ q)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin 1 → T =>
      MvPolynomial.eval (fun i => ι (x i)) p =
        MvPolynomial.eval (fun i => ι (x i)) q) ≤
      (d : ℝ) / (Fintype.card T : ℝ) := by
  let S : Finset K := Finset.univ.image ι
  have hS : S.Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact ⟨ι t, by simp [S]⟩
  let f : T → S := fun t => ⟨ι t, by simp [S]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply hι
      exact congrArg Subtype.val hab
    · intro y
      have hy : (y : K) ∈ Finset.univ.image ι := by simpa [S] using y.property
      rcases Finset.mem_image.mp hy with ⟨t, -, ht⟩
      refine ⟨t, ?_⟩
      apply Subtype.ext
      exact ht
  let e : T ≃ S := Equiv.ofBijective f hf
  have hcard : S.card = Fintype.card T := by
    have := Fintype.card_congr e
    simpa [Fintype.card_coe] using this.symm
  have hsub := finiteSubset_mvPolynomial_agree_eventProb_le_degree_div_card
    hS p q hpq hp hq
  have htransport :
      Probability.eventProb (fun x : Fin 1 → T =>
        MvPolynomial.eval (fun i => ι (x i)) p =
          MvPolynomial.eval (fun i => ι (x i)) q) =
        Probability.eventProb (fun x : Fin 1 → S =>
          MvPolynomial.eval (fun i => (x i : K)) p =
            MvPolynomial.eval (fun i => (x i : K)) q) := by
    apply Probability.eventProb_equiv (Equiv.piCongrRight (fun _ => e))
    intro x
    rfl
  calc
    Probability.eventProb (fun x : Fin 1 → T =>
        MvPolynomial.eval (fun i => ι (x i)) p =
          MvPolynomial.eval (fun i => ι (x i)) q) =
        Probability.eventProb (fun x : Fin 1 → S =>
          MvPolynomial.eval (fun i => (x i : K)) p =
            MvPolynomial.eval (fun i => (x i : K)) q) := htransport
    _ ≤ (d : ℝ) / (S.card : ℝ) := hsub
    _ = (d : ℝ) / (Fintype.card T : ℝ) := by rw [hcard]

/-- The agreement bound for a uniformly sampled fresh curve parameter (one avoiding the forced
interpolation scalars): the probability is at most `d / |AlmssFreshCurveParameter scalar|`. -/
theorem almssFreshCurveParameter_mvPolynomial_agree_eventProb_le_degree_div_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    {d : ℕ} (P Q : MvPolynomial (Fin 1) K) (hPQ : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    letI : Nonempty (AlmssFreshCurveParameter scalar) :=
      almssFreshCurveParameter_nonempty scalar hfresh
    Probability.eventProb (fun t : Fin 1 → AlmssFreshCurveParameter scalar =>
      MvPolynomial.eval (fun i => (t i : K)) P =
        MvPolynomial.eval (fun i => (t i : K)) Q) ≤
      (d : ℝ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  exact finiteType_mvPolynomial_agree_eventProb_le_degree_div_card
    (fun t : AlmssFreshCurveParameter scalar => (t : K)) Subtype.val_injective
    P Q hPQ hP hQ

theorem almssFreshCurveParameter_card_eq_forbidden_filter
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssFreshCurveParameter scalar) =
      (Finset.univ.filter
        (fun t : K => ∀ n : AlmssBatchNode p h m, t ≠ scalar (.inl n))).card := by
  rw [Fintype.card_subtype]

/-- The curve-correction bound for the regular verifier. The first coordinate is sampled from an
arbitrary nonempty finite subset `S`, so the collision term is charged against `S.card`. The event
bounded keeps the self-correction line check, the line/curve check and the forced-node
disagreement. -/
theorem regularFiniteSubset_curveCorr_wrongOutput_prob_le_indexed
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset F} (hS : S.Nonempty)
    (A : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (P : MvPolynomial (Fin m) F)
    (hB : ∀ ab, (B ab).natDegree ≤ d) (hP : P.totalDegree ≤ d)
    (nodes : Finset ι) (coord : ι → F)
    (hcoord : Set.InjOn coord nodes)
    (points : ι → Fin m → F)
    (Q : MvPolynomial (Fin 1) F)
    (hQ : Q.totalDegree ≤ q)
    (hdegree : d * (nodes.card - 1) ≤ q)
    (bad : ι → Prop)
    (hbad : ∀ i ∈ nodes, bad i →
      MvPolynomial.eval (fun _ : Fin 1 => coord i) Q ≠
        MvPolynomial.eval (points i) P) :
    Probability.eventProb (fun rand : (Fin 1 → S) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes coord points (rand.1 0 : F)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
            (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : ι, i ∈ nodes ∧ bad i) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) +
        (q : ℕ) / (S.card : ℝ) := by
  classical
  rcases hS with ⟨s, hs⟩
  letI : Nonempty S := ⟨⟨s, hs⟩⟩
  let curve : F → (Fin m → F) :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord points
  let Pcurve : MvPolynomial (Fin 1) F :=
    PCP.MRAlmostLinear.ppcptoCurveRestriction nodes coord points P
  let WrongNodes : Prop :=
    ∃ i : ι, i ∈ nodes ∧ bad i
  let SelfBad : ((Fin 1 → S) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    (B (curve (rand.1 0 : F), rand.2.1)).eval (rand.2.2 : F) =
        A (fun i => curve (rand.1 0 : F) i + (rand.2.2 : F) * rand.2.1 i) ∧
      (B (curve (rand.1 0 : F), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0 : F)) P
  let Collision : ((Fin 1 → S) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    Q ≠ Pcurve ∧
      MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
        MvPolynomial.eval (fun i => (rand.1 i : F)) Pcurve
  have hPcurveDegree : Pcurve.totalDegree ≤ d * (nodes.card - 1) := by
    calc
      Pcurve.totalDegree ≤ P.totalDegree * (nodes.card - 1) :=
        PCP.MRAlmostLinear.ppcptoCurveRestriction_totalDegree_le nodes coord points hcoord P
      _ ≤ d * (nodes.card - 1) :=
        Nat.mul_le_mul_right (nodes.card - 1) hP
  have hPcurveDegree' : Pcurve.totalDegree ≤ q :=
    hPcurveDegree.trans hdegree
  have hwrongNe : WrongNodes → Q ≠ Pcurve := by
    rintro ⟨i, hi, hbi⟩ hQP
    apply hbad i hi hbi
    calc
      MvPolynomial.eval (fun _ : Fin 1 => coord i) Q =
          MvPolynomial.eval (fun _ : Fin 1 => coord i) Pcurve := by rw [hQP]
      _ = MvPolynomial.eval (points i) P :=
        PCP.MRAlmostLinear.eval_ppcptoCurveRestriction_node nodes coord points hcoord hi P
  have hrestrictionEval : ∀ t : Fin 1 → S,
      MvPolynomial.eval (fun i => (t i : F)) Pcurve =
        MvPolynomial.eval (curve (t 0 : F)) P := by
    intro t
    have ht : (fun _ : Fin 1 => (t 0 : F)) = (fun i => (t i : F)) := by
      funext i
      fin_cases i
      rfl
    rw [← ht]
    exact PCP.MRAlmostLinear.eval_ppcptoCurveRestriction nodes coord points P (t 0 : F)
  have hcover : ∀ rand : (Fin 1 → S) × ((Fin m → F) × Fˣ),
      ((B (curve (rand.1 0 : F), rand.2.1)).eval (rand.2.2 : F) =
          A (fun i => curve (rand.1 0 : F) i + (rand.2.2 : F) * rand.2.1 i) ∧
        MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
          (B (curve (rand.1 0 : F), rand.2.1)).eval 0 ∧
        WrongNodes) →
      SelfBad rand ∨ Collision rand := by
    intro rand hrand
    by_cases hself : (B (curve (rand.1 0 : F), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0 : F)) P
    · exact Or.inl ⟨hrand.1, hself⟩
    · right
      refine ⟨hwrongNe hrand.2.2, ?_⟩
      calc
        MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
            (B (curve (rand.1 0 : F), rand.2.1)).eval 0 := hrand.2.1
        _ = MvPolynomial.eval (curve (rand.1 0 : F)) P := not_ne_iff.mp hself
        _ = MvPolynomial.eval (fun i => (rand.1 i : F)) Pcurve :=
          (hrestrictionEval rand.1).symm
  have hselfProb :
      Probability.eventProb SelfBad ≤
        PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro t
    simpa only [SelfBad] using
      (almssPolySelfCorr_wrongOutput_prob_le A
        (fun b => B (curve (t 0 : F), b)) P
        (fun b => hB (curve (t 0 : F), b)) hP (curve (t 0 : F)))
  have hcollisionProb :
      Probability.eventProb Collision ≤ (q : ℕ) / (S.card : ℝ) := by
    apply eventProb_prod_le_of_left_fiber_bound
    intro inner
    by_cases hne : Q ≠ Pcurve
    · have hdist := finiteSubset_mvPolynomial_agree_eventProb_le_degree_div_card
        ⟨s, hs⟩ Q Pcurve hne hQ hPcurveDegree'
      have hevent : (fun t : Fin 1 → S => Collision (t, inner)) = fun t =>
          MvPolynomial.eval (fun i => (t i : F)) Q =
            MvPolynomial.eval (fun i => (t i : F)) Pcurve := by
        funext t
        apply propext
        exact and_iff_right hne
      rw [hevent]
      exact hdist
    · calc
        eventProb (fun t : Fin 1 → S => Collision (t, inner)) ≤
            eventProb (fun _t : Fin 1 → S => False) := by
          apply eventProb_mono
          intro t ht
          exact hne ht.1
        _ = 0 := by simp
        _ ≤ (q : ℕ) / (S.card : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    eventProb (fun rand : (Fin 1 → S) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes coord points (rand.1 0 : F)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
            (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : ι, i ∈ nodes ∧ bad i)
        ≤ eventProb (fun rand => SelfBad rand ∨ Collision rand) := by
          apply eventProb_mono
          intro rand hrand
          exact hcover rand (by simpa [curve, WrongNodes] using hrand)
    _ ≤ eventProb SelfBad + eventProb Collision := eventProb_or_le _ _
    _ ≤ (PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) +
        (q : ℕ) / (S.card : ℝ) := by gcongr

/-- The finite-type form of the regular curve-correction bound.  An injective sampled carrier is
reindexed onto its image in the field, retaining the complete self-correction, line/curve, and
forced-node event. -/
theorem regularFiniteType_curveCorr_wrongOutput_prob_le_indexed
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d q : ℕ} {iota : Type*} [Fintype iota] [DecidableEq iota]
    {T : Type*} [Fintype T] [Nonempty T]
    (sample : T → F) (hsample : Function.Injective sample)
    (A : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (P : MvPolynomial (Fin m) F)
    (hB : ∀ ab, (B ab).natDegree ≤ d) (hP : P.totalDegree ≤ d)
    (nodes : Finset iota) (coord : iota → F)
    (hcoord : Set.InjOn coord nodes)
    (points : iota → Fin m → F)
    (Q : MvPolynomial (Fin 1) F)
    (hQ : Q.totalDegree ≤ q)
    (hdegree : d * (nodes.card - 1) ≤ q)
    (bad : iota → Prop)
    (hbad : ∀ i ∈ nodes, bad i →
      MvPolynomial.eval (fun _ : Fin 1 => coord i) Q ≠
        MvPolynomial.eval (points i) P) :
    Probability.eventProb (fun rand : (Fin 1 → T) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes coord points (sample (rand.1 0))
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval (fun i => sample (rand.1 i)) Q =
            (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : iota, i ∈ nodes ∧ bad i) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) +
        (q : ℕ) / (Fintype.card T : ℝ) := by
  classical
  let S : Finset F := Finset.univ.image sample
  have hS : S.Nonempty := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    exact ⟨sample t, by simp [S]⟩
  let f : T → S := fun t => ⟨sample t, by simp [S]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply hsample
      exact congrArg Subtype.val hab
    · intro y
      have hy : (y : F) ∈ Finset.univ.image sample := by simpa [S] using y.property
      rcases Finset.mem_image.mp hy with ⟨t, -, ht⟩
      refine ⟨t, ?_⟩
      apply Subtype.ext
      exact ht
  let e : T ≃ S := Equiv.ofBijective f hf
  have hcard : S.card = Fintype.card T := by
    have h := Fintype.card_congr e
    simpa [Fintype.card_coe] using h.symm
  have hsub := regularFiniteSubset_curveCorr_wrongOutput_prob_le_indexed
    hS A B P hB hP nodes coord hcoord points Q hQ hdegree bad hbad
  have htransport :
      Probability.eventProb (fun rand : (Fin 1 → T) × ((Fin m → F) × Fˣ) =>
          let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
            nodes coord points (sample (rand.1 0))
          (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
              A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
            MvPolynomial.eval (fun i => sample (rand.1 i)) Q =
              (B (curvePoint, rand.2.1)).eval 0 ∧
            ∃ i : iota, i ∈ nodes ∧ bad i) =
        Probability.eventProb (fun rand : (Fin 1 → S) × ((Fin m → F) × Fˣ) =>
          let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
            nodes coord points (rand.1 0 : F)
          (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
              A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
            MvPolynomial.eval (fun i => (rand.1 i : F)) Q =
              (B (curvePoint, rand.2.1)).eval 0 ∧
            ∃ i : iota, i ∈ nodes ∧ bad i) := by
    apply Probability.eventProb_equiv
      ((Equiv.piCongrRight (fun _ : Fin 1 => e)).prodCongr (Equiv.refl _))
    intro rand
    simp [e, f]
  rw [htransport]
  exact hsub.trans_eq (by rw [hcard])

/-- The event decomposition of condition (2) for the regular verifier, with no probability
estimate. Following the paper's order, the accepted condition-(2) sum is compared first with the
decoded point/line and line/curve checks, and only then with the forced-node correction event for
the fresh curve parameter. -/
theorem regularConditionTwo_event_decomposition
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (R : AlmssRegularVerifierRandomness K p h m scalar) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
    let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
      almssDecodedLineOracle (hh := hh) b Xold
    let curveOf : AlmssRegularVerifierRandomness K p h m scalar → AlmssCurve K h m := fun R =>
      almssAnchoredBatchCurve
        (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
        nodesTwo nodesFirst nodesRestrict R.batch.1 scalar R.anchorPoint
    let Q : AlmssRegularVerifierRandomness K p h m scalar →
        MvPolynomial (Fin 1) K := fun R =>
      Polynomial.toMvPolynomial (0 : Fin 1)
        (almssDecodedCurveOracle b Xold (curveOf R))
    let alpha := almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst
    let point := curveEval (curveOf R) (R.curveParameter : K)
    let lineBad :=
        (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
          f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
    let curveBad :=
        (B (point, R.lineDirection)).eval 0 ≠
          (almssDecodedCurveOracle b Xold (curveOf R)).eval (R.curveParameter : K)
    let correctionGood :=
        (B (point, R.lineDirection)).eval (R.lineParameter : K) =
            f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
          MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K)) (Q R) =
            (B (point, R.lineDirection)).eval 0 ∧
          ∃ n : AlmssBatchNode p h m,
            MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q R) ≠
              MvPolynomial.eval
                (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                  (fun j => (blockTag j : K)) (fun j => (enum j : K))
                  nodesTwo nodesFirst nodesRestrict R.batch.1 n) P
    ((∑ j : Fin (mPrime m + 3),
        PCP.ABSSW.weightedBarycentricCoefficient alpha j *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P) ≠ 0) →
      (¬ (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X) ∨ lineBad ∨ curveBad ∨ correctionGood := by
  classical
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f : (Fin (mPrime m + 1) → K) → K := almssDecodedPointOracle hh b Xold
  let B : ((Fin (mPrime m + 1) → K) × (Fin (mPrime m + 1) → K)) → Polynomial K :=
    almssDecodedLineOracle (hh := hh) b Xold
  let curveOf : AlmssRegularVerifierRandomness K p h m scalar → AlmssCurve K h m := fun R =>
    almssAnchoredBatchCurve
      (fun j => (levelTag j : K)) (fun j => (blockTag j : K)) (fun j => (enum j : K))
      nodesTwo nodesFirst nodesRestrict R.batch.1 scalar R.anchorPoint
  let Q : AlmssRegularVerifierRandomness K p h m scalar →
      MvPolynomial (Fin 1) K := fun R =>
    Polynomial.toMvPolynomial (0 : Fin 1)
      (almssDecodedCurveOracle b Xold (curveOf R))
  dsimp
  let point := curveEval (curveOf R) (R.curveParameter : K)
  let lineBad : Prop :=
    (B (point, R.lineDirection)).eval (R.lineParameter : K) ≠
      f (fun j => point j + (R.lineParameter : K) * R.lineDirection j)
  let curveBad : Prop :=
    (B (point, R.lineDirection)).eval 0 ≠
      (almssDecodedCurveOracle b Xold (curveOf R)).eval (R.curveParameter : K)
  let correctionGood : Prop :=
    (B (point, R.lineDirection)).eval (R.lineParameter : K) =
        f (fun j => point j + (R.lineParameter : K) * R.lineDirection j) ∧
      MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K)) (Q R) =
        (B (point, R.lineDirection)).eval 0 ∧
      ∃ n : AlmssBatchNode p h m,
        MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl n)) (Q R) ≠
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1 n) P
  intro hinput
  by_cases haccept :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
        L R X
  · by_cases hline : lineBad
    · exact Or.inr (Or.inl hline)
    · by_cases hcurve : curveBad
      · exact Or.inr (Or.inr (Or.inl hcurve))
      · refine Or.inr (Or.inr (Or.inr ?_))
        refine ⟨not_ne_iff.mp hline, ?_, ?_⟩
        · have hcurve' := not_ne_iff.mp hcurve
          calc
            MvPolynomial.eval (fun _ : Fin 1 => (R.curveParameter : K)) (Q R) =
                (almssDecodedCurveOracle b Xold (curveOf R)).eval
                  (R.curveParameter : K) := by
              dsimp [Q]
              rw [MvPolynomial.eval_toMvPolynomial]
            _ = (B (point, R.lineDirection)).eval 0 := hcurve'.symm
        · by_contra hno
          have hsum :=
            almssRegularSupportedVerifierData_conditionTwo_curve_sum_eq_zero enum levelTag blockTag
              Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
              hnodesRestrict scalar hcard hfresh L R X haccept
          have hall : ∀ j : Fin (mPrime m + 3),
              MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (.inl j))) (Q R) =
                MvPolynomial.eval
                  (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                    (fun j => (blockTag j : K)) (fun j => (enum j : K))
                    nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P := by
            intro j
            apply not_ne_iff.mp
            intro hj
            apply hno
            exact ⟨.inl j, hj⟩
          have hsumP :
              ∑ j : Fin (mPrime m + 3),
                PCP.ABSSW.weightedBarycentricCoefficient
                    (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
                  MvPolynomial.eval
                    (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                      (fun j => (blockTag j : K)) (fun j => (enum j : K))
                      nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P = 0 := by
            calc
              (∑ j : Fin (mPrime m + 3),
                  PCP.ABSSW.weightedBarycentricCoefficient
                      (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
                    MvPolynomial.eval
                      (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
                        (fun j => (blockTag j : K)) (fun j => (enum j : K))
                        nodesTwo nodesFirst nodesRestrict R.batch.1 (.inl j)) P) =
                  ∑ j : Fin (mPrime m + 3),
                    PCP.ABSSW.weightedBarycentricCoefficient
                        (almssConditionTwoAffineEmbedding R.batch.1 nodesFirst hnodesFirst) j *
                      MvPolynomial.eval (fun _ : Fin 1 => scalar (.inl (.inl j))) (Q R) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [hall j]
              _ = 0 := by
                simpa [Q, curveOf, almssForcedScalar_apply,
                  almssVerifierBatchCurve] using hsum
          exact hinput hsumP
  · exact Or.inl haccept

end

end
end PCP.GoldreichSudan
