import PCP.ABSSW.LDT.Warmup
import PCP.DHK.HadLR.Uniformity
import PCP.MRAlmostLinear.Curve.Interpolation
import Codes.ReedMuller.Distance

/-!
# Polynomial self-correction for Lemma 5.6

This file proves the fixed-point self-correction estimate of Proposition 46 of
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS), *Proof verification and the hardness of approximation
problems*, and the curve-correction bound of their Lemma 57 built on it. Both are used in the
proof of Lemma 5.6 of Goldreich–Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*.

For a fixed point `a`, the self-corrector samples a direction `b` and a nonzero scalar `t`, checks
the line oracle against the received point table at `a + t·b`, and returns the line oracle's
value at zero. If that returned value is wrong but the check accepts, either the received point
table is wrong at the sampled affine point, or two distinct degree-bounded univariate polynomials
agree at `t`. The first event has probability exactly the distance of the point table from the
polynomial, since `a + t·b` is uniform; the second is bounded by counting univariate roots.
-/

namespace PCP.GoldreichSudan
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **ALMSS Proposition 46, accepted-wrong-output bound.** For a point table `A`, line answers `B`
of degree at most `d` and a polynomial `P` of total degree at most `d`, the probability over a
uniform direction `b` and nonzero scalar `t` that the line check at `a + t·b` accepts while the
line value at `0` differs from `P(a)` is at most `dist(A, P) + d / (|F| - 1)`. This is stronger
than the paper's `2√ε + d/(|F|-1)`. -/
theorem almssPolySelfCorr_wrongOutput_prob_le
    {m d : ℕ} (A : (Fin m → F) → F)
    (B : (Fin m → F) → Polynomial F)
    (P : MvPolynomial (Fin m) F)
    (hB : ∀ b, (B b).natDegree ≤ d) (hP : P.totalDegree ≤ d)
    (a : Fin m → F) :
    eventProb (fun bt : (Fin m → F) × Fˣ =>
        (B bt.1).eval (bt.2 : F) =
            A (fun i => a i + (bt.2 : F) * bt.1 i) ∧
          (B bt.1).eval 0 ≠ MvPolynomial.eval a P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  classical
  let PointBad : ((Fin m → F) × Fˣ) → Prop := fun bt =>
    A (fun i => a i + (bt.2 : F) * bt.1 i) ≠
      MvPolynomial.eval (fun i => a i + (bt.2 : F) * bt.1 i) P
  let Collision : ((Fin m → F) × Fˣ) → Prop := fun bt =>
    (B bt.1).eval 0 ≠ MvPolynomial.eval a P ∧
      (B bt.1).eval (bt.2 : F) =
        MvPolynomial.eval (fun i => a i + (bt.2 : F) * bt.1 i) P
  have hcover : ∀ bt : (Fin m → F) × Fˣ,
      ((B bt.1).eval (bt.2 : F) =
          A (fun i => a i + (bt.2 : F) * bt.1 i) ∧
        (B bt.1).eval 0 ≠ MvPolynomial.eval a P) →
      PointBad bt ∨ Collision bt := by
    intro bt hbt
    by_cases hpoint : PointBad bt
    · exact Or.inl hpoint
    · right
      refine ⟨hbt.2, ?_⟩
      rw [hbt.1]
      exact not_ne_iff.mp hpoint
  have hpointProb :
      eventProb PointBad =
        PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) := by
    rw [eventProb_prod_eq_avg_left]
    calc
      Probability.avg (fun t : Fˣ => eventProb (fun b : Fin m → F => PointBad (b, t))) =
          Probability.avg (fun _t : Fˣ =>
            PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P)) := by
        apply Probability.avg_eq_of_const
        intro t
        have hu := DHK.HadLintest.eventProb_smul_add_eq
          (fun x : Fin m → F => A x ≠ MvPolynomial.eval x P)
          (t : F) t.ne_zero a
        have harg : ∀ b : Fin m → F,
            (t : F) • b + a = fun i => a i + (t : F) * b i := by
          intro b
          funext i
          simp [add_comm]
        simpa only [PointBad, PCP.ALMSS.dist, harg] using hu
      _ = PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) := Probability.avg_const _
  have hcollisionProb :
      eventProb Collision ≤
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro b
    by_cases hbase : (B b).eval 0 ≠ MvPolynomial.eval a P
    · have hagree :=
        PCP.ABSSW.polynomial_eval_eq_eventProb_units_le_degree_div_card_sub_one
          (B b) (PCP.ABSSW.affineLineRestriction P a b)
          (hB b)
          ((PCP.ABSSW.affineLineRestriction_natDegree_le_totalDegree P a b).trans hP)
          (by
            simpa [PCP.ABSSW.affineLineRestriction_eval] using hbase)
      have hevent : (fun t : Fˣ => Collision (b, t)) = fun t : Fˣ =>
          (B b).eval (t : F) =
            MvPolynomial.eval (fun i => a i + (t : F) * b i) P := by
        funext t
        apply propext
        exact and_iff_right hbase
      rw [hevent]
      simpa only [PCP.ABSSW.affineLineRestriction_eval] using hagree
    · have hfalse : ∀ t : Fˣ, ¬ Collision (b, t) := by
        intro t ht
        exact hbase ht.1
      calc
        eventProb (fun t : Fˣ => Collision (b, t)) ≤
            eventProb (fun _t : Fˣ => False) :=
          eventProb_mono (fun t ht => False.elim (hfalse t ht))
        _ = 0 := by simp
        _ ≤ (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    eventProb (fun bt : (Fin m → F) × Fˣ =>
        (B bt.1).eval (bt.2 : F) =
            A (fun i => a i + (bt.2 : F) * bt.1 i) ∧
          (B bt.1).eval 0 ≠ MvPolynomial.eval a P)
        ≤ eventProb (fun bt => PointBad bt ∨ Collision bt) :=
          eventProb_mono hcover
    _ ≤ eventProb PointBad + eventProb Collision := eventProb_or_le _ _
    _ ≤ PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
      rw [hpointProb]
      gcongr

/-- **ALMSS Lemma 57, curve-correction wrong-output bound.** Let `Q` be a univariate polynomial of
degree at most `d(l - 1)` and consider the curve interpolating `points` at the distinct parameters
`zeta`. The probability over the curve parameter, the direction and the nonzero line scalar that
the line check and the curve-line consistency check both accept while `Q(zeta i) ≠ P(points i)`
for some `i` is at most `dist(A, P) + d / (|F| - 1) + d(l - 1) / |F|`. Such an event forces either
a wrong self-corrected value (Proposition 46) or a collision of `Q` with the restriction of `P` to
the curve at the sampled parameter. -/
theorem almssCurveCorr_wrongOutput_prob_le
    {m d l : ℕ} (A : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (P : MvPolynomial (Fin m) F)
    (hB : ∀ ab, (B ab).natDegree ≤ d) (hP : P.totalDegree ≤ d)
    (zeta : Fin l → F) (hzeta : Function.Injective zeta)
    (points : Fin l → Fin m → F)
    (Q : MvPolynomial (Fin 1) F)
    (hQ : Q.totalDegree ≤ d * (l - 1)) :
    eventProb (fun rand : (Fin 1 → F) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          (Finset.univ : Finset (Fin l)) zeta points (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 Q = (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : Fin l,
            MvPolynomial.eval (fun _ : Fin 1 => zeta i) Q ≠
              MvPolynomial.eval (points i) P) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) +
        (d * (l - 1) : ℕ) / (Fintype.card F : ℝ) := by
  classical
  let nodes : Finset (Fin l) := Finset.univ
  let curve : F → (Fin m → F) :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes zeta points
  let Pcurve : MvPolynomial (Fin 1) F :=
    PCP.MRAlmostLinear.ppcptoCurveRestriction nodes zeta points P
  let WrongNodes : Prop :=
    ∃ i : Fin l,
      MvPolynomial.eval (fun _ : Fin 1 => zeta i) Q ≠ MvPolynomial.eval (points i) P
  let SelfBad : ((Fin 1 → F) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    (B (curve (rand.1 0), rand.2.1)).eval (rand.2.2 : F) =
        A (fun i => curve (rand.1 0) i + (rand.2.2 : F) * rand.2.1 i) ∧
      (B (curve (rand.1 0), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0)) P
  let Collision : ((Fin 1 → F) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    Q ≠ Pcurve ∧ MvPolynomial.eval rand.1 Q = MvPolynomial.eval rand.1 Pcurve
  have hcoord : Set.InjOn zeta nodes := by
    intro i _hi j _hj hij
    exact hzeta hij
  have hPcurveDegree : Pcurve.totalDegree ≤ d * (l - 1) := by
    calc
      Pcurve.totalDegree ≤ P.totalDegree * (nodes.card - 1) :=
        PCP.MRAlmostLinear.ppcptoCurveRestriction_totalDegree_le nodes zeta points hcoord P
      _ ≤ d * (l - 1) := by
        simpa [nodes] using Nat.mul_le_mul_right (l - 1) hP
  have hwrongNe : WrongNodes → Q ≠ Pcurve := by
    rintro ⟨i, hi⟩ hQP
    apply hi
    calc
      MvPolynomial.eval (fun _ : Fin 1 => zeta i) Q =
          MvPolynomial.eval (fun _ : Fin 1 => zeta i) Pcurve := by rw [hQP]
      _ = MvPolynomial.eval (points i) P := by
        exact PCP.MRAlmostLinear.eval_ppcptoCurveRestriction_node nodes zeta points hcoord
          (Finset.mem_univ i) P
  have hrestrictionEval : ∀ t : Fin 1 → F,
      MvPolynomial.eval t Pcurve = MvPolynomial.eval (curve (t 0)) P := by
    intro t
    have ht : (fun _ : Fin 1 => t 0) = t := by
      funext i
      fin_cases i
      rfl
    rw [← ht]
    exact PCP.MRAlmostLinear.eval_ppcptoCurveRestriction nodes zeta points P (t 0)
  have hcover : ∀ rand : (Fin 1 → F) × ((Fin m → F) × Fˣ),
      ((B (curve (rand.1 0), rand.2.1)).eval (rand.2.2 : F) =
          A (fun i => curve (rand.1 0) i + (rand.2.2 : F) * rand.2.1 i) ∧
        MvPolynomial.eval rand.1 Q = (B (curve (rand.1 0), rand.2.1)).eval 0 ∧
        WrongNodes) →
      SelfBad rand ∨ Collision rand := by
    intro rand hrand
    by_cases hself : (B (curve (rand.1 0), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0)) P
    · exact Or.inl ⟨hrand.1, hself⟩
    · right
      refine ⟨hwrongNe hrand.2.2, ?_⟩
      calc
        MvPolynomial.eval rand.1 Q =
            (B (curve (rand.1 0), rand.2.1)).eval 0 := hrand.2.1
        _ = MvPolynomial.eval (curve (rand.1 0)) P := not_ne_iff.mp hself
        _ = MvPolynomial.eval rand.1 Pcurve := (hrestrictionEval rand.1).symm
  have hselfProb :
      eventProb SelfBad ≤
        PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro t
    simpa only [SelfBad] using
      (almssPolySelfCorr_wrongOutput_prob_le A
        (fun b => B (curve (t 0), b)) P (fun b => hB (curve (t 0), b)) hP
        (curve (t 0)))
  have hcollisionProb :
      eventProb Collision ≤
        (d * (l - 1) : ℕ) / (Fintype.card F : ℝ) := by
    apply eventProb_prod_le_of_left_fiber_bound
    intro inner
    by_cases hne : Q ≠ Pcurve
    · have hdist := Codes.ReedMuller.distance_eventProb_le hne hQ hPcurveDegree
      have hevent : (fun t : Fin 1 → F => Collision (t, inner)) = fun t =>
          MvPolynomial.eval t Q = MvPolynomial.eval t Pcurve := by
        funext t
        apply propext
        exact and_iff_right hne
      rw [hevent]
      exact hdist
    · calc
        eventProb (fun t : Fin 1 → F => Collision (t, inner)) ≤
            eventProb (fun _t : Fin 1 → F => False) := by
          apply eventProb_mono
          intro t ht
          exact hne ht.1
        _ = 0 := by simp
        _ ≤ (d * (l - 1) : ℕ) / (Fintype.card F : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    eventProb (fun rand : (Fin 1 → F) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          (Finset.univ : Finset (Fin l)) zeta points (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 Q = (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : Fin l,
            MvPolynomial.eval (fun _ : Fin 1 => zeta i) Q ≠
              MvPolynomial.eval (points i) P)
        ≤ eventProb (fun rand => SelfBad rand ∨ Collision rand) := by
          apply eventProb_mono
          intro rand hrand
          exact hcover rand (by simpa [curve, nodes, WrongNodes] using hrand)
    _ ≤ eventProb SelfBad + eventProb Collision := eventProb_or_le _ _
    _ ≤ (PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) +
        (d * (l - 1) : ℕ) / (Fintype.card F : ℝ) := by gcongr

/-! ### Lemma 57 with nodes indexed by a finite type

The construction of Lemma 5.6 (`PCP.GoldreichSudan.Lemma56.Construction`) labels its forced
condition nodes by a disjoint sum of finite types rather than by `Fin l`. The following is the
same curve-correction argument for nodes in a finite set `nodes` of an arbitrary index type. The
predicate `bad` selecting the nodes whose discrepancy counts is separate from the set of
interpolation nodes, so the curve may pass through an extra random anchor whose discrepancy is not
counted.
-/

/-- **ALMSS Lemma 57, indexed form.** For a finite set `nodes` with injective parameters `coord`
and `Q` of degree at most `q ≥ d(|nodes| - 1)`, the probability that both checks accept while
some node of `nodes` satisfies `bad` (which forces a wrong output there) is at most
`dist(A, P) + d / (|F| - 1) + q / |F|`. -/
theorem almssCurveCorr_wrongOutput_prob_le_indexed
    {m d q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    eventProb (fun rand : (Fin 1 → F) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes coord points (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 Q = (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : ι, i ∈ nodes ∧ bad i) ≤
      PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) +
        (q : ℕ) / (Fintype.card F : ℝ) := by
  classical
  let curve : F → (Fin m → F) :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve nodes coord points
  let Pcurve : MvPolynomial (Fin 1) F :=
    PCP.MRAlmostLinear.ppcptoCurveRestriction nodes coord points P
  let WrongNodes : Prop :=
    ∃ i : ι, i ∈ nodes ∧ bad i
  let SelfBad : ((Fin 1 → F) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    (B (curve (rand.1 0), rand.2.1)).eval (rand.2.2 : F) =
        A (fun i => curve (rand.1 0) i + (rand.2.2 : F) * rand.2.1 i) ∧
      (B (curve (rand.1 0), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0)) P
  let Collision : ((Fin 1 → F) × ((Fin m → F) × Fˣ)) → Prop := fun rand =>
    Q ≠ Pcurve ∧ MvPolynomial.eval rand.1 Q = MvPolynomial.eval rand.1 Pcurve
  have hPcurveDegree : Pcurve.totalDegree ≤ d * (nodes.card - 1) := by
    calc
      Pcurve.totalDegree ≤ P.totalDegree * (nodes.card - 1) :=
        PCP.MRAlmostLinear.ppcptoCurveRestriction_totalDegree_le nodes coord points hcoord P
      _ ≤ d * (nodes.card - 1) := by
        exact Nat.mul_le_mul_right (nodes.card - 1) hP
  have hPcurveDegree' : Pcurve.totalDegree ≤ q :=
    hPcurveDegree.trans hdegree
  have hwrongNe : WrongNodes → Q ≠ Pcurve := by
    rintro ⟨i, hi, hbi⟩ hQP
    apply hbad i hi hbi
    calc
      MvPolynomial.eval (fun _ : Fin 1 => coord i) Q =
          MvPolynomial.eval (fun _ : Fin 1 => coord i) Pcurve := by rw [hQP]
      _ = MvPolynomial.eval (points i) P := by
        exact PCP.MRAlmostLinear.eval_ppcptoCurveRestriction_node nodes coord points hcoord hi P
  have hrestrictionEval : ∀ t : Fin 1 → F,
      MvPolynomial.eval t Pcurve = MvPolynomial.eval (curve (t 0)) P := by
    intro t
    have ht : (fun _ : Fin 1 => t 0) = t := by
      funext i
      fin_cases i
      rfl
    rw [← ht]
    exact PCP.MRAlmostLinear.eval_ppcptoCurveRestriction nodes coord points P (t 0)
  have hcover : ∀ rand : (Fin 1 → F) × ((Fin m → F) × Fˣ),
      ((B (curve (rand.1 0), rand.2.1)).eval (rand.2.2 : F) =
          A (fun i => curve (rand.1 0) i + (rand.2.2 : F) * rand.2.1 i) ∧
        MvPolynomial.eval rand.1 Q = (B (curve (rand.1 0), rand.2.1)).eval 0 ∧
        WrongNodes) →
      SelfBad rand ∨ Collision rand := by
    intro rand hrand
    by_cases hself : (B (curve (rand.1 0), rand.2.1)).eval 0 ≠
        MvPolynomial.eval (curve (rand.1 0)) P
    · exact Or.inl ⟨hrand.1, hself⟩
    · right
      refine ⟨hwrongNe hrand.2.2, ?_⟩
      calc
        MvPolynomial.eval rand.1 Q =
            (B (curve (rand.1 0), rand.2.1)).eval 0 := hrand.2.1
        _ = MvPolynomial.eval (curve (rand.1 0)) P := not_ne_iff.mp hself
        _ = MvPolynomial.eval rand.1 Pcurve := (hrestrictionEval rand.1).symm
  have hselfProb :
      eventProb SelfBad ≤
        PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro t
    simpa only [SelfBad] using
      (almssPolySelfCorr_wrongOutput_prob_le A
        (fun b => B (curve (t 0), b)) P (fun b => hB (curve (t 0), b)) hP
        (curve (t 0)))
  have hcollisionProb :
      eventProb Collision ≤
        (q : ℕ) / (Fintype.card F : ℝ) := by
    apply eventProb_prod_le_of_left_fiber_bound
    intro inner
    by_cases hne : Q ≠ Pcurve
    · have hdist := Codes.ReedMuller.distance_eventProb_le hne hQ hPcurveDegree'
      have hevent : (fun t : Fin 1 → F => Collision (t, inner)) = fun t =>
          MvPolynomial.eval t Q = MvPolynomial.eval t Pcurve := by
        funext t
        apply propext
        exact and_iff_right hne
      rw [hevent]
      exact hdist
    · calc
        eventProb (fun t : Fin 1 → F => Collision (t, inner)) ≤
            eventProb (fun _t : Fin 1 → F => False) := by
          apply eventProb_mono
          intro t ht
          exact hne ht.1
        _ = 0 := by simp
        _ ≤ (q : ℕ) / (Fintype.card F : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    eventProb (fun rand : (Fin 1 → F) × ((Fin m → F) × Fˣ) =>
        let curvePoint := PCP.MRAlmostLinear.ppcptoInterpolatingCurve
          nodes coord points (rand.1 0)
        (B (curvePoint, rand.2.1)).eval (rand.2.2 : F) =
            A (fun i => curvePoint i + (rand.2.2 : F) * rand.2.1 i) ∧
          MvPolynomial.eval rand.1 Q = (B (curvePoint, rand.2.1)).eval 0 ∧
          ∃ i : ι, i ∈ nodes ∧ bad i)
        ≤ eventProb (fun rand => SelfBad rand ∨ Collision rand) := by
          apply eventProb_mono
          intro rand hrand
          exact hcover rand (by simpa [curve, WrongNodes] using hrand)
    _ ≤ eventProb SelfBad + eventProb Collision := eventProb_or_le _ _
    _ ≤ (PCP.ALMSS.dist A (fun x => MvPolynomial.eval x P) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) +
        (q : ℕ) / (Fintype.card F) := by gcongr

end

end
end PCP.GoldreichSudan
