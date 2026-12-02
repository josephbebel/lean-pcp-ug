import PCP.GoldreichSudan.Lemma56.SameWitness.CurveTuple
import PCP.GoldreichSudan.Lemma56.Regular.Arithmetic

universe u v

namespace PCP.GoldreichSudan
section

open DHK
open scoped BigOperators

noncomputable section

/-!
# Goldreich–Sudan Lemma 5.6: mismatch bounds proportional to the rejection probability

Part of the proof of Lemma 5.6 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*) for the regular Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier
`almssRegularSupportedVerifierData`. Write `r` for its rejection probability, `f` and `B` for the
decoded point and line oracles, and `P` for a polynomial of total degree below `dParam h m`
within distance `1/50000` of `f`. The main result,
`almssRegularSupportedVerifierData_point_line_curve_mismatch_le_rejection`, shows that when
`r ≤ 10⁻⁶`,

```text
D ≤ 3r,   LM ≤ 8r,   CM ≤ 18r,
```

where `D = dist(f, eval P)`, `LM` is the probability that the decoded line differs from the
restriction of `P`, and `CM` the same for the decoded curve. All three bounds are proportional
to `r`, with no additive `1/|K|` term.

## Outline

The ALMSS low-degree test gives `D ≤ 2 * LF` for the line-failure rate over all line parameters,

```text
LF = Pr_{line, t ∈ K}[B(line)(t) ≠ f(line(t))],
```

while the regular verifier samples only nonzero parameters,

```text
U = Pr_{line, s ∈ Kˣ}[B(line)(s) ≠ f(line(s))].
```

The two differ by the zero slice `Z = Pr_line[B(line)(0) ≠ f(line.base)]`, and averaging gives
`|K| * LF = (|K| - 1) * U + Z`. The verifier picks a curve `C`, a fresh parameter `u`, and a line
through `a = C(u)`; its curve-line check, together with `P`, gives the cover

```text
B(line)(0) ≠ f(a)  →  B(line)(0) ≠ Q_C(u)  ∨  Q_C ≠ curveRestriction(C, P)  ∨  f(a) ≠ P(a).
```

The first event has probability at most `r`, the second is `CM`, and the third has probability
exactly `D`, because the base point `C(u)` is uniform on the point space
(`almssRegularVerifier_pointLineSample_eventProb_eq`). Hence `|K| * LF ≤ |K| * r + CM + D`.
The curve and line bounds

```text
(1 - ellPP / |Fresh|) * CM ≤ LM + r,      (1 - dParam / (|K| - 1)) * LM ≤ r + D
```

(`almssRegularSupportedVerifierData_curvePolynomialMismatch_mul_le` and
`almssRegularSupportedVerifierData_linePolynomialMismatch_mul_le`), with both factors at least
`1/2` for a large field, turn these inequalities into a contraction in `D`, from which the three
bounds follow.

The curve-line check is what controls the zero slice. Without it, adding a nonzero multiple of
`X^(|K|-1) - 1` to each line polynomial changes only its value at `0`, so the nonzero line
values alone cannot bound `Z`.
-/

/-- Splitting a finite-field sum into its zero term and its nonzero terms, indexed by units. -/
theorem almss_sum_field_eq_sum_units_add_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (g : K → ℝ) :
    ∑ x : K, g x = g 0 + ∑ u : Kˣ, g (u : K) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset K)) (p := fun x : K => x = 0) g
  rw [← hsplit]
  have hfilter :
      (Finset.univ : Finset K).filter (fun x : K => x = 0) = {0} := by
    ext x
    simp
  rw [hfilter]
  simp only [Finset.sum_singleton]
  congr 1
  rw [Finset.sum_subtype (p := fun x : K => x ≠ 0)
    (Finset.univ.filter fun x : K => x ≠ 0) (by simp) g]
  let e : {x : K // x ≠ 0} ≃ Kˣ := (unitsEquivNeZero (G₀ := K)).symm
  exact Fintype.sum_equiv e (fun x : {x : K // x ≠ 0} => g x)
    (fun u : Kˣ => g (u : K)) (fun x => rfl)

/-- Normalized form of the zero/nonzero split:
`|K| * avg g = (|K| - 1) * avg_{u ∈ Kˣ} g u + g 0`. -/
theorem almss_avg_field_eq_units_add_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (g : K → ℝ) :
    (Fintype.card K : ℝ) * Probability.avg g =
      ((Fintype.card K - 1 : ℕ) : ℝ) * Probability.avg (fun u : Kˣ => g (u : K)) + g 0 := by
  classical
  unfold Probability.avg
  rw [Fintype.card_units]
  have hK : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hU_nat : 0 < Fintype.card K - 1 :=
    Nat.sub_pos_of_lt Fintype.one_lt_card
  have hU : ((Fintype.card K - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hU_nat)
  field_simp
  rw [almss_sum_field_eq_sum_units_add_zero]
  ring

/-- For any event `E` on lines and parameters,
`|K| * Pr_{line, t ∈ K}[E] = (|K| - 1) * Pr_{line, t ∈ Kˣ}[E] + Pr_line[E line 0]`. -/
theorem almss_eventProb_lineParameter_decomposition
    {K Line : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Line] [Nonempty Line] (E : Line → K → Prop) :
    (Fintype.card K : ℝ) * Probability.eventProb (fun z : Line × K => E z.1 z.2) =
      ((Fintype.card K - 1 : ℕ) : ℝ) *
          Probability.eventProb (fun z : Line × Kˣ => E z.1 (z.2 : K)) +
        Probability.eventProb (fun line : Line => E line 0) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.eventProb
  rw [← Probability.avg_mul_left, ← Probability.avg_mul_left, ← Probability.avg_add]
  apply congrArg Probability.avg
  funext line
  exact almss_avg_field_eq_units_add_zero
    (fun t : K => if E line t then (1 : ℝ) else 0)

set_option maxHeartbeats 1500000 in
/-- Zero-slice bound: the probability that the decoded line through the curve point `C(u)`
disagrees at parameter `0` with `f(C(u))` is at most `r + CM + dist(f, eval P)` for every
polynomial `P`, where `CM` is the probability that the decoded curve differs from the restriction
of `P`. It follows from the curve-line check, which compares that line value with the
decoded curve at `u`. -/
theorem almssRegularSupportedVerifierData_zeroLineSlice_le_rejection_add_curveMismatch_add_dist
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
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
    let baseOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      curveEval (curveOf R) R.curveParameter
    let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssLineThrough (curveOf R) R.curveParameter R.lineDirection
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssDecodedCurveOracle b Xold (curveOf R)
    Probability.eventProb (fun R => (B (lineOf R)).eval 0 ≠ f (baseOf R)) ≤
      V.rejProb L X +
        Probability.eventProb (fun R => Q R ≠ almssCurveRestriction (curveOf R) P) +
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let baseOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    curveEval (curveOf R) R.curveParameter
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough (curveOf R) R.curveParameter R.lineDirection
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let ZeroBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    (B (lineOf R)).eval 0 ≠ f (baseOf R)
  let CheckBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    (B (lineOf R)).eval 0 ≠ (Q R).eval (R.curveParameter : K)
  let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    Q R ≠ almssCurveRestriction (curveOf R) P
  let PointBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    f (baseOf R) ≠ MvPolynomial.eval (baseOf R) P
  have hcover : ∀ R, ZeroBad R → CheckBad R ∨ CurveBad R ∨ PointBad R := by
    intro R hzeroSlice
    by_cases hcheck : CheckBad R
    · exact Or.inl hcheck
    by_cases hcurve : CurveBad R
    · exact Or.inr (Or.inl hcurve)
    right
    right
    intro hpoint
    apply hzeroSlice
    have hcheckEq : (B (lineOf R)).eval 0 = (Q R).eval (R.curveParameter : K) :=
      not_ne_iff.mp hcheck
    have hcurveEq : Q R = almssCurveRestriction (curveOf R) P := not_ne_iff.mp hcurve
    calc
      (B (lineOf R)).eval 0 = (Q R).eval (R.curveParameter : K) := hcheckEq
      _ = (almssCurveRestriction (curveOf R) P).eval (R.curveParameter : K) := by
        rw [hcurveEq]
      _ = MvPolynomial.eval (baseOf R) P := by
        simpa [baseOf] using almssCurveRestriction_eval (curveOf R) P (R.curveParameter : K)
      _ = f (baseOf R) := hpoint.symm
  have hcheckProb : Probability.eventProb CheckBad ≤ V.rejProb L X := by
    have hbound :=
      almssRegularSupportedVerifierData_decodedCurve_rejection_le enum levelTag blockTag Eorig
        Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar
        hcard hfresh L X
    change Probability.eventProb CheckBad ≤ V.rejProb L X
    convert hbound using 1
    apply congrArg Probability.eventProb
    funext R
    rfl
  have hpointProb : Probability.eventProb PointBad =
      PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
    let Point := Fin (mPrime m + 1) → K
    have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
      nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh
      (fun sample : Point × (Point × Kˣ) =>
        f sample.1 ≠ MvPolynomial.eval sample.1 P)
    have hforget :
        Probability.eventProb (fun sample : Point × (Point × Kˣ) =>
          f sample.1 ≠ MvPolynomial.eval sample.1 P) =
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
      exact PCP.ALMSS.eventProb_prod_fst
        (B := Point × Kˣ) (fun z : Point => f z ≠ MvPolynomial.eval z P)
    simpa [PointBad, baseOf, curveOf, Point] using hsample.trans hforget
  have hunion := Probability.eventProb_union3_le (Bad := ZeroBad) (A := CheckBad)
    (B := CurveBad) (C := PointBad) hcover
  change Probability.eventProb ZeroBad ≤
    V.rejProb L X + Probability.eventProb CurveBad +
      PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P)
  rw [← hpointProb]
  exact hunion.trans (by linarith)

set_option maxHeartbeats 2000000 in
/-- `|K| * LF ≤ |K| * r + CM + dist(f, eval P)` for every polynomial `P`, where `LF` is the ALMSS
line-failure rate over all line parameters in `K` and `CM` the curve-mismatch probability of `P`.
Compared with `almssRegularSupportedVerifierData_lineFailRate_le_rejProb_add`, the zero parameter
is accounted for by the curve-line check instead of an additive `1 / |K|`. -/
theorem almssRegularSupportedVerifierData_card_mul_lineFailRate_le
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
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssDecodedCurveOracle b Xold (curveOf R)
    (Fintype.card K : ℝ) * PCP.ALMSS.lineFailRate f B ≤
      (Fintype.card K : ℝ) * V.rejProb L X +
        Probability.eventProb (fun R => Q R ≠ almssCurveRestriction (curveOf R) P) +
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let Point := Fin (mPrime m + 1) → K
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let baseOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    curveEval (curveOf R) R.curveParameter
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough (curveOf R) R.curveParameter R.lineDirection
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let UnitBad : AlmssLine K m × Kˣ → Prop := fun sample =>
    (B sample.1).eval (sample.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1.1 sample.1.2 (sample.2 : K))
  let UnitBadAssoc : Point × (Point × Kˣ) → Prop := fun sample =>
    (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
      f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K))
  let UnitBadRegular : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    (B (lineOf R)).eval (R.lineParameter : K) ≠
      f (PCP.ALMSS.lineMap (baseOf R) R.lineDirection (R.lineParameter : K))
  let ZeroBad : AlmssLine K m → Prop := fun line =>
    (B line).eval 0 ≠ f line.1
  let ZeroBadRegular : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    (B (lineOf R)).eval 0 ≠ f (baseOf R)
  let CurveBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    Q R ≠ almssCurveRestriction (curveOf R) P
  have hdecomp :
      (Fintype.card K : ℝ) * PCP.ALMSS.lineFailRate f B =
        ((Fintype.card K - 1 : ℕ) : ℝ) * Probability.eventProb UnitBad +
          Probability.eventProb ZeroBad := by
    have h := almss_eventProb_lineParameter_decomposition
      (K := K) (Line := AlmssLine K m)
      (fun line t => (B line).eval t ≠
        f (PCP.ALMSS.lineMap line.1 line.2 t))
    simpa [PCP.ALMSS.lineFailRate, UnitBad, ZeroBad, PCP.ALMSS.lineMap] using h
  have hunitAssoc : Probability.eventProb UnitBad = Probability.eventProb UnitBadAssoc := by
    apply Probability.eventProb_equiv (Equiv.prodAssoc Point Point Kˣ)
    intro sample
    rfl
  have hunitEq : Probability.eventProb UnitBadRegular = Probability.eventProb UnitBad := by
    have hsample := almssRegularVerifier_pointLineSample_eventProb_eq levelTag blockTag enum
      nodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh
      (fun sample : Point × (Point × Kˣ) =>
        (B (sample.1, sample.2.1)).eval (sample.2.2 : K) ≠
          f (PCP.ALMSS.lineMap sample.1 sample.2.1 (sample.2.2 : K)))
    calc
      Probability.eventProb UnitBadRegular = Probability.eventProb UnitBadAssoc := by
        simpa [UnitBadRegular, UnitBadAssoc, lineOf, baseOf, curveOf, Point,
          almssLineThrough, PCP.ALMSS.lineMap] using hsample
      _ = Probability.eventProb UnitBad := hunitAssoc.symm
  have hunit : Probability.eventProb UnitBad ≤ V.rejProb L X := by
    have hreject := almssRegularSupportedVerifierData_decodedLine_rejection_le enum levelTag
      blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict
      hnodesRestrict scalar hcard hfresh L X
    have hregular : Probability.eventProb UnitBadRegular ≤ V.rejProb L X := by
      convert hreject using 1
      apply congrArg Probability.eventProb
      funext R
      rfl
    rw [← hunitEq]
    exact hregular
  have hzeroEq : Probability.eventProb ZeroBadRegular = Probability.eventProb ZeroBad := by
    have hsample := almssRegularVerifier_line_eventProb_eq levelTag blockTag enum nodesTwo
      nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh ZeroBad
    simpa [ZeroBadRegular, ZeroBad, lineOf, baseOf, curveOf, almssLineThrough] using hsample
  have hzeroBound : Probability.eventProb ZeroBad ≤
      V.rejProb L X + Probability.eventProb CurveBad +
        PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
    have hbound :=
      almssRegularSupportedVerifierData_zeroLineSlice_le_rejection_add_curveMismatch_add_dist
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh L X P
    rw [← hzeroEq]
    simpa [ZeroBadRegular, CurveBad, Q, B, f, lineOf, baseOf, curveOf, V, Xold] using hbound
  have hcardSplit :
      ((Fintype.card K - 1 : ℕ) : ℝ) + 1 = (Fintype.card K : ℝ) := by
    have hcard : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr inferInstance
    exact_mod_cast Nat.sub_add_cancel hcard
  rw [hdecomp]
  calc
    ((Fintype.card K - 1 : ℕ) : ℝ) * Probability.eventProb UnitBad +
        Probability.eventProb ZeroBad ≤
      ((Fintype.card K - 1 : ℕ) : ℝ) * V.rejProb L X +
        (V.rejProb L X + Probability.eventProb CurveBad +
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P)) := by
      gcongr
    _ = (Fintype.card K : ℝ) * V.rejProb L X + Probability.eventProb CurveBad +
        PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
      rw [← hcardSplit]
      ring

set_option maxHeartbeats 2500000 in
/-- If `P` has total degree below `dParam h m`, is within distance `1/50000` of the decoded point
oracle `f`, and `r ≤ 10⁻⁶`, then `dist(f, eval P) ≤ 2 * LF`: `P` is the polynomial given by the
ALMSS low-degree test, so the test's proportional estimate applies to it. -/
theorem almssRegularSupportedVerifierData_samePolynomial_dist_le_two_lineFailRate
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
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdist :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar X))
        (fun z => MvPolynomial.eval z P) ≤ 1 / 50000) :
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) ≤
      2 * PCP.ALMSS.lineFailRate f B := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let Q := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R)
  let CurveBad : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
    Q R ≠ almssCurveRestriction (curveOf R) P
  have hbridge := almssRegularSupportedVerifierData_card_mul_lineFailRate_le
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
    nodesRestrict hnodesRestrict scalar hcard hfresh L X P
  have hbridge' :
      (Fintype.card K : ℝ) * PCP.ALMSS.lineFailRate f B ≤
        (Fintype.card K : ℝ) * V.rejProb L X + Probability.eventProb CurveBad +
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := by
    simpa [V, Xold, f, B, Q, CurveBad, curveOf] using hbridge
  have hcurveOne : Probability.eventProb CurveBad ≤ 1 := Probability.eventProb_le_one _
  have hdpos : 0 < dParam h m := dParam_pos hh
  have hqLargeNat : 800000 ≤ Fintype.card K := by
    have hcubic : 8 ≤ (dParam h m + 1) ^ 3 := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ (dParam h m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hqPos : (0 : ℝ) < Fintype.card K := by positivity
  have hqLarge : (800000 : ℝ) ≤ Fintype.card K := by exact_mod_cast hqLargeNat
  have hrej' : V.rejProb L X ≤ 1 / 1000000 := by simpa [V] using hrej
  have hdist' : PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) ≤ 1 / 50000 := by
    simpa [f, Xold] using hdist
  have hlineSmall : PCP.ALMSS.lineFailRate f B ≤ 1 / 100000 := by
    have hmul : PCP.ALMSS.lineFailRate f B * (Fintype.card K : ℝ) ≤
        (1 / 100000 : ℝ) * (Fintype.card K : ℝ) := by
      calc
      PCP.ALMSS.lineFailRate f B * (Fintype.card K : ℝ) =
          (Fintype.card K : ℝ) * PCP.ALMSS.lineFailRate f B := by ring
      _ ≤ (Fintype.card K : ℝ) * V.rejProb L X + Probability.eventProb CurveBad +
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) := hbridge'
      _ ≤ (Fintype.card K : ℝ) * (1 / 1000000 : ℝ) + 1 + 1 / 50000 := by
        gcongr
      _ ≤ (1 / 100000 : ℝ) * (Fintype.card K : ℝ) := by
        nlinarith
    exact le_of_mul_le_mul_right hmul hqPos
  obtain ⟨G, hG, hGdist⟩ :=
    almssDecodedOracles_exists_closePolynomial hh b Xold hfield hlineSmall
  have hPG : P = G := by
    by_contra hne
    have hagree := Codes.ReedMuller.distance_eventProb_le hne
      (Nat.le_of_lt hP) (Nat.le_of_lt hG)
    have hcomplement := Probability.eventProb_not_eq_one_sub
      (fun z : Fin (mPrime m + 1) → K => MvPolynomial.eval z P = MvPolynomial.eval z G)
    have hdisagreeLower :
        1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤
          Probability.eventProb (fun z : Fin (mPrime m + 1) → K =>
            MvPolynomial.eval z P ≠ MvPolynomial.eval z G) := by
      rw [hcomplement]
      linarith
    have hcover : ∀ z : Fin (mPrime m + 1) → K,
        MvPolynomial.eval z P ≠ MvPolynomial.eval z G →
          f z ≠ MvPolynomial.eval z P ∨ f z ≠ MvPolynomial.eval z G := by
      intro z hneEval
      by_cases hPpoint : f z = MvPolynomial.eval z P
      · right
        intro hGpoint
        exact hneEval (hPpoint.symm.trans hGpoint)
      · exact Or.inl hPpoint
    have hdisagreeUpper :
        Probability.eventProb (fun z : Fin (mPrime m + 1) → K =>
          MvPolynomial.eval z P ≠ MvPolynomial.eval z G) ≤
          PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) +
            PCP.ALMSS.dist f (fun z => MvPolynomial.eval z G) := by
      have hmono := Probability.eventProb_mono hcover
      exact hmono.trans (Probability.eventProb_or_le
        (fun z : Fin (mPrime m + 1) → K => f z ≠ MvPolynomial.eval z P)
        (fun z : Fin (mPrime m + 1) → K => f z ≠ MvPolynomial.eval z G))
    have hGdistSmall : PCP.ALMSS.dist f (fun z => MvPolynomial.eval z G) ≤ 1 / 50000 := by
      calc
        PCP.ALMSS.dist f (fun z => MvPolynomial.eval z G) ≤
            2 * PCP.ALMSS.lineFailRate f B := hGdist
        _ ≤ 2 * (1 / 100000 : ℝ) := by gcongr
        _ = 1 / 50000 := by norm_num
    have hdegreeRatio :
        (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hqPos]
      have hlinear : 100 * dParam h m ≤ Fintype.card K := by
        have hcubic : dParam h m ≤ (dParam h m + 1) ^ 3 := by
          calc
            dParam h m ≤ dParam h m + 1 := Nat.le_succ _
            _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
        omega
      have hlinear' : (100 : ℝ) * dParam h m ≤ Fintype.card K := by
        exact_mod_cast hlinear
      nlinarith
    linarith
  rw [hPG]
  exact hGdist

/-- Under `100000 * (dParam h m + 1)^3 ≤ |K|`, both factors `1 - dParam / (|K| - 1)` and
`1 - ellPP / |Fresh|` in the line and curve mismatch bounds are at least `1/2`. -/
theorem almssRegular_rootFactors_ge_half
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    (1 / 2 : ℝ) ≤
        1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ≤
        1 - (ellPP h m : ℕ) /
          (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
  have herror := almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
    scalar hh hm hp hfield (r := 0) (distance := 0) (by norm_num) (by norm_num)
  have hdterm_nonneg :
      0 ≤ (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) := by
    positivity
  have hellterm_nonneg :
      0 ≤ (ellPP h m : ℕ) /
        (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
    positivity
  constructor <;> nlinarith

set_option maxHeartbeats 3000000 in
/-- **Proportional mismatch bounds.** Let `P` have total degree below `dParam h m` and be within
distance `1/50000` of the decoded point oracle, let `100000 * (dParam h m + 1)^3 ≤ |K|`, and let
`r ≤ 10⁻⁶` be the rejection probability of the regular verifier. Then the point distance is at
most `3r`, the probability that the decoded line differs from the restriction of `P` is at most
`8r`, and the same for the decoded curve is at most `18r`. -/
theorem almssRegularSupportedVerifierData_point_line_curve_mismatch_le_rejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdist :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar X))
        (fun z => MvPolynomial.eval z P) ≤ 1 / 50000) :
    let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
    let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
      scalar X
    let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
    let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssLineThrough (curveOf R) R.curveParameter R.lineDirection
    let f := almssDecodedPointOracle hh b Xold
    let B := almssDecodedLineOracle (hh := hh) b Xold
    let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      almssDecodedCurveOracle b Xold (curveOf R) ≠ almssCurveRestriction (curveOf R) P
    let LineBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      B (lineOf R) ≠
        restrictToLine (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P
    PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P) ≤ 3 * V.rejProb L X ∧
      Probability.eventProb LineBad ≤ 8 * V.rejProb L X ∧
      Probability.eventProb CurveBad ≤ 18 * V.rejProb L X := by
  classical
  dsimp
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let Xold := almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar X
  let curveOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssRegularVerifierCurve levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar R
  let lineOf := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssLineThrough (curveOf R) R.curveParameter R.lineDirection
  let f := almssDecodedPointOracle hh b Xold
  let B := almssDecodedLineOracle (hh := hh) b Xold
  let CurveBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    almssDecodedCurveOracle b Xold (curveOf R) ≠ almssCurveRestriction (curveOf R) P
  let LineBad := fun R : AlmssRegularVerifierRandomness K p h m scalar =>
    B (lineOf R) ≠
      restrictToLine (⟨(lineOf R).1, (lineOf R).2⟩ : Line K (mPrime m + 1)) P
  let D := PCP.ALMSS.dist f (fun z => MvPolynomial.eval z P)
  let LF := PCP.ALMSS.lineFailRate f B
  let LM := Probability.eventProb LineBad
  let CM := Probability.eventProb CurveBad
  let r := V.rejProb L X
  let qK : ℝ := Fintype.card K
  let lineFactor : ℝ :=
    1 - (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)
  let curveFactor : ℝ :=
    1 - (ellPP h m : ℕ) /
      (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ)
  have hDlf : D ≤ 2 * LF := by
    simpa [D, LF, f, B, Xold] using
      (almssRegularSupportedVerifierData_samePolynomial_dist_le_two_lineFailRate
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hP hrej hdist)
  have hbridge : qK * LF ≤ qK * r + CM + D := by
    simpa [qK, LF, r, CM, D, V, Xold, f, B, CurveBad, curveOf] using
      (almssRegularSupportedVerifierData_card_mul_lineFailRate_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh L X P)
  have hline : lineFactor * LM ≤ r + D := by
    simpa [lineFactor, LM, r, D, V, Xold, f, B, LineBad, lineOf, curveOf] using
      (almssRegularSupportedVerifierData_linePolynomialMismatch_mul_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP)
  have hcurve : curveFactor * CM ≤ LM + r := by
    simpa [curveFactor, CM, LM, r, V, Xold, B, CurveBad, LineBad, lineOf, curveOf] using
      (almssRegularSupportedVerifierData_curvePolynomialMismatch_mul_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst hnodesFirst
        nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP)
  obtain ⟨hlineFactor, hcurveFactor⟩ :=
    almssRegular_rootFactors_ge_half scalar hh hm hp hfield
  have hlineFactor' : (1 / 2 : ℝ) ≤ lineFactor := by
    simpa [lineFactor] using hlineFactor
  have hcurveFactor' : (1 / 2 : ℝ) ≤ curveFactor := by
    simpa [curveFactor] using hcurveFactor
  have hqNat : 100 ≤ Fintype.card K := by
    have hcubic : 8 ≤ (dParam h m + 1) ^ 3 := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ (dParam h m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hqReal : (100 : ℝ) ≤ qK := by
    dsimp [qK]
    exact_mod_cast hqNat
  have hr : 0 ≤ r := by
    dsimp [r, V]
    exact Probability.eventProb_nonneg _
  have hD : 0 ≤ D := by
    dsimp [D, PCP.ALMSS.dist]
    exact Probability.eventProb_nonneg _
  have hLF : 0 ≤ LF := by
    dsimp [LF, PCP.ALMSS.lineFailRate]
    exact Probability.eventProb_nonneg _
  have hLM : 0 ≤ LM := by
    exact Probability.eventProb_nonneg _
  have hCM : 0 ≤ CM := by
    exact Probability.eventProb_nonneg _
  have hlineHalf : (1 / 2 : ℝ) * LM ≤ r + D := by
    calc
      (1 / 2 : ℝ) * LM ≤ lineFactor * LM :=
        mul_le_mul_of_nonneg_right hlineFactor' hLM
      _ ≤ r + D := hline
  have hcurveHalf : (1 / 2 : ℝ) * CM ≤ LM + r := by
    calc
      (1 / 2 : ℝ) * CM ≤ curveFactor * CM :=
        mul_le_mul_of_nonneg_right hcurveFactor' hCM
      _ ≤ LM + r := hcurve
  have hD3 : D ≤ 3 * r := by
    nlinarith
  have hLM8 : LM ≤ 8 * r := by
    nlinarith
  have hCM18 : CM ≤ 18 * r := by
    nlinarith
  change D ≤ 3 * r ∧ LM ≤ 8 * r ∧ CM ≤ 18 * r
  exact ⟨hD3, hLM8, hCM18⟩

end

end
end PCP.GoldreichSudan
