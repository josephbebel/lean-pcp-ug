import PCP.GoldreichSudan.Theorem22.SampledInner
import PCP.GoldreichSudan.Codes.BinaryCode
/-!
# Goldreich–Sudan Sections 3.3–3.4: concatenated testers with sampled inner blocks

Testers for the concatenated codes of Sections 3.3–3.4 of Goldreich–Sudan (*Locally Testable
Codes and PCPs of Almost-Linear Length*). With probability `1/3` each, the tester runs the
self-corrected outer test, runs the inner tester of Lemma 3.2 on a uniformly random block, or runs
it on the block of the first line chosen by the outer test. The last two branches pay for the two
block-distance averages of
`PCP.GoldreichSudan.PartTwoSampledInner.concatDistance_le_sampledInnerCost`,
so the soundness coefficient has no incidence-density factor. Since the inner tester's
coefficient is bounded below in terms of the inner degree only, the soundness coefficient of the
field tester (`exists_sampledConcatTester`) and of the binary tester
(`exists_sampledBinaryTester`, with slope `binaryUniformCoefficient`) is uniform in the field
size and the dimension.
-/

namespace PCP.GoldreichSudan
section
namespace PartTwoSampledInner
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h d' m n : ℕ}

/-- Random coins of the three-branch tester: a branch in `Fin 3`, the coins of the self-corrected
outer test, a uniform block index, and inner-tester coins, where `none` is a dummy outcome that
accepts. -/
abbrev SampledConcatRand (R : Fin n → Line F m) (h d' : ℕ) (Rand : Type*) :=
  Fin 3 × (SelfCorrectedOuterRand R h d' × (Fin n × Option Rand))

/-- The coins of the concatenated tester selected by three-branch coins `z`: branch `0` runs the
outer test; branches `1` and `2` run the inner tester on the uniform block or on the block of the
first line chosen by the outer coins, respectively. -/
def sampledConcatCoins {Rand : Type*} (R : Fin n → Line F m)
    (z : SampledConcatRand R h d' Rand) : ConcatTesterRand R h d' Rand :=
  ⟨decide (z.1 = 0), z.2.1,
    z.2.2.2.map (fun ri =>
      (if z.1 = 1 then z.2.2.1 else (pointFirstLeftEntry z.2.1.1).1, ri))⟩

/-- The first line chosen by the outer coins is distributed as a uniform covered point `r` followed
by a uniform marked line through `r`. -/
theorem avg_selectedInner_left (R : Fin n → Line F m) [Nonempty (CoveredPoint R)]
    (f : Fin n → ℝ) :
    Probability.avg (fun x : SelfCorrectedOuterRand R h d' =>
      f (pointFirstLeftEntry x.1).1) =
      Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt => f jt.1)) := by
  classical
  let (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  let : Nonempty (CoveredPointChoice R) := inferInstance
  rw [Probability.avg_product_right_const (α := PointFirstTruncRand R)
    (β := MlAssign F h d' × MlAssign F h d')
    (fun x => f (pointFirstLeftEntry x).1)]
  change Probability.avg (fun x : CoveredPoint R × (CoveredPointChoice R × CoveredPointChoice R) =>
    f (x.2.1 x.1).1.1) = _
  rw [Probability.avg_prod_eq_avg_avg (α := CoveredPoint R)
    (β := CoveredPointChoice R × CoveredPointChoice R)
    (fun r z => f (z.1 r).1.1)]
  apply congrArg Probability.avg
  funext r
  rw [Probability.avg_product_right_const (α := CoveredPointChoice R)
    (β := CoveredPointChoice R) (fun x => f (x r).1.1)]
  exact avg_coveredPointChoice_eval r (fun jt => f jt.1)

/-- The rejection probability of the three-branch experiment is one third of the sum of the
outer rejection probability, the inner rejection probability on a uniform block, and the inner
rejection probability on the block selected through a uniform covered point; dummy inner
outcomes never reject. -/
theorem sampledConcat_eventProb
    {Rand : Type*} [Fintype Rand]
    (R : Fin n → Line F m) [Nonempty (Fin n)] [Nonempty (CoveredPoint R)]
    (outer : SelfCorrectedOuterRand R h d' → Prop) (inner : Fin n → Rand → Prop) :
    Probability.eventProb (fun z : SampledConcatRand R h d' Rand =>
      if z.1 = 0 then outer z.2.1
      else match z.2.2.2 with
        | none => False
        | some ri => inner
            (if z.1 = 1 then z.2.2.1 else (pointFirstLeftEntry z.2.1.1).1) ri) =
      (Probability.eventProb outer +
        Probability.avg (fun j : Fin n =>
          Probability.eventProb (fun ri : Option Rand => match ri with
            | none => False
            | some r => inner j r)) +
        Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.eventProb (fun ri : Option Rand => match ri with
              | none => False
              | some r => inner jt.1 r)))) / 3 := by
  classical
  let (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  let : Nonempty (CoveredPointChoice R) := inferInstance
  let : Nonempty (SelfCorrectedOuterRand R h d') := inferInstance
  rw [Probability.eventProb_prod_eq_avg_right, Probability.avg_fin_eq_sum_div, Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have houter :
      Probability.eventProb (fun z : SelfCorrectedOuterRand R h d' × (Fin n × Option Rand) =>
        outer z.1) = Probability.eventProb outer := by
    unfold Probability.eventProb
    exact Probability.avg_product_right_const
      (α := SelfCorrectedOuterRand R h d') (β := Fin n × Option Rand)
      (fun x => if outer x then 1 else 0)
  have huniform :
      Probability.eventProb (fun z : SelfCorrectedOuterRand R h d' × (Fin n × Option Rand) =>
        match z.2.2 with | none => False | some ri => inner z.2.1 ri) =
        Probability.avg (fun j : Fin n =>
          Probability.eventProb (fun ri : Option Rand => match ri with
            | none => False | some r => inner j r)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp only [Probability.eventProb_prod_eq_avg_right, Probability.avg_const]
  have hselected :
      Probability.eventProb (fun z : SelfCorrectedOuterRand R h d' × (Fin n × Option Rand) =>
        match z.2.2 with
        | none => False
        | some ri => inner (pointFirstLeftEntry z.1.1).1 ri) =
        Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.eventProb (fun ri : Option Rand => match ri with
              | none => False | some r => inner jt.1 r))) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp only [Probability.eventProb_prod_eq_avg_right, Probability.avg_const]
    exact avg_selectedInner_left (h := h) (d' := d') R
      (fun j => Probability.eventProb (fun ri : Option Rand => match ri with
        | none => False | some r => inner j r))
  rw [houter, huniform, hselected]
  norm_num

/-- The concatenated field tester. From the inner tester of Lemma 3.2 with coefficient `cI` and a
truncated outer tester satisfying `RejectsFar` with constant `c` and slack `gamma`, there is a
linear tester of the concatenated code with `2|s| + innerQueryCount d'` queries rejecting words at
distance `ε` with probability at least `cI / (3cI + 6c + 12|s|) * (c ε - gamma)`. The
normalization `cI / (3cI + 6c + 12|s|)` is at least its value at `innerUniformCoefficient d'`,
which depends only on `d'`, `c` and `|s|`. -/
theorem exists_sampledConcatTester
    (hd' : 0 < d') (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    [Nonempty (Fin n)] [Nonempty (CoveredPoint R)]
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c gamma : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c gamma) :
    ∃ (Rand : Type) (_ : Fintype Rand) (cI : ℝ), 0 < cI ∧
    innerUniformCoefficient d' ≤ cI ∧
    innerUniformCoefficient d' /
        (3 * innerUniformCoefficient d' + 6 * c + 12 * s.card) ≤
      cI / (3 * cI + 6 * c + 12 * s.card) ∧
    ∃ tester : CodewordTester F (concatCodewordsFin hd R)
        (2 * s.card + innerQueryCount d') (SampledConcatRand R h d' Rand)
        (fun epsilon => cI / (3 * cI + 6 * c + 12 * s.card) * (c * epsilon - gamma)),
      ∃ row : SampledConcatRand R h d' Rand → Fin (2 * s.card + innerQueryCount d') → F,
        ∀ x a, tester.accept x a ↔ ∑ i, row x i * a i = 0 := by
  classical
  obtain ⟨Rand, instRand, cI, query, accept, innerRow, hcI,
      hcIUniform, hinnerRow, hcomplete, hsound⟩ := lemma3_2_linear F h d' hd' hfield
  let : Fintype Rand := instRand
  let T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand (fun epsilon => cI * epsilon) :=
    { query := query, accept := accept, completeness := hcomplete, soundness := hsound }

  let (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  let : Nonempty (CoveredPointChoice R) := inferInstance
  let : Nonempty (SelfCorrectedOuterRand R h d') := inferInstance
  have hden : 0 < 3 * cI + 6 * c + 12 * (s.card : ℝ) := by positivity
  have hkappa : 0 < innerUniformCoefficient d' := by
    unfold innerUniformCoefficient
    positivity
  have hnormalizedUniform :
      innerUniformCoefficient d' /
          (3 * innerUniformCoefficient d' + 6 * c + 12 * s.card) ≤
        cI / (3 * cI + 6 * c + 12 * s.card) := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    have hcross := mul_nonneg (sub_nonneg.mpr hcIUniform)
      (show 0 ≤ 6 * c + 12 * (s.card : ℝ) by positivity)
    nlinarith
  let tester : CodewordTester F (concatCodewordsFin hd R)
      (2 * s.card + innerQueryCount d') (SampledConcatRand R h d' Rand)
      (fun epsilon => cI / (3 * cI + 6 * c + 12 * s.card) * (c * epsilon - gamma)) := {
    query := fun x => concatTesterQuery R h d' s T (sampledConcatCoins R x)
    accept := fun x => concatTesterAccept R s T (sampledConcatCoins R x)
    completeness := fun w hw x => concatTester_complete hd R s hs T w hw (sampledConcatCoins R x)
    soundness := by
      intro w epsilon hepsilon
      let wp : Fin n × MlAssign F h d' → F := fun y => w (concatIndex F n h d' y)
      let err : Fin n → ℝ := fun j =>
        PCP.RobustLTC.distanceToCode (innerCodewords F h d') (fun y => wp (j, y))
      let outer : SelfCorrectedOuterRand R h d' → Prop := fun x =>
        ¬ selfCorrectedOuterAccept s (fun i => wp (selfCorrectedOuterQuery R h d' s x i))
      let inner : Fin n → Rand → Prop := fun j ri =>
        ¬ T.accept ri (fun i => wp (j, (assignIdx F h d').symm (T.query ri i)))
      let optrej : Fin n → ℝ := fun j =>
        Probability.eventProb (fun ri : Option Rand => match ri with
          | none => False | some r => inner j r)
      let Q := Probability.eventProb outer
      let U := Probability.avg optrej
      let V := Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt => optrej jt.1))
      have hblock (j : Fin n) : cI * err j ≤ 2 * optrej j := by
        let wj : Fin (Fintype.card (MlAssign F h d')) → F :=
          fun i => wp (j, (assignIdx F h d').symm i)
        have ht := T.soundness wj
          (PCP.RobustLTC.distanceToCode (innerCode F h d').codewords wj) le_rfl
        rw [lemma32_innerCodewords_reindex] at ht
        simp only [wj, Equiv.symm_apply_apply] at ht
        have ho := eventProb_option_some_lower (inner j)
        change cI * err j ≤ Probability.eventProb (inner j) at ht
        have ho' : (1 / 2 : ℝ) * Probability.eventProb (inner j) ≤ optrej j :=
          ho.trans_eq (by
            unfold Probability.eventProb
            apply congrArg Probability.avg
            funext ri
            cases ri <;> rfl)
        linarith [ho']
      have hA := Probability.avg_le_avg hblock
      simp only [Probability.avg_mul_left] at hA
      have hB := Probability.avg_le_avg (fun x : SelfCorrectedOuterRand R h d' =>
        hblock (pointFirstLeftEntry x.1).1)
      simp only [Probability.avg_mul_left] at hB
      rw [avg_selectedInner_left (h := h) (d' := d') R err,
        avg_selectedInner_left (h := h) (d' := d') R optrej] at hB
      have hcore := concatDistance_le_sampledInnerCost hd R wp s hs hs0 hc hR
      rw [← selfCorrectedOuter_eventProb_eq R wp s] at hcore
      have hweighted :
          cI * (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp - gamma) ≤
            cI * Q + 2 * c * U + 4 * (s.card : ℝ) * V := by
        have hscaled := mul_le_mul_of_nonneg_left hcore hcI.le
        have hpayA := mul_le_mul_of_nonneg_left hA hc
        have hpayB := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * (s.card : ℝ) by positivity)
        change cI * (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp -
          gamma) ≤ cI * (Q + c * Probability.avg err + 2 * (s.card : ℝ) *
            Probability.avg (fun r : CoveredPoint R =>
              Probability.avgOn (markedAt R r.1) (fun jt => err jt.1))) at hscaled
        change c * (cI * Probability.avg err) ≤ c * (2 * U) at hpayA
        change 2 * (s.card : ℝ) * (cI * Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt => err jt.1))) ≤
          2 * (s.card : ℝ) * (2 * V) at hpayB
        linarith only [hscaled, hpayA, hpayB]
      have hreject :
          Probability.eventProb (fun x : SampledConcatRand R h d' Rand =>
            ¬ concatTesterAccept R s T (sampledConcatCoins R x)
              (fun i => w (concatTesterQuery R h d' s T (sampledConcatCoins R x) i))) =
            (Q + U + V) / 3 := by
        calc
          _ = Probability.eventProb (fun z : SampledConcatRand R h d' Rand =>
              if z.1 = 0 then outer z.2.1
              else match z.2.2.2 with
                | none => False
                | some ri => inner
                    (if z.1 = 1 then z.2.2.1 else (pointFirstLeftEntry z.2.1.1).1) ri) := by
            apply congrArg Probability.eventProb
            funext z
            apply propext
            rw [concatTesterAccept_localView_iff]
            by_cases hz : z.1 = 0 <;> cases ho : z.2.2.2 <;>
              simp [sampledConcatCoins, hz, ho, outer, inner, wp]
          _ = (Q + U + V) / 3 := sampledConcat_eventProb R outer inner
      have hQ : 0 ≤ Q := Probability.eventProb_nonneg outer
      have hopt (j : Fin n) : 0 ≤ optrej j := Probability.eventProb_nonneg _
      have hU : 0 ≤ U := Probability.avg_nonneg hopt
      have hV : 0 ≤ V := by
        apply Probability.avg_nonneg
        intro r
        exact Probability.avgOn_nonneg_of_nonneg _ _ (fun jt _ => hopt jt.1)
      have hpaid : cI * Q + 2 * c * U + 4 * (s.card : ℝ) * V ≤
          (3 * cI + 6 * c + 12 * s.card) * ((Q + U + V) / 3) := by
        nlinarith [mul_nonneg hc hQ, mul_nonneg (Nat.cast_nonneg s.card) hQ,
          mul_nonneg hcI.le hU, mul_nonneg (Nat.cast_nonneg s.card) hU,
          mul_nonneg hcI.le hV, mul_nonneg hc hV]
      have hepsilon' : epsilon ≤ PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp := by
        rw [← distanceToCode_concatCodewordsFin_eq hd R]
        exact hepsilon
      have hscale := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hepsilon' hc) gamma) hcI.le
      rw [hreject, div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).2
      nlinarith [hscale.trans (hweighted.trans hpaid)] }
  refine ⟨Rand, inferInstance, cI, hcI, hcIUniform, hnormalizedUniform, tester,
    (fun x => concatTesterRow R s innerRow (sampledConcatCoins R x)), ?_⟩
  intro x a
  exact concatTesterAccept_iff_sum_row R s T innerRow hinnerRow (sampledConcatCoins R x) a


/-- The rejection slope of the Section 3.4 binary tester. It depends only on the inner degree `d'`
and the outer coefficient `c`, not on the field or the dimension. -/
def binaryUniformCoefficient (d' : ℕ) (c : ℝ) : ℝ :=
  min 1 (innerUniformCoefficient d' /
    (3 * innerUniformCoefficient d' + 6 * c + 12 * (d' + 1 : ℕ)) * c / 2) /
    (2 * (d' + 1) + innerQueryCount d' + 2 : ℕ)

/-- The binary tester of Section 3.4. If the truncated outer tester satisfies `RejectsFar` with
constant `c > 0` and slack `gamma ≥ 0`, and the uncovered points have mass at most `rho < 1`, then
the binary concatenated code has a tester with `2(d' + 1) + innerQueryCount d' + 3` queries
rejecting words at distance `ε` with probability at least
`binaryUniformCoefficient d' c * ε - gamma`. -/
theorem exists_sampledBinaryTester
    [Algebra (ZMod 2) F] {k'' : ℕ}
    (b : Module.Basis (Fin k'') (ZMod 2) F)
    (hd' : 0 < d') (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d : ℕ} [Nonempty (Fin n)] (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {rho : ℝ} (hrho : rho < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ rho)
    {c gamma : ℝ} (hc : 0 < c) (hgamma : 0 ≤ gamma)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c gamma) :
    ∃ s : Finset F, s.card = d' + 1 ∧ 0 ∉ s ∧
      ∃ (Rand : Type) (_ : Fintype Rand),
        Nonempty (CodewordTester (ZMod 2) (binaryCodewordsFin b hd R)
          (2 * s.card + innerQueryCount d' + 3)
          (BinaryMixedRand F n h d' k'' (2 * s.card + innerQueryCount d')
            (SampledConcatRand R h d' Rand))
          (fun epsilon => binaryUniformCoefficient d' c * epsilon - gamma)) := by
  classical
  obtain ⟨s, hsCard, hs0⟩ := exists_nonzeroInterpolationSet F d' hd' hfield
  have hcoveredLower := coveredPoint_card_lower_of_uncoveredMass_le R huncovered
  have hcoveredReal : (0 : ℝ) < Fintype.card (CoveredPoint R) := by
    have hambient : (0 : ℝ) < Fintype.card (Fin m → F) := by
      exact_mod_cast Fintype.card_pos
    exact (mul_pos (sub_pos.mpr hrho) hambient).trans_le hcoveredLower
  have hcoveredNat : 0 < Fintype.card (CoveredPoint R) := by
    exact_mod_cast hcoveredReal
  let : Nonempty (CoveredPoint R) := Fintype.card_pos_iff.mp hcoveredNat
  obtain ⟨Rand, instRand, cI, hcI, _, hnormalized, T, row, hrow⟩ :=
    exists_sampledConcatTester hd' hfield hd R s (by omega) hs0 hc.le hR
  let : Fintype Rand := instRand
  let (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  let : Nonempty (CoveredPointChoice R) := inferInstance
  let : Nonempty (SelfCorrectedOuterRand R h d') := inferInstance
  let : Nonempty (SampledConcatRand R h d' Rand) := inferInstance
  let lam : ℝ := cI / (3 * cI + 6 * c + 12 * s.card)
  have hden : 0 < 3 * cI + 6 * c + 12 * (s.card : ℝ) := by positivity
  have hlampos : 0 < lam := div_pos hcI hden
  have hlamle : lam ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  let T2 := binaryCodewordTesterOfConcat b hd R hc.le hlampos.le T row hrow
  have hbetapos : 0 < binaryUniformCoefficient d' c := by
    unfold binaryUniformCoefficient innerUniformCoefficient
    positivity
  have hmin :
      min 1 (innerUniformCoefficient d' /
        (3 * innerUniformCoefficient d' + 6 * c + 12 * s.card) * c / 2) ≤
      min 1 (lam * c / 2) := by
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnormalized hc.le) (by norm_num)
  have hbeta :
      binaryUniformCoefficient d' c ≤
        min 1 (lam * c / 2) / (2 * s.card + innerQueryCount d' + 2 : ℕ) := by
    unfold binaryUniformCoefficient
    rw [← hsCard]
    exact div_le_div_of_nonneg_right hmin (by positivity)
  have hslack : lam * gamma / 2 /
      (2 * s.card + innerQueryCount d' + 2 : ℕ) ≤ gamma := by
    apply (div_le_iff₀ (by positivity)).2
    have hpay := mul_le_mul_of_nonneg_right hlamle hgamma
    have hq : (1 : ℝ) ≤ (2 * s.card + innerQueryCount d' + 2 : ℕ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * s.card + innerQueryCount d' + 2)
    have hpayQ := mul_le_mul_of_nonneg_left hq hgamma
    nlinarith only [hpay, hpayQ, hgamma]
  refine ⟨s, hsCard, hs0, Rand, inferInstance, ⟨{
    query := T2.query
    accept := T2.accept
    completeness := T2.completeness
    soundness := ?_ }⟩⟩
  intro w epsilon hepsilon
  by_cases heps : 0 ≤ epsilon
  · have hpaid := sub_le_sub (mul_le_mul_of_nonneg_right hbeta heps) hslack
    calc
      binaryUniformCoefficient d' c * epsilon - gamma ≤
          min 1 (lam * c / 2) /
              (2 * s.card + innerQueryCount d' + 2 : ℕ) * epsilon -
            lam * gamma / 2 / (2 * s.card + innerQueryCount d' + 2 : ℕ) := hpaid
      _ = (min 1 (lam * c / 2) * epsilon - lam * gamma / 2) /
          (2 * s.card + innerQueryCount d' + 2 : ℕ) := by ring
      _ ≤ _ := T2.soundness w epsilon hepsilon
  · have hneg : binaryUniformCoefficient d' c * epsilon ≤ gamma :=
      (mul_nonpos_of_nonneg_of_nonpos hbetapos.le (le_of_not_ge heps)).trans hgamma
    exact (sub_nonpos.mpr hneg).trans (Probability.eventProb_nonneg _)


end
end PartTwoSampledInner
end
end PCP.GoldreichSudan
