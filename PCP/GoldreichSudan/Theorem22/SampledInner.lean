import PCP.GoldreichSudan.Codes.InnerMultilinear

/-!
# Goldreich–Sudan Section 3.3: soundness of the concatenated tester with sampled inner blocks

Soundness of the concatenated code in Section 3.3 of Goldreich–Sudan (*Locally Testable Codes and
PCPs of Almost-Linear Length*). The outer test picks a covered point and two lines through it;
the inner blocks it reads are therefore distributed according to the incidence of the sampled
lines, not uniformly. The bounds below keep that selected-block average separate from the
uniform block average that appears in the distance of the concatenated code, so no incidence
density factor is lost. The tester that pays for both averages is built in
`PCP.GoldreichSudan.Theorem22.SampledTester`.
-/

namespace PCP.GoldreichSudan
section
namespace PartTwoSampledInner

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h d' m n : ℕ}

/-- Averaged over covered points `r` and pairs of marked lines through `r`, the probability that
the line symbols `a` of the two lines disagree at `r` is at most the probability that the
self-corrected inner words differ, plus `2|s|` times the average distance of the inner blocks of
the marked lines from the multilinear encodings of their symbols. -/
theorem avg_decodedMismatch_le_sampledCost
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (a : Fin n → Sym F (d + 1))
    (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s) :
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0))) ≤
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        2 * (s.card : ℝ) *
          Probability.avg (fun r : CoveredPoint R =>
            Probability.avgOn (markedAt R r.1) (fun jt =>
              PCP.RobustLTC.relativeDistance (fun x => w (jt.1, x))
                (mlEncode (symToMl hd (a jt.1))))) := by
  classical
  let cost : Fin n → ℝ := fun j =>
    PCP.RobustLTC.relativeDistance (fun x => w (j, x))
      (mlEncode (symToMl hd (a j)))
  let correctedMismatch : (Fin n × F) → (Fin n × F) → ℝ := fun jt jt' =>
    Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
      selfCorrectWord (fun x => w (jt.1, x))
          (powAssign h d' jt.2) b.1 s ≠
        selfCorrectWord (fun x => w (jt'.1, x))
          (powAssign h d' jt'.2) b.2 s)
  have havgOnMono (S : Finset (Fin n × F))
      {f g : (Fin n × F) → ℝ} (hfg : ∀ x ∈ S, f x ≤ g x) :
      Probability.avgOn S f ≤ Probability.avgOn S g := by
    unfold Probability.avgOn
    by_cases hS : S.card = 0
    · simp [hS]
    · simp only [hS, ↓reduceDIte]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum hfg) (by positivity)
  have havgOnAdd (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (f g : (Fin n × F) → ℝ) :
      Probability.avgOn S (fun x => f x + g x) = Probability.avgOn S f + Probability.avgOn S g := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte, Finset.sum_add_distrib]
    ring
  have havgOnMulLeft (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (c : ℝ) (f : (Fin n × F) → ℝ) :
      Probability.avgOn S (fun x => c * f x) = c * Probability.avgOn S f := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte]
    rw [← Finset.mul_sum]
    ring
  have havgOnConst (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (c : ℝ) : Probability.avgOn S (fun _ => c) = c := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hS
    field_simp [hcard]
  have hpoint (r : CoveredPoint R) :
      Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) ≤
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' => correctedMismatch jt jt')) +
          2 * (s.card : ℝ) *
            Probability.avgOn (markedAt R r.1) (fun jt => cost jt.1) := by
    let S := markedAt R r.1
    have hS : S.Nonempty := r.property
    have hinner (jt : Fin n × F) :
        Probability.avgOn S (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0) ≤
          Probability.avgOn S (fun jt' =>
            correctedMismatch jt jt' + (s.card : ℝ) * (cost jt.1 + cost jt'.1)) := by
      apply havgOnMono
      intro jt' _
      exact decodedMismatch_le_selfCorrectedMismatch_add_cost hd a w jt jt' s hs hs0
    have houter := havgOnMono S (fun jt _ => hinner jt)
    calc
      Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) =
          Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) := by rfl
      _ ≤ Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              correctedMismatch jt jt' +
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) := houter
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt') +
              Probability.avgOn S (fun jt' =>
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) := by
        apply congrArg (Probability.avgOn S)
        funext jt
        exact havgOnAdd S hS _ _
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt')) +
          Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              (s.card : ℝ) * (cost jt.1 + cost jt'.1))) :=
        havgOnAdd S hS _ _
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt')) +
          2 * (s.card : ℝ) * Probability.avgOn S (fun jt => cost jt.1) := by
        congr 1
        calc
          Probability.avgOn S (fun jt =>
              Probability.avgOn S (fun jt' =>
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) =
              Probability.avgOn S (fun jt =>
                (s.card : ℝ) * Probability.avgOn S (fun jt' =>
                  cost jt.1 + cost jt'.1)) := by
            apply congrArg (Probability.avgOn S)
            funext jt
            exact havgOnMulLeft S hS (s.card : ℝ)
              (fun jt' => cost jt.1 + cost jt'.1)
          _ = Probability.avgOn S (fun jt =>
                (s.card : ℝ) *
                  (cost jt.1 + Probability.avgOn S (fun jt' => cost jt'.1))) := by
            apply congrArg (Probability.avgOn S)
            funext jt
            rw [havgOnAdd S hS, havgOnConst S hS]
          _ = (s.card : ℝ) *
                Probability.avgOn S (fun jt =>
                  cost jt.1 + Probability.avgOn S (fun jt' => cost jt'.1)) :=
            havgOnMulLeft S hS (s.card : ℝ) _
          _ = (s.card : ℝ) *
                (Probability.avgOn S (fun jt => cost jt.1) +
                  Probability.avgOn S (fun _ => Probability.avgOn S (fun jt' => cost jt'.1))) := by
            rw [havgOnAdd S hS]
          _ = 2 * (s.card : ℝ) * Probability.avgOn S (fun jt => cost jt.1) := by
            rw [havgOnConst S hS]
            ring
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_mul_left] at havg
  exact havg

/-- The Section 3.3 soundness inequality. If the truncated tester satisfies `RejectsFar` with
constant `c ≥ 0` and slack `gamma`, then `c` times the distance of `w` from the concatenated code,
minus `gamma`, is at most the self-corrected mismatch probability, plus `c` times the uniform
average inner-block distance, plus `2|s|` times the inner-block distance averaged over the blocks
the outer test selects. -/
theorem concatDistance_le_sampledInnerCost
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c gamma : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c gamma) :
    c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) w - gamma ≤
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        c * Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d') (fun x => w (j, x))) +
        2 * (s.card : ℝ) *
          Probability.avg (fun r : CoveredPoint R =>
            Probability.avgOn (markedAt R r.1) (fun jt =>
              PCP.RobustLTC.distanceToCode (innerCodewords F h d')
                (fun x => w (jt.1, x)))) := by
  obtain ⟨a, ha, _⟩ := exists_decodedOuterWord_distance_bridge hd w
  have hdist := distanceToCode_concatCodewords_le_avg_inner_add_outer hd R w a
  have hsampled := avg_decodedMismatch_le_sampledCost hd R a w s hs hs0
  simp_rw [← ha] at hdist hsampled
  have houter := hR a
  rw [truncTester_rejProb_eq] at houter
  have hcorrected := houter.trans hsampled
  have hscaled := mul_le_mul_of_nonneg_left hdist hc
  linarith

end
end PartTwoSampledInner
end
end PCP.GoldreichSudan
