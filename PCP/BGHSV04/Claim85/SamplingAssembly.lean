import PCP.BGHSV04.Robustness.Claim86

/-!
# §8.1 Claim 8.5: combining the three sampling events

This file proves the deterministic finite-probability part of Claim 8.5.  The three hypotheses
`hproof_bad`, `hinput_bad`, and `hmismatch_bad` of `claim85_good_line_repair_probability_ge` are
the three bounds that the paper's Sampling Lemma B.3 gives for a `λ`-biased line sample.  The
line space `L` is a parameter here; the variance bound and the transport to canonical lines are
proved in `PCP.BGHSV04.Claim85.Sampling`.

On a line outside those three bad events, the input mismatch density divided by
the input density is at least `δ' - δ/324`.  The polynomial root bound shows that
every other degree-bounded line polynomial is at distance at least `1/2` from the proof line,
while the corrected polynomial costs the input mismatch fraction.
-/

namespace PCP.BGHSV04
section


open PCP.RobustLTC Probability

noncomputable section

/-- Punctured distance is bounded by the full line distance. -/
theorem puncturedLineDistance_le_relativeDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F → F) : puncturedLineDistance u v ≤ relativeDistance u v := by
  unfold puncturedLineDistance puncturedLineHammingDistance relativeDistance hammingDistance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.univ : Finset F).filter
      (fun t => t ≠ 0 ∧ u t ≠ v t) ⊆
      (Finset.univ : Finset F).filter (fun t => u t ≠ v t) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Fraction of the input restriction that disagrees with the corrected input: the mismatch
density divided by the input density (`0` when the input density is `0`). -/
def claim85InputRepairDistance {L : Type*} (inputDensity mismatchDensity : L → ℝ)
    (l : L) : ℝ :=
  if inputDensity l = 0 then 0 else mismatchDensity l / inputDensity l

/-- The Claim 8.5 local repair event on line `l`: every line polynomial `q` of degree at most `d`
either is the corrected polynomial, and then the input repair distance is at least `τ`, or is at
relative distance at least `1/2` from the actual line values. -/
def claim85LocalRepairEvent {L F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (actual : L → F → F) (corrected : L → Polynomial F)
    (inputRepair : L → ℝ) (d : ℕ) (τ : ℝ) (l : L) : Prop :=
  ∀ q : Polynomial F, q.natDegree ≤ d →
    (q = corrected l → τ ≤ inputRepair l) ∧
    (q ≠ corrected l → (1 / 2 : ℝ) ≤
      relativeDistance (actual l) (fun t => q.eval t))

theorem claim85LocalRepairEvent_of_good
    {L F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {actual : L → F → F} {corrected : L → Polynomial F}
    {inputRepair : L → ℝ} {d : ℕ} {τ : ℝ} {l : L}
    (hclose : relativeDistance (actual l) (fun t => (corrected l).eval t) < 1 / 3)
    (hinput : τ ≤ inputRepair l)
    (hcorrected : (corrected l).natDegree ≤ d)
    (hdegree : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : d + 1 ≤ Fintype.card F) :
    claim85LocalRepairEvent actual corrected inputRepair d τ l := by
  intro q hq
  constructor
  · intro hqeq
    simpa [hqeq] using hinput
  · intro hqne
    have hclose' : puncturedLineDistance (actual l)
        (fun t => (corrected l).eval t) ≤ (1 / 3 : ℝ) := by
      exact (puncturedLineDistance_le_relativeDistance _ _).trans hclose.le
    have hline := punctured_line_distance_ge_of_polynomial
      (ε := (1 / 3 : ℝ)) hclose' hcorrected hq hqne.symm hcard
    linarith [hdegree]

/-- Outside the three bad events of Sampling Lemma B.3, each of probability at most `δ/12`, the
local repair event holds with threshold `δ' - δ/324`; hence it has probability at least
`1 - δ/4`. -/
theorem claim85_good_line_repair_probability_ge
    {L F : Type*} [Fintype L] [Nonempty L]
    [Field F] [Fintype F] [DecidableEq F]
    {actual : L → F → F} {corrected : L → Polynomial F}
    {inputDensity mismatchDensity : L → ℝ}
    {d : ℕ} {μI μB δ δ' : ℝ}
    (hIpos : 0 < μI)
    (hdelta : 0 < δ) (hdelta_lt : δ < δ') (hdelta'_le_one : δ' ≤ 1)
    (hglobal : δ' * μI ≤ μB)
    (hcorrected : ∀ l, (corrected l).natDegree ≤ d)
    (hmismatch_le : ∀ l, mismatchDensity l ≤ inputDensity l)
    (hproof_bad : eventProb (fun l =>
      (1 / 3 : ℝ) ≤ relativeDistance (actual l) (fun t => (corrected l).eval t)) ≤ δ / 12)
    (hinput_bad : eventProb (fun l => (1 + δ / 648) * μI < inputDensity l) ≤ δ / 12)
    (hmismatch_bad : eventProb (fun l => mismatchDensity l < μB - δ / 648 * μI) ≤ δ / 12)
    (hdegree : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : d + 1 ≤ Fintype.card F) :
    1 - δ / 4 ≤
      eventProb (fun l => claim85LocalRepairEvent actual corrected
        (claim85InputRepairDistance inputDensity mismatchDensity) d
        (δ' - δ / 324) l) := by
  let E₁ : L → Prop := fun l =>
    (1 / 3 : ℝ) ≤ relativeDistance (actual l) (fun t => (corrected l).eval t)
  let E₂ : L → Prop := fun l => (1 + δ / 648) * μI < inputDensity l
  let E₃ : L → Prop := fun l => mismatchDensity l < μB - δ / 648 * μI
  let Bad : L → Prop := fun l => E₁ l ∨ E₂ l ∨ E₃ l
  have hbad : eventProb Bad ≤ δ / 4 := by
    have hunion := eventProb_union3_le (Bad := Bad) (A := E₁) (B := E₂) (C := E₃) (by
      intro l hl
      exact hl)
    rw [show eventProb E₁ = eventProb (fun l =>
      (1 / 3 : ℝ) ≤ relativeDistance (actual l) (fun t => (corrected l).eval t)) by rfl,
      show eventProb E₂ = eventProb (fun l => (1 + δ / 648) * μI < inputDensity l) by rfl,
      show eventProb E₃ = eventProb (fun l => mismatchDensity l < μB - δ / 648 * μI) by rfl] at hunion
    linarith
  have hgood : 1 - δ / 4 ≤ eventProb (fun l => ¬ Bad l) := by
    rw [eventProb_not_eq_one_sub]
    linarith
  have hsubset : eventProb (fun l => ¬ Bad l) ≤
      eventProb (fun l => claim85LocalRepairEvent actual corrected
        (claim85InputRepairDistance inputDensity mismatchDensity) d
        (δ' - δ / 324) l) := by
    apply eventProb_mono
    intro l hl
    have hE₁ : ¬ E₁ l := fun h => hl (Or.inl h)
    have hE₂ : ¬ E₂ l := fun h => hl (Or.inr (Or.inl h))
    have hE₃ : ¬ E₃ l := fun h => hl (Or.inr (Or.inr h))
    have hmis_lower : (δ' - δ / 648) * μI ≤ mismatchDensity l := by
      have h1 : μB - δ / 648 * μI ≤ mismatchDensity l := le_of_not_gt hE₃
      nlinarith [hglobal]
    have hmis_pos : 0 < mismatchDensity l := by
      have hcoef : 0 < δ' - δ / 648 := by linarith
      have hpos : 0 < (δ' - δ / 648) * μI := mul_pos hcoef hIpos
      exact hpos.trans_le hmis_lower
    have hin_upper : inputDensity l ≤ (1 + δ / 648) * μI := le_of_not_gt hE₂
    have hin_pos : 0 < inputDensity l := by
      exact lt_of_lt_of_le hmis_pos (hmismatch_le l)
    have hratio : δ' - δ / 324 ≤
        claim85InputRepairDistance inputDensity mismatchDensity l := by
      unfold claim85InputRepairDistance
      rw [ite_eq_right (ne_of_gt hin_pos)]
      apply (le_div_iff₀ hin_pos).2
      have hcoef : 0 ≤ δ' - δ / 324 := by linarith
      have hmul : (δ' - δ / 324) * inputDensity l ≤
          (δ' - δ / 324) * ((1 + δ / 648) * μI) := by
        exact mul_le_mul_of_nonneg_left hin_upper hcoef
      have hscalar : (δ' - δ / 324) * (1 + δ / 648) ≤ δ' - δ / 648 := by
        nlinarith [hdelta, hdelta_lt, hdelta'_le_one]
      have hmul' : (δ' - δ / 324) * ((1 + δ / 648) * μI) ≤
          (δ' - δ / 648) * μI := by
        have h := mul_le_mul_of_nonneg_right hscalar (le_of_lt hIpos)
        nlinarith
      exact hmul.trans (hmul'.trans hmis_lower)
    exact claim85LocalRepairEvent_of_good
      (hclose := lt_of_not_ge hE₁) hratio (hcorrected l) hdegree hcard
  exact hgood.trans hsubset

end
end
end PCP.BGHSV04
