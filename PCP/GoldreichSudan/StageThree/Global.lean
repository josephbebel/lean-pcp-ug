import PCP.GoldreichSudan.StageThree.Soundness

/-!
# Goldreich–Sudan §4.2.4 — global Stage-III sampling

This file combines the Stage-II good-event estimate (Lemma 4.9) with the Stage-III union bound for
a fixed good outer sample, proving Lemma 4.12 for the full two-stage sampling experiment. The
experiment is represented directly as the paper's nested finite distribution: first average
uniformly over `(S₁,S₂)`, then use the uniform `T` distribution on the uniformized Stage-III sample
space `stageThreeCoins`. On a Stage-II-bad outer sample the violation event is set to `True`, so
those samples are charged to Lemma 4.9's `1/5` failure probability rather than assigning a
biased distribution to an empty or dependent `T` fiber.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

section GlobalStageThree

variable [Nonempty Q]

/-- The Stage-II good event for an outer sample `(S₁,S₂)`: every common question `x` has a
nonempty tagged conditional coin fiber on both sides, and the restricted verifier `W_{S₁,S₂}`
accepts every strategy triple with probability at most `6ε`. -/
def stageThreeGood (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ} {ε : ℝ}
    (SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂)) : Prop :=
  (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ SS.1 x)) ∧
  (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ SS.2 x)) ∧
  ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
    V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε

/-- The nested Stage-III violation probability: uniformly average over outer samples `(S₁,S₂)`,
then sample `T` uniformly from the Stage-III sample space of that outer sample and ask that some
strategy triple be accepted with probability more than `7ε`. A bad outer sample contributes one.
-/
def stageThreeNestedViolationProb (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ N : ℕ} {ε : ℝ} : ℝ := by
  classical
  exact Probability.avg fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
    if stageThreeGood (ε := ε) V SS then
      Probability.eventProb (fun T : Fin N → V.stageThreeCoins SS.1 SS.2 =>
        ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
          7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2)
      else 1

/-! ### Finite sample-size tails -/

/-- A positive exponential tail eventually falls below any positive target. -/
theorem eventually_mul_exp_neg_le {K c target : ℝ} (hK : 0 < K) (hc : 0 < c)
    (htarget : 0 < target) :
    ∀ᶠ N : ℕ in Filter.atTop, K * Real.exp (-(c * (N : ℝ))) ≤ target := by
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hscale : Filter.Tendsto (fun n : ℕ => c * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop' hc hnat
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(c * (n : ℝ))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hlt : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(c * (n : ℝ))) < target / K :=
    hexp.eventually_lt_const (by positivity)
  filter_upwards [hlt] with n hn
  exact le_of_lt <| by
    calc
      K * Real.exp (-(c * (n : ℝ))) < K * (target / K) :=
        mul_lt_mul_of_pos_left hn hK
      _ = target := by field_simp

/-- The five finite tail inequalities used by Lemma 4.12 can be met simultaneously by positive
natural sample sizes. This is the finite existence part of the paper's displayed sample-size
choice; the asymptotic size bounds are handled separately, in the proof of Lemma 4.5. -/
theorem exists_stageThreeTailSizes
    [Fintype A] [Fintype A₁] [Fintype A₂]
    [Nonempty A] [Nonempty A₁] [Nonempty A₂] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N₁ N₂ N : ℕ),
      0 < N₁ ∧ 0 < N₂ ∧ 0 < N ∧
      2 * (Fintype.card Q : ℝ) *
          Real.exp (-((δ ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20 ∧
      2 * (Fintype.card Q : ℝ) *
          Real.exp (-((δ ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20 ∧
      ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (δ / 2) * (N₁ : ℝ))) ≤ 1 / 20 ∧
      ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (δ / 2) * (N₂ : ℝ))) ≤ 1 / 20 ∧
      (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
          Real.exp (-(2 * δ ^ (2 : ℕ) * (N : ℝ))) ≤ 2 / 15 := by
  have hstat : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (Fintype.card Q : ℝ) *
          Real.exp (-((δ ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (n : ℝ))) ≤ 1 / 20 := by
    have h := eventually_mul_exp_neg_le
      (K := 2 * (Fintype.card Q : ℝ))
      (c := (δ ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)))
      (target := 1 / 20) (by positivity) (by positivity) (by norm_num)
    simpa [mul_assoc] using h
  have hBE : ∀ᶠ n : ℕ in Filter.atTop,
      ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (δ / 2) * (n : ℝ))) ≤ 1 / 20 := by
    have h := eventually_mul_exp_neg_le
      (K := ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ))
      (c := (1 / 10) * (δ / 2)) (target := 1 / 20)
      (by positivity) (by positivity) (by norm_num)
    simpa [mul_assoc] using h
  have hT : ∀ᶠ n : ℕ in Filter.atTop,
      (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
          Real.exp (-(2 * δ ^ (2 : ℕ) * (n : ℝ))) ≤ 2 / 15 := by
    have h := eventually_mul_exp_neg_le
      (K := (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ))
      (c := 2 * δ ^ (2 : ℕ)) (target := 2 / 15)
      (by positivity) (by positivity) (by norm_num)
    simpa [mul_assoc] using h
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < n := by
    rw [Filter.eventually_atTop]
    exact ⟨1, fun n hn => lt_of_lt_of_le Nat.zero_lt_one hn⟩
  obtain ⟨N₁, hN₁data⟩ :=
    Filter.Eventually.exists ((hstat.and hBE).and hpos)
  obtain ⟨N₂, hN₂data⟩ :=
    Filter.Eventually.exists ((hstat.and hBE).and hpos)
  obtain ⟨N, hNdata⟩ :=
    Filter.Eventually.exists (hT.and hpos)
  rcases hN₁data with ⟨⟨hstat₁, hBE₁⟩, hpos₁⟩
  rcases hN₂data with ⟨⟨hstat₂, hBE₂⟩, hpos₂⟩
  rcases hNdata with ⟨hT, hposN⟩
  exact ⟨N₁, N₂, N, hpos₁, hpos₂, hposN, hstat₁, hstat₂, hBE₁, hBE₂, hT⟩

/-- The explicit finite-tail form of GS Lemma 4.9.  This is the direct input to the
Stage-III global union bound; the asymptotic form, with sample sizes given by a polynomial
majorant, is `lemma49`. -/
theorem lemma49_of_tail_bounds [Nonempty Q] [Fintype Q₁] [Fintype Q₂] [Nonempty Ω]
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hstat₁ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20)
    (hstat₂ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20)
    (hBE3tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) ≤ 1 / 20)
    (hBE4tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) ≤ 1 / 20) :
    Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ SS.1 x)) ∧
      (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ SS.2 x)) ∧
      ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε) ≥ 4 / 5 := by
  classical
  letI : Nonempty Q₁ := ⟨V.q₁ (Classical.arbitrary Ω)⟩
  letI : Nonempty Q₂ := ⟨V.q₂ (Classical.arbitrary Ω)⟩
  letI : Nonempty (Fin N₁ → Q₁) := ⟨fun _ => Classical.arbitrary Q₁⟩
  letI : Nonempty (Fin N₂ → Q₂) := ⟨fun _ => Classical.arbitrary Q₂⟩
  let splitOf : (Q → A) → Set Q := fun P => Classical.choose (hV.split P)
  have hsplit₁ : ∀ P : Q → A, ∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∈ splitOf P ∧
        V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2 := by
    intro P P₁ P₂
    simpa [splitOf] using (Classical.choose_spec (hV.split P)).1 P₁ P₂
  have hsplit₂ : ∀ P : Q → A, ∀ (_P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∉ splitOf P ∧
        V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) < ε / 2 := by
    intro P P₁ P₂
    simpa [splitOf] using (Classical.choose_spec (hV.split P)).2 P₁ P₂
  let D₁ : (Fin N₁ → Q₁) → Prop := fun S₁ => ∃ x : Q,
    ε / (Fintype.card Q : ℝ) <
      |probA V.q₁ S₁ (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)|
  let D₂ : (Fin N₂ → Q₂) → Prop := fun S₂ => ∃ x : Q,
    ε / (Fintype.card Q : ℝ) <
      |probA V.q₂ S₂ (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)|
  have hD₁sample :
      Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => D₁ S₁) ≤
        2 * (Fintype.card Q : ℝ) *
          Real.exp (-((ε ^ (2 : ℕ) / 4) *
            (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) := by
    simpa [D₁, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (eventProb_exists_probA_deviation_le_relative V.q V.q₁ hN₁ hε hε1.le
        hV.uniform_q hV.uniform_q₁)
  have hD₂sample :
      Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => D₂ S₂) ≤
        2 * (Fintype.card Q : ℝ) *
          Real.exp (-((ε ^ (2 : ℕ) / 4) *
            (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) := by
    simpa [D₂, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (eventProb_exists_probA_deviation_le_relative V.q V.q₂ hN₂ hε hε1.le
        hV.uniform_q hV.uniform_q₂)
  have hfst (E : (Fin N₁ → Q₁) → Prop) :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => E SS.1) =
        Probability.eventProb E := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp only [Probability.eventProb_const]
    unfold Probability.avg Probability.eventProb Probability.propIndicator
    rfl
  have hsnd (E : (Fin N₂ → Q₂) → Prop) :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => E SS.2) =
        Probability.eventProb E := by
    rw [Probability.eventProb_prod_eq_avg_left]
    simp only [Probability.eventProb_const]
    unfold Probability.avg Probability.eventProb Probability.propIndicator
    rfl
  have hD₁ :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1) =
          Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => D₁ S₁) := hfst _
      _ ≤ 2 * (Fintype.card Q : ℝ) *
          Real.exp (-((ε ^ (2 : ℕ) / 4) *
            (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) := hD₁sample
      _ ≤ 1 / 20 := hstat₁
  have hD₂ :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₂ SS.2) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₂ SS.2) =
          Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => D₂ S₂) := hsnd _
      _ ≤ 2 * (Fintype.card Q : ℝ) *
          Real.exp (-((ε ^ (2 : ℕ) / 4) *
            (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) := hD₂sample
      _ ≤ 1 / 20 := hstat₂
  have hBE3sample :
      Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ splitOf ε) ≤
        ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) :=
    eventProb_BE3_le hε hV splitOf hsplit₁ hN₁
  have hBE4sample :
      Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ splitOf ε) ≤
        ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) :=
    eventProb_BE4_le hε hV splitOf hsplit₂ hN₂
  have hBE3 :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        V.BE3 SS.1 splitOf ε) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          V.BE3 SS.1 splitOf ε) =
          Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ splitOf ε) :=
        hfst (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ splitOf ε)
      _ ≤ ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := hBE3sample
      _ ≤ 1 / 20 := hBE3tail
  have hBE4 :
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        V.BE4 SS.2 splitOf ε) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          V.BE4 SS.2 splitOf ε) =
          Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ splitOf ε) :=
        hsnd (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ splitOf ε)
      _ ≤ ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) := hBE4sample
      _ ≤ 1 / 20 := hBE4tail
  let Bad : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) → Prop := fun SS =>
    D₁ SS.1 ∨ D₂ SS.2 ∨ V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε
  have hbad : Probability.eventProb Bad ≤ 1 / 5 := by
    have h34 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => V.BE3 SS.1 splitOf ε)
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => V.BE4 SS.2 splitOf ε)
    have h234 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₂ SS.2)
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)
    have h1234 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1)
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        D₂ SS.2 ∨ V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)
    calc
      Probability.eventProb Bad ≤
          Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1) +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              D₂ SS.2 ∨ V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε) := by
        simpa [Bad] using h1234
      _ ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1) +
          (Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₂ SS.2) +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)) := by
        linarith
      _ ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₁ SS.1) +
          (Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => D₂ SS.2) +
            (Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              V.BE3 SS.1 splitOf ε) +
              Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
                V.BE4 SS.2 splitOf ε))) := by
        linarith
      _ ≤ 1 / 20 + (1 / 20 + (1 / 20 + 1 / 20)) := by
        linarith [hD₁, hD₂, hBE3, hBE4]
      _ = 1 / 5 := by norm_num
  have hgoodData : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂), ¬ Bad SS →
      (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ SS.1 x)) ∧
      (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ SS.2 x)) ∧
      ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε := by
    intro SS hnot
    have hnot' : ¬ (D₁ SS.1 ∨ D₂ SS.2 ∨ V.BE3 SS.1 splitOf ε ∨
        V.BE4 SS.2 splitOf ε) := by
      simpa [Bad] using hnot
    have hnotD₁ : ¬ D₁ SS.1 := by
      intro hD
      exact hnot' (Or.inl hD)
    have hnotD₂ : ¬ D₂ SS.2 := by
      intro hD
      exact hnot' (Or.inr (Or.inl hD))
    have hnotBE3 : ¬ V.BE3 SS.1 splitOf ε := by
      intro hE
      exact hnot' (Or.inr (Or.inr (Or.inl hE)))
    have hnotBE4 : ¬ V.BE4 SS.2 splitOf ε := by
      intro hE
      exact hnot' (Or.inr (Or.inr (Or.inr hE)))
    have hnotD₁' : ¬ ∃ x : Q,
        ε / (Fintype.card Q : ℝ) <
          |probA V.q₁ SS.1 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| := by
      simpa [D₁] using hnotD₁
    have hnotD₂' : ¬ ∃ x : Q,
        ε / (Fintype.card Q : ℝ) <
          |probA V.q₂ SS.2 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| := by
      simpa [D₂] using hnotD₂
    have hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ SS.1 x) := by
      intro x
      refine (fiberTotal_pos_iff V.q V.q₁ SS.1 x).mp ?_
      by_contra hpos
      have hzero : fiberTotal V.q V.q₁ SS.1 x = 0 := by
        exact le_antisymm (le_of_not_gt hpos)
          (fiberTotal_nonneg V.q V.q₁ SS.1 x)
      have hprob : probA V.q₁ SS.1 (fun r : Ω => V.q r = x) = 0 := by
        rw [probA_q_eq, hzero]
        simp
      have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hdev : ε / (Fintype.card Q : ℝ) <
          |probA V.q₁ SS.1 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| := by
        rw [hprob, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hQpos)]
        exact (div_lt_div_iff_of_pos_right hQpos).mpr hε1
      exact hnotD₁' ⟨x, hdev⟩
    have hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ SS.2 x) := by
      intro x
      refine (fiberTotal_pos_iff V.q V.q₂ SS.2 x).mp ?_
      by_contra hpos
      have hzero : fiberTotal V.q V.q₂ SS.2 x = 0 := by
        exact le_antisymm (le_of_not_gt hpos)
          (fiberTotal_nonneg V.q V.q₂ SS.2 x)
      have hprob : probA V.q₂ SS.2 (fun r : Ω => V.q r = x) = 0 := by
        rw [probA_q_eq, hzero]
        simp
      have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hdev : ε / (Fintype.card Q : ℝ) <
          |probA V.q₂ SS.2 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| := by
        rw [hprob, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hQpos)]
        exact (div_lt_div_iff_of_pos_right hQpos).mpr hε1
      exact hnotD₂' ⟨x, hdev⟩
    have hclose₁ : ∀ x : Q,
        |probA V.q₁ SS.1 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
          ε / (Fintype.card Q : ℝ) := by
      intro x
      exact le_of_not_gt (fun hgt => hnotD₁' ⟨x, hgt⟩)
    have hclose₂ : ∀ x : Q,
        |probA V.q₂ SS.2 (fun r : Ω => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
          ε / (Fintype.card Q : ℝ) := by
      intro x
      exact le_of_not_gt (fun hgt => hnotD₂' ⟨x, hgt⟩)
    have hsd₁ : UniqueGames.DKKMS.statDist (weightA V.q₁ SS.1) (weightB V.q V.q₁ SS.1) ≤ ε :=
      statDist_le_of_forall_probA_close V.q V.q₁ SS.1
        (fun x => (fiberTotal_pos_iff V.q V.q₁ SS.1 x).mpr (hne₁ x)) hε.le hclose₁
    have hsd₂ : UniqueGames.DKKMS.statDist (weightA V.q₂ SS.2) (weightB V.q V.q₂ SS.2) ≤ ε :=
      statDist_le_of_forall_probA_close V.q V.q₂ SS.2
        (fun x => (fiberTotal_pos_iff V.q V.q₂ SS.2 x).mpr (hne₂ x)) hε.le hclose₂
    have hBE1 : ¬ V.BE1 SS.1 ε := by
      intro hE
      exact (not_lt_of_ge hsd₁) hE
    have hBE2 : ¬ V.BE2 SS.2 ε := by
      intro hE
      exact (not_lt_of_ge hsd₂) hE
    letI : Nonempty (taggedCoins V.q₁ SS.1) := by
      rcases hne₁ (Classical.arbitrary Q) with ⟨p⟩
      exact ⟨⟨p.val, p.property.2⟩⟩
    letI : Nonempty (taggedCoins V.q₂ SS.2) := by
      rcases hne₂ (Classical.arbitrary Q) with ⟨p⟩
      exact ⟨⟨p.val, p.property.2⟩⟩
    have hsound : ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε := by
      intro P P₁ P₂
      exact restrictedAcceptProb_le_six_mul_of_not_bad SS.1 SS.2 splitOf
        hne₁ hne₂ hBE1 hBE2 hnotBE3 hnotBE4 P P₁ P₂
    exact ⟨hne₁, hne₂, hsound⟩
  have hgoodProb : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      ¬ Bad SS) ≥ 4 / 5 := by
    rw [Probability.eventProb_not_eq_one_sub Bad]
    linarith
  have hmono := Probability.eventProb_mono hgoodData
  linarith


/-! ### The global `2/3` Stage-III soundness estimate -/

/-- **Lemma 4.12**: under the explicit finite Stage-II tail conditions, the nested Stage-III
experiment has strategy-union violation probability at most `1/3`; hence the soundness is at most
`7ε` with probability at least `2/3`. -/
theorem uniformizedLemma412
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε) {N₁ N₂ N : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : 0 < N)
    (hstat₁ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20)
    (hstat₂ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20)
    (hBE3tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) ≤ 1 / 20)
    (hBE4tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) ≤ 1 / 20)
    (hTtail : (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) ≤ 2 / 15) :
    V.stageThreeNestedViolationProb (N₁ := N₁) (N₂ := N₂) (N := N) (ε := ε) ≤ 1 / 3 := by
  classical
  letI : Nonempty Q₁ := ⟨V.q₁ (Classical.arbitrary Ω)⟩
  letI : Nonempty Q₂ := ⟨V.q₂ (Classical.arbitrary Ω)⟩
  letI : Nonempty (Fin N₁ → Q₁) := ⟨fun _ => Classical.arbitrary Q₁⟩
  letI : Nonempty (Fin N₂ → Q₂) := ⟨fun _ => Classical.arbitrary Q₂⟩
  have hgood : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      stageThreeGood (ε := ε) V SS) ≥ 4 / 5 := by
    simpa [stageThreeGood] using
      (lemma49_of_tail_bounds (V := V) hε hε1 hV hN₁ hN₂
        hstat₁ hstat₂ hBE3tail hBE4tail)
  let τ : ℝ := (((Fintype.card A ^ Fintype.card Q : ℕ) *
      (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
      (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
      Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ)))
  have hτ0 : 0 ≤ τ := by
    dsimp [τ]
    exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hpoint : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂),
      (if stageThreeGood (ε := ε) V SS then
          Probability.eventProb (fun T : Fin N → V.stageThreeCoins SS.1 SS.2 =>
            ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
              7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2)
        else 1) ≤
      (if stageThreeGood (ε := ε) V SS then 0 else 1) + τ := by
    intro SS
    by_cases hSS : stageThreeGood (ε := ε) V SS
    · rw [ite_eq_left hSS, ite_eq_left hSS]
      have hdata :
          (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ SS.1 x)) ∧
          (∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ SS.2 x)) ∧
          ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
            V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε := by
        simpa [stageThreeGood] using hSS
      have htail := eventProb_stageThreeAccept_gt_seven_mul_le (V := V) SS.1 SS.2
        hdata.1 hdata.2.1 hN hε hdata.2.2
      simpa [τ] using htail
    · rw [ite_eq_right hSS, ite_eq_right hSS]
      linarith
  have hbad : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      ¬ stageThreeGood (ε := ε) V SS) ≤ 1 / 5 := by
    rw [Probability.eventProb_not_eq_one_sub (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      stageThreeGood (ε := ε) V SS)]
    linarith
  have hbadAvg :
      Probability.avg (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        if stageThreeGood (ε := ε) V SS then 0 else 1) =
        Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          ¬ stageThreeGood (ε := ε) V SS) := by
    unfold Probability.eventProb
    apply congrArg Probability.avg
    funext SS
    by_cases hSS : stageThreeGood (ε := ε) V SS <;> simp [hSS]
  calc
    V.stageThreeNestedViolationProb (N₁ := N₁) (N₂ := N₂) (N := N) (ε := ε) =
        Probability.avg (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          if stageThreeGood (ε := ε) V SS then
            Probability.eventProb (fun T : Fin N → V.stageThreeCoins SS.1 SS.2 =>
              ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
                7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2)
          else 1) := rfl
    _ ≤ Probability.avg (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          (if stageThreeGood (ε := ε) V SS then 0 else 1) + τ) := avg_le_avg' hpoint
    _ = Probability.avg (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          if stageThreeGood (ε := ε) V SS then 0 else 1) + Probability.avg (fun _ => τ) :=
      avg_add' _ _
    _ = Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          ¬ stageThreeGood (ε := ε) V SS) + τ := by
      rw [hbadAvg, Probability.avg_const]
    _ ≤ 1 / 5 + 2 / 15 := by
      linarith [hbad, hTtail]
    _ = 1 / 3 := by norm_num

/-! ### Extraction of one good finite Stage-III sample -/

/-- The nested estimate in `uniformizedLemma412` supplies a finite choice of restricted samples
`(S₁,S₂)` and an indexed Stage-III sample `T` with no strategy triple accepted with probability
more than `7ε`. This is the witness from which the Stage-III verifier `W_{S₁,S₂,T}` is built. -/
theorem exists_stageThreeGoodSample
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε) {N₁ N₂ N : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : 0 < N)
    (hstat₁ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20)
    (hstat₂ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20)
    (hBE3tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) ≤ 1 / 20)
    (hBE4tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) ≤ 1 / 20)
    (hTtail : (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) ≤ 2 / 15) :
    ∃ (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
      (T : Fin N → V.stageThreeCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
          V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂ ≤ 7 * ε := by
  classical
  letI : Nonempty Q₁ := ⟨V.q₁ (Classical.arbitrary Ω)⟩
  letI : Nonempty Q₂ := ⟨V.q₂ (Classical.arbitrary Ω)⟩
  letI : Nonempty (Fin N₁ → Q₁) := ⟨fun _ => Classical.arbitrary Q₁⟩
  letI : Nonempty (Fin N₂ → Q₂) := ⟨fun _ => Classical.arbitrary Q₂⟩
  have hprob := uniformizedLemma412 (V := V) hε hε1 hV hN₁ hN₂ hN
    hstat₁ hstat₂ hBE3tail hBE4tail hTtail
  let f : ((Fin N₁ → Q₁) × (Fin N₂ → Q₂)) → ℝ := fun SS =>
    if stageThreeGood (ε := ε) V SS then
      Probability.eventProb (fun T : Fin N → V.stageThreeCoins SS.1 SS.2 =>
        ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
          7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2)
    else 1
  have hfavg : Probability.avg f ≤ 1 / 3 := by
    simpa [f, stageThreeNestedViolationProb] using hprob
  have hf_le_one : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂), f SS ≤ 1 := by
    intro SS
    by_cases hSS : stageThreeGood (ε := ε) V SS
    · rw [show f SS = Probability.eventProb (fun T : Fin N → V.stageThreeCoins SS.1 SS.2 =>
          ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
            7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2) by
          simp [f, hSS]]
      exact Probability.eventProb_le_one _
    · simp [f, hSS]
  obtain ⟨SS, hSSlt⟩ : ∃ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂), f SS < 1 := by
    by_contra hnone
    have hlower : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂), (1 : ℝ) ≤ f SS := by
      intro SS
      exact le_of_not_gt (fun hlt => hnone ⟨SS, hlt⟩)
    have hone : (1 : ℝ) ≤ Probability.avg f := by
      rw [← Probability.avg_const (α := (Fin N₁ → Q₁) × (Fin N₂ → Q₂)) (1 : ℝ)]
      exact avg_le_avg' hlower
    linarith
  have hgood : stageThreeGood (ε := ε) V SS := by
    by_contra hbad
    have hfSS : f SS = 1 := by simp [f, hbad]
    linarith
  let E : (Fin N → V.stageThreeCoins SS.1 SS.2) → Prop := fun T =>
    ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
      7 * ε < V.uniformizedStageThreeAcceptProb SS.1 SS.2 T s.1 s.2.1 s.2.2
  have hEprob : Probability.eventProb E < 1 := by
    simpa [f, hgood, E] using hSSlt
  letI : Nonempty (V.stageThreeCoins SS.1 SS.2) := by
    let x : Q := Classical.choice (inferInstance : Nonempty Q)
    obtain ⟨p₁⟩ := hgood.1 x
    obtain ⟨p₂⟩ := hgood.2.1 x
    have hpair : 0 < V.stageThreePairCard SS.1 SS.2 x :=
      V.stageThreePairCard_pos SS.1 SS.2 hgood.1 hgood.2.1 x
    have hmultiple : 0 < V.stageThreeCardMultiple SS.1 SS.2 :=
      V.stageThreeCardMultiple_pos SS.1 SS.2 hgood.1 hgood.2.1
    have hmult : 0 < V.stageThreeMultiplicity SS.1 SS.2 x := by
      exact Nat.div_pos
        (Nat.le_of_dvd hmultiple (V.stageThreePairCard_dvd_multiple SS.1 SS.2 x)) hpair
    exact ⟨⟨x, ⟨⟨0, hmult⟩, ⟨p₁, p₂⟩⟩⟩⟩
  letI : Nonempty (Fin N → V.stageThreeCoins SS.1 SS.2) :=
    ⟨fun _ => Classical.arbitrary _⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin N → V.stageThreeCoins SS.1 SS.2, ¬ E T := by
    by_contra hnone
    have hall : ∀ T : Fin N → V.stageThreeCoins SS.1 SS.2, E T := by
      intro T
      by_contra hnot
      exact hnone ⟨T, hnot⟩
    have hone : Probability.eventProb E = 1 := (eventProb_eq_one_iff E).2 hall
    linarith
  refine ⟨SS.1, SS.2, T, hgood, ?_⟩
  intro P P₁ P₂
  exact le_of_not_gt (fun hgt => hT ⟨(P, P₁, P₂), hgt⟩)

end GlobalStageThree

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
