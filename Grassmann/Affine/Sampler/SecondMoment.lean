import Grassmann.Affine.Flat.Basic
import PCP.DHK.HadLintest.Statement

/-!
# Finite second-moment bounds for subflat sampling

Second-moment estimates for a finite sampler: a uniformly random `ω : Ω` determines a set of
points `{x | contains ω x}`, each point is included with probability `p₁`, and two distinct points
are both included with probability at most `p₂`. Under these hypotheses (for subflat sampling they
come from affine-Grassmann counting) the file bounds the second moment of the number of points of
an event `E` that the sample hits, and proves the variance identity and the one-sided Chebyshev
lower-tail estimate used in `Grassmann.Affine.Sampler.Concentration`.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Codes Probability

noncomputable section

namespace SecondMoment

variable {Ω Point : Type*}

/-- The number of points of `E` contained in the sampled set `{x | contains ω x}`. -/
def hitCount [Fintype Point] (contains : Ω → Point → Prop) (E : Point → Prop)
    (ω : Ω) : ℝ :=
  ∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)

/-- Density of `E` inside a sampled finite set of cardinality `sampleCard`. -/
def density [Fintype Point] (contains : Ω → Point → Prop) (E : Point → Prop)
    (sampleCard : ℕ) (ω : Ω) : ℝ :=
  hitCount contains E ω / (sampleCard : ℝ)

/-- Real cardinality of an event. -/
def eventCount [Fintype Point] (E : Point → Prop) : ℝ :=
  ∑ x : Point, Agreement.propIndicator (E x)

theorem hitCount_sq_avg_eq_diag_add_offDiag
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop) :
    Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ)) =
      (∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x)) +
        (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          eventProb
            (fun ω : Ω =>
              (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))) := by
  classical
  have hsquare :
      ∀ ω : Ω,
        hitCount contains E ω ^ (2 : ℕ) =
          (∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)) +
            (∑ p ∈ (Finset.univ : Finset Point).offDiag,
              Agreement.propIndicator
                ((E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))) := by
    intro ω
    change
      Codes.HadLintest.eventMultiplicity (Finset.univ : Finset Point)
          (fun x ω => E x ∧ contains ω x) ω ^ (2 : ℕ) =
        (∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)) +
          (∑ p ∈ (Finset.univ : Finset Point).offDiag,
            Agreement.propIndicator
              ((E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)))
    simpa using
      (Codes.HadLintest.eventMultiplicity_sq_eq_single_add_offDiag
        (Ω := Ω) (ι := Point)
        (s := (Finset.univ : Finset Point))
        (P := fun x ω => E x ∧ contains ω x) ω)
  calc
    Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ))
        =
      Probability.avg
        (fun ω : Ω =>
          (∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)) +
            (∑ p ∈ (Finset.univ : Finset Point).offDiag,
              Agreement.propIndicator
                ((E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)))) := by
          congr
          funext ω
          exact hsquare ω
    _ =
      (∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x)) +
        (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          eventProb
            (fun ω : Ω =>
              (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))) := by
        let diag : Ω → ℝ :=
          fun ω => ∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)
        let offDiag : Ω → ℝ :=
          fun ω =>
            ∑ p ∈ (Finset.univ : Finset Point).offDiag,
              Agreement.propIndicator
                ((E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))
        have havg_add :
            Probability.avg (fun ω : Ω => diag ω + offDiag ω) =
              Probability.avg diag + Probability.avg offDiag := by
          unfold Probability.avg
          rw [Finset.sum_add_distrib, add_div]
        have hdiag :
            Probability.avg diag =
              ∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x) := by
          exact (Codes.HadLintest.sum_eventProb_eq_avg_sum
            (Ω := Ω) (ι := Point)
            (s := (Finset.univ : Finset Point))
            (P := fun x ω => E x ∧ contains ω x)).symm
        have hoff :
            Probability.avg offDiag =
              ∑ p ∈ (Finset.univ : Finset Point).offDiag,
                eventProb
                  (fun ω : Ω =>
                    (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)) := by
          exact (Codes.HadLintest.sum_offDiag_eventProb_eq_avg_sum
            (Ω := Ω) (ι := Point)
            (s := (Finset.univ : Finset Point))
            (P := fun x ω => E x ∧ contains ω x)).symm
        simpa [diag, offDiag] using havg_add.trans (by rw [hdiag, hoff])

theorem eventCount_sq_eq_diag_add_offDiag [Fintype Point] [DecidableEq Point]
    (E : Point → Prop) :
    eventCount (Point := Point) E ^ (2 : ℕ) =
      eventCount (Point := Point) E +
        (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          Agreement.propIndicator (E p.1 ∧ E p.2)) := by
  classical
  change
    Codes.HadLintest.eventMultiplicity (Finset.univ : Finset Point)
        (fun x _ => E x) () ^ (2 : ℕ) =
      eventCount (Point := Point) E +
        (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          Agreement.propIndicator (E p.1 ∧ E p.2))
  simpa [eventCount] using
    (Codes.HadLintest.eventMultiplicity_sq_eq_single_add_offDiag
      (Ω := Unit) (ι := Point)
      (s := (Finset.univ : Finset Point))
      (P := fun x _ => E x) ())

theorem offDiag_eventCount_eq_sq_sub [Fintype Point] [DecidableEq Point]
    (E : Point → Prop) :
    (∑ p ∈ (Finset.univ : Finset Point).offDiag,
      Agreement.propIndicator (E p.1 ∧ E p.2)) =
      eventCount (Point := Point) E ^ (2 : ℕ) - eventCount (Point := Point) E := by
  have h := eventCount_sq_eq_diag_add_offDiag (Point := Point) E
  linarith

theorem eventProb_with_fixed_point_le
    [Fintype Ω] (contains : Ω → Point → Prop) (E : Point → Prop)
    {p₁ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁)
    (x : Point) :
    eventProb (fun ω : Ω => E x ∧ contains ω x) ≤
      Agreement.propIndicator (E x) * p₁ := by
  classical
  by_cases hx : E x
  · have heq :
        (fun ω : Ω => E x ∧ contains ω x) =
          fun ω : Ω => contains ω x := by
      funext ω
      simp [hx]
    rw [heq, hpoint x]
    simp [Agreement.propIndicator, hx]
  · have heq :
        (fun ω : Ω => E x ∧ contains ω x) =
          fun _ω : Ω => False := by
      funext ω
      simp [hx]
    rw [heq, eventProb_false]
    simp [Agreement.propIndicator, hx]

theorem eventProb_with_fixed_pair_le
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {p₂ : ℝ}
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤ p₂)
    {p : Point × Point}
    (hp : p ∈ (Finset.univ : Finset Point).offDiag) :
    eventProb
        (fun ω : Ω =>
          (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)) ≤
      Agreement.propIndicator (E p.1 ∧ E p.2) * p₂ := by
  classical
  have hne : p.1 ≠ p.2 := by
    exact (Finset.mem_offDiag.mp hp).2.2
  by_cases hE : E p.1 ∧ E p.2
  · have heq :
        (fun ω : Ω =>
          (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)) =
          fun ω : Ω => contains ω p.1 ∧ contains ω p.2 := by
      funext ω
      simp [hE.1, hE.2]
    rw [heq]
    simpa [Agreement.propIndicator, hE] using hpair p.1 p.2 hne
  · have heq :
        (fun ω : Ω =>
          (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2)) =
          fun _ω : Ω => False := by
      funext ω
      apply propext
      constructor
      · intro h
        exact hE ⟨h.1.1, h.2.1⟩
      · intro hfalse
        exact False.elim hfalse
    rw [heq, eventProb_false]
    simp [Agreement.propIndicator, hE]

/--
Second moment of the hit count: if each point is included with probability `p₁` and each pair of
distinct points with probability at most `p₂`, then `E[hitCount²] ≤ |E| p₁ + (|E|² - |E|) p₂`.
-/
theorem avg_hitCount_sq_le_eventCount_mul_point_add_offDiag_mul_pair
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {p₁ p₂ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁)
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤ p₂) :
    Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ)) ≤
      eventCount (Point := Point) E * p₁ +
        (eventCount (Point := Point) E ^ (2 : ℕ) -
          eventCount (Point := Point) E) * p₂ := by
  classical
  rw [hitCount_sq_avg_eq_diag_add_offDiag]
  have hdiag :
      (∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x)) ≤
        eventCount (Point := Point) E * p₁ := by
    calc
      (∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x)) ≤
          ∑ x : Point, Agreement.propIndicator (E x) * p₁ := by
          apply Finset.sum_le_sum
          intro x _hx
          exact eventProb_with_fixed_point_le contains E hpoint x
      _ = eventCount (Point := Point) E * p₁ := by
          rw [eventCount, Finset.sum_mul]
  have hoff :
      (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          eventProb
            (fun ω : Ω =>
              (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))) ≤
        (eventCount (Point := Point) E ^ (2 : ℕ) -
          eventCount (Point := Point) E) * p₂ := by
    calc
      (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          eventProb
            (fun ω : Ω =>
              (E p.1 ∧ contains ω p.1) ∧ (E p.2 ∧ contains ω p.2))) ≤
        ∑ p ∈ (Finset.univ : Finset Point).offDiag,
          Agreement.propIndicator (E p.1 ∧ E p.2) * p₂ := by
          apply Finset.sum_le_sum
          intro p hp
          exact eventProb_with_fixed_pair_le contains E hpair hp
      _ =
        (∑ p ∈ (Finset.univ : Finset Point).offDiag,
          Agreement.propIndicator (E p.1 ∧ E p.2)) * p₂ := by
          rw [Finset.sum_mul]
      _ =
        (eventCount (Point := Point) E ^ (2 : ℕ) -
          eventCount (Point := Point) E) * p₂ := by
          rw [offDiag_eventCount_eq_sq_sub]
  linarith

/-- The second-moment bound for the hit count, divided by `sampleCard²`: a bound on
`E[density²]`. -/
theorem avg_density_sq_le_eventCount_mul_point_add_offDiag_mul_pair
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {sampleCard : ℕ} (hsampleCard_pos : 0 < sampleCard)
    {p₁ p₂ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁)
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤ p₂) :
    Probability.avg (fun ω : Ω => density contains E sampleCard ω ^ (2 : ℕ)) ≤
      (eventCount (Point := Point) E * p₁ +
        (eventCount (Point := Point) E ^ (2 : ℕ) -
          eventCount (Point := Point) E) * p₂) /
        (sampleCard : ℝ) ^ (2 : ℕ) := by
  classical
  have hsq :
      Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ)) ≤
        eventCount (Point := Point) E * p₁ +
          (eventCount (Point := Point) E ^ (2 : ℕ) -
            eventCount (Point := Point) E) * p₂ :=
    avg_hitCount_sq_le_eventCount_mul_point_add_offDiag_mul_pair
      contains E hpoint hpair
  have hsample_nonneg : 0 ≤ (sampleCard : ℝ) ^ (2 : ℕ) := sq_nonneg _
  have hsample_ne : (sampleCard : ℝ) ^ (2 : ℕ) ≠ 0 := by
    have hsample_ne' : (sampleCard : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hsampleCard_pos
    positivity
  calc
    Probability.avg (fun ω : Ω => density contains E sampleCard ω ^ (2 : ℕ))
        =
      Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ) /
        (sampleCard : ℝ) ^ (2 : ℕ)) := by
        congr
        funext ω
        simp [density]
        ring
    _ =
      Probability.avg (fun ω : Ω => hitCount contains E ω ^ (2 : ℕ)) /
        (sampleCard : ℝ) ^ (2 : ℕ) := by
        unfold Probability.avg
        rw [← Finset.sum_div]
        ring
    _ ≤
      (eventCount (Point := Point) E * p₁ +
        (eventCount (Point := Point) E ^ (2 : ℕ) -
          eventCount (Point := Point) E) * p₂) /
        (sampleCard : ℝ) ^ (2 : ℕ) := by
        exact div_le_div_of_nonneg_right hsq hsample_nonneg

theorem eventProb_mul_const_eq_avg_indicator_mul
    {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (c : ℝ) :
    eventProb E * c =
      Probability.avg (fun ω : Ω => Agreement.propIndicator (E ω) * c) := by
  classical
  change Probability.avg (fun ω : Ω => Agreement.propIndicator (E ω)) * c =
    Probability.avg (fun ω : Ω => Agreement.propIndicator (E ω) * c)
  unfold Probability.avg
  rw [← Finset.sum_mul]
  ring

theorem avg_indicator_mul_const_le_avg_of_event_imp_square_ge
    {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (Z : Ω → ℝ) {r : ℝ}
    (hpoint : ∀ ω : Ω, E ω → r ≤ Z ω ^ (2 : ℕ)) :
    eventProb E * r ≤ Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) := by
  classical
  rw [eventProb_mul_const_eq_avg_indicator_mul]
  apply Probability.avg_le_avg'
  intro ω
  by_cases hE : E ω
  · simp [Agreement.propIndicator, hE]
    exact hpoint ω hE
  · simpa [Agreement.propIndicator, hE] using sq_nonneg (Z ω)

/-- Centered second moment identity for finite uniform averages: if `E[Z] = μ`, then
`E[(Z - μ)²] = E[Z²] - μ²`. -/
theorem avg_centered_sq_eq_avg_sq_sub_mean_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) {μ : ℝ}
    (hmean : Probability.avg Z = μ) :
    Probability.avg (fun ω : Ω => (Z ω - μ) ^ (2 : ℕ)) =
      Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) - μ ^ (2 : ℕ) := by
  classical
  unfold Probability.avg at hmean ⊢
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  have hsumZ : (∑ ω : Ω, Z ω) = μ * (Fintype.card Ω : ℝ) := by
    have h := congrArg (fun r : ℝ => r * (Fintype.card Ω : ℝ)) hmean
    field_simp [hcard] at h
    linarith
  have hsum_center :
      (∑ ω : Ω, (Z ω - μ) ^ (2 : ℕ)) =
        (∑ ω : Ω, Z ω ^ (2 : ℕ)) -
          2 * μ * (∑ ω : Ω, Z ω) +
            (Fintype.card Ω : ℝ) * μ ^ (2 : ℕ) := by
    calc
      (∑ ω : Ω, (Z ω - μ) ^ (2 : ℕ)) =
          ∑ ω : Ω, (Z ω ^ (2 : ℕ) - 2 * μ * Z ω + μ ^ (2 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro ω _hω
        ring
      _ =
          (∑ ω : Ω, Z ω ^ (2 : ℕ)) -
            2 * μ * (∑ ω : Ω, Z ω) +
              (Fintype.card Ω : ℝ) * μ ^ (2 : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.mul_sum]
        simp [nsmul_eq_mul, mul_assoc]
  rw [hsum_center, hsumZ]
  field_simp [hcard]
  ring

/-- A second-moment bound `E[Z²] ≤ μ² + μβ` implies the variance bound `Var Z ≤ μβ`. -/
theorem variance_le_of_second_moment_bound
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) {μ β : ℝ}
    (hmean : Probability.avg Z = μ)
    (hsecond : Probability.avg (fun ω : Ω => Z ω ^ (2 : ℕ)) ≤ μ ^ (2 : ℕ) + μ * β) :
    Probability.avg (fun ω : Ω => (Z ω - μ) ^ (2 : ℕ)) ≤ μ * β := by
  rw [avg_centered_sq_eq_avg_sq_sub_mean_sq Z hmean]
  linarith

/--
One-sided Chebyshev lower-tail estimate: if `0 < a ≤ μ` and `Var Z ≤ μβ`, then
`Z < a/2` with probability at most `4β/a`.
-/
theorem lower_tail_of_variance_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {μ a β : ℝ}
    (ha_pos : 0 < a)
    (ha_le_mu : a ≤ μ)
    (hvar : Probability.avg (fun ω : Ω => (Z ω - μ) ^ (2 : ℕ)) ≤ μ * β) :
    eventProb (fun ω : Ω => Z ω < a / 2) ≤ 4 * β / a := by
  classical
  have hμ_pos : 0 < μ := lt_of_lt_of_le ha_pos ha_le_mu
  let r : ℝ := (μ / 2) ^ (2 : ℕ)
  have hdev :
      ∀ ω : Ω, Z ω < a / 2 → r ≤ (Z ω - μ) ^ (2 : ℕ) := by
    intro ω hω
    have hdiff_le : Z ω - μ ≤ -(μ / 2) := by
      linarith
    have hsq : (μ / 2) ^ (2 : ℕ) ≤ (Z ω - μ) ^ (2 : ℕ) := by
      nlinarith
    simpa [r] using hsq
  have hmarkov :
    eventProb (fun ω : Ω => Z ω < a / 2) * r ≤
        Probability.avg (fun ω : Ω => (Z ω - μ) ^ (2 : ℕ)) :=
    avg_indicator_mul_const_le_avg_of_event_imp_square_ge
      (fun ω : Ω => Z ω < a / 2) (fun ω => Z ω - μ) hdev
  have hr_pos : 0 < r := by
    have hhalf_pos : 0 < μ / 2 := by linarith
    exact sq_pos_of_pos hhalf_pos
  have hprob_mul_le : eventProb (fun ω : Ω => Z ω < a / 2) * r ≤ μ * β :=
    le_trans hmarkov hvar
  have hvar_nonneg : 0 ≤ Probability.avg (fun ω : Ω => (Z ω - μ) ^ (2 : ℕ)) := by
    unfold Probability.avg
    exact div_nonneg
      (Finset.sum_nonneg fun ω _hω => sq_nonneg _)
      (Nat.cast_nonneg _)
  have hμβ_nonneg : 0 ≤ μ * β := le_trans hvar_nonneg hvar
  have hβ_nonneg : 0 ≤ β :=
    nonneg_of_mul_nonneg_right hμβ_nonneg hμ_pos
  have hr_eq : r = μ ^ (2 : ℕ) / 4 := by
    dsimp [r]
    ring
  rw [hr_eq] at hprob_mul_le hr_pos
  have hdiv :
      eventProb (fun ω : Ω => Z ω < a / 2) ≤ μ * β / (μ ^ (2 : ℕ) / 4) := by
    exact (le_div_iff₀ hr_pos).2 hprob_mul_le
  calc
    eventProb (fun ω : Ω => Z ω < a / 2) ≤
        μ * β / (μ ^ (2 : ℕ) / 4) := hdiv
    _ = 4 * β / μ := by
        field_simp [ne_of_gt hμ_pos]
    _ ≤ 4 * β / a := by
        exact div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) hβ_nonneg) ha_pos ha_le_mu

end SecondMoment

end

end Grassmann.Affine
