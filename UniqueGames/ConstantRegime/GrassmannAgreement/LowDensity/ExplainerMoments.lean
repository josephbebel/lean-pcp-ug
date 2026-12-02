import UniqueGames.ConstantRegime.GrassmannAgreement.AdjacentPairCover
import Probability.Average.Lemmas

/-!
# Explainer moment identities

This file isolates the finite Fubini step behind the explainer-moment diagnostic in
`notes/archive/notes/ConstantRegime/20260617b.md`.  The Grassmann-specific work is the exact counting of ambient extensions; once
those pointwise probabilities are known, these lemmas convert them into averaged moment
identities.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

variable {Label Ω : Type*}

/-- Uniform mass of objects explained by one label. -/
def labelExplainedMass [Fintype Ω]
    (Explained : Label → Ω → Prop)
    [∀ ell : Label, DecidablePred (Explained ell)] (ell : Label) : ℝ :=
  finitePredicateMass (Explained ell)

/-- A weighted indicator average is the weight times the event mass. -/
theorem finitePredicateMass_weightedIndicator
    {Ω : Type*} [Fintype Ω] (Event : Ω → Prop) [DecidablePred Event] (c : ℝ) :
    Probability.avg (fun x : Ω => if Event x then c else 0) = c * finitePredicateMass Event := by
  unfold finitePredicateMass
  calc
    Probability.avg (fun x : Ω => if Event x then c else 0)
        = Probability.avg (fun x : Ω => c * (if Event x then (1 : ℝ) else 0)) := by
          congr 1
          ext x
          by_cases hx : Event x <;> simp [hx]
    _ = c * Probability.avg (fun x : Ω => if Event x then (1 : ℝ) else 0) := by
      rw [Probability.avg_mul_left]

/--
If a uniform label explains each object with the same pointwise probability `q`, then the average
over labels of their explained masses is `q`.
-/
theorem avg_labelExplainedMass_eq_of_pointwise_label_avg
    [Fintype Label] [Nonempty Label] [Fintype Ω] [Nonempty Ω]
    (Explained : Label → Ω → Prop)
    [∀ ell : Label, DecidablePred (Explained ell)] (q : ℝ)
    (hpoint :
      ∀ x : Ω, Probability.avg (fun ell : Label =>
        if Explained ell x then (1 : ℝ) else 0) = q) :
    Probability.avg (fun ell : Label => labelExplainedMass Explained ell) = q := by
  unfold labelExplainedMass finitePredicateMass
  rw [Probability.avg_avg_comm]
  calc
    Probability.avg (fun x : Ω =>
        Probability.avg (fun ell : Label => if Explained ell x then (1 : ℝ) else 0))
        = Probability.avg (fun _x : Ω => q) := by
          congr 1
          ext x
          exact hpoint x
    _ = q := Probability.avg_const q

/--
If a uniform label explains an object with probability `q` exactly on an event `Good` and with
probability zero off that event, then the average label explained mass is
`q * mass(Good)`.
-/
theorem avg_labelExplainedMass_eq_weighted_eventMass_of_pointwise_label_avg
    [Fintype Label] [Nonempty Label] [Fintype Ω] [Nonempty Ω]
    (Explained : Label → Ω → Prop)
    [∀ ell : Label, DecidablePred (Explained ell)]
    (Good : Ω → Prop) [DecidablePred Good] (q : ℝ)
    (hpoint :
      ∀ x : Ω, Probability.avg (fun ell : Label =>
        if Explained ell x then (1 : ℝ) else 0) =
          if Good x then q else 0) :
    Probability.avg (fun ell : Label => labelExplainedMass Explained ell) =
      q * finitePredicateMass Good := by
  unfold labelExplainedMass finitePredicateMass
  rw [Probability.avg_avg_comm]
  calc
    Probability.avg (fun x : Ω =>
        Probability.avg (fun ell : Label => if Explained ell x then (1 : ℝ) else 0))
        = Probability.avg (fun x : Ω => if Good x then q else 0) := by
          congr 1
          ext x
          exact hpoint x
    _ = q * Probability.avg (fun x : Ω => if Good x then (1 : ℝ) else 0) := by
      rw [finitePredicateMass_weightedIndicator]
      simp [finitePredicateMass]

/--
For any nonnegative finite family `p`, some label controls the second moment by
`p label * E[p]`.  This is the finite max step used in the mixing diagnostic.
-/
theorem exists_label_mul_avg_ge_avg_sq_of_nonneg
    {Label : Type*} [Fintype Label] [Nonempty Label]
    (p : Label → ℝ) (hp_nonneg : ∀ ell : Label, 0 ≤ p ell) :
    ∃ ell : Label, Probability.avg (fun ell' : Label => p ell' ^ 2) ≤ p ell * Probability.avg p := by
  classical
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset Label)) (f := p) (h := Finset.univ_nonempty) with
    ⟨ell, _hell, hmax⟩
  refine ⟨ell, ?_⟩
  calc
    Probability.avg (fun ell' : Label => p ell' ^ 2)
        ≤ Probability.avg (fun ell' : Label => p ell * p ell') := by
          apply Probability.avg_le_avg
          intro ell'
          have hle : p ell' ≤ p ell := hmax ell' (Finset.mem_univ ell')
          have hnonneg : 0 ≤ p ell' := hp_nonneg ell'
          calc
            p ell' ^ 2 = p ell' * p ell' := by ring
            _ ≤ p ell * p ell' := mul_le_mul_of_nonneg_right hle hnonneg
    _ = p ell * Probability.avg p := by
      rw [Probability.avg_mul_left]

/--
If edge-explanation masses satisfy a small-set-mixing inequality
`e_lambda ≤ p_lambda^2 + σ p_lambda`, then some label has large enough patch mass to account for
the global edge moment.
-/
theorem exists_label_large_of_mixing_moments
    {Label : Type*} [Fintype Label] [Nonempty Label]
    (p e : Label → ℝ) (hp_nonneg : ∀ ell : Label, 0 ≤ p ell)
    (μ ν σ : ℝ)
    (hμ : Probability.avg p = μ) (hν : Probability.avg e = ν)
    (hmix : ∀ ell : Label, e ell ≤ p ell ^ 2 + σ * p ell) :
    ∃ ell : Label, ν ≤ (p ell + σ) * μ := by
  obtain ⟨ell, hell⟩ := exists_label_mul_avg_ge_avg_sq_of_nonneg p hp_nonneg
  refine ⟨ell, ?_⟩
  have hmix_avg :
      Probability.avg e ≤ Probability.avg (fun ell' : Label => p ell' ^ 2 + σ * p ell') :=
    Probability.avg_le_avg hmix
  have hsplit :
      Probability.avg (fun ell' : Label => p ell' ^ 2 + σ * p ell') =
        Probability.avg (fun ell' : Label => p ell' ^ 2) + σ * Probability.avg p := by
    rw [Probability.avg_add, Probability.avg_mul_left]
  calc
    ν = Probability.avg e := hν.symm
    _ ≤ Probability.avg (fun ell' : Label => p ell' ^ 2) + σ * Probability.avg p := by
      rw [hsplit] at hmix_avg
      exact hmix_avg
    _ ≤ p ell * Probability.avg p + σ * Probability.avg p := by
      linarith [hell]
    _ = (p ell + σ) * μ := by
      rw [hμ]
      ring

/--
Ratio form of `exists_label_large_of_mixing_moments`: when `μ = E[p] > 0`, some label satisfies
`ν / μ - σ ≤ p label`.
-/
theorem exists_label_mass_ge_div_sub_of_mixing_moments
    {Label : Type*} [Fintype Label] [Nonempty Label]
    (p e : Label → ℝ) (hp_nonneg : ∀ ell : Label, 0 ≤ p ell)
    (μ ν σ : ℝ) (hμpos : 0 < μ)
    (hμ : Probability.avg p = μ) (hν : Probability.avg e = ν)
    (hmix : ∀ ell : Label, e ell ≤ p ell ^ 2 + σ * p ell) :
    ∃ ell : Label, ν / μ - σ ≤ p ell := by
  obtain ⟨ell, hell⟩ :=
    exists_label_large_of_mixing_moments p e hp_nonneg μ ν σ hμ hν hmix
  refine ⟨ell, ?_⟩
  have hν_div_mul : (ν / μ) * μ = ν := by
    field_simp [ne_of_gt hμpos]
  have hmul : (ν / μ) * μ ≤ (p ell + σ) * μ := by
    rw [hν_div_mul]
    exact hell
  have hdiv : ν / μ ≤ p ell + σ := by
    nlinarith [hmul, hμpos]
  linarith

/--
Paper-shaped moment corollary.  If the average patch-explanation mass is `q`, the average
edge-explanation mass is `(q / 2) * agreement`, and each label satisfies the small-set-mixing
bound `e ≤ p^2 + σp`, then some label explains at least `agreement / 2 - σ` of the patches.
-/
theorem exists_label_mass_ge_half_agreement_sub_of_mixing_moments
    {Label : Type*} [Fintype Label] [Nonempty Label]
    (p e : Label → ℝ) (hp_nonneg : ∀ ell : Label, 0 ≤ p ell)
    (q agreement σ : ℝ) (hq : 0 < q)
    (hpatch : Probability.avg p = q)
    (hedge : Probability.avg e = (q / 2) * agreement)
    (hmix : ∀ ell : Label, e ell ≤ p ell ^ 2 + σ * p ell) :
    ∃ ell : Label, agreement / 2 - σ ≤ p ell := by
  obtain ⟨ell, hell⟩ :=
    exists_label_mass_ge_div_sub_of_mixing_moments
      p e hp_nonneg q ((q / 2) * agreement) σ hq hpatch hedge hmix
  refine ⟨ell, ?_⟩
  have hratio : ((q / 2) * agreement) / q - σ = agreement / 2 - σ := by
    field_simp [ne_of_gt hq]
  rwa [← hratio]

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
