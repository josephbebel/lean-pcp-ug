import Mathlib.Algebra.Order.Chebyshev
import Probability.Average.Basic

/-!
# Local-majority averaging lemmas for finite incidence systems

A finite incidence system here is a finite type `Patch` together with, for each patch `p`, a
finite nonempty type `Face p` and a predicate `Good p` on it. This file proves the averaging
facts used in the Grassmann agreement argument, independently of any linear algebra:

* `finite_incidence_many_patches_have_many_good_faces`: if the average good-face density is at
  least `θ`, then at least a `θ / 2` fraction of patches have good-face density at least `θ / 2`;
* `finite_incidence_good_pair_mass_ge_incidence_sq`: two faces sampled independently from a
  uniformly random patch are both good with probability at least `θ ^ 2`;
* `finite_incidence_consistency_mass_ge_incidence_sq`: hence, if any two good faces of a patch
  are consistent, a random face pair is consistent with probability at least `θ ^ 2`.

In the Grassmann setting the patches are `k`-dimensional subspaces and the faces are the
`r`-dimensional subspaces of a patch (compare `GrassmannPatchOver` and `GrassmannFaceUnder`);
there these lemmas give the first step of the dimension descent in
`UniqueGames.GrassmannAgreement.DimensionDescent`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

lemma finiteAvg_le_of_forall_le {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) :
    Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hfg a)) (by positivity)

lemma finiteAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    Probability.avg (fun a => f a + g a) = Probability.avg f + Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, add_div]

lemma finiteAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  classical
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  field_simp [hcard]

lemma finiteAvg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    Probability.avg (fun a => f a * c) = Probability.avg f * c := by
  unfold Probability.avg
  rw [← Finset.sum_mul]
  ring

lemma finiteAvg_indicator_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    0 ≤ Probability.avg (fun a => if P a then (1 : ℝ) else 0) := by
  exact Probability.avg_nonneg (fun a => by by_cases ha : P a <;> simp [ha])

lemma finiteAvg_indicator_le_one {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    Probability.avg (fun a => if P a then (1 : ℝ) else 0) ≤ 1 := by
  have hle :
      Probability.avg (fun a => if P a then (1 : ℝ) else 0) ≤ Probability.avg (fun _ : α => 1) := by
    exact finiteAvg_le_of_forall_le (fun a => by by_cases ha : P a <;> simp [ha])
  rw [finiteAvg_const] at hle
  exact hle

/--
If a `[0,1]`-valued finite density has average at least `θ`, then at least `θ / 2` of the
points have density at least `θ / 2`.
-/
theorem finiteAvg_indicator_many_ge_half_of_avg_ge {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ)
    (hf1 : ∀ a, f a ≤ 1)
    (havg : θ ≤ Probability.avg f) :
    θ / 2 ≤ Probability.avg (fun a => if θ / 2 ≤ f a then (1 : ℝ) else 0) := by
  classical
  have hpoint₁ :
      ∀ a, f a ≤ if θ / 2 ≤ f a then (1 : ℝ) else θ / 2 := by
    intro a
    by_cases ha : θ / 2 ≤ f a
    · simp [ha, hf1 a]
    · have hlt : f a < θ / 2 := lt_of_not_ge ha
      simp [ha, le_of_lt hlt]
  have havg₁ :
      Probability.avg f ≤ Probability.avg (fun a => if θ / 2 ≤ f a then (1 : ℝ) else θ / 2) :=
    finiteAvg_le_of_forall_le hpoint₁
  have hpoint₂ :
      ∀ a,
        (if θ / 2 ≤ f a then (1 : ℝ) else θ / 2) ≤
          (if θ / 2 ≤ f a then (1 : ℝ) else 0) + θ / 2 := by
    intro a
    by_cases ha : θ / 2 ≤ f a
    · have hhalf_nonneg : 0 ≤ θ / 2 := by positivity
      simp [ha, hhalf_nonneg]
    · simp [ha]
  have havg₂ :
      Probability.avg (fun a => if θ / 2 ≤ f a then (1 : ℝ) else θ / 2) ≤
        Probability.avg (fun a => (if θ / 2 ≤ f a then (1 : ℝ) else 0) + θ / 2) :=
    finiteAvg_le_of_forall_le hpoint₂
  have hsplit :
      Probability.avg (fun a => (if θ / 2 ≤ f a then (1 : ℝ) else 0) + θ / 2) =
        Probability.avg (fun a => if θ / 2 ≤ f a then (1 : ℝ) else 0) + θ / 2 := by
    rw [finiteAvg_add, finiteAvg_const]
  linarith

/-- The good-face density of patch `p`: the fraction of faces `s : Face p` with `Good p s`. -/
def incidenceDensity {Patch : Type*} [Fintype Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    (p : Patch) : ℝ :=
  Probability.avg (fun s : Face p => if Good p s then (1 : ℝ) else 0)

lemma incidenceDensity_nonneg {Patch : Type*} [Fintype Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    (p : Patch) :
    0 ≤ incidenceDensity Face Good p := by
  exact finiteAvg_indicator_nonneg (Good p)

lemma incidenceDensity_le_one {Patch : Type*} [Fintype Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    (p : Patch) :
    incidenceDensity Face Good p ≤ 1 := by
  exact finiteAvg_indicator_le_one (Good p)

/--
Finite incidence local-majority lemma: if the average good-face density is at least `θ`, then at
least `θ / 2` of patches have good-face density at least `θ / 2`.
-/
theorem finite_incidence_many_patches_have_many_good_faces
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    {θ : ℝ}
    (hθ0 : 0 < θ)
    (hinc :
      θ ≤ Probability.avg (fun p : Patch => incidenceDensity Face Good p)) :
    θ / 2 ≤
      Probability.avg (fun p : Patch =>
        if θ / 2 ≤ incidenceDensity Face Good p then (1 : ℝ) else 0) := by
  exact finiteAvg_indicator_many_ge_half_of_avg_ge hθ0
    (incidenceDensity_le_one Face Good)
    hinc

lemma finiteAvg_sq_ge_sq_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Probability.avg f) ^ 2 ≤ Probability.avg (fun a => f a ^ 2) := by
  classical
  let s : ℝ := ∑ a : α, f a
  let ssq : ℝ := ∑ a : α, f a ^ 2
  let c : ℝ := Fintype.card α
  have hc_pos : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos (α := α))
  have hcs : s ^ 2 ≤ c * ssq := by
    dsimp [s, ssq, c]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f)
    simpa using h
  have hdiv : s ^ 2 / c ^ 2 ≤ ssq / c := by
    field_simp [hc_pos.ne', (sq_pos_of_pos hc_pos).ne']
    nlinarith
  have hrewrite :
      (s / c) ^ 2 = s ^ 2 / c ^ 2 := by
    ring
  unfold Probability.avg
  change (s / c) ^ 2 ≤ ssq / c
  rw [hrewrite]
  exact hdiv

/--
For fixed `p`, independently sampling two faces gives the square of the local good-face density.
-/
lemma finite_incidence_good_pair_density_eq_sq
    {Patch : Type*} [Fintype Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    (p : Patch) :
    Probability.avg (fun s : Face p =>
      Probability.avg (fun t : Face p =>
        if Good p s ∧ Good p t then (1 : ℝ) else 0)) =
      (incidenceDensity Face Good p) ^ 2 := by
  classical
  let d : ℝ := incidenceDensity Face Good p
  have hinner :
      ∀ s : Face p,
        Probability.avg (fun t : Face p => if Good p s ∧ Good p t then (1 : ℝ) else 0) =
          (if Good p s then (1 : ℝ) else 0) * d := by
    intro s
    by_cases hs : Good p s
    · simp [d, incidenceDensity, hs]
    · have hzero :
          (fun t : Face p => if Good p s ∧ Good p t then (1 : ℝ) else 0) =
            fun _ : Face p => 0 := by
        funext t
        simp [hs]
      rw [hzero, finiteAvg_const]
      simp [d, hs]
  calc
    Probability.avg (fun s : Face p =>
      Probability.avg (fun t : Face p =>
        if Good p s ∧ Good p t then (1 : ℝ) else 0))
        = Probability.avg (fun s : Face p => (if Good p s then (1 : ℝ) else 0) * d) := by
          apply Probability.avg_eq_of_const
          intro s
          exact hinner s
    _ = d ^ 2 := by
          rw [finiteAvg_mul_const]
          simp [d, incidenceDensity, pow_two]

/--
The total good-face-pair mass is the average square of local good-face densities.
-/
theorem finite_incidence_good_pair_mass_eq_avg_sq
    {Patch : Type*} [Fintype Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)] :
    Probability.avg (fun p : Patch =>
      Probability.avg (fun s : Face p =>
        Probability.avg (fun t : Face p =>
          if Good p s ∧ Good p t then (1 : ℝ) else 0))) =
      Probability.avg (fun p : Patch => (incidenceDensity Face Good p) ^ 2) := by
  apply Probability.avg_eq_of_const
  intro p
  exact finite_incidence_good_pair_density_eq_sq Face Good p

/--
If the finite incidence agreement is at least `θ`, then the independently sampled good-face-pair
mass is at least `θ ^ 2`.
-/
theorem finite_incidence_good_pair_mass_ge_incidence_sq
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hinc :
      θ ≤ Probability.avg (fun p : Patch => incidenceDensity Face Good p)) :
    θ ^ 2 ≤
      Probability.avg (fun p : Patch =>
        Probability.avg (fun s : Face p =>
          Probability.avg (fun t : Face p =>
            if Good p s ∧ Good p t then (1 : ℝ) else 0))) := by
  have hpair_eq := finite_incidence_good_pair_mass_eq_avg_sq Face Good
  rw [hpair_eq]
  have havg_nonneg :
      0 ≤ Probability.avg (fun p : Patch => incidenceDensity Face Good p) := by
    exact Probability.avg_nonneg (incidenceDensity_nonneg Face Good)
  have hsq :
      θ ^ 2 ≤ (Probability.avg (fun p : Patch => incidenceDensity Face Good p)) ^ 2 := by
    nlinarith
  exact le_trans hsq (finiteAvg_sq_ge_sq_avg (fun p : Patch => incidenceDensity Face Good p))

/--
If any two good faces of the same patch form a `Consistent` pair, then average good-face density
at least `θ ≥ 0` forces the probability that a uniformly random patch and two independent uniform
faces of it form a consistent pair to be at least `θ ^ 2`.
-/
theorem finite_incidence_consistency_mass_ge_incidence_sq
    {Patch : Type*} [Fintype Patch] [Nonempty Patch]
    (Face : Patch → Type*) [∀ p, Fintype (Face p)] [∀ p, Nonempty (Face p)]
    (Good : ∀ p, Face p → Prop) [∀ p, DecidablePred (Good p)]
    (Consistent : ∀ p, Face p → Face p → Prop)
    [∀ p s t, Decidable (Consistent p s t)]
    {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hinc :
      θ ≤ Probability.avg (fun p : Patch => incidenceDensity Face Good p))
    (hgood :
      ∀ p (s t : Face p), Good p s → Good p t → Consistent p s t) :
    θ ^ 2 ≤
      Probability.avg (fun p : Patch =>
        Probability.avg (fun s : Face p =>
          Probability.avg (fun t : Face p =>
            if Consistent p s t then (1 : ℝ) else 0))) := by
  have hpair := finite_incidence_good_pair_mass_ge_incidence_sq Face Good hθ0 hinc
  refine le_trans hpair ?_
  refine finiteAvg_le_of_forall_le ?_
  intro p
  refine finiteAvg_le_of_forall_le ?_
  intro s
  refine finiteAvg_le_of_forall_le ?_
  intro t
  by_cases hs : Good p s
  · by_cases ht : Good p t
    · have hc : Consistent p s t := hgood p s t hs ht
      simp [hs, ht, hc]
    · by_cases hc : Consistent p s t <;> simp [ht, hc]
  · by_cases hc : Consistent p s t <;> simp [hs, hc]

end GrassmannAgreement

end

end
end UniqueGames
