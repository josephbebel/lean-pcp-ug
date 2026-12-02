import Probability.FDist.MapBind

/-!
# Rao's heavy-answer estimate

This file proves the finite probability estimate in the proof of Lemma 17 of Rao, *Parallel
Repetition in Projection Games and a Concentration Bound*. Call an answer `a` heavy for `r` if
`Pr[A = a | R = r] ≥ τ`. If `A` and `B` are conditionally independent given `R`, then the
probability that `A = f_R(B)` and `A` is not heavy for `R` is at most `τ`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {A B R : Type*}
variable [Fintype A] [Fintype B] [Fintype R]
variable [DecidableEq A]

/-- Rao's heavy-answer estimate. Let `(R, A, B)` be sampled as `R ~ μR`, then `A ~ pA R` and
`B ~ pB R` independently, and let `τ ≥ 0`. The probability that `A = f R B` and
`(pA R).p A < τ` is at most `τ`. -/
theorem _root_.Games.ProjectionGame.projection_heavy_bad_bound
    (μR : FDist R)
    (pA : R → FDist A)
    (pB : R → FDist B)
    (f : R → B → A)
    {τ : ℝ}
    (hτ0 : 0 ≤ τ) :
    let joint : FDist (R × (A × B)) :=
      μR.bind fun r =>
        (pA r).bind fun a =>
          (pB r).map fun b => (r, (a, b))
    let heavy : R → A → Prop :=
      fun r a => τ ≤ ((pA r).p a : ℝ)
    joint.prob
      (fun rab =>
        rab.2.1 = f rab.1 rab.2.2 ∧ ¬ heavy rab.1 rab.2.1)
      ≤ τ := by
  classical
  dsimp only
  let bad : R × (A × B) → Prop :=
    fun rab =>
      rab.2.1 = f rab.1 rab.2.2 ∧ ¬ τ ≤ ((pA rab.1).p rab.2.1 : ℝ)
  have hinner_eq :
      ∀ r : R,
        (((pA r).bind fun a =>
            (pB r).map fun b => (r, (a, b))).prob bad)
          =
        ∑ b, ((pB r).p b : ℝ) *
          (if ¬ τ ≤ ((pA r).p (f r b) : ℝ) then
            ((pA r).p (f r b) : ℝ)
          else
            0) := by
    intro r
    rw [FDist.prob_bind]
    calc
      (∑ a, ((pA r).p a : ℝ) *
          ((pB r).map (fun b => (r, (a, b)))).prob bad)
          =
        ∑ a, ((pA r).p a : ℝ) *
          (pB r).prob (fun b => a = f r b ∧ ¬ τ ≤ ((pA r).p a : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [FDist.prob_map_preimage]
      _ =
        ∑ a, ((pA r).p a : ℝ) *
          (∑ b, if a = f r b ∧ ¬ τ ≤ ((pA r).p a : ℝ) then ((pB r).p b : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          have hprob :
              (pB r).prob (fun b => a = f r b ∧ ¬τ ≤ ((pA r).p a : ℝ)) =
                ∑ b,
                  if a = f r b ∧ ¬τ ≤ ((pA r).p a : ℝ) then
                    ((pB r).p b : ℝ)
                  else
                    0 := by
            unfold FDist.prob FDist.probNNReal
            rw [NNReal.coe_sum]
            refine Finset.sum_congr rfl ?_
            intro b _hb
            by_cases heq : a = f r b
            · subst a
              by_cases hlt : ((pA r).p (f r b) : ℝ) < τ
              · have hnot : ¬τ ≤ ((pA r).p (f r b) : ℝ) := not_le.mpr hlt
                simp [hnot]
              · have hle : τ ≤ ((pA r).p (f r b) : ℝ) := le_of_not_gt hlt
                simp [hle]
            · simp [heq]
          rw [hprob]
      _ =
        ∑ a, ∑ b,
          ((pA r).p a : ℝ) *
            (if a = f r b ∧ ¬ τ ≤ ((pA r).p a : ℝ) then ((pB r).p b : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
      _ =
        ∑ b, ∑ a,
          ((pA r).p a : ℝ) *
            (if a = f r b ∧ ¬ τ ≤ ((pA r).p a : ℝ) then ((pB r).p b : ℝ) else 0) := by
          rw [Finset.sum_comm]
      _ =
        ∑ b, ((pB r).p b : ℝ) *
          (if ¬ τ ≤ ((pA r).p (f r b) : ℝ) then
            ((pA r).p (f r b) : ℝ)
          else
            0) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases hheavy : τ ≤ ((pA r).p (f r b) : ℝ)
          · rw [ite_eq_right (by simpa using hheavy)]
            have hzero :
                (∑ a,
                  ((pA r).p a : ℝ) *
                    (if a = f r b ∧ ¬τ ≤ ((pA r).p a : ℝ) then
                      ((pB r).p b : ℝ)
                    else
                      0)) = 0 := by
              rw [Finset.sum_eq_zero]
              intro a _ha
              by_cases ha : a = f r b
              · subst a
                simp [hheavy]
              · simp [ha]
            rw [hzero]
            ring
          · rw [ite_eq_left hheavy]
            rw [Finset.sum_eq_single (f r b)]
            · simp [hheavy, mul_comm]
            · intro a _ha ha
              have hne : a ≠ f r b := ha
              simp [hne]
            · intro hmem
              simp at hmem
  have hinner_le :
      ∀ r : R,
        (((pA r).bind fun a =>
            (pB r).map fun b => (r, (a, b))).prob bad)
          ≤ τ := by
    intro r
    rw [hinner_eq r]
    calc
      (∑ b, ((pB r).p b : ℝ) *
          (if ¬ τ ≤ ((pA r).p (f r b) : ℝ) then
            ((pA r).p (f r b) : ℝ)
          else
            0))
          ≤ ∑ b, ((pB r).p b : ℝ) * τ := by
          refine Finset.sum_le_sum ?_
          intro b _hb
          by_cases hheavy : τ ≤ ((pA r).p (f r b) : ℝ)
          · rw [ite_eq_right (by simpa using hheavy)]
            simpa using mul_nonneg (NNReal.coe_nonneg ((pB r).p b)) hτ0
          · rw [ite_eq_left hheavy]
            exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hheavy))
              (NNReal.coe_nonneg _)
      _ = τ := by
          rw [← Finset.sum_mul]
          have hmass : (∑ b, ((pB r).p b : ℝ)) = 1 := by
            exact_mod_cast (pB r).mass_one
          simp [hmass]
  rw [FDist.prob_bind]
  calc
    (∑ r, (μR.p r : ℝ) *
        (((pA r).bind fun a =>
          (pB r).map fun b => (r, (a, b))).prob bad))
        ≤ ∑ r, (μR.p r : ℝ) * τ := by
        refine Finset.sum_le_sum ?_
        intro r _hr
        exact mul_le_mul_of_nonneg_left (hinner_le r) (NNReal.coe_nonneg _)
    _ = τ := by
        rw [← Finset.sum_mul]
        have hmass : (∑ r, (μR.p r : ℝ)) = 1 := by
          exact_mod_cast μR.mass_one
        simp [hmass]

omit [Fintype A] [Fintype B] [Fintype R] [DecidableEq A] in
/-- `projection_heavy_bad_bound` for random variables `Rvar`, `Avar`, `Bvar` on a finite
probability space whose joint law is `R ~ μR` followed by independent `A ~ pA R`, `B ~ pB R`. -/
theorem _root_.Games.ProjectionGame.projection_heavy_bad_bound_of_map_eq
    {Ω : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq R] [DecidableEq (R × (A × B))]
    (μ : FDist Ω)
    (Rvar : Ω → R) (Avar : Ω → A) (Bvar : Ω → B)
    (μR : FDist R)
    (pA : R → FDist A)
    (pB : R → FDist B)
    (f : R → B → A)
    {τ : ℝ}
    (hτ0 : 0 ≤ τ)
    (hmap :
      μ.map (fun ω => (Rvar ω, (Avar ω, Bvar ω))) =
        μR.bind fun r =>
          (pA r).bind fun a =>
            (pB r).map fun b => (r, (a, b))) :
    μ.prob
        (fun ω =>
          Avar ω = f (Rvar ω) (Bvar ω) ∧ ¬ τ ≤ ((pA (Rvar ω)).p (Avar ω) : ℝ))
      ≤ τ := by
  classical
  let bad : R × (A × B) → Prop :=
    fun rab => rab.2.1 = f rab.1 rab.2.2 ∧ ¬ τ ≤ ((pA rab.1).p rab.2.1 : ℝ)
  have hprob_eq :
      μ.prob
          (fun ω =>
            Avar ω = f (Rvar ω) (Bvar ω) ∧ ¬ τ ≤ ((pA (Rvar ω)).p (Avar ω) : ℝ)) =
        μ.prob (fun ω => bad (Rvar ω, (Avar ω, Bvar ω))) := by
    exact μ.prob_congr (by intro ω; rfl)
  rw [hprob_eq, ← FDist.prob_map_preimage μ (fun ω => (Rvar ω, (Avar ω, Bvar ω))) bad, hmap]
  exact ProjectionGame.projection_heavy_bad_bound μR pA pB f hτ0

end

end

end Games.Rao
