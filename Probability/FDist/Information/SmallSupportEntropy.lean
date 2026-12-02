import Probability.FDist.Information.FintypeTensorization

/-!
# Small-support entropy bounds for finite public fibers

Corollary 26 of Rao's parallel-repetition paper (Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*) bounds an averaged fixed-event total-variation distance by first
turning the event-probability and small-answer-support hypotheses into a bound on a posterior
entropy cost. This file proves that finite log-sum step and the resulting tensorization bounds.

An event is described by a public law `η` on `ρ` and fiber masses `m r a` (the probability of
the event with answer `a` inside the public fiber `r`).

## Main definitions

* `publicFiberEventMass`: the total event probability `∑ᵣ η(r) ∑ₐ m(r, a)`.
* `publicFiberPosterior`: the posterior law of `(r, a)` given the event.
* `publicFiberPosteriorLogCost`: the posterior average of `log₂ (1 / m(r, a))`.
* `publicFiberSupportBudget`: the `η`-average of the number of answers with `m(r, a) ≠ 0`.

## Main results

* `publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower`: support at most `2^h` and
  event probability at least `2^{-d}` give posterior log-cost at most `h + d`.
* `mixed_conditioned_piFin_product_tv_avg_le_of_smallSupport_eventMass_lower` and its
  finite-index-type and abstract-kernel versions: the resulting average total-variation bound `β`
  when `h + d ≤ β² n`.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ρ ζ : Type*} [Fintype ρ] [Fintype ζ]

/-- Total mass `∑ᵣ η(r) ∑ₐ m(r, a)` of an event decomposed over public values: the probability
of the event, written as public mass times public-fiber event mass. -/
def publicFiberEventMass (η : FDist ρ) (m : ρ → ζ → NNReal) : ℝ :=
  ∑ r : ρ, (η.p r : ℝ) * ∑ a : ζ, (m r a : ℝ)

/-- `NNReal` version of `publicFiberEventMass`, used to build posterior finite
distributions. -/
def publicFiberEventMassNNReal (η : FDist ρ) (m : ρ → ζ → NNReal) : NNReal :=
  ∑ r : ρ, η.p r * ∑ a : ζ, m r a

theorem publicFiberEventMassNNReal_coe
    (η : FDist ρ) (m : ρ → ζ → NNReal) :
    (publicFiberEventMassNNReal η m : ℝ) = publicFiberEventMass η m := by
  unfold publicFiberEventMassNNReal publicFiberEventMass
  simp only [NNReal.coe_sum, NNReal.coe_mul]

/-- Posterior average of the logarithmic public-fiber conditioning cost:
`∑ η(r) m(r, a) / P · log₂ (1 / m(r, a))` over the pairs with `m(r, a) ≠ 0`, where `P` is
`publicFiberEventMass η m`. -/
def publicFiberPosteriorLogCost (η : FDist ρ) (m : ρ → ζ → NNReal) : ℝ :=
  ∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
    (((η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) / publicFiberEventMass η m) *
      log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)

/-- The `η`-weighted average `∑ᵣ η(r) · #{a : m(r, a) ≠ 0}` of the number of answers of positive
fiber mass. If each public fiber has at most `2^h` such answers, this is at most `2^h`. -/
def publicFiberSupportBudget (η : FDist ρ) (m : ρ → ζ → NNReal) : ℝ :=
  ∑ r : ρ, (η.p r : ℝ) * (Fintype.card {a : ζ // m r a ≠ 0} : ℝ)

theorem publicFiber_active_mass_eq_eventMass
    (η : FDist ρ) (m : ρ → ζ → NNReal) :
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
      (η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) =
      publicFiberEventMass η m := by
  classical
  let P : ρ × ζ → Prop := fun x => m x.1 x.2 ≠ 0
  let f : ρ × ζ → ℝ := fun x => (η.p x.1 : ℝ) * (m x.1 x.2 : ℝ)
  have hsub :
      (∑ x ∈ (Finset.univ.filter P), f x) =
        ∑ x : {x : ρ × ζ // P x}, f x := by
    exact Finset.sum_subtype (Finset.univ.filter P) (by intro x; simp [P]) f
  calc
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
      (η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) =
        ∑ x : {x : ρ × ζ // P x}, f x := by rfl
    _ = ∑ x ∈ (Finset.univ.filter P), f x := hsub.symm
    _ = ∑ x : ρ × ζ, f x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _hx
      by_cases hx : P x
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx]
        have hm : (m x.1 x.2 : ℝ) = 0 := by
          exact_mod_cast not_not.mp hx
        simp [f, hm]
    _ = ∑ r : ρ, (η.p r : ℝ) * ∑ a : ζ, (m r a : ℝ) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro r _hr
      rw [Finset.mul_sum]
    _ = publicFiberEventMass η m := by rfl

theorem publicFiber_active_mass_eq_eventMassNNReal
    (η : FDist ρ) (m : ρ → ζ → NNReal) :
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
      η.p x.1.1 * m x.1.1 x.1.2) =
      publicFiberEventMassNNReal η m := by
  apply NNReal.coe_injective
  rw [publicFiberEventMassNNReal_coe]
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  exact publicFiber_active_mass_eq_eventMass η m

/-- The posterior law of `(r, a)` given the event, on the pairs with `m(r, a) ≠ 0`: the pair
`(r, a)` has mass `η(r) m(r, a) / ∑ᵣ' η(r') ∑ₐ' m(r', a')`. -/
def publicFiberPosterior
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0) :
    FDist {x : ρ × ζ // m x.1 x.2 ≠ 0} := by
  classical
  refine
    { p := fun x => η.p x.1.1 * m x.1.1 x.1.2 / publicFiberEventMassNNReal η m
      mass_one := ?_ }
  calc
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
        η.p x.1.1 * m x.1.1 x.1.2 / publicFiberEventMassNNReal η m) =
        (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
          η.p x.1.1 * m x.1.1 x.1.2) / publicFiberEventMassNNReal η m := by
      rw [Finset.sum_div]
    _ = publicFiberEventMassNNReal η m / publicFiberEventMassNNReal η m := by
      rw [publicFiber_active_mass_eq_eventMassNNReal η m]
    _ = 1 := div_self hE

@[simp]
theorem publicFiberPosterior_apply
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (x : {x : ρ × ζ // m x.1 x.2 ≠ 0}) :
    (publicFiberPosterior η m hE).p x =
      η.p x.1.1 * m x.1.1 x.1.2 / publicFiberEventMassNNReal η m := by
  rfl

theorem publicFiberPosterior_apply_coe
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (x : {x : ρ × ζ // m x.1 x.2 ≠ 0}) :
    ((publicFiberPosterior η m hE).p x : ℝ) =
      ((η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) / publicFiberEventMass η m := by
  rw [publicFiberPosterior_apply]
  simp [publicFiberEventMassNNReal_coe]

theorem publicFiber_active_publicMass_eq_supportBudget
    (η : FDist ρ) (m : ρ → ζ → NNReal) :
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, (η.p x.1.1 : ℝ)) =
      publicFiberSupportBudget η m := by
  classical
  let P : ρ × ζ → Prop := fun x => m x.1 x.2 ≠ 0
  let f : ρ × ζ → ℝ := fun x => (η.p x.1 : ℝ)
  have hsub :
      (∑ x ∈ (Finset.univ.filter P), f x) =
        ∑ x : {x : ρ × ζ // P x}, f x := by
    exact Finset.sum_subtype (Finset.univ.filter P) (by intro x; simp [P]) f
  calc
    (∑ x : {x : ρ × ζ // m x.1 x.2 ≠ 0}, (η.p x.1.1 : ℝ)) =
        ∑ x : {x : ρ × ζ // P x}, f x := by rfl
    _ = ∑ x ∈ (Finset.univ.filter P), f x := hsub.symm
    _ = ∑ x : ρ × ζ, if P x then f x else 0 := by
      exact Finset.sum_filter P f
    _ = ∑ r : ρ, ∑ a : ζ, if m r a ≠ 0 then (η.p r : ℝ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ r : ρ, (η.p r : ℝ) *
          (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro r _hr
      rw [← Finset.sum_filter]
      have hsubr :
          (∑ a ∈ (Finset.univ.filter (fun a : ζ => m r a ≠ 0)), (η.p r : ℝ)) =
            ∑ a : {a : ζ // m r a ≠ 0}, (η.p r : ℝ) := by
        exact Finset.sum_subtype (Finset.univ.filter (fun a : ζ => m r a ≠ 0))
          (by intro a; simp) (fun _ : ζ => (η.p r : ℝ))
      rw [hsubr]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = publicFiberSupportBudget η m := by rfl

/-- If every public fiber has support size at most `K`, then the weighted support size
`publicFiberSupportBudget η m` is at most `K`. This is the finite-support hypothesis in Rao's
Corollary 26. -/
theorem publicFiberSupportBudget_le_of_card_le
    (η : FDist ρ) (m : ρ → ζ → NNReal) {K : ℝ}
    (hK : ∀ r : ρ, (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) ≤ K) :
    publicFiberSupportBudget η m ≤ K := by
  unfold publicFiberSupportBudget
  calc
    (∑ r : ρ, (η.p r : ℝ) *
        (Fintype.card {a : ζ // m r a ≠ 0} : ℝ)) ≤
        ∑ r : ρ, (η.p r : ℝ) * K := by
      refine Finset.sum_le_sum ?_
      intro r _hr
      exact mul_le_mul_of_nonneg_left (hK r) (NNReal.coe_nonneg _)
    _ = K := by
      rw [← Finset.sum_mul]
      simp [η.sum_real_p_eq_one]

/-- If each fiber mass is at most one, then the total event mass is at most the weighted support
size `publicFiberSupportBudget η m`. In applications the fiber masses are event probabilities
inside public fibers. -/
theorem publicFiberEventMass_le_supportBudget_of_le_one
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1) :
    publicFiberEventMass η m ≤ publicFiberSupportBudget η m := by
  classical
  unfold publicFiberEventMass publicFiberSupportBudget
  refine Finset.sum_le_sum ?_
  intro r _hr
  have hfiber :
      (∑ a : ζ, (m r a : ℝ)) ≤
        (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) := by
    calc
      (∑ a : ζ, (m r a : ℝ)) ≤
          ∑ a : ζ, if m r a ≠ 0 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum ?_
        intro a _ha
        by_cases ha : m r a ≠ 0
        · simp [ha, hm r a]
        · have hzero : (m r a : ℝ) = 0 := by
            exact_mod_cast not_not.mp ha
          simp [ha, hzero]
      _ = (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) := by
        rw [← Finset.sum_filter]
        have hsub :
            (∑ a ∈ (Finset.univ.filter (fun a : ζ => m r a ≠ 0)), (1 : ℝ)) =
              ∑ a : {a : ζ // m r a ≠ 0}, (1 : ℝ) := by
          exact Finset.sum_subtype (Finset.univ.filter (fun a : ζ => m r a ≠ 0))
            (by intro a; simp) (fun _ : ζ => (1 : ℝ))
        rw [hsub]
        simp [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hfiber (NNReal.coe_nonneg _)

/-- Finite log-sum (Jensen) step of Rao's Corollary 26: when the event mass `P` is positive, the
posterior log-cost is at most `log₂ (publicFiberSupportBudget η m / P)`. -/
theorem publicFiberPosteriorLogCost_le_log2_supportBudget_div_eventMass
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : 0 < publicFiberEventMass η m) :
    publicFiberPosteriorLogCost η m ≤
      log2 (publicFiberSupportBudget η m / publicFiberEventMass η m) := by
  classical
  let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
  let w : Active → ℝ :=
    fun x => ((η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) /
      publicFiberEventMass η m
  let z : Active → ℝ := fun x => (m x.1.1 x.1.2 : ℝ)
  have hw : ∀ x : Active, 0 ≤ w x := by
    intro x
    exact div_nonneg
      (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      (le_of_lt hE)
  have hactive_mass :
      (∑ x : Active, (η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) =
        publicFiberEventMass η m := by
    exact publicFiber_active_mass_eq_eventMass η m
  have hwsum : (∑ x : Active, w x) = 1 := by
    calc
      (∑ x : Active, w x) =
          (∑ x : Active, (η.p x.1.1 : ℝ) * (m x.1.1 x.1.2 : ℝ)) /
            publicFiberEventMass η m := by
        rw [Finset.sum_div]
      _ = publicFiberEventMass η m / publicFiberEventMass η m := by
        rw [hactive_mass]
      _ = 1 := by
        exact div_self (ne_of_gt hE)
  have hz : ∀ x : Active, 0 < z x := by
    intro x
    exact_mod_cast (pos_iff_ne_zero.mpr x.2)
  have hlog :=
    FDist.weighted_log2_inv_le_log2_sum_weighted_inv
      (w := w) (z := z) hw hwsum hz
  have hsum_inv :
      (∑ x : Active, w x * (z x)⁻¹) =
        publicFiberSupportBudget η m / publicFiberEventMass η m := by
    have hterm : ∀ x : Active,
        w x * (z x)⁻¹ = (η.p x.1.1 : ℝ) / publicFiberEventMass η m := by
      intro x
      have hm_pos : 0 < (m x.1.1 x.1.2 : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr x.2)
      dsimp [w, z]
      field_simp [ne_of_gt hE, ne_of_gt hm_pos]
    calc
      (∑ x : Active, w x * (z x)⁻¹) =
          ∑ x : Active, (η.p x.1.1 : ℝ) / publicFiberEventMass η m := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        exact hterm x
      _ = (∑ x : Active, (η.p x.1.1 : ℝ)) / publicFiberEventMass η m := by
        rw [Finset.sum_div]
      _ = publicFiberSupportBudget η m / publicFiberEventMass η m := by
        rw [publicFiber_active_publicMass_eq_supportBudget η m]
  calc
    publicFiberPosteriorLogCost η m = ∑ x : Active, w x * log2 ((z x)⁻¹) := by
      rfl
    _ ≤ log2 (∑ x : Active, w x * (z x)⁻¹) := hlog
    _ = log2 (publicFiberSupportBudget η m / publicFiberEventMass η m) := by
      rw [hsum_inv]

/-- Uniform-support form of the finite log-sum bound. -/
theorem publicFiberPosteriorLogCost_le_log2_cardBound_div_eventMass
    (η : FDist ρ) (m : ρ → ζ → NNReal) {K : ℝ}
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (hE : 0 < publicFiberEventMass η m)
    (hK : ∀ r : ρ, (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) ≤ K) :
    publicFiberPosteriorLogCost η m ≤ log2 (K / publicFiberEventMass η m) := by
  have hmain :=
    publicFiberPosteriorLogCost_le_log2_supportBudget_div_eventMass η m hE
  have hsupport_le_K := publicFiberSupportBudget_le_of_card_le η m hK
  have hevent_le_support := publicFiberEventMass_le_supportBudget_of_le_one η m hm
  have hsupport_pos : 0 < publicFiberSupportBudget η m := lt_of_lt_of_le hE hevent_le_support
  have hfrac_pos :
      0 < publicFiberSupportBudget η m / publicFiberEventMass η m :=
    div_pos hsupport_pos hE
  have hfrac_le :
      publicFiberSupportBudget η m / publicFiberEventMass η m ≤
        K / publicFiberEventMass η m := by
    exact div_le_div_of_nonneg_right hsupport_le_K (le_of_lt hE)
  exact le_trans hmain (log2_le_log2 hfrac_pos hfrac_le)

/-- Entropy form of Rao's Corollary 26: if `m ≤ 1`, every public fiber has at most `2^h` answers
of positive mass, and the event probability is at least `2^{-d}`, then the posterior log-cost is
at most `h + d`. -/
theorem publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
    (η : FDist ρ) (m : ρ → ζ → NNReal) {h d : ℝ}
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (hE : 0 < publicFiberEventMass η m)
    (hK : ∀ r : ρ, (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) ≤ pow2 h)
    (hprob : pow2 (-d) ≤ publicFiberEventMass η m) :
    publicFiberPosteriorLogCost η m ≤ h + d := by
  have hmain :=
    publicFiberPosteriorLogCost_le_log2_cardBound_div_eventMass
      η m hm hE hK
  have hlogprob :
      log2 ((publicFiberEventMass η m)⁻¹) ≤ d :=
    log2_inv_le_of_pow2_neg_le hE hprob
  have hbound :
      log2 (pow2 h / publicFiberEventMass η m) ≤ h + d := by
    calc
      log2 (pow2 h / publicFiberEventMass η m) =
          h - log2 (publicFiberEventMass η m) := by
        rw [log2_div (ne_of_gt (pow2_pos h)) (ne_of_gt hE)]
        simp
      _ ≤ h + d := by
        have hneg : -log2 (publicFiberEventMass η m) ≤ d := by
          simpa using hlogprob
        linarith
  exact le_trans hmain hbound

/-- Fixed-public, fixed-answer tensorization from a posterior log-cost bound.

For each positive public-answer fiber `(r, a)`, condition the coordinatewise product with law
`κ r` on the event `E r a`. If the posterior log-cost is at most `β² n` (with `0 ≤ β`), then
after mixing these conditioned products with the posterior law of `(r, a)`, the average over
coordinates of the total-variation distance to the unconditioned coordinate laws is at most
`β`. -/
theorem mixed_conditioned_piFin_product_tv_avg_le_of_publicFiberPosteriorLogCost
    {α : Type*} [Fintype α]
    (η : FDist ρ) (κ : ρ → Fin n → FDist α)
    (E : ρ → ζ → (Fin n → α) → Prop)
    [∀ r a, DecidablePred (E r a)]
    (hE : publicFiberEventMassNNReal η
        (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≠ 0)
    {β : ℝ} (hn : n ≠ 0) (hβ : 0 ≤ β)
    (hbudget :
      publicFiberPosteriorLogCost η
          (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≤
        β ^ 2 * (n : ℝ)) :
    let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
    let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
    let post : FDist Active := publicFiberPosterior η m hE
    let hFiber : ∀ x : Active,
        (FDist.pi (fun i => κ x.1.1 i)).probNNReal
          (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
      fun x => x.2
    ((∑ i : Fin n,
      FDist.tv
        (post.bind fun x =>
          ((((FDist.pi (fun i => κ x.1.1 i)).cond
            (fun xs => E x.1.1 x.1.2 xs) (hFiber x)).map fun xs => xs i).map
              fun a => (x, a)))
        (post.bind fun x => (κ x.1.1 i).map fun a => (x, a))) / (n : ℝ)) ≤ β := by
  classical
  let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
  let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
  let post : FDist Active := publicFiberPosterior η m hE
  let hFiber : ∀ x : Active,
      (FDist.pi (fun i => κ x.1.1 i)).probNNReal
        (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
    fun x => x.2
  have hbudget' :
      (∑ x : Active,
        (post.p x : ℝ) *
          log2 (((FDist.pi (fun i => κ x.1.1 i)).prob
            (fun xs => E x.1.1 x.1.2 xs))⁻¹)) ≤
        β ^ 2 * (n : ℝ) := by
    have heq :
        (∑ x : Active,
          (post.p x : ℝ) *
            log2 (((FDist.pi (fun i => κ x.1.1 i)).prob
              (fun xs => E x.1.1 x.1.2 xs))⁻¹)) =
          publicFiberPosteriorLogCost η m := by
      unfold publicFiberPosteriorLogCost
      refine Finset.sum_congr rfl ?_
      intro x _hx
      have hprob :
          (FDist.pi (fun i => κ x.1.1 i)).prob
              (fun xs => E x.1.1 x.1.2 xs) =
            (m x.1.1 x.1.2 : ℝ) := by
        rfl
      rw [publicFiberPosterior_apply_coe, hprob]
    rw [heq]
    exact hbudget
  have hmain :=
    FDist.mixed_conditioned_piFin_product_tv_avg_le_of_budget
      (η := post)
      (κ := fun x : Active => fun i => κ x.1.1 i)
      (E := fun x : Active => fun xs => E x.1.1 x.1.2 xs)
      hFiber hn hβ hbudget'
  simpa [m, Active, post, hFiber] using hmain

/-- Rao Corollary 26 in the finite fixed-event tensorization form.

If the positive answer support over every public value has size at most `2^h`, the total event
mass is at least `2^{-d}`, and `h + d ≤ β² n`, then the posterior mixture of conditioned product
fibers has average coordinate TV at most `β`. -/
theorem mixed_conditioned_piFin_product_tv_avg_le_of_smallSupport_eventMass_lower
    {α : Type*} [Fintype α]
    (η : FDist ρ) (κ : ρ → Fin n → FDist α)
    (E : ρ → ζ → (Fin n → α) → Prop)
    [∀ r a, DecidablePred (E r a)]
    (hE : publicFiberEventMassNNReal η
        (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≠ 0)
    {h d β : ℝ}
    (hn : n ≠ 0) (hβ : 0 ≤ β)
    (hsupport :
      ∀ r : ρ,
        (Fintype.card
          {a : ζ // (FDist.pi (κ r)).probNNReal (E r a) ≠ 0} : ℝ) ≤ pow2 h)
    (hprob :
      pow2 (-d) ≤
        publicFiberEventMass η
          (fun r a => (FDist.pi (κ r)).probNNReal (E r a)))
    (hbudget : h + d ≤ β ^ 2 * (n : ℝ)) :
    let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
    let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
    let post : FDist Active := publicFiberPosterior η m hE
    let hFiber : ∀ x : Active,
        (FDist.pi (fun i => κ x.1.1 i)).probNNReal
          (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
      fun x => x.2
    ((∑ i : Fin n,
      FDist.tv
        (post.bind fun x =>
          ((((FDist.pi (fun i => κ x.1.1 i)).cond
            (fun xs => E x.1.1 x.1.2 xs) (hFiber x)).map fun xs => xs i).map
              fun a => (x, a)))
        (post.bind fun x => (κ x.1.1 i).map fun a => (x, a))) / (n : ℝ)) ≤ β := by
  classical
  let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
  have hm : ∀ r a, (m r a : ℝ) ≤ 1 := by
    intro r a
    change (FDist.pi (κ r)).prob (E r a) ≤ 1
    exact (FDist.pi (κ r)).prob_le_one (E r a)
  have hEpos : 0 < publicFiberEventMass η m :=
    lt_of_lt_of_le (pow2_pos (-d)) hprob
  have hlog :
      publicFiberPosteriorLogCost η m ≤ h + d :=
    publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
      η m hm hEpos hsupport hprob
  have hcost_budget :
      publicFiberPosteriorLogCost η m ≤ β ^ 2 * (n : ℝ) :=
    le_trans hlog hbudget
  exact
    mixed_conditioned_piFin_product_tv_avg_le_of_publicFiberPosteriorLogCost
      η κ E hE hn hβ hcost_budget

/-- Version of `mixed_conditioned_piFin_product_tv_avg_le_of_publicFiberPosteriorLogCost` over an
arbitrary finite coordinate type `ι`. -/
theorem mixed_conditioned_pi_product_tv_avg_le_of_publicFiberPosteriorLogCost_fintype
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (η : FDist ρ) (κ : ρ → ι → FDist α)
    (E : ρ → ζ → (ι → α) → Prop)
    [∀ r a, DecidablePred (E r a)]
    (hE : publicFiberEventMassNNReal η
        (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≠ 0)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hbudget :
      publicFiberPosteriorLogCost η
          (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≤
        β ^ 2 * (Fintype.card ι : ℝ)) :
    let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
    let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
    let post : FDist Active := publicFiberPosterior η m hE
    let hFiber : ∀ x : Active,
        (FDist.pi (fun i => κ x.1.1 i)).probNNReal
          (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
      fun x => x.2
    ((∑ i : ι,
      FDist.tv
        (post.bind fun x =>
          ((((FDist.pi (fun i => κ x.1.1 i)).cond
            (fun xs => E x.1.1 x.1.2 xs) (hFiber x)).map fun xs => xs i).map
              fun a => (x, a)))
        (post.bind fun x => (κ x.1.1 i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
  let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
  let post : FDist Active := publicFiberPosterior η m hE
  let hFiber : ∀ x : Active,
      (FDist.pi (fun i => κ x.1.1 i)).probNNReal
        (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
    fun x => x.2
  have hbudget' :
      (∑ x : Active,
        (post.p x : ℝ) *
          log2 (((FDist.pi (fun i => κ x.1.1 i)).prob
            (fun xs => E x.1.1 x.1.2 xs))⁻¹)) ≤
        β ^ 2 * (Fintype.card ι : ℝ) := by
    have heq :
        (∑ x : Active,
          (post.p x : ℝ) *
            log2 (((FDist.pi (fun i => κ x.1.1 i)).prob
              (fun xs => E x.1.1 x.1.2 xs))⁻¹)) =
          publicFiberPosteriorLogCost η m := by
      unfold publicFiberPosteriorLogCost
      refine Finset.sum_congr rfl ?_
      intro x _hx
      have hprob :
          (FDist.pi (fun i => κ x.1.1 i)).prob
              (fun xs => E x.1.1 x.1.2 xs) =
            (m x.1.1 x.1.2 : ℝ) := by
        rfl
      rw [publicFiberPosterior_apply_coe, hprob]
    rw [heq]
    exact hbudget
  have hmain :=
    FDist.mixed_conditioned_pi_product_tv_avg_le_of_budget_fintype
      (η := post)
      (κ := fun x : Active => fun i => κ x.1.1 i)
      (E := fun x : Active => fun xs => E x.1.1 x.1.2 xs)
      hFiber hι hβ hbudget'
  simpa [m, Active, post, hFiber] using hmain

/-- Version of `mixed_conditioned_piFin_product_tv_avg_le_of_smallSupport_eventMass_lower` over
an arbitrary finite coordinate type `ι`. -/
theorem mixed_conditioned_pi_product_tv_avg_le_of_smallSupport_eventMass_lower_fintype
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (η : FDist ρ) (κ : ρ → ι → FDist α)
    (E : ρ → ζ → (ι → α) → Prop)
    [∀ r a, DecidablePred (E r a)]
    (hE : publicFiberEventMassNNReal η
        (fun r a => (FDist.pi (κ r)).probNNReal (E r a)) ≠ 0)
    {h d β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hsupport :
      ∀ r : ρ,
        (Fintype.card
          {a : ζ // (FDist.pi (κ r)).probNNReal (E r a) ≠ 0} : ℝ) ≤ pow2 h)
    (hprob :
      pow2 (-d) ≤
        publicFiberEventMass η
          (fun r a => (FDist.pi (κ r)).probNNReal (E r a)))
    (hbudget : h + d ≤ β ^ 2 * (Fintype.card ι : ℝ)) :
    let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
    let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
    let post : FDist Active := publicFiberPosterior η m hE
    let hFiber : ∀ x : Active,
        (FDist.pi (fun i => κ x.1.1 i)).probNNReal
          (fun xs => E x.1.1 x.1.2 xs) ≠ 0 :=
      fun x => x.2
    ((∑ i : ι,
      FDist.tv
        (post.bind fun x =>
          ((((FDist.pi (fun i => κ x.1.1 i)).cond
            (fun xs => E x.1.1 x.1.2 xs) (hFiber x)).map fun xs => xs i).map
              fun a => (x, a)))
        (post.bind fun x => (κ x.1.1 i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let m : ρ → ζ → NNReal := fun r a => (FDist.pi (κ r)).probNNReal (E r a)
  have hm : ∀ r a, (m r a : ℝ) ≤ 1 := by
    intro r a
    change (FDist.pi (κ r)).prob (E r a) ≤ 1
    exact (FDist.pi (κ r)).prob_le_one (E r a)
  have hEpos : 0 < publicFiberEventMass η m :=
    lt_of_lt_of_le (pow2_pos (-d)) hprob
  have hlog :
      publicFiberPosteriorLogCost η m ≤ h + d :=
    publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
      η m hm hEpos hsupport hprob
  have hcost_budget :
      publicFiberPosteriorLogCost η m ≤ β ^ 2 * (Fintype.card ι : ℝ) :=
    le_trans hlog hbudget
  exact
    mixed_conditioned_pi_product_tv_avg_le_of_publicFiberPosteriorLogCost_fintype
      η κ E hE hι hβ hcost_budget

/-- Public-fiber posterior mixture tensorization for abstract kernels over an arbitrary finite
coordinate type, the form used for Rao's set of coordinates outside `S`.

Suppose `m ≤ 1`, each positive fiber `x = (r, a)` satisfies
`∑ᵢ TV(K x i, L x i) ≤ √(|ι| log₂ (1 / m(r, a)))`, and the posterior log-cost is at most
`β² |ι|`. Then the average over `i` of the total-variation distance between the two posterior
mixtures is at most `β`. -/
theorem mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × ζ // m x.1 x.2 ≠ 0} → ι → FDist α)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hfiber :
      ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)))
    (hbudget :
      publicFiberPosteriorLogCost η m ≤ β ^ 2 * (Fintype.card ι : ℝ)) :
    let post : FDist {x : ρ × ζ // m x.1 x.2 ≠ 0} := publicFiberPosterior η m hE
    ((∑ i : ι,
      FDist.tv
        (post.bind fun x => (K x i).map fun a => (x, a))
        (post.bind fun x => (L x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let Active : Type _ := {x : ρ × ζ // m x.1 x.2 ≠ 0}
  let post : FDist Active := publicFiberPosterior η m hE
  let budget : Active → ℝ := fun x => log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)
  have hbudget_nonneg : ∀ x : Active, 0 ≤ budget x := by
    intro x
    have hm_pos : 0 < (m x.1.1 x.1.2 : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr x.2)
    have hone : 1 ≤ ((m x.1.1 x.1.2 : ℝ))⁻¹ :=
      (one_le_inv₀ hm_pos).mpr (hm x.1.1 x.1.2)
    exact log2_nonneg_of_one_le hone
  have hbudget_sum :
      (∑ x : Active, (post.p x : ℝ) * budget x) =
        publicFiberPosteriorLogCost η m := by
    unfold publicFiberPosteriorLogCost
    refine Finset.sum_congr rfl ?_
    intro x _hx
    rw [publicFiberPosterior_apply_coe]
  have hbudget' :
      (∑ x : Active, (post.p x : ℝ) * budget x) ≤
        β ^ 2 * (Fintype.card ι : ℝ) := by
    rw [hbudget_sum]
    exact hbudget
  have hmain :=
    mixed_coordinate_kernel_tv_avg_le_of_budget_fintype
      (η := post) (K := K) (L := L) (budget := budget)
      hbudget_nonneg hfiber hι hβ hbudget'
  simpa [post, Active] using hmain

/-- Version of `mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype` with the
log-cost hypothesis replaced by: every public fiber has at most `2^h` answers of positive mass,
the event probability is at least `2^{-d}`, and `h + d ≤ β² |ι|`. -/
theorem mixed_publicFiber_kernel_tv_avg_le_of_smallSupport_eventMass_lower_fintype
    {ι α : Type*} [Fintype ι] [Fintype α]
    (η : FDist ρ) (m : ρ → ζ → NNReal)
    (hE : publicFiberEventMassNNReal η m ≠ 0)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × ζ // m x.1 x.2 ≠ 0} → ι → FDist α)
    {h d β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hsupport :
      ∀ r : ρ, (Fintype.card {a : ζ // m r a ≠ 0} : ℝ) ≤ pow2 h)
    (hprob : pow2 (-d) ≤ publicFiberEventMass η m)
    (hbudget : h + d ≤ β ^ 2 * (Fintype.card ι : ℝ))
    (hfiber :
      ∀ x : {x : ρ × ζ // m x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m x.1.1 x.1.2 : ℝ))⁻¹))) :
    let post : FDist {x : ρ × ζ // m x.1 x.2 ≠ 0} := publicFiberPosterior η m hE
    ((∑ i : ι,
      FDist.tv
        (post.bind fun x => (K x i).map fun a => (x, a))
        (post.bind fun x => (L x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  have hEpos : 0 < publicFiberEventMass η m :=
    lt_of_lt_of_le (pow2_pos (-d)) hprob
  have hlog :
      publicFiberPosteriorLogCost η m ≤ h + d :=
    publicFiberPosteriorLogCost_le_add_of_cardBound_eventMass_lower
      η m hm hEpos hsupport hprob
  have hcost_budget :
      publicFiberPosteriorLogCost η m ≤ β ^ 2 * (Fintype.card ι : ℝ) :=
    le_trans hlog hbudget
  exact
    mixed_publicFiber_kernel_tv_avg_le_of_posteriorLogCost_fintype
      η m hE hm K L hι hβ hfiber hcost_budget

end FDist

end

end Probability
