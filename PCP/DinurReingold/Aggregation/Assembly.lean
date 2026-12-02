import PCP.DinurReingold.Aggregation.Basic
import PCP.DinurReingold.Aggregation.TestPrime

/-!
# Lemma A.9 and the soundness of the consistency test (Dinur–Reingold, Appendix A)

This module completes the soundness half of **Theorem 4.10** of Dinur and Reingold, *Assignment
Testers: Towards a Combinatorial Proof of the PCP Theorem*, for a rotation-consistent table `F`.

It combines `PCP.DinurReingold.Aggregation.Basic` (the plurality function, the test of
Figure 3, the chain `G_{x,i}` and Propositions A.4, A.10, A.11, A.12) with
`PCP.DinurReingold.Aggregation.TestPrime` (the mental-experiment test `T'`, Proposition A.7 and
Lemma A.8), which imports the former.

## Contents

* `rejectCond`, `badCond`, `rejectNotBadCond`: the three conditional probabilities of `T'` given
  its tuple `x̄ = z` and its selected index `i`.
* `rejectCond_eq_Gstep`: for `z ∈ S_a`, `Pr[T' rejects ∣ x̄ = z, i = i₀]` is one step of the
  averaging operator `Gstep` of the chain `G_{x₀,i₀}` applied to the indicator of `S_aᶜ`.
* `sum_mul_Gstep`, `sum_mul_Gstep_compl`: self-adjointness of `Gstep` (the chain is reversible
  with respect to the uniform distribution), turning `𝔼_{z ∼ P_a}[Gstep 1_{S_aᶜ}(z)]` into
  `∑_{z ∈ S_aᶜ} Gstep P_a z`, which is what Equation (4) bounds.
* `sum_wrong_eq_sum_events`: the sum defining `T'`'s behaviour, indexed by pairs `(x̄, i)` with
  `i ∈ wrong(x̄)`, equals a sum over the conditioning events `E_{x₀,i₀,a}` (`i₀ ∈ [ℓ]`, `x₀ ∈ V`,
  `a ≠ f(x₀)`) of a sum over `S_a`.
* `event_bound`: Lemma A.9 for a single event, `Pr[T' rejects ∧ ¬B ∣ E_{x₀,i₀,a}] ≥ 1/36`
  (Appendix A's `1/4 - 2/9`), from Equation (4) (`one_quarter_le_sum_compl_Gstep_condDist`) and
  Proposition A.7 (`badEvent_prob_lt_two_ninths`). Here `condDist` is identified with the
  conditional law of `T'`: `Pr[E ∣ x̄ = z] = 1/k(z)` on `S_a` and `0` elsewhere, and
  `Pr[x̄ = z] = 1/|X̄|` is constant, so Bayes' rule gives `condDist`. In the formalization this is
  the algebraic identity `sum_condDist_mul`.
* `badFraction_div_sixteen_le_selectProb`: `Pr[i ≠ 0] ≥ γ/16`, from
  `Pr[i ≠ 0 ∣ x̄] = |wrong(x̄)|/k(x̄) ≥ 1/16` for bad `x̄`.
* `tPrimeRejectNotBadProb_ge`: **Lemma A.9**, `Pr[T' rejects ∧ ¬B] ≥ γ/576`.
* `consistency_soundness_rotationConsistent`: **Theorem 4.10, soundness, for rotation-consistent
  `F`**, with the explicit constant `c = 5184 = 9 · 576 = 9 · 36 · 16`
  (Lemma A.8's `9`, times Lemma A.9's `36 = 1/(1/4 - 2/9)` and `16`).
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {ℓ : ℕ}

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- `kFun` (defined in `PCP.DinurReingold.Aggregation.TestPrime`) and `kMax` (defined in
`PCP.DinurReingold.Aggregation.Basic`) are the same function. -/
theorem kFun_eq_kMax (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar : Fin ℓ → V) :
    kFun α F f xbar = kMax α F f xbar := rfl

/-! ## The conditional probabilities of `T'` given `x̄` and the selected index -/

/-- `Pr[T' rejects ∧ ¬B ∣ x̄ = z, i selected]`: the inner two sums of
`tPrimeRejectNotBadProb`. -/
def rejectNotBadCond (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (z : Fin ℓ → V)
    (i : Fin ℓ) : ℝ :=
  ∑ b : Fin ℓ → Bool,
    coinWeightAt α i b *
      ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ y : Fin ℓ → V,
          (if F z i ≠ F (mixTuple z y b) i ∧ ¬ BadEvent α F f z b then (1 : ℝ) else 0))

/-- `Pr[T' rejects ∣ x̄ = z, i selected]`. -/
def rejectCond (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (z : Fin ℓ → V) (i : Fin ℓ) : ℝ :=
  ∑ b : Fin ℓ → Bool,
    coinWeightAt α i b *
      ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ y : Fin ℓ → V, (if F z i ≠ F (mixTuple z y b) i then (1 : ℝ) else 0))

/-- `Pr[B ∣ x̄ = z, i selected]`, the quantity Proposition A.7 bounds by `2/9`. -/
def badCond (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (z : Fin ℓ → V) (i : Fin ℓ) : ℝ :=
  ∑ b : Fin ℓ → Bool, coinWeightAt α i b * (if BadEvent α F f z b then (1 : ℝ) else 0)

omit [Fintype A] [DecidableEq V] in
/-- `tPrimeRejectNotBadProb` in terms of `rejectNotBadCond` (definitional). -/
theorem tPrimeRejectNotBadProb_eq_sum (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) :
    tPrimeRejectNotBadProb α F f
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V, ∑ i ∈ wrongCoords F f xbar,
          (1 / kMax α F f xbar) * rejectNotBadCond α F f xbar i := rfl

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- `Pr[B ∣ x̄ = z, i] < 2/9` (Proposition A.7), restated for `badCond`. -/
theorem badCond_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (z : Fin ℓ → V) {i : Fin ℓ} (hi : i ∈ wrongCoords F f z) :
    badCond α F f z i < 2 / 9 :=
  badEvent_prob_lt_two_ninths hα0 hα1 F f z hi

omit [Fintype A] [DecidableEq V] in
/-- `Pr[rejects ∧ ¬B] ≥ Pr[rejects] - Pr[B]`, at the level of the conditional probabilities. -/
theorem rejectCond_sub_badCond_le [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (z : Fin ℓ → V) (i : Fin ℓ) :
    rejectCond α F z i - badCond α F f z i ≤ rejectNotBadCond α F f z i := by
  have hN : (Fintype.card (Fin ℓ → V) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [rejectCond, badCond, rejectNotBadCond, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hB : (if BadEvent α F f z b then (1 : ℝ) else 0)
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ _y : Fin ℓ → V, (if BadEvent α F f z b then (1 : ℝ) else 0) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hB, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity))
    (coinWeightAt_nonneg hα0 hα1 i b)
  by_cases hb : BadEvent α F f z b <;>
    by_cases hr : F z i ≠ F (mixTuple z y b) i <;> simp [hb, hr]

/-! ## Step 1: `T'`'s step is one step of the chain `G_{x₀,i₀}` -/

omit [Fintype A] in
/-- **Identification of `T'`'s step with `Gstep`.** For a tuple `z ∈ S_a ⊆ V_{x₀,i₀}`, the
conditional rejection probability of `T'` (having selected `i₀`) is exactly one step of the
averaging operator of Definition A.3's chain, applied to the indicator of `S_aᶜ`: `T'` rejects iff
`F(x̄')_{i₀} ≠ a`, i.e. iff `x̄' ∉ S_a`. -/
theorem rejectCond_eq_Gstep (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) {i₀ : Fin ℓ} {x₀ : V} {a : A}
    (z : Vxi V ℓ i₀ x₀) (hz : F z.1 i₀ = a) :
    rejectCond α F z.1 i₀
      = Gstep α (fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0) z := by
  have h := sum_coinAt_filler_eq_Gstep (V := V) α z
    (fun u => if F z.1 i₀ ≠ F u i₀ then (1 : ℝ) else 0)
  have hfun : (fun w : Vxi V ℓ i₀ x₀ => if F z.1 i₀ ≠ F w.1 i₀ then (1 : ℝ) else 0)
      = fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0 := by
    funext w
    have hmem : w ∈ sliceSet F i₀ x₀ a ↔ F w.1 i₀ = a := by
      simp [sliceSet]
    by_cases hw : F w.1 i₀ = a
    · rw [ite_eq_right (by rw [hz, hw]; exact fun h => h rfl),
        ite_eq_right (by simp [Finset.mem_compl, hmem, hw])]
    · rw [ite_eq_left (by rw [hz]; exact fun h => hw h.symm),
        ite_eq_left (by simp [Finset.mem_compl, hmem, hw])]
  have hrc : rejectCond α F z.1 i₀
      = ∑ b : Fin ℓ → Bool,
          (∏ j, if j = i₀ then (if b j then (1 : ℝ) else 0) else (if b j then α else (1 - α))) *
            ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
              ∑ y : Fin ℓ → V,
                (if F z.1 i₀ ≠ F (fun j => if b j then z.1 j else y j) i₀ then (1 : ℝ) else 0)) :=
    rfl
  rw [hrc, h, hfun]

/-! ## Step 1': self-adjointness of `Gstep` -/

omit [Fintype A] [DecidableEq A] in
/-- The chain `G_{x,i}` is reversible with respect to the uniform distribution (`Gkernel_comm`),
so its averaging operator is self-adjoint. -/
theorem sum_mul_Gstep {i₀ : Fin ℓ} {x₀ : V} (α : ℝ) (P g : Vxi V ℓ i₀ x₀ → ℝ) :
    (∑ z, P z * Gstep α g z) = ∑ z, Gstep α P z * g z := by
  have hL : (∑ z, P z * Gstep α g z)
      = ∑ z, ∑ z', P z * (Gkernel α z z' * g z') := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Gstep, Finset.mul_sum]
  have hR : (∑ z, Gstep α P z * g z)
      = ∑ z, ∑ z', Gkernel α z z' * P z' * g z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Gstep, Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [Gkernel_comm α z z']
  ring

omit [Fintype A] [DecidableEq A] in
/-- `𝔼_{z ∼ P}[ (A₀ 1_{Sᶜ})(z) ] = ∑_{z ∈ Sᶜ} (A₀ P)(z)`: the two readings of Equation (5). -/
theorem sum_mul_Gstep_compl {i₀ : Fin ℓ} {x₀ : V} (α : ℝ) (P : Vxi V ℓ i₀ x₀ → ℝ)
    (S : Finset (Vxi V ℓ i₀ x₀)) :
    (∑ z, P z * Gstep α (fun w => if w ∈ Sᶜ then (1 : ℝ) else 0) z) = ∑ z ∈ Sᶜ, Gstep α P z := by
  rw [sum_mul_Gstep]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ## Step 2a: the event partition

Appendix A's Lemma A.9 groups `T'`'s randomness by the conditioning events `E_{x₀,i₀,a}`.  Since
`x₀ = x̄_{i₀}` and `a = F(x̄)_{i₀}` are *determined* by `(x̄, i₀)`, and since `i₀ ∈ wrong(x̄)` is
equivalent to `a ≠ f(x₀)`, this grouping is an exact reindexing of the sum over pairs `(x̄, i)`
with `i ∈ wrong(x̄)` into a sum over `(i₀, x₀, a)` with `a ≠ f(x₀)` of a sum over `S_a`. -/

omit [Fintype A] in
/-- A sum over `S_a ⊆ V_{x₀,i₀}` written as a sum over the corresponding subset of `X̄`. -/
theorem sum_sliceSet_eq_sum_filter (F : (Fin ℓ → V) → Fin ℓ → A) (i₀ : Fin ℓ) (x₀ : V) (a : A)
    (H : (Fin ℓ → V) → ℝ) :
    (∑ z ∈ sliceSet F i₀ x₀ a, H z.1)
      = ∑ xbar ∈ Finset.univ.filter fun xbar : Fin ℓ → V => (xbar i₀, F xbar i₀) = (x₀, a),
          H xbar := by
  rw [sliceSet, Finset.sum_filter,
    sum_Vxi_eq_sum_ite (V := V) (i := i₀) (x := x₀) (fun u => if F u i₀ = a then H u else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : u i₀ = x₀ <;> by_cases h2 : F u i₀ = a <;> simp [h1, h2, Prod.ext_iff]

/-- **The event partition.**  Summing any quantity `G(x̄, i)` over the pairs `(x̄, i)` with
`i ∈ wrong(x̄)` — which is exactly the index set of `T'`'s outer sums — is the same as summing it
over the conditioning events `E_{x₀,i₀,a}` of Appendix A: over all `i₀ ∈ [ℓ]`, `x₀ ∈ V` and
`a ≠ f(x₀)`, of the sum over `z̄ ∈ S_a = {z̄ ∈ V_{x₀,i₀} | F(z̄)_{i₀} = a}`. -/
theorem sum_wrong_eq_sum_events (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (G : (Fin ℓ → V) → Fin ℓ → ℝ) :
    (∑ xbar : Fin ℓ → V, ∑ i ∈ wrongCoords F f xbar, G xbar i)
      = ∑ i₀ : Fin ℓ, ∑ x₀ : V, ∑ a : A,
          (if a ≠ f x₀ then ∑ z ∈ sliceSet F i₀ x₀ a, G z.1 i₀ else 0) := by
  have h1 : ∀ xbar : Fin ℓ → V, (∑ i ∈ wrongCoords F f xbar, G xbar i)
      = ∑ i₀ : Fin ℓ, (if F xbar i₀ ≠ f (xbar i₀) then G xbar i₀ else 0) := by
    intro xbar
    rw [wrongCoords, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun xbar (_ : xbar ∈ Finset.univ) => h1 xbar, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ (fun xbar : Fin ℓ → V => (xbar i₀, F xbar i₀))
      (fun xbar => if F xbar i₀ ≠ f (xbar i₀) then G xbar i₀ else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = f x₀
  · rw [ite_eq_right (by simp [ha])]
    refine Finset.sum_eq_zero fun xbar hxbar => ?_
    obtain ⟨-, hx⟩ := Finset.mem_filter.mp hxbar
    have hx1 : xbar i₀ = x₀ := congrArg Prod.fst hx
    have hx2 : F xbar i₀ = a := congrArg Prod.snd hx
    exact ite_eq_right (not_not.mpr (by rw [hx1, hx2]; exact ha))
  · rw [ite_eq_left ha, sum_sliceSet_eq_sum_filter F i₀ x₀ a (fun u => G u i₀)]
    refine Finset.sum_congr rfl fun xbar hxbar => ?_
    obtain ⟨-, hx⟩ := Finset.mem_filter.mp hxbar
    have hx1 : xbar i₀ = x₀ := congrArg Prod.fst hx
    have hx2 : F xbar i₀ = a := congrArg Prod.snd hx
    exact ite_eq_left (by rw [hx1, hx2]; exact ha)

/-! ## Step 2b: Lemma A.9 for a single conditioning event

Bayes' rule for `T'`: conditioned on `x̄ = z̄`, the index `i = i₀` is selected with probability
`1/k(z̄)`, and the event `E_{x₀,i₀,a}` then occurs iff `z̄ ∈ S_a`; the prior `Pr[x̄ = z̄] = 1/|X̄|`
is constant.  Hence `Pr[E_{x₀,i₀,a}] · |X̄| = ∑_{z̄ ∈ S_a} 1/k(z̄) =: eventWeight`, and the
posterior is `1/k(z̄)` normalised by that — which is exactly `condDist`.  The content
of that identification is the algebraic identity `sum_condDist_mul` below: any average against the
posterior is the corresponding `1/k`-weighted sum over `S_a`, divided by `eventWeight`. -/

omit [Fintype A] in
/-- `Pr[E_{x₀,i₀,a}] · |X̄|`, the unnormalised weight of the conditioning event: each `z̄ ∈ S_a`
contributes its selection probability `1/k(z̄)`. -/
def eventWeight (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V)
    (a : A) : ℝ :=
  ∑ z ∈ sliceSet F i₀ x₀ a, 1 / kMax α F f z.1

omit [Fintype A] in
theorem eventWeight_pos {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V) (a : A)
    (hS : (sliceSet F i₀ x₀ a).Nonempty) : 0 < eventWeight α F f i₀ x₀ a :=
  sum_one_div_kMax_pos hα hkl F f i₀ x₀ a hS

omit [Fintype A] in
/-- `P_a` vanishes off `S_a`. -/
theorem condDist_eq_zero_of_notMem (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (i₀ : Fin ℓ) (x₀ : V) (a : A) {z : Vxi V ℓ i₀ x₀} (hz : z ∉ sliceSet F i₀ x₀ a) :
    condDist α F f i₀ x₀ a z = 0 := by
  rw [condDist, ite_eq_right hz, zero_div]

omit [Fintype A] in
/-- **Bayes' rule for `T'`.** Averaging any quantity `R` against the posterior
`P_a = condDist` is the `1/k`-weighted sum of `R` over `S_a`, normalised by
`Pr[E_{x₀,i₀,a}] · |X̄| = eventWeight`. (Both sides are `0` when `S_a = ∅`.) -/
theorem sum_condDist_mul (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (i₀ : Fin ℓ) (x₀ : V)
    (a : A) (R : Vxi V ℓ i₀ x₀ → ℝ) :
    (∑ z, condDist α F f i₀ x₀ a z * R z)
      = (∑ z ∈ sliceSet F i₀ x₀ a, (1 / kMax α F f z.1) * R z) / eventWeight α F f i₀ x₀ a := by
  have hterm : ∀ z : Vxi V ℓ i₀ x₀,
      condDist α F f i₀ x₀ a z * R z
        = (if z ∈ sliceSet F i₀ x₀ a then (1 / kMax α F f z.1) * R z else 0) /
            eventWeight α F f i₀ x₀ a := by
    intro z
    rw [condDist, eventWeight]
    split <;> simp [div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => hterm z, ← Finset.sum_div,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- **Lemma A.9, for a single conditioning event `E_{x₀,i₀,a}`.**
`Pr[T' rejects ∧ ¬B ∣ E_{x₀,i₀,a}] ≥ 1/4 - 2/9 = 1/36`, in unnormalised form (both sides
multiplied by `Pr[E_{x₀,i₀,a}] · |X̄| = eventWeight`).

The `1/4` is Appendix A's Equation (4) (`one_quarter_le_sum_compl_Gstep_condDist`, which combines
Propositions A.4, A.10, A.11 and A.12) and the `2/9` is Proposition A.7
(`badEvent_prob_lt_two_ninths`). -/
theorem event_bound [Nonempty A] [Nonempty V] [NeZero ℓ] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) (i₀ : Fin ℓ) (x₀ : V) (a : A) (ha : a ≠ plurality ℓ F x₀) :
    (1 / 36) * eventWeight α F (plurality ℓ F) i₀ x₀ a
      ≤ ∑ z ∈ sliceSet F i₀ x₀ a,
          (1 / kMax α F (plurality ℓ F) z.1) *
            rejectNotBadCond α F (plurality ℓ F) z.1 i₀ := by
  rcases (sliceSet F i₀ x₀ a).eq_empty_or_nonempty with hemp | hne
  · rw [eventWeight, hemp]
    simp
  have hD : 0 < eventWeight α F (plurality ℓ F) i₀ x₀ a :=
    eventWeight_pos hα0 hkl F (plurality ℓ F) i₀ x₀ a hne
  rw [← le_div_iff₀ hD, ← sum_condDist_mul α F (plurality ℓ F) i₀ x₀ a
    (fun z => rejectNotBadCond α F (plurality ℓ F) z.1 i₀)]
  -- the pointwise comparison `Pr[rejects ∧ ¬B ∣ x̄ = z] ≥ (A₀ 1_{S_aᶜ})(z) - 2/9`
  have hpoint : ∀ z : Vxi V ℓ i₀ x₀,
      condDist α F (plurality ℓ F) i₀ x₀ a z *
          (Gstep α (fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0) z - 2 / 9)
        ≤ condDist α F (plurality ℓ F) i₀ x₀ a z *
            rejectNotBadCond α F (plurality ℓ F) z.1 i₀ := by
    intro z
    by_cases hz : z ∈ sliceSet F i₀ x₀ a
    · refine mul_le_mul_of_nonneg_left ?_
        (condDist_nonneg hα0 F (plurality ℓ F) i₀ x₀ a z)
      have hza : F z.1 i₀ = a := by simpa [sliceSet] using hz
      have hi : i₀ ∈ wrongCoords F (plurality ℓ F) z.1 := by
        rw [wrongCoords, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hza, z.2]; exact ha⟩
      have h1 := rejectCond_sub_badCond_le hα0.le hα1 F (plurality ℓ F) z.1 i₀
      have h2 := badCond_lt hα0 hα1 F (plurality ℓ F) z.1 hi
      have h3 := rejectCond_eq_Gstep α F z hza
      linarith
    · rw [condDist_eq_zero_of_notMem α F (plurality ℓ F) i₀ x₀ a hz]
      simp
  calc (1 : ℝ) / 36
      ≤ (∑ z ∈ (sliceSet F i₀ x₀ a)ᶜ,
          Gstep α (condDist α F (plurality ℓ F) i₀ x₀ a) z) - 2 / 9 := by
        have h4 := one_quarter_le_sum_compl_Gstep_condDist hα0 hα1 hkl hαl hF i₀ x₀ a ha hne
        linarith
    _ = ∑ z, condDist α F (plurality ℓ F) i₀ x₀ a z *
          (Gstep α (fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0) z - 2 / 9) := by
        have hsum1 := sum_mul_Gstep_compl (V := V) α (condDist α F (plurality ℓ F) i₀ x₀ a)
          (sliceSet F i₀ x₀ a)
        have hsum2 := sum_condDist hα0 hkl F (plurality ℓ F) i₀ x₀ a hne
        have hexp : (∑ z, condDist α F (plurality ℓ F) i₀ x₀ a z *
              (Gstep α (fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0) z - 2 / 9))
            = (∑ z, condDist α F (plurality ℓ F) i₀ x₀ a z *
                Gstep α (fun w => if w ∈ (sliceSet F i₀ x₀ a)ᶜ then (1 : ℝ) else 0) z)
              - (2 / 9) * ∑ z, condDist α F (plurality ℓ F) i₀ x₀ a z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hexp, hsum1, hsum2]
        ring
    _ ≤ ∑ z, condDist α F (plurality ℓ F) i₀ x₀ a z *
          rejectNotBadCond α F (plurality ℓ F) z.1 i₀ :=
        Finset.sum_le_sum fun z _ => hpoint z

/-! ## Step 3: `Pr[i ≠ 0] ≥ γ/16`, and Lemma A.9 -/

omit [Fintype A] [DecidableEq V] in
/-- **The `γ/16` step of Lemma A.9.**  `T'` selects an index `i ≠ 0` with probability
`|wrong(x̄)|/k(x̄)`, which is at least `1/16` for every *bad* tuple
(`one_div_sixteen_le_card_wrong_div_kMax`); averaging over the `γ`-fraction of bad tuples gives
`Pr[i ≠ 0] ≥ γ/16`. -/
theorem badFraction_div_sixteen_le_selectProb [Nonempty V] {α : ℝ} (hα : 0 < α)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) :
    badFraction F f (1 / α) / 16
      ≤ (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V, ∑ _i ∈ wrongCoords F f xbar, 1 / kMax α F f xbar := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  have hinner : ∀ xbar : Fin ℓ → V, (∑ _i ∈ wrongCoords F f xbar, 1 / kMax α F f xbar)
      = ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar :=
    fun xbar => sum_one_div_kMax_over_wrong α F f xbar
  have hnn : ∀ xbar : Fin ℓ → V,
      (0 : ℝ) ≤ ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar :=
    fun xbar => div_nonneg (Nat.cast_nonneg _) (kMax_pos hα F f xbar).le
  have h1 : ((Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar).card : ℝ) / 16
      ≤ ∑ xbar : Fin ℓ → V, ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar := by
    have hsub : (∑ xbar ∈ Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar,
          ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar)
        ≤ ∑ xbar : Fin ℓ → V, ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun xbar _ _ => hnn xbar
    have hlow : (∑ _xbar ∈ Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar,
          (1 : ℝ) / 16)
        ≤ ∑ xbar ∈ Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar,
          ((wrongCoords F f xbar).card : ℝ) / kMax α F f xbar :=
      Finset.sum_le_sum fun xbar hxbar =>
        one_div_sixteen_le_card_wrong_div_kMax hα F f xbar (Finset.mem_filter.mp hxbar).2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hlow
    linarith
  rw [badFraction, Finset.sum_congr rfl fun xbar (_ : xbar ∈ Finset.univ) => hinner xbar,
    show ((Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar).card : ℝ) /
        (Fintype.card (Fin ℓ → V) : ℝ) / 16
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        (((Finset.univ.filter fun xbar : Fin ℓ → V => IsBad F f (1 / α) xbar).card : ℝ) / 16) by
      ring]
  exact mul_le_mul_of_nonneg_left h1 hNnn

/-- **Lemma A.9** (Dinur–Reingold, Appendix A): `Pr[T' rejects ∧ ¬B] = Ω(γ)`, with the explicit
constant `576 = 36 · 16` — `36 = 1/(1/4 - 2/9)` from `event_bound` and `16` from
`badFraction_div_sixteen_le_selectProb`. -/
theorem tPrimeRejectNotBadProb_ge [Nonempty A] [Nonempty V] [NeZero ℓ] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1)
    {F : (Fin ℓ → V) → Fin ℓ → A} (hF : RotationConsistent ℓ F) :
    badFraction F (plurality ℓ F) (1 / α) / 576
      ≤ tPrimeRejectNotBadProb α F (plurality ℓ F) := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  have hkey : badFraction F (plurality ℓ F) (1 / α) / 576
      ≤ (1 / 36) * ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V, ∑ _i ∈ wrongCoords F (plurality ℓ F) xbar,
          1 / kMax α F (plurality ℓ F) xbar) := by
    have h := badFraction_div_sixteen_le_selectProb hα0 F (plurality ℓ F)
    linarith
  refine le_trans hkey ?_
  rw [tPrimeRejectNotBadProb_eq_sum,
    sum_wrong_eq_sum_events F (plurality ℓ F)
      (fun xbar _i => 1 / kMax α F (plurality ℓ F) xbar),
    sum_wrong_eq_sum_events F (plurality ℓ F)
      (fun xbar i => (1 / kMax α F (plurality ℓ F) xbar) *
        rejectNotBadCond α F (plurality ℓ F) xbar i),
    ← mul_assoc, mul_comm (1 / 36 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hNnn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ≠ plurality ℓ F x₀
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hb := event_bound hα0 hα1 hkl hαl hF i₀ x₀ a ha
    rw [eventWeight] at hb
    exact hb
  · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]

/-! ## Theorem 4.10, soundness, for a rotation-consistent table -/

/-- **Theorem 4.10, soundness, for a rotation-consistent table `F`**, with the explicit constant
`c = 5184 = 9 · 36 · 16`: Lemma A.8's `9` (`tPrimeRejectNotBadProb_le`) times Lemma A.9's
`576 = 36 · 16` (`tPrimeRejectNotBadProb_ge`). -/
theorem gamma_div_5184_le_consistencyRejectProb [Nonempty A] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) {F : (Fin ℓ → V) → Fin ℓ → A}
    (hF : RotationConsistent ℓ F) {γ : ℝ} (hγ : 0 < γ)
    (hbad : γ < badFraction F (plurality ℓ F) (1 / α)) :
    γ / 5184 ≤ consistencyRejectProb α F := by
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hkl
  have : NeZero ℓ := ⟨fun h => by rw [h] at hℓ; norm_num at hℓ⟩
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hVne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have hcV : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr hV
    have hc : Fintype.card (Fin ℓ → V) = 0 := by
      rw [Fintype.card_fun, Fintype.card_fin, hcV, Nat.zero_pow hℓ0]
    rw [badFraction, hc] at hbad
    simp at hbad
    linarith
  have h9 := tPrimeRejectNotBadProb_le hα0 hα1 F (plurality ℓ F)
  have hA9 := tPrimeRejectNotBadProb_ge hα0 hα1 hkl hαl hF
  linarith

/-- **Theorem 4.10, soundness, for a rotation-consistent table `F`** (Dinur–Reingold, proved in
Appendix A): there is an absolute constant `c > 0` (here `c = 5184`) such that, if the fraction
of `ℓ`-tuples that are *bad* with respect to the plurality function (at threshold `1/α`) exceeds
`γ > 0`, the consistency test of Figure 3 rejects with probability at least `γ/c`.

Both families of hypotheses are the paper's, and both are necessary:

* `RotationConsistent ℓ F`: assumed throughout §4.3 and again in Appendix A (before
  Proposition A.2); it is what makes Proposition A.10 (`card_sliceSet_div_le_half`) true. The
  paper's Proposition A.2 reduces the general case to this one, but by *changing the test*
  (Figure 3's caption: "the query `x̄'` is also rotated cyclically by a random shift"), so it is
  not a statement about `consistencyRejectProb` as defined here; see
  `PCP.DinurReingold.consistency_soundness_revised`.
* `16/α ≤ ℓ` and `α³ℓ ≤ 1`: the paper's `α = ℓ^{-1/3}` (with `ℓ ≥ 64`), used in
  Proposition A.11. Some such constraint is unavoidable:
  `PCP.DinurReingold.not_consistency_soundness_unconstrained` refutes the unconstrained statement.

**The constant.** `c = 5184 = 9 · 576 = 9 · 36 · 16` where the `9` is Lemma A.8
(`tPrimeRejectNotBadProb_le`), the `36` is `1/(1/4 - 2/9)` from Equation (4)
(`one_quarter_le_sum_compl_Gstep_condDist`) and Proposition A.7
(`badEvent_prob_lt_two_ninths`), and the `16` is the selection bound
`Pr[i ≠ 0] ≥ γ/16` of Lemma A.9's first display. -/
theorem consistency_soundness_rotationConsistent :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
        (ℓ : ℕ) (α : ℝ), 0 < α → α ≤ 1 → 16 / α ≤ (ℓ : ℝ) → α ^ 3 * (ℓ : ℝ) ≤ 1 →
        ∀ (F : (Fin ℓ → V) → Fin ℓ → A), RotationConsistent ℓ F →
        ∀ (γ : ℝ), 0 < γ →
          γ < badFraction F (plurality ℓ F) (1 / α) →
          γ / c ≤ consistencyRejectProb α F :=
  ⟨5184, by norm_num, fun _ℓ _α hα0 hα1 hkl hαl _F hF _γ hγ hbad =>
    gamma_div_5184_le_consistencyRejectProb hα0 hα1 hkl hαl hF hγ hbad⟩

end

end
end PCP.DinurReingold
