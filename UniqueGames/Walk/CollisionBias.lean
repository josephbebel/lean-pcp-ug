import Boolean.FiniteGroup.Cayley
import UniqueGames.Walk.Lazy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Collision probability and Fourier bias

For a weight function `μ : G → NNReal` on a finite `F₂`-vector space `G` with a nondegenerate
pairing:

* the *collision probability* of `μ` is `∑_x μ(x)²` (for a probability distribution, the
  probability `Pr[X₁ = X₂]` that two independent samples agree);
* the squared Fourier biases `bias(r) := 𝔼_{x∼μ}[χ_r(x)]` sum to `|G|` times it:
  `∑_r bias(r)² = |G| · ∑_x μ(x)²` (`sum_bias_sq_eq_card_mul_collisionProb`).

As a consequence, if `μ` is a probability distribution with collision probability at least
`1 - η`, then at most `|G| η / δ` frequencies `r` have `bias(r)² ≤ 1 - δ`
(`card_bad_le_of_collisionProb_ge`), and fewer than half of them when `η < δ / 2`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section Collision

variable {G : Type*} [AddCommGroup G] [Fintype G] [Module F2 G]

variable (B : Pairing G)
variable (μ : G → NNReal)

/-- The (Fourier) bias of a frequency `r` against a distribution `μ`:
`bias(r) = 𝔼_{x∼μ}[χ_r(x)]`. -/
noncomputable def bias (r : G) : ℝ :=
  cayleyEigenvalue (B := B) (μ := μ) r

/-- Collision probability of `μ`: `Pr[X₁ = X₂] = ∑_x μ(x)^2`. -/
noncomputable def collisionProb : ℝ :=
  ∑ x : G, ((μ x : ℝ) ^ 2)

lemma bias_eq_wavg_chi (r : G) :
    bias (B := B) (μ := μ) r = wavg (μ := μ) (fun x : G => chi B r x) := rfl

lemma bias_eq_sum (r : G) :
    bias (B := B) (μ := μ) r = ∑ x : G, (μ x : ℝ) * chi B r x := by
  simp [bias, cayleyEigenvalue, wavg]

omit [AddCommGroup G] [Module F2 G] in
lemma collisionProb_eq_sum :
    collisionProb (μ := μ) = ∑ x : G, (μ x : ℝ) * (μ x : ℝ) := by
  simp only [collisionProb, pow_two]

/-!
## Collision ↔ average squared bias
-/

/-- Parseval for the bias: for a nondegenerate pairing, `∑_r bias(r)² = |G| · ∑_x μ(x)²`. -/
theorem sum_bias_sq_eq_card_mul_collisionProb (hB : B.flip.Nondegenerate) :
    (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2)
      =
    (Fintype.card G : ℝ) * collisionProb (μ := μ) := by
  classical
  -- Step 1: expand `bias(r)^2` and turn it into a triple sum.
  have htriple :
      (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2)
        =
      ∑ r : G, ∑ x : G, ∑ y : G,
        ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y) := by
    refine Finset.sum_congr rfl ?_
    intro r _hr
    simp [bias_eq_sum (B := B) (μ := μ), pow_two, Finset.sum_mul_sum]
  -- Step 2: swap sum order to put `r` innermost.
  have hswap_rx :
      (∑ r : G, ∑ x : G, ∑ y : G,
          ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y))
        =
      ∑ x : G, ∑ r : G, ∑ y : G,
          ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y) := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
        (f := fun r x => ∑ y : G, ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y)))
  have hswap_ry :
      (∑ x : G, ∑ r : G, ∑ y : G,
          ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y))
        =
      ∑ x : G, ∑ y : G, ∑ r : G,
          ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
        (f := fun r y => ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y)))
  -- Step 3: evaluate the inner sum over `r` by orthogonality.
  have hinner :
      ∀ x y : G,
        (∑ r : G, ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y))
          =
        (μ x : ℝ) * (μ y : ℝ) * (if x = y then (Fintype.card G : ℝ) else 0) := by
    intro x y
    calc
      (∑ r : G, ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y))
          =
        (μ x : ℝ) * (μ y : ℝ) * (∑ r : G, chi B r x * chi B r y) := by
          calc
            (∑ r : G, ((μ x : ℝ) * chi B r x) * ((μ y : ℝ) * chi B r y))
                =
              ∑ r : G, ((μ x : ℝ) * (μ y : ℝ)) * (chi B r x * chi B r y) := by
                refine Finset.sum_congr rfl ?_
                intro r _hr
                ring
            _ =
              ((μ x : ℝ) * (μ y : ℝ)) * (∑ r : G, chi B r x * chi B r y) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset G))
                    (f := fun r : G => chi B r x * chi B r y)
                    (a := (μ x : ℝ) * (μ y : ℝ))).symm
            _ = (μ x : ℝ) * (μ y : ℝ) * (∑ r : G, chi B r x * chi B r y) := by ring
      _ =
        (μ x : ℝ) * (μ y : ℝ) * (if x = y then (Fintype.card G : ℝ) else 0) := by
          simp [sum_chi_mul_chi (B := B) hB x y]
  -- Step 4: collapse the `if` sum on the diagonal.
  have hdiag :
      (∑ x : G, ∑ y : G, (μ x : ℝ) * (μ y : ℝ) * (if x = y then (Fintype.card G : ℝ) else 0))
        =
      ∑ x : G, (μ x : ℝ) * (μ x : ℝ) * (Fintype.card G : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x _hx
    simp only [mul_ite, mul_assoc, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Step 5: pull out the constant `|G|` and rewrite as `collisionProb`.
  have hfactor :
      (∑ x : G, (μ x : ℝ) * (μ x : ℝ) * (Fintype.card G : ℝ))
        =
      (Fintype.card G : ℝ) * ∑ x : G, (μ x : ℝ) * (μ x : ℝ) := by
    have :
        (∑ x : G, (μ x : ℝ) * (μ x : ℝ) * (Fintype.card G : ℝ))
          =
        (∑ x : G, (μ x : ℝ) * (μ x : ℝ)) * (Fintype.card G : ℝ) := by
      simpa [mul_assoc] using
        (Finset.sum_mul (s := (Finset.univ : Finset G))
          (f := fun x : G => (μ x : ℝ) * (μ x : ℝ))
          (a := (Fintype.card G : ℝ))).symm
    simpa [mul_comm, mul_left_comm, mul_assoc] using this.trans (by simp only [mul_comm])
  calc
    (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2)
        =
      ∑ x : G, ∑ y : G, (μ x : ℝ) * (μ y : ℝ) * (if x = y then (Fintype.card G : ℝ) else 0) := by
        rw [htriple, hswap_rx, hswap_ry]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        refine Finset.sum_congr rfl ?_
        intro y _hy
        exact hinner x y
    _ =
      ∑ x : G, (μ x : ℝ) * (μ x : ℝ) * (Fintype.card G : ℝ) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ =
      (Fintype.card G : ℝ) * ∑ x : G, (μ x : ℝ) * (μ x : ℝ) := by
        simp only [hfactor]
    _ = (Fintype.card G : ℝ) * collisionProb (μ := μ) := by
        simp [collisionProb_eq_sum (μ := μ)]

/-- The collision probability is the average squared bias: `∑_x μ(x)² = |G|⁻¹ ∑_r bias(r)²`. -/
theorem collisionProb_eq_avg_bias_sq (hB : B.flip.Nondegenerate) :
    collisionProb (μ := μ)
      =
    (1 / (Fintype.card G : ℝ)) * ∑ r : G, (bias (B := B) (μ := μ) r) ^ 2 := by
  classical
  have hcard0 : (Fintype.card G : ℝ) ≠ 0 := by
    have : Fintype.card G ≠ 0 := Fintype.card_ne_zero (α := G)
    exact_mod_cast this
  have h := sum_bias_sq_eq_card_mul_collisionProb (B := B) (μ := μ) hB
  have :
      (1 / (Fintype.card G : ℝ)) * (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2)
        =
      collisionProb (μ := μ) := by
    calc
      (1 / (Fintype.card G : ℝ)) * (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2)
          =
        (1 / (Fintype.card G : ℝ)) * ((Fintype.card G : ℝ) * collisionProb (μ := μ)) := by
          simp [h]
      _ = collisionProb (μ := μ) := by
          simp only [one_div, ne_eq, hcard0, not_false_eq_true, inv_mul_cancel_left₀]
  simpa using this.symm

/-!
## Counting lemma: collision near `1` ⇒ most biases near `±1`

The probability hypothesis gives `|bias(r)| ≤ 1`, hence nonnegative deficits
`1 - bias(r)^2`. Markov's inequality then bounds the density of frequencies
whose squared bias is bounded away from one by the average deficit.
-/

lemma neg_one_le_bias (hμ : IsProbDist (G := G) μ) (r : G) :
    (-1 : ℝ) ≤ bias (B := B) (μ := μ) r := by
  simpa [bias] using (neg_one_le_cayleyEigenvalue (B := B) (μ := μ) hμ r)

lemma bias_le_one (hμ : IsProbDist (G := G) μ) (r : G) :
    bias (B := B) (μ := μ) r ≤ (1 : ℝ) := by
  simpa [bias] using (cayleyEigenvalue_le_one (B := B) (μ := μ) hμ r)

lemma bias_sq_le_one (hμ : IsProbDist (G := G) μ) (r : G) :
    (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) := by
  have h1 : (- (1 : ℝ)) ≤ bias (B := B) (μ := μ) r := neg_one_le_bias (B := B) (μ := μ) hμ r
  have h2 : bias (B := B) (μ := μ) r ≤ (1 : ℝ) := bias_le_one (B := B) (μ := μ) hμ r
  have : (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq' h1 h2
  simpa using this

lemma one_sub_bias_sq_nonneg (hμ : IsProbDist (G := G) μ) (r : G) :
    0 ≤ (1 : ℝ) - (bias (B := B) (μ := μ) r) ^ 2 := by
  exact sub_nonneg.2 (bias_sq_le_one (B := B) (μ := μ) hμ r)

/-- The total bias deficit: `∑_r (1 - bias(r)²) = |G| · (1 - ∑_x μ(x)²)`. -/
theorem sum_one_sub_bias_sq_eq_card_mul_one_sub_collisionProb (hB : B.flip.Nondegenerate) :
    (∑ r : G, ((1 : ℝ) - (bias (B := B) (μ := μ) r) ^ 2))
      =
    (Fintype.card G : ℝ) * ((1 : ℝ) - collisionProb (μ := μ)) := by
  classical
  have hsum := sum_bias_sq_eq_card_mul_collisionProb (B := B) (μ := μ) hB
  calc
    (∑ r : G, ((1 : ℝ) - (bias (B := B) (μ := μ) r) ^ 2))
        =
      (∑ r : G, (1 : ℝ)) - (∑ r : G, (bias (B := B) (μ := μ) r) ^ 2) := by
        exact
          (Finset.sum_sub_distrib (s := (Finset.univ : Finset G))
            (f := fun _r : G => (1 : ℝ))
            (g := fun r : G => (bias (B := B) (μ := μ) r) ^ 2))
    _ = (Fintype.card G : ℝ) - (Fintype.card G : ℝ) * collisionProb (μ := μ) := by
        simp [hsum]
    _ = (Fintype.card G : ℝ) * ((1 : ℝ) - collisionProb (μ := μ)) := by
        simp [mul_sub, mul_one]

/-- For a nondegenerate pairing, if `μ` is a probability distribution with collision
probability at least `1 - η` and `0 < δ`, then at most `|G| η / δ` frequencies `r` satisfy `bias(r)² ≤ 1 - δ`. -/
theorem card_bad_le_of_collisionProb_ge
    (hB : B.flip.Nondegenerate)
    (hμ : IsProbDist (G := G) μ)
    {η δ : ℝ}
    (hδ : 0 < δ)
    (hcol : (1 : ℝ) - η ≤ collisionProb (μ := μ)) :
    (Finset.card (Finset.univ.filter fun r : G =>
        (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ) : ℝ)
      ≤
    (Fintype.card G : ℝ) * η / δ := by
  classical
  let bad : Finset G :=
    Finset.univ.filter fun r : G => (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ
  let deficit : G → ℝ := fun r : G => (1 : ℝ) - (bias (B := B) (μ := μ) r) ^ 2

  have hdef_nonneg : ∀ r : G, 0 ≤ deficit r := by
    intro r
    simpa [deficit] using one_sub_bias_sq_nonneg (B := B) (μ := μ) hμ r

  -- Each bad `r` contributes at least `δ` to the deficit `deficit r`.
  have hδ_le_def : ∀ r : G, r ∈ bad → δ ≤ deficit r := by
    intro r hr
    have hr' :
        (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ := by
      simpa [bad] using (Finset.mem_filter.1 hr).2
    have : δ ≤ (1 : ℝ) - (bias (B := B) (μ := μ) r) ^ 2 := by linarith
    simpa [deficit] using this

  have hsum_le_bad :
      (bad.card : ℝ) * δ ≤ ∑ r ∈ bad, deficit r := by
    have :
        (∑ _r ∈ bad, δ) ≤ ∑ r ∈ bad, deficit r := by
      refine Finset.sum_le_sum ?_
      intro r hr
      exact hδ_le_def r hr
    simpa using this

  -- Compare the bad-set deficit sum with the full deficit sum using nonnegativity.
  have hsum_bad_le_univ : (∑ r ∈ bad, deficit r) ≤ ∑ r : G, deficit r := by
    have hrewrite :
        (∑ r ∈ bad, deficit r) = ∑ r : G,
          if (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ then deficit r else 0 := by
      simpa [bad] using
        (Finset.sum_filter (s := (Finset.univ : Finset G))
          (p := fun r : G => (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ)
          (f := deficit))
    have hterm :
        ∀ r : G,
          (if (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ then deficit r else 0) ≤ deficit r := by
      intro r
      by_cases hr :
          (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ <;> simp [hr, hdef_nonneg r]
    have :
        (∑ r : G,
            if (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ then deficit r else 0)
          ≤
        ∑ r : G, deficit r := by
      refine Finset.sum_le_sum ?_
      intro r _hr
      exact hterm r
    simpa [hrewrite] using this

  -- Evaluate the full deficit sum using the collision/bias identity.
  have hsum_def :
      (∑ r : G, deficit r) = (Fintype.card G : ℝ) * ((1 : ℝ) - collisionProb (μ := μ)) := by
    simpa [deficit] using
      (sum_one_sub_bias_sq_eq_card_mul_one_sub_collisionProb (B := B) (μ := μ) hB)

  -- Convert `collisionProb ≥ 1 - η` into a bound on `1 - collisionProb`.
  have hcol' : (1 : ℝ) - collisionProb (μ := μ) ≤ η := by linarith
  have hcard_nonneg : 0 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (Nat.zero_le _)
  have hsum_def_le : (Fintype.card G : ℝ) * ((1 : ℝ) - collisionProb (μ := μ)) ≤
      (Fintype.card G : ℝ) * η := by
    exact mul_le_mul_of_nonneg_left hcol' hcard_nonneg

  have htotal : (∑ r : G, deficit r) ≤ (Fintype.card G : ℝ) * η := by
    rw [hsum_def]
    exact hsum_def_le

  have hmain :
      (bad.card : ℝ) * δ ≤ (Fintype.card G : ℝ) * η := by
    exact le_trans hsum_le_bad (le_trans hsum_bad_le_univ htotal)

  -- Divide by `δ > 0`.
  have : (bad.card : ℝ) ≤ (Fintype.card G : ℝ) * η / δ := by
    exact (le_div_iff₀ hδ).2 (by simpa [mul_assoc] using hmain)
  simpa [bad] using this

/-- If `μ` is a probability distribution with collision probability at least `1 - η`, where
`0 < δ` and `η < δ / 2`, then fewer than `|G| / 2` frequencies `r` satisfy `bias(r)² ≤ 1 - δ`. -/
theorem card_bad_lt_half_of_collisionProb_ge
    (hB : B.flip.Nondegenerate)
    (hμ : IsProbDist (G := G) μ)
    {η δ : ℝ}
    (hδ : 0 < δ)
    (hη : η < δ / 2)
    (hcol : (1 : ℝ) - η ≤ collisionProb (μ := μ)) :
    (Finset.card (Finset.univ.filter fun r : G =>
        (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ) : ℝ)
      <
    (Fintype.card G : ℝ) / 2 := by
  have hbad :=
    card_bad_le_of_collisionProb_ge (B := B) (μ := μ) hB hμ (η := η) (δ := δ) hδ hcol
  have hδpos : 0 < (δ : ℝ) := hδ
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by
    have : (0 : ℕ) < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have hηδ : η / δ < (1 : ℝ) / 2 := by
    have h : η / δ < (δ / 2) / δ := (div_lt_div_of_pos_right hη hδpos)
    have hδsimp : (δ / 2) / δ = (1 : ℝ) / 2 := by
      simp only [div_eq_mul_inv, mul_comm, ne_eq, hδpos.ne', not_false_eq_true,
        inv_mul_cancel_left₀, one_mul]
    simpa [hδsimp] using h
  have hmul : (Fintype.card G : ℝ) * η / δ < (Fintype.card G : ℝ) / 2 := by
    have h' : (Fintype.card G : ℝ) * (η / δ) < (Fintype.card G : ℝ) * ((1 : ℝ) / 2) := by
      nlinarith [hηδ, hcard_pos]
    simpa [div_eq_mul_inv, mul_assoc] using h'
  exact lt_of_le_of_lt hbad hmul

end Collision

end

end
end UniqueGames
