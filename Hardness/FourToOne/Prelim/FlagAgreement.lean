import Hardness.FourToOne.Prelim.Grassmann

/-!
# The quantitative extension of agreement (Lemma 6.25, corrected flag inequality)

This module proves a corrected form of the flag inequality in the proof of Lemma 6.25 ("Extension
of Agreement") of Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*
(ECCC TR26-179).  The paper's chain of inequalities absorbs the `γ₁ p₀ / H` term into `2 γ₀ p₀`,
which fails when `γ₀ = 0` (`Hardness/FourToOne/ERRATA.md` E120); here the additive error `H⁻¹` is
kept explicit.

## The statement

Let `Q ⊆ L ⊆ L'` be random full flags with `dim Q = q`, `dim L = ℓ`, `dim L' = ℓ + 1`, and assume
that *conditional on `L'`*, `L` is uniform among the hyperplanes of `L'` containing `Q`; there are

  `H = 2^{ℓ+1-q} - 1`

of them.  Let `W ⊇ Q` have codimension `w`, let `f : W → 𝔽₂` be linear, and put

  `δ = P[ F[L']|_L = f|_L  |  L ⊆ W ]`.

Let `η` be the largest full-agreement probability obtained either by `(f, W)` itself or by an
extension of `f` to a one-dimensional extension `Y` of `W`, *with the table sampled conditional on
`L' ⊆ Y`* (terms with zero conditioning mass being omitted).  There are `2^w - 1` such `Y` and two
extensions of `f` to each.  If `H ≥ 2(2^w - 1)` then

  `δ ≤ 2 η + H⁻¹`  (`flagAgreement_le_two_fullAgreement_add`),

and consequently `δ ≥ 2/H` forces `η ≥ δ/4` (`flagAgreement_quarter_le`).

The proof is a direct flag count resting on two facts, which enter the flag count as hypotheses on
the flag sets; their uniqueness halves are proved as linear algebra in the section *Flag
geometry* below:

* a disagreement on an `L'` lying inside `W` that agrees on `Q` agrees on exactly one hyperplane
  of `L'` containing `Q`;
* when `L'` leaves `W` by one dimension, exactly one hyperplane of `L'` lies in `W`.

## Two points the paper does not address

* **Degenerate flags and conditioning.**  The raw mixed-type sampler of §6.2 is not supported
  only on full-rank flags, so applying this lemma to it requires first comparing the raw sampler,
  conditionally, to a full-flag law and then adding that comparison error to `δ ≤ 2η + H⁻¹`.  An
  unconditional exceptional probability must moreover be divided by the relevant conditioning mass
  before it may be added, since conditioning amplifies it.  This file does not carry out that
  comparison.
* **Definitions 6.49 and 6.52 use different agreement predicates.**  Definition 6.49
  (pre-answerable, Bob) asks for agreement only after *restricting* `G[L']` to `L`; Definition 6.52
  (answerable, Bob) asks for *full* agreement on `L'`.  Total variation cannot convert one
  predicate into the other, so Proposition 6.53 does not relate them; an extension lemma of this
  kind relates them, either by strengthening pre-answerability to full agreement where Lemma 6.25
  is used inside Lemma 6.51, or by invoking the corrected lemma inside Proposition 6.53.

## Convention

All probabilities here are ordinary real-valued finite sums of a nonnegative weight `ρ` (the law of
`L'`); no total-variation normalisation is involved, so the factor of two between
`Probability.Hellinger.l1Distance` and the total variation distance (see
`Hardness.FourToOne.Prelim.HellingerTensorization`) does not arise.  `δ` is a conditional
probability, `N / D`.
-/

open scoped BigOperators

noncomputable section

namespace Hardness.FourToOne

/-! ## The arithmetic core -/

/-- **The arithmetic core of the corrected Lemma 6.25.**

With `p₀ = P[L' ⊆ W]`, `a₀ = P[L' ⊆ W and full agreement]`, `a₁ = P[L' ⊆ W, agreement on Q, but
not full agreement]`, and for each one-dimensional extension `Y` of `W`,
`p Y = P[L' ⊆ Y, L' ⊄ W]` and `a Y = P[that, and agreement on L' ∩ W]`, the flag count gives

  `D = p₀ + H⁻¹ Σ_Y p Y`,   `δ · D = a₀ + H⁻¹ (a₁ + Σ_Y a Y)`.

The two extensions of `f` to `Y` give `a₀ ≤ η p₀` and `a₀ + a Y/2 ≤ η (p₀ + p Y)`.  Using these,
`a₁ ≤ p₀`, and `1 - 2m/H ≥ 0` (which is where `H ≥ 2(2^w - 1)` enters, `m` being the number of
one-dimensional extensions), the numerator is at most `(2η + H⁻¹)` times the denominator.

The `H⁻¹ a₁` term is *not* absorbed into `2 a₀`: that absorption is the paper's error. -/
theorem flagAgreement_numerator_le {Y : Type*} [Fintype Y]
    (H p₀ a₀ a₁ η : ℝ) (p a : Y → ℝ)
    (hH : 0 < H) (hcard : 2 * (Fintype.card Y : ℝ) ≤ H)
    (hη : 0 ≤ η) (hp₀ : 0 ≤ p₀) (ha₀ : 0 ≤ a₀) (hp : ∀ y, 0 ≤ p y)
    (ha₁p₀ : a₁ ≤ p₀)
    (ha₀η : a₀ ≤ η * p₀)
    (haη : ∀ y, a₀ + a y / 2 ≤ η * (p₀ + p y)) :
    a₀ + (a₁ + ∑ y, a y) / H ≤ (2 * η + H⁻¹) * (p₀ + (∑ y, p y) / H) := by
  have hHinv : 0 < H⁻¹ := inv_pos.2 hH
  set m : ℝ := (Fintype.card Y : ℝ) with hm_def
  have hm0 : (0 : ℝ) ≤ m := by rw [hm_def]; positivity
  have hSp0 : (0 : ℝ) ≤ ∑ y, p y := Finset.sum_nonneg fun y _ => hp y
  -- the union bound over the one-dimensional extensions
  have hstep : ∀ y : Y, a y ≤ 2 * η * (p₀ + p y) - 2 * a₀ := by
    intro y; linarith [haη y]
  have hsum : (∑ y, a y) ≤ 2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀ := by
    have hrw : ∀ y : Y, 2 * η * (p₀ + p y) - 2 * a₀
        = (2 * η * p₀ - 2 * a₀) + 2 * η * p y := fun y => by ring
    calc (∑ y, a y) ≤ ∑ y, (2 * η * (p₀ + p y) - 2 * a₀) :=
          Finset.sum_le_sum fun y _ => hstep y
      _ = ∑ y, ((2 * η * p₀ - 2 * a₀) + 2 * η * p y) :=
          Finset.sum_congr rfl fun y _ => hrw y
      _ = m * (2 * η * p₀ - 2 * a₀) + 2 * η * ∑ y, p y := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hm_def]
      _ = 2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀ := by ring
  -- `1 - 2 m H⁻¹ ≥ 0`
  have h2r : 2 * m * H⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hcard hHinv.le
    rw [mul_inv_cancel₀ (ne_of_gt hH)] at h
    linarith
  -- scale the two bounds by `H⁻¹ ≥ 0`
  have h1 : a₁ * H⁻¹ ≤ p₀ * H⁻¹ := mul_le_mul_of_nonneg_right ha₁p₀ hHinv.le
  have h2 : (∑ y, a y) * H⁻¹
      ≤ (2 * η * (m * p₀ + ∑ y, p y) - 2 * m * a₀) * H⁻¹ :=
    mul_le_mul_of_nonneg_right hsum hHinv.le
  -- the positivity certificate: `(1 - 2 m H⁻¹)(η p₀ - a₀) ≥ 0`
  have h3 : (0 : ℝ) ≤ (1 - 2 * m * H⁻¹) * (η * p₀ - a₀) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : (0 : ℝ) ≤ η * p₀ := mul_nonneg hη hp₀
  have h5 : (0 : ℝ) ≤ (∑ y, p y) * (H⁻¹ * H⁻¹) :=
    mul_nonneg hSp0 (mul_nonneg hHinv.le hHinv.le)
  rw [div_eq_mul_inv, div_eq_mul_inv, add_mul]
  linarith [h1, h2, h3, h4, h5]

/-- If `δ ≤ 2η + H⁻¹` and `δ ≥ 2/H`, then `η ≥ δ/4`: the usable form of the corrected
Lemma 6.25. -/
theorem flagAgreement_quarter_le {H δ η : ℝ}
    (hδ : δ ≤ 2 * η + H⁻¹) (hlow : 2 / H ≤ δ) : δ / 4 ≤ η := by
  have h : H⁻¹ ≤ δ / 2 := by
    rw [inv_eq_one_div]
    have : 2 / H = 2 * (1 / H) := by ring
    rw [this] at hlow
    linarith
  linarith

/-! ## The flag count -/

section FlagCount

variable {S : Type*} [Fintype S] {T : Type*} [DecidableEq T] {Y : Type*} [Fintype Y]
  [DecidableEq Y]

/-- **The corrected Lemma 6.25 of TR26-179**, as a flag count over an abstract finite probability
space.

Data.  `S` indexes the values of the big space `L'`, carrying the law `ρ`.  `flags s` is the set of
hyperplanes of `L'` containing `Q`; there are `H = 2^{ℓ+1-q} - 1` of them for every `s`, and `L` is
conditionally uniform on this set.  `subW L` is "`L ⊆ W`", `inW s` is "`L' ⊆ W`", and `ext s` names
the *unique* one-dimensional extension `Y = W + L'` of `W` when `L'` leaves `W` by exactly one
dimension (`none` otherwise, in particular when `L' ⊆ W`).  `E s L` is the restricted-agreement
event `F[L']|_L = f|_L`, `full s` is full agreement `F[L'] = f|_{L'}`, `agQ s` is agreement on `Q`,
and `agY y s` is agreement on `L' ∩ W`.

The two counting facts enter as `hinW_sub` (every hyperplane of an `L' ⊆ W` lies in `W`),
`hext_one` / `hN_ext` (when `L'` leaves `W` by one dimension exactly one hyperplane of `L'` lies in
`W`), and `hN_inW_notfull` (a disagreement on an `L'` inside `W` that agrees on `Q` agrees on
exactly one hyperplane containing `Q`).  Their uniqueness halves are proved as linear algebra in
`flag_eq_inf_ker` and `flag_eq_inf_of_not_le` below.

`η` enters only through its two defining inequalities `hEta0`, `hEtaY`, which is exactly what
"largest full-agreement probability obtained by `(f,W)` or by an extension of `f` to a
one-dimensional extension `Y` of `W`, conditional on `L' ⊆ Y`" gives: `η ≥ a₀/p₀`, and, averaging
over the two extensions of `f` to `Y`, `η ≥ (a₀ + a Y/2)/(p₀ + p Y)`.

`hcard : 2·(card Y) ≤ H` is the hypothesis `H ≥ 2(2^w − 1)`.

The conclusion is `δ = N/D ≤ 2η + H⁻¹` with the additive error kept explicit. -/
theorem flagAgreement_le_two_fullAgreement_add
    (ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s)
    (flags : S → Finset T) (H : ℕ) (hHpos : 0 < H) (hflag_card : ∀ s, (flags s).card = H)
    (subW : T → Prop) [DecidablePred subW]
    (inW : S → Prop) [DecidablePred inW]
    (ext : S → Option Y)
    (Ev : S → T → Prop) [∀ s, DecidablePred (Ev s)]
    (full agQ : S → Prop) [DecidablePred full] [DecidablePred agQ]
    (agY : Y → S → Prop) [∀ y, DecidablePred (agY y)]
    -- the flag counts
    (hinW_sub : ∀ s, inW s → ∀ L ∈ flags s, subW L)
    (hinW_ext : ∀ s, inW s → ext s = none)
    (hext_one : ∀ s y, ext s = some y → 1 ≤ ((flags s).filter subW).card)
    (hN_inW_notfull : ∀ s, inW s → ¬ full s →
      ((flags s).filter fun L => subW L ∧ Ev s L).card ≤ if agQ s then 1 else 0)
    (hN_ext : ∀ s y, ext s = some y →
      ((flags s).filter fun L => subW L ∧ Ev s L).card ≤ if agY y s then 1 else 0)
    (hN_none : ∀ s, ¬ inW s → ext s = none →
      ((flags s).filter fun L => subW L ∧ Ev s L).card = 0)
    -- the named masses
    (p₀ a₀ a₁ η : ℝ) (p a : Y → ℝ)
    (hp₀ : p₀ = ∑ s, if inW s then ρ s else 0)
    (ha₀ : a₀ = ∑ s, if inW s ∧ full s then ρ s else 0)
    (ha₁ : a₁ = ∑ s, if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
    (hpY : ∀ y, p y = ∑ s, if ext s = some y then ρ s else 0)
    (haY : ∀ y, a y = ∑ s, if ext s = some y ∧ agY y s then ρ s else 0)
    -- `η` is the best full-agreement probability
    (hη : 0 ≤ η) (hEta0 : a₀ ≤ η * p₀) (hEtaY : ∀ y, a₀ + a y / 2 ≤ η * (p₀ + p y))
    -- `H ≥ 2(2^w − 1)`
    (hcard : 2 * (Fintype.card Y : ℝ) ≤ (H : ℝ))
    -- the conditioning has positive mass
    (hDpos : 0 < ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ)) :
    (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
        / (∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ))
      ≤ 2 * η + (H : ℝ)⁻¹ := by
  classical
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  -- for every `s`, the `y`-sum picks out the single extension named by `ext s`
  have hextsum : ∀ s : S, (∑ y, if ext s = some y then ρ s else 0)
      = if ext s = none then 0 else ρ s := by
    intro s
    cases hs : ext s with
    | none => simp [hs]
    | some y =>
        simp only [hs, Option.some.injEq]
        rw [Finset.sum_ite_eq Finset.univ y fun _ => ρ s]
        simp
  -- the denominator: `D = p₀ + H⁻¹ Σ_Y p Y`
  have hD : p₀ + (∑ y, p y) / (H : ℝ)
      ≤ ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) := by
    have hpt : ∀ s : S,
        (if inW s then ρ s else 0) + (∑ y, if ext s = some y then ρ s else 0) / (H : ℝ)
          ≤ ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) := by
      intro s
      by_cases hs : inW s
      · rw [if_pos hs, hextsum s, if_pos (hinW_ext s hs), zero_div, add_zero]
        have hfil : (flags s).filter subW = flags s :=
          Finset.filter_true_of_mem fun L hL => hinW_sub s hs L hL
        rw [hfil, hflag_card s]
        rw [mul_div_assoc, div_self (ne_of_gt hHR), mul_one]
      · rw [if_neg hs, zero_add, hextsum s]
        cases hs' : ext s with
        | none =>
            rw [if_pos rfl, zero_div]
            exact div_nonneg (mul_nonneg (hρ s) (by positivity)) hHR.le
        | some y =>
            rw [if_neg (by simp [hs'])]
            have h1 : (1 : ℝ) ≤ (((flags s).filter subW).card : ℝ) := by
              exact_mod_cast hext_one s y hs'
            rw [div_le_div_iff_of_pos_right hHR]
            nlinarith [hρ s]
    calc p₀ + (∑ y, p y) / (H : ℝ)
        = ∑ s, ((if inW s then ρ s else 0)
            + (∑ y, if ext s = some y then ρ s else 0) / (H : ℝ)) := by
          rw [Finset.sum_add_distrib, ← hp₀, ← Finset.sum_div]
          congr 2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => hpY y
      _ ≤ ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) :=
          Finset.sum_le_sum fun s _ => hpt s
  -- the numerator: `N ≤ a₀ + H⁻¹ (a₁ + Σ_Y a Y)`
  have hN : (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
      ≤ a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := by
    have hextsum' : ∀ s : S, (∑ y, if ext s = some y ∧ agY y s then ρ s else 0)
        = ∑ y, (if ext s = some y then (if agY y s then ρ s else 0) else 0) := by
      intro s
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : ext s = some y <;> by_cases h2 : agY y s <;> simp [h1, h2]
    have hpt : ∀ s : S,
        ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ)
          ≤ (if inW s ∧ full s then ρ s else 0)
            + ((if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
              + ∑ y, if ext s = some y ∧ agY y s then ρ s else 0) / (H : ℝ) := by
      intro s
      rw [hextsum' s]
      set c : ℕ := ((flags s).filter fun L => subW L ∧ Ev s L).card with hc
      have hmono : ∀ B : ℝ, (c : ℝ) ≤ B → ρ s * (c : ℝ) / (H : ℝ) ≤ ρ s * B / (H : ℝ) := by
        intro B hB
        gcongr
        exact hρ s
      have hzero : c = 0 → ρ s * (c : ℝ) / (H : ℝ) = 0 := by
        intro hc0
        rw [hc0]
        simp
      by_cases hs : inW s
      · have hnone : ext s = none := hinW_ext s hs
        have hYsum : (∑ y, if ext s = some y then (if agY y s then ρ s else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hnone]
        rw [hYsum, add_zero]
        by_cases hf : full s
        · have e1 : (if inW s ∧ full s then ρ s else 0) = ρ s := if_pos ⟨hs, hf⟩
          have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
          rw [e1, e2, zero_div, add_zero]
          have hcH : (c : ℝ) ≤ (H : ℝ) := by
            have hle := Finset.card_filter_le (flags s) fun L => subW L ∧ Ev s L
            rw [hflag_card s, ← hc] at hle
            exact_mod_cast hle
          refine le_trans (hmono (H : ℝ) hcH) ?_
          rw [mul_div_assoc, div_self (ne_of_gt hHR), mul_one]
        · have e1 : (if inW s ∧ full s then ρ s else 0) = 0 := if_neg (by tauto)
          rw [e1, zero_add]
          have hb := hN_inW_notfull s hs hf
          rw [← hc] at hb
          by_cases hq : agQ s
          · have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = ρ s := if_pos ⟨hs, hf, hq⟩
            rw [e2, if_pos hq] at *
            have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hb
            refine le_trans (hmono 1 hc1) ?_
            rw [mul_one]
          · have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
            rw [e2, zero_div, hzero (Nat.le_zero.1 (by rwa [if_neg hq] at hb))]
      · have e1 : (if inW s ∧ full s then ρ s else 0) = 0 := if_neg (by tauto)
        have e2 : (if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0) = 0 := if_neg (by tauto)
        rw [e1, e2, zero_add, zero_add]
        by_cases hn : ext s = none
        · have hYsum : (∑ y, if ext s = some y then (if agY y s then ρ s else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hn]
          rw [hYsum, zero_div, hzero (by rw [hc]; exact hN_none s hs hn)]
        · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hn
          have hpick : (∑ y', if ext s = some y' then (if agY y' s then ρ s else 0) else 0)
              = if agY y s then ρ s else 0 := by
            rw [hy]
            simp only [Option.some.injEq]
            rw [Finset.sum_ite_eq Finset.univ y fun y' => if agY y' s then ρ s else 0]
            simp
          rw [hpick]
          have hb := hN_ext s y hy
          rw [← hc] at hb
          by_cases hyy : agY y s
          · rw [if_pos hyy] at *
            have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hb
            refine le_trans (hmono 1 hc1) ?_
            rw [mul_one]
          · rw [if_neg hyy, zero_div, hzero (Nat.le_zero.1 (by rwa [if_neg hyy] at hb))]
    calc (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
        ≤ ∑ s, ((if inW s ∧ full s then ρ s else 0)
            + ((if inW s ∧ ¬ full s ∧ agQ s then ρ s else 0)
              + ∑ y, if ext s = some y ∧ agY y s then ρ s else 0) / (H : ℝ)) :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := by
          rw [Finset.sum_add_distrib, ← ha₀, ← Finset.sum_div, Finset.sum_add_distrib, ← ha₁]
          congr 3
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (haY y).symm
  -- combine with the arithmetic core
  have hp₀0 : 0 ≤ p₀ := by
    rw [hp₀]
    exact Finset.sum_nonneg fun s _ => by by_cases h : inW s <;> simp [h, hρ s]
  have ha₀0 : 0 ≤ a₀ := by
    rw [ha₀]
    exact Finset.sum_nonneg fun s _ => by by_cases h : inW s ∧ full s <;> simp [h, hρ s]
  have hpY0 : ∀ y, 0 ≤ p y := by
    intro y
    rw [hpY y]
    exact Finset.sum_nonneg fun s _ => by by_cases h : ext s = some y <;> simp [h, hρ s]
  have ha₁p₀ : a₁ ≤ p₀ := by
    rw [ha₁, hp₀]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : inW s ∧ ¬ full s ∧ agQ s
    · rw [if_pos h, if_pos h.1]
    · rw [if_neg h]
      by_cases h' : inW s <;> simp [h', hρ s]
  have hcore := flagAgreement_numerator_le (H : ℝ) p₀ a₀ a₁ η p a hHR hcard hη hp₀0 ha₀0
    hpY0 ha₁p₀ hEta0 hEtaY
  have hcoef : (0 : ℝ) ≤ 2 * η + (H : ℝ)⁻¹ := by positivity
  rw [div_le_iff₀ hDpos]
  calc (∑ s, ρ s * (((flags s).filter fun L => subW L ∧ Ev s L).card : ℝ) / (H : ℝ))
      ≤ a₀ + (a₁ + ∑ y, a y) / (H : ℝ) := hN
    _ ≤ (2 * η + (H : ℝ)⁻¹) * (p₀ + (∑ y, p y) / (H : ℝ)) := hcore
    _ ≤ (2 * η + (H : ℝ)⁻¹) * ∑ s, ρ s * (((flags s).filter subW).card : ℝ) / (H : ℝ) :=
        mul_le_mul_of_nonneg_left hD hcoef

end FlagCount

/-! ## Flag geometry

The two counting facts used above, proved as linear algebra over `𝔽₂`.  Both are instances of a
single statement: a hyperplane of `L'` that is contained in a *proper* subspace of `L'` is that
subspace. -/

section Geometry

open Boolean

variable {V : Type*} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]

/-- A codimension-one subspace `L` of `L'` contained in a proper subspace `M` of `L'` equals `M`.
This is the uniqueness underlying both counting facts of the flag count. -/
theorem flag_eq_of_lt {L M L' : Submodule F2 V} (hLM : L ≤ M) (hML : M < L')
    (h : Module.finrank F2 L + 1 = Module.finrank F2 L') :
    L = M := by
  have hlt : Module.finrank F2 M < Module.finrank F2 L' :=
    Submodule.finrank_lt_finrank_of_lt hML
  have hle : Module.finrank F2 M ≤ Module.finrank F2 L := by omega
  exact Submodule.eq_of_le_of_finrank_le hLM hle

/-- **When `L'` leaves `W` by one dimension, exactly one hyperplane of `L'` lies in `W`**: the
uniqueness half.  A codimension-one subspace `L` of `L'` contained in `W`, where `L' ⊄ W`, is
forced to be `L' ⊓ W`. -/
theorem flag_eq_inf_of_not_le {L L' W : Submodule F2 V} (hLL' : L ≤ L') (hLW : L ≤ W)
    (hnot : ¬ L' ≤ W) (h : Module.finrank F2 L + 1 = Module.finrank F2 L') :
    L = L' ⊓ W :=
  flag_eq_of_lt (le_inf hLL' hLW)
    (lt_of_le_of_ne inf_le_left fun hEq => hnot (hEq ▸ inf_le_right)) h

/-- **A disagreement on an `L'` lying inside `W` agrees on exactly one hyperplane containing
`Q`**: the uniqueness half.  If a linear functional `g` vanishes on the codimension-one subspace
`L` of `L'` but not on all of `L'`, then `L = L' ⊓ ker g`. -/
theorem flag_eq_inf_ker {L L' : Submodule F2 V} (g : V →ₗ[F2] F2)
    (hLL' : L ≤ L') (hLg : L ≤ LinearMap.ker g) (hnot : ¬ L' ≤ LinearMap.ker g)
    (h : Module.finrank F2 L + 1 = Module.finrank F2 L') :
    L = L' ⊓ LinearMap.ker g :=
  flag_eq_inf_of_not_le hLL' hLg hnot h

end Geometry

end Hardness.FourToOne

end
