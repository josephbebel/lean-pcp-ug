import PCP.BSVW03.Basic

/-!
# BSVW §2.2 — the `ε`-Orthogonality Lemma (Lemma 2.3)

This file formalizes Lemma 2.3 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

The paper's statement (§2.2), quoted verbatim:

> **Lemma 2.3 (ε-Orthogonality Lemma).** For ε ≥ 0 let C ⊆ μ_p^S be an ε-orthogonal code of
> blocklength |S| over the alphabet μ_p. Let u ∈ ℂ^S be a vector with ‖u‖_S ≤ 1. Then,
> **[Unique Decoding]** If |⟨u, w⟩_S| ≥ 1 − δ for some w ∈ C, then for any v ∈ C, v ≠ w,
> `|⟨u, v⟩_S| ≤ ε + √(2δ)`.
> **[List Decoding]** For any distribution D on C,
> `|∑_{v ∈ C} D_v · ⟨v, u⟩_S| ≤ √(‖D‖² + ε) ≤ √(‖D‖_∞ + ε)`.

## Design choice: indexed family instead of a `Finset`/`Set` of codewords

The paper phrases `C` as a *set* of codewords, each automatically distinct and each an
`ε`-orthogonal unit vector. We instead phrase the code as an **indexed family**
`v : ι → (S → ℂ)`, with `EpsOrthogonal v ε` requiring the unit-norm and small-inner-product
conditions only across *distinct indices* `i ≠ j` (not distinct *values* `v i ≠ v j`). The proof
of Theorem 3.5 (`PCP.BSVW03.zpDerandAffAcceptance_part1`) instantiates `v` as
`v_α = χ_α↾S` for `α` ranging over a combinatorial cube, and that family need not be injective a
priori (nothing here forces `α ≠ β → v α ≠ v β`, only `α ≠ β → ‖⟨v α, v β⟩_S‖ ≤ ε`). Working
with the index set throughout avoids ever having to establish injectivity as a side condition.

## Main definitions

* `EpsOrthogonal v ε` — the family `v : ι → (S → ℂ)` consists of `‖·‖_S`-unit vectors that are
  pairwise `ε`-orthogonal at distinct indices (§2.2).

## Main results

* `epsOrthogonal_uniqueDecoding` — the Unique Decoding half of Lemma 2.3.
* `epsOrthogonal_listDecoding` — the List Decoding half of Lemma 2.3, in the sharper
  `√(‖D‖² + ε)` form.
* `epsOrthogonal_listDecoding_sup` — the paper's weaker `√(‖D‖_∞ + ε)` corollary.
-/

namespace PCP.BSVW03
section

open scoped BigOperators
open scoped Classical

noncomputable section

/-! ## The `ε`-orthogonality condition -/

/-- **`ε`-orthogonal code** (§2.2), phrased as an indexed family
`v : ι → (S → ℂ)` rather than a `Set`/`Finset` of codewords: every `v i` is a `‖·‖_S`-unit vector,
and any two `v i`, `v j` at *distinct indices* `i ≠ j` are nearly orthogonal,
`‖⟨v i, v j⟩_S‖ ≤ ε`. We do not require `v` injective; Theorem 3.5's proof instantiates `v` with
character restrictions `v_α = χ_α ↾ S`, and nothing in this analysis needs `α ≠ β → v α ≠ v β`. -/
def EpsOrthogonal {ι S : Type*} [Fintype S] (v : ι → (S → ℂ)) (ε : ℝ) : Prop :=
  (∀ i, normS (v i) = 1) ∧ ∀ i j, i ≠ j → ‖innerS (v i) (v j)‖ ≤ ε

/-! ## Small algebraic helper lemmas about `innerS` -/

section InnerHelpers

variable {S : Type*} [Fintype S]

/-- `⟨u, u⟩_S = ‖u‖_S ^ 2`, as an equation of complex numbers (not just real parts). -/
theorem innerS_self_eq (u : S → ℂ) : innerS u u = ((normS u ^ 2 : ℝ) : ℂ) := by
  have hmul : ∀ y : S, u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [Complex.mul_conj, ← Complex.sq_norm]
  have hsum : (∑ y : S, u y * (starRingEnd ℂ) (u y)) = ((∑ y : S, ‖u y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun y _ => hmul y
  rw [innerS_def, hsum, show ((Fintype.card S : ℂ)) = ((Fintype.card S : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_div, normS_sq]

/-- Conjugate symmetry: `⟨y, x⟩_S = conj ⟨x, y⟩_S`. -/
theorem innerS_conj_symm (x y : S → ℂ) : innerS y x = (starRingEnd ℂ) (innerS x y) := by
  simp only [innerS_def]
  rw [map_div₀, map_sum, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, Complex.conj_conj]
  ring

/-- `innerS` is additive in its first argument. -/
theorem innerS_add_left (a b y : S → ℂ) :
    innerS (fun z => a z + b z) y = innerS a y + innerS b y := by
  simp only [innerS_def, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `innerS` is additive in its second argument. -/
theorem innerS_add_right (x a b : S → ℂ) :
    innerS x (fun z => a z + b z) = innerS x a + innerS x b := by
  simp only [innerS_def, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_add]
  ring

/-- `innerS` is linear (not conjugate-linear) in its first argument. -/
theorem innerS_smul_left (c : ℂ) (a y : S → ℂ) :
    innerS (fun z => c * a z) y = c * innerS a y := by
  simp only [innerS_def]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `innerS` is conjugate-linear in its second argument. -/
theorem innerS_smul_right (c : ℂ) (x y : S → ℂ) :
    innerS x (fun z => c * y z) = (starRingEnd ℂ) c * innerS x y := by
  simp only [innerS_def]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul]
  ring

/-- `innerS` is linear in its first argument, for a finite linear combination indexed by `ι`. -/
theorem innerS_sum_left {ι : Type*} [Fintype ι] (c : ι → ℂ) (x : ι → S → ℂ) (y : S → ℂ) :
    innerS (fun z => ∑ i, c i * x i z) y = ∑ i, c i * innerS (x i) y := by
  have hnum : (∑ z : S, (∑ i : ι, c i * x i z) * (starRingEnd ℂ) (y z))
      = ∑ i : ι, c i * ∑ z : S, x i z * (starRingEnd ℂ) (y z) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [innerS_def]
  rw [hnum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

/-- `innerS` is conjugate-linear in its second argument, for a finite linear combination
indexed by `ι`. -/
theorem innerS_sum_right {ι : Type*} [Fintype ι] (c : ι → ℂ) (x : ι → S → ℂ) (y : S → ℂ) :
    innerS y (fun z => ∑ i, c i * x i z) = ∑ i, (starRingEnd ℂ) (c i) * innerS y (x i) := by
  have hconj : ∀ z : S, (starRingEnd ℂ) (∑ i : ι, c i * x i z)
      = ∑ i : ι, (starRingEnd ℂ) (c i) * (starRingEnd ℂ) (x i z) := by
    intro z
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  have hnum : (∑ z : S, y z * (starRingEnd ℂ) (∑ i : ι, c i * x i z))
      = ∑ i : ι, (starRingEnd ℂ) (c i) * ∑ z : S, y z * (starRingEnd ℂ) (x i z) := by
    have hstep1 : (∑ z : S, y z * (starRingEnd ℂ) (∑ i : ι, c i * x i z))
        = ∑ z : S, ∑ i : ι, y z * ((starRingEnd ℂ) (c i) * (starRingEnd ℂ) (x i z)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hconj z, Finset.mul_sum]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [innerS_def]
  rw [hnum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

end InnerHelpers

/-! ## Unique Decoding -/

section UniqueDecoding

variable {ι S : Type*} [Fintype S] {v : ι → S → ℂ} {ε δ : ℝ} {u : S → ℂ} {w i : ι}

/-- The coefficient `c := ⟨u, w⟩_S` in the orthogonal decomposition `u = u' + c • v w` has
`‖c‖ ≤ 1`, since `u` and `v w` are both `‖·‖_S`-unit-bounded. -/
theorem norm_coeff_le_one (hC : EpsOrthogonal v ε) (hu : normS u ≤ 1) :
    ‖innerS u (v w)‖ ≤ 1 := by
  have hcs := norm_innerS_le u (v w)
  rw [hC.1 w, mul_one] at hcs
  exact hcs.trans hu

/-- The purely arithmetic core of the residual-norm bound: from `a ≤ 1`, `0 ≤ a`, and
`1 - δ ≤ c`, `0 ≤ c`, conclude `a ^ 2 - c ^ 2 ≤ 2 * δ` (no lower bound on `δ` is needed). Split on
whether `δ ≥ 1/2`: if so the trivial bound `a ^ 2 - c ^ 2 ≤ 1 ≤ 2δ` suffices (using only `a ≤ 1`,
`0 ≤ c`); otherwise `1 - δ > 0` so `c ≥ 1 - δ ≥ 0` lets us square the inequality directly. -/
theorem sq_diff_le_two_delta {a c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (hc : 1 - δ ≤ c) (hc0 : 0 ≤ c) : a ^ 2 - c ^ 2 ≤ 2 * δ := by
  rcases le_total (1 / 2 : ℝ) δ with h | h
  · nlinarith [sq_nonneg c, mul_nonneg ha0 (sub_nonneg.mpr ha)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : (0:ℝ) ≤ c + (1 - δ)),
      mul_nonneg ha0 (sub_nonneg.mpr ha), sq_nonneg δ]

/-- `‖u - c • v w‖_S ^ 2 = normS u ^ 2 - ‖c‖ ^ 2` where `c = ⟨u, v w⟩_S`, phrased pointwise via
the function `u' z = u z - c * v w z`. -/
theorem normS_sub_coeff_sq (hC : EpsOrthogonal v ε) (u : S → ℂ) (w : ι) :
    normS (fun z => u z - innerS u (v w) * v w z) ^ 2
      = normS u ^ 2 - ‖innerS u (v w)‖ ^ 2 := by
  set c := innerS u (v w) with hc_def
  have hpt : (fun z => u z - c * v w z) = fun z => u z + (-c) * v w z := by
    funext z; ring
  have hexpand : innerS (fun z => u z + (-c) * v w z) (fun z => u z + (-c) * v w z)
      = innerS u u + innerS u (fun z => (-c) * v w z)
        + innerS (fun z => (-c) * v w z) u
        + innerS (fun z => (-c) * v w z) (fun z => (-c) * v w z) := by
    rw [innerS_add_left, innerS_add_right, innerS_add_right]
    ring
  have h1 : innerS u (fun z => (-c) * v w z) = (starRingEnd ℂ) (-c) * innerS u (v w) :=
    innerS_smul_right (-c) u (v w)
  have h2 : innerS (fun z => (-c) * v w z) u = (-c) * innerS (v w) u :=
    innerS_smul_left (-c) (v w) u
  have h3 : innerS (fun z => (-c) * v w z) (fun z => (-c) * v w z)
      = (-c) * (starRingEnd ℂ) (-c) * innerS (v w) (v w) := by
    rw [innerS_smul_left, innerS_smul_right]
    ring
  have hvwu : innerS (v w) u = (starRingEnd ℂ) c := by
    rw [innerS_conj_symm u (v w)]
  have hvwvw : innerS (v w) (v w) = ((1 : ℝ) : ℂ) := by
    rw [innerS_self_eq, hC.1 w]; norm_num
  have hcc : c * (starRingEnd ℂ) c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm]
  have hkey : innerS (fun z => u z + (-c) * v w z) (fun z => u z + (-c) * v w z)
      = innerS u u - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hexpand, h1, h2, h3, hvwu, hvwvw, ← hc_def]
    simp only [Complex.ofReal_one]
    linear_combination -hcc
  rw [hpt]
  have hcast : ((normS (fun z => u z + (-c) * v w z) ^ 2 : ℝ) : ℂ)
      = ((normS u ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← innerS_self_eq, hkey, innerS_self_eq]
    push_cast
    ring
  exact_mod_cast hcast

/-- **Unique Decoding**, the first half of Lemma 2.3 (§2.2): if `‖u‖_S ≤ 1`, `0 ≤ δ` and
`|⟨u, v w⟩_S| ≥ 1 - δ`, then `|⟨u, v i⟩_S| ≤ ε + √(2δ)` for every index `i ≠ w`. -/
theorem epsOrthogonal_uniqueDecoding (hC : EpsOrthogonal v ε) (hu : normS u ≤ 1)
    (hδ : 0 ≤ δ) (hw : 1 - δ ≤ ‖innerS u (v w)‖) (hne : i ≠ w) :
    ‖innerS u (v i)‖ ≤ ε + Real.sqrt (2 * δ) := by
  set c := innerS u (v w) with hc_def
  set u' : S → ℂ := fun z => u z - c * v w z with hu'_def
  have hεnonneg : 0 ≤ ε := (norm_nonneg _).trans (hC.2 i w hne)
  have hu'sq : normS u' ^ 2 = normS u ^ 2 - ‖c‖ ^ 2 :=
    normS_sub_coeff_sq hC u w
  have hc1 : ‖c‖ ≤ 1 := norm_coeff_le_one hC hu
  have harith : normS u' ^ 2 ≤ 2 * δ := by
    rw [hu'sq]
    exact sq_diff_le_two_delta (normS_nonneg u) hu hw (norm_nonneg c)
  have hu'norm : normS u' ≤ Real.sqrt (2 * δ) :=
    (Real.le_sqrt (normS_nonneg u') (by linarith)).mpr harith
  have hdecomp : u = fun z => u' z + c * v w z := by funext z; simp [hu'_def]
  have hsplit : innerS u (v i) = innerS u' (v i) + c * innerS (v w) (v i) := by
    conv_lhs => rw [hdecomp]
    rw [innerS_add_left, innerS_smul_left]
  have hbound1 : ‖innerS u' (v i)‖ ≤ Real.sqrt (2 * δ) := by
    calc ‖innerS u' (v i)‖ ≤ normS u' * normS (v i) := norm_innerS_le u' (v i)
    _ = normS u' := by rw [hC.1 i, mul_one]
    _ ≤ Real.sqrt (2 * δ) := hu'norm
  have hbound2 : ‖c * innerS (v w) (v i)‖ ≤ ε := by
    rw [norm_mul]
    calc ‖c‖ * ‖innerS (v w) (v i)‖ ≤ 1 * ε := by
          gcongr
          exact hC.2 w i (Ne.symm hne)
    _ = ε := by ring
  calc ‖innerS u (v i)‖ = ‖innerS u' (v i) + c * innerS (v w) (v i)‖ := by rw [hsplit]
  _ ≤ ‖innerS u' (v i)‖ + ‖c * innerS (v w) (v i)‖ := norm_add_le _ _
  _ ≤ Real.sqrt (2 * δ) + ε := by gcongr
  _ = ε + Real.sqrt (2 * δ) := by ring

end UniqueDecoding

/-! ## List Decoding -/

section ListDecoding

variable {ι S : Type*} [Fintype S] [Fintype ι] {v : ι → S → ℂ} {ε : ℝ} {u : S → ℂ} {D : ι → ℝ}

/-- The weighted combination `w = ∑ D i • v i` used in the List Decoding argument. -/
private def combo (v : ι → S → ℂ) (D : ι → ℝ) : S → ℂ := fun z => ∑ i, (D i : ℂ) * v i z

theorem innerS_combo_left (v : ι → S → ℂ) (D : ι → ℝ) (y : S → ℂ) :
    innerS (combo v D) y = ∑ i, (D i : ℂ) * innerS (v i) y :=
  innerS_sum_left (fun i => (D i : ℂ)) v y

theorem innerS_combo_right (v : ι → S → ℂ) (D : ι → ℝ) (x : S → ℂ) :
    innerS x (combo v D) = ∑ i, (D i : ℂ) * innerS x (v i) := by
  have h := innerS_sum_right (fun i => (D i : ℂ)) v x
  simp only [Complex.conj_ofReal] at h
  exact h

omit [Fintype ι] in
/-- Termwise bound on the real part of `⟨v i, v j⟩_S`: it is exactly `1` on the diagonal and
at most `ε` off the diagonal. -/
theorem re_innerS_le (hC : EpsOrthogonal v ε) (hε : 0 ≤ ε) (i j : ι) :
    (innerS (v i) (v j)).re ≤ (if i = j then (1 : ℝ) else 0) + ε := by
  classical
  by_cases h : i = j
  · subst h
    rw [innerS_self_eq, hC.1 i]
    simp [hε]
  · have := (Complex.re_le_norm (innerS (v i) (v j))).trans (hC.2 i j h)
    simpa [h] using this

/-- The double-sum bound underlying `normS (combo v D) ^ 2 ≤ ∑ D i ^ 2 + ε`. -/
theorem sum_D_mul_D_re_innerS_le (hC : EpsOrthogonal v ε) (hε : 0 ≤ ε) (D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1) :
    ∑ i, ∑ j, D i * D j * (innerS (v i) (v j)).re ≤ (∑ i, D i ^ 2) + ε := by
  have hstep : ∑ i, ∑ j, D i * D j * (innerS (v i) (v j)).re
      ≤ ∑ i, ∑ j, D i * D j * ((if i = j then (1 : ℝ) else 0) + ε) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (re_innerS_le hC hε i j) (mul_nonneg (hD i) (hD j))
  refine hstep.trans (le_of_eq ?_)
  have hrw : ∀ i, ∑ j, D i * D j * ((if i = j then (1 : ℝ) else 0) + ε)
      = D i ^ 2 + ε * D i * ∑ j, D j := by
    intro i
    have hterm : ∀ j, D i * D j * ((if i = j then (1 : ℝ) else 0) + ε)
        = (if i = j then D i * D j else 0) + ε * D i * D j := by
      intro j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    ring
  simp_rw [hrw, hDsum, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hDsum, mul_one]

/-- `normS (combo v D) ^ 2 ≤ (∑ D i ^ 2) + ε`. -/
theorem normS_combo_sq_le (hC : EpsOrthogonal v ε) (hε : 0 ≤ ε) (D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1) :
    normS (combo v D) ^ 2 ≤ (∑ i, D i ^ 2) + ε := by
  have h1 : normS (combo v D) ^ 2 = (innerS (combo v D) (combo v D)).re := by
    rw [innerS_self_eq, Complex.ofReal_re]
  rw [h1, innerS_combo_left]
  have h2 : (∑ i, (D i : ℂ) * innerS (v i) (combo v D)).re
      = ∑ i, D i * (innerS (v i) (combo v D)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.mul_re]
      simp
  rw [h2]
  have h3 : ∀ i, (innerS (v i) (combo v D)).re = ∑ j, D j * (innerS (v i) (v j)).re := by
    intro i
    rw [innerS_combo_right, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_re]
    simp
  simp_rw [h3, Finset.mul_sum]
  have := sum_D_mul_D_re_innerS_le hC hε D hD hDsum
  simpa [mul_assoc] using this

/-- **List Decoding**, the second half of Lemma 2.3 (§2.2), sharp `‖D‖²` form:
for any distribution `D` on the code, `|∑ D i · ⟨v i, u⟩_S| ≤ √(‖D‖² + ε)`. -/
theorem epsOrthogonal_listDecoding (hC : EpsOrthogonal v ε) (hε : 0 ≤ ε) (hu : normS u ≤ 1)
    (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1) :
    ‖∑ i, (D i : ℂ) * innerS (v i) u‖ ≤ Real.sqrt ((∑ i, D i ^ 2) + ε) := by
  have heq : ∑ i, (D i : ℂ) * innerS (v i) u = innerS (combo v D) u := by
    rw [innerS_combo_left]
  rw [heq]
  have hcs : ‖innerS (combo v D) u‖ ≤ normS (combo v D) := by
    calc ‖innerS (combo v D) u‖ ≤ normS (combo v D) * normS u := norm_innerS_le _ _
    _ ≤ normS (combo v D) * 1 := by gcongr; exact normS_nonneg _
    _ = normS (combo v D) := mul_one _
  refine hcs.trans ?_
  have hsq := normS_combo_sq_le hC hε D hD hDsum
  have hnn : 0 ≤ (∑ i, D i ^ 2) + ε := by positivity
  exact (Real.le_sqrt (normS_nonneg _) hnn).mpr hsq

/-- The paper's weaker `√(‖D‖_∞ + ε)` corollary of List Decoding (§2.2): given a
uniform bound `D i ≤ M` on the distribution, `|∑ D i · ⟨v i, u⟩_S| ≤ √(M + ε)`. -/
theorem epsOrthogonal_listDecoding_sup (hC : EpsOrthogonal v ε) (hε : 0 ≤ ε) (hu : normS u ≤ 1)
    (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (hDsum : ∑ i, D i = 1) {M : ℝ} (hM : ∀ i, D i ≤ M) :
    ‖∑ i, (D i : ℂ) * innerS (v i) u‖ ≤ Real.sqrt (M + ε) := by
  refine (epsOrthogonal_listDecoding hC hε hu D hD hDsum).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have : ∑ i, D i ^ 2 ≤ M * ∑ i, D i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hM i) (hD i)
  rw [hDsum, mul_one] at this
  linarith

end ListDecoding

end

end
end PCP.BSVW03
