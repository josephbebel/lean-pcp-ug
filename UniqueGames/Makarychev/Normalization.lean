import UniqueGames.Makarychev.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Chlamtac–Makarychev–Makarychev normalization

Reference: arXiv:0903.0367, Lemma 2.1, quoted there from Chlamtac–Makarychev–Makarychev,
*Unique games on expanding constraint graphs are easy* (FOCS 2006).

Given a feasible point `{uᵢ}` of the vector relaxation, the construction sends nonzero vectors
to unit vectors and zero vectors to zero. The resulting vectors `{ũᵢ}` satisfy

* `⟪ũᵢ, ṽ_j⟫ = ⟪uᵢ, v_j⟫ / max(‖uᵢ‖², ‖v_j‖²)`,
* `ũᵢ ⊥ ũ_j` for `i ≠ j`,
* `ℓ₂²` triangle inequalities across the whole instance,
* `‖ṽ_j − ũᵢ‖² ≤ 2‖v_j − uᵢ‖² / max(‖uᵢ‖², ‖v_j‖²)`.

## The construction

Write `α = ‖uᵢ‖²`. Put

`ũᵢ = α⁻¹ · (1_{(0,α]} ⊗ uᵢ) ∈ L²(ℝ; H)`,

the `H`-valued function on the line that is `α⁻¹ uᵢ` on `(0, α]` and `0` elsewhere. Then

`⟪ũᵢ, ṽ_j⟫ = (αβ)⁻¹ · |(0,α] ∩ (0,β]| · ⟪uᵢ, v_j⟫ = (αβ)⁻¹ · min(α,β) · ⟪uᵢ, v_j⟫`

and `min(α,β)/(αβ) = 1/max(α,β)`, which is property 2; taking `i = j`, `u = v` gives property 3.
Properties 1 and 5 are then pure arithmetic in the numbers `⟪uᵢ, v_j⟫` and `‖uᵢ‖²`, and that is
where the two extra SDP constraints (`SDPFeasible`) enter.

## What the target space is

The normalized vectors live in `L²(ℝ; H)`, **not** in `H`. They have to: with `|Lab| = 1` every
`‖uᵢ‖` is `1`, so property 2 forces `ũ = u`, and property 1 then asserts an `ℓ₂²` triangle
inequality that three unit vectors of `H` need not satisfy; see
`UniqueGames.Makarychev.Counterexample.no_normalization_Ltri`.
-/

namespace UniqueGames.Makarychev

open SDP MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## The arithmetic core of properties 1 and 5

Everything about the normalization that is not the construction itself reduces to inequalities
between the numbers `⟪uᵢ, v_j⟫` and the squared norms. They are isolated here, split according to
which of the three squared norms is largest. -/

/-- Clearing denominators in `a/p + b/q ≤ 1 + c/r`. -/
theorem div_add_div_le_one_add_div {a b c p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : a * q * r + b * p * r ≤ p * q * r + c * p * q) : a / p + b / q ≤ 1 + c / r := by
  rw [← sub_nonneg]
  have hkey : 1 + c / r - (a / p + b / q)
      = (p * q * r + c * p * q - (a * q * r + b * p * r)) / (p * q * r) := by
    field_simp
  rw [hkey]
  exact div_nonneg (by linarith) (by positivity)

/-- Normalized triangle inequality, middle vertex heaviest.  Here everything is divided by `β`
and the claim is `(A+B)/β ≤ 1 + C/β ≤ 1 + C/max(α,γ)`. -/
theorem cmm_triangle_arith_mid {α β γ A B C : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hγβ : γ ≤ β)
    (hC0 : 0 ≤ C) (htri : A + B ≤ β + C) :
    A / max α β + B / max β γ ≤ 1 + C / max α γ := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hM : 0 < max α γ := lt_max_of_lt_left hα
  have hMle : max α γ ≤ β := max_le hαβ hγβ
  rw [max_eq_right hαβ, max_eq_left hγβ]
  refine div_add_div_le_one_add_div hβ hβ hM ?_
  nlinarith [mul_nonneg hC0 (sub_nonneg.2 hMle), mul_pos hβ hM]

/-- Normalized triangle inequality, first vertex heaviest. -/
theorem cmm_triangle_arith_left {α β γ A B C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α)
    (hγα : γ ≤ α) (hBβ : B ≤ β) (htri : A + B ≤ β + C) :
    A / max α β + B / max β γ ≤ 1 + C / max α γ := by
  have hm : 0 < max β γ := lt_max_of_lt_left hβ
  have hmα : max β γ ≤ α := max_le hβα hγα
  have hβm : β ≤ max β γ := le_max_left _ _
  rw [max_eq_left hβα, max_eq_left hγα]
  refine div_add_div_le_one_add_div hα hm hα ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hBβ) (sub_nonneg.2 hmα),
    mul_nonneg (sub_nonneg.2 hβm) hα.le,
    mul_nonneg (sub_nonneg.2 htri) hm.le, hα.le, mul_pos hα hm]

/-- Normalized triangle inequality, last vertex heaviest.  Mirror image of
`cmm_triangle_arith_left` under `(A, α) ↔ (B, γ)`. -/
theorem cmm_triangle_arith_right {α β γ A B C : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβγ : β ≤ γ)
    (hαγ : α ≤ γ) (hAβ : A ≤ β) (htri : A + B ≤ β + C) :
    A / max α β + B / max β γ ≤ 1 + C / max α γ := by
  have hm : 0 < max α β := lt_max_of_lt_left hα
  have hmγ : max α β ≤ γ := max_le hαγ hβγ
  have hβm : β ≤ max α β := le_max_right _ _
  rw [max_eq_right hβγ, max_eq_right hαγ]
  refine div_add_div_le_one_add_div hm hγ hγ ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hAβ) (sub_nonneg.2 hmγ),
    mul_nonneg (sub_nonneg.2 hβm) hγ.le,
    mul_nonneg (sub_nonneg.2 htri) hm.le, hγ.le, mul_pos hm hγ]

/-- **Lemma 2.1(1), in numbers.** If the SDP triangle inequality `A + B ≤ β + C` holds and the
inner products do not exceed the squared norms, then the *normalized* inner products
`A/max(α,β)`, `B/max(β,γ)`, `C/max(α,γ)` (the cosines of the normalized vectors)
satisfy the `ℓ₂²` triangle inequality in the form `cos + cos ≤ 1 + cos`. -/
theorem cmm_triangle_arith {α β γ A B C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hC0 : 0 ≤ C) (hAβ : A ≤ β) (hBβ : B ≤ β) (htri : A + B ≤ β + C) :
    A / max α β + B / max β γ ≤ 1 + C / max α γ := by
  rcases le_total α β with hab | hab
  · rcases le_total γ β with hcb | hcb
    · exact cmm_triangle_arith_mid hα hab hcb hC0 htri
    · exact cmm_triangle_arith_right hα hγ hcb (hab.trans hcb) hAβ htri
  · rcases le_total γ α with hca | hca
    · exact cmm_triangle_arith_left hα hβ hab hca hBβ htri
    · exact cmm_triangle_arith_right hα hγ (hab.trans hca) hca hAβ htri

/-! ## The construction in `L²(ℝ; H)` -/

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert space the normalization is built in: square-integrable `H`-valued functions on
the line. -/
abbrev CMMSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Type _ :=
  MeasureTheory.Lp H 2 (volume : Measure ℝ)

/-- `bar c α = 1_{(0,α]} · c`, the `H`-valued step function of height `c` and width `α`. -/
def bar (c : H) (α : ℝ) : CMMSpace H :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) measure_Ioc_lt_top.ne c

/-- The overlap of two steps is the measure of the intersection of their supports. -/
theorem inner_bar_bar (c d : H) (α β : ℝ) :
    ⟪bar c α, bar d β⟫_ℝ
      = (volume.real (Set.Ioc (0 : ℝ) α ∩ Set.Ioc (0 : ℝ) β)) * ⟪c, d⟫_ℝ := by
  unfold bar
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
    ((indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := β)) (hμs := measure_Ioc_lt_top.ne)
        (c := d)).mono (fun x hx _ => by rw [hx]))]
  have hind : ∀ x : ℝ, ⟪c, (Set.Ioc (0 : ℝ) β).indicator (fun _ => d) x⟫_ℝ
      = (Set.Ioc (0 : ℝ) β).indicator (fun _ => ⟪c, d⟫_ℝ) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) β <;> simp [hx]
  simp only [hind]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
    smul_eq_mul]

/-- Two steps of widths `α, β ≥ 0` overlap in a set of measure `min α β`. -/
theorem volume_real_Ioc_inter {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    volume.real (Set.Ioc (0 : ℝ) α ∩ Set.Ioc (0 : ℝ) β) = min α β := by
  rw [Set.Ioc_inter_Ioc, max_self, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min hα hβ)]

/-- The overlap of two steps of widths `α, β ≥ 0`. -/
theorem inner_bar_bar' (c d : H) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ⟪bar c α, bar d β⟫_ℝ = min α β * ⟪c, d⟫_ℝ := by
  rw [inner_bar_bar, volume_real_Ioc_inter hα hβ]

/-- **The normalized vector of Lemma 2.1**: `ũᵢ = ‖uᵢ‖⁻² · 1_{(0,‖uᵢ‖²]} · uᵢ`. -/
def cmmVec (L : VectorLabeling V Lab H) (u : V) (i : Lab) : CMMSpace H :=
  (‖L.vec u i‖ ^ 2)⁻¹ • bar (L.vec u i) (‖L.vec u i‖ ^ 2)

/-- A vanishing vector normalizes to `0`: the step it defines has width `0`, hence is the zero
function. This is the convention with which Lemma 2.1 extends to the zero vectors, which the
paper's property 3 excludes. -/
theorem cmmVec_eq_zero (L : VectorLabeling V Lab H) {u : V} {i : Lab} (h : L.vec u i = 0) :
    cmmVec L u i = 0 := by
  unfold cmmVec
  rw [h]
  simp

/-- **Lemma 2.1(2)**: the normalized inner products. Holds at every pair, including the ones
where a vector of the original solution vanishes: there both sides are `0`. -/
theorem inner_cmmVec (L : VectorLabeling V Lab H) (u v : V) (i j : Lab) :
    ⟪cmmVec L u i, cmmVec L v j⟫_ℝ
      = ⟪L.vec u i, L.vec v j⟫_ℝ / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := by
  by_cases hu0 : L.vec u i = 0
  · rw [cmmVec_eq_zero L hu0, inner_zero_left, hu0, inner_zero_left, zero_div]
  by_cases hv0 : L.vec v j = 0
  · rw [cmmVec_eq_zero L hv0, inner_zero_right, hv0, inner_zero_right, zero_div]
  have hα : (0 : ℝ) < ‖L.vec u i‖ ^ 2 := by
    have := norm_pos_iff.mpr hu0; positivity
  have hβ : (0 : ℝ) < ‖L.vec v j‖ ^ 2 := by
    have := norm_pos_iff.mpr hv0; positivity
  unfold cmmVec
  rw [real_inner_smul_left, real_inner_smul_right, inner_bar_bar' _ _ hα.le hβ.le]
  -- `min α β / (α β) = 1 / max α β`
  have hmm : min (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) * max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)
      = ‖L.vec u i‖ ^ 2 * ‖L.vec v j‖ ^ 2 := min_mul_max _ _
  have hMpos : (0 : ℝ) < max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := lt_max_of_lt_left hα
  have hmin : min (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)
      = ‖L.vec u i‖ ^ 2 * ‖L.vec v j‖ ^ 2 / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := by
    rw [eq_div_iff hMpos.ne']
    exact hmm
  have hu : ‖L.vec u i‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hv : ‖L.vec v j‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  rw [hmin]
  field_simp

/-- **Lemma 2.1(3)**, exactly as the paper states it: a **non-zero** vector normalizes to a unit
vector. This is property 2 at `u = v, i = j`. -/
theorem norm_cmmVec_of_ne (L : VectorLabeling V Lab H) {u : V} {i : Lab} (h0 : L.vec u i ≠ 0) :
    ‖cmmVec L u i‖ = 1 := by
  have hα : (0 : ℝ) < ‖L.vec u i‖ ^ 2 := by
    have := norm_pos_iff.mpr h0; positivity
  have h := inner_cmmVec L u u i i
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, max_self] at h
  have h1 : ‖cmmVec L u i‖ ^ 2 = 1 := by
    rw [h, div_self hα.ne']
  nlinarith [norm_nonneg (cmmVec L u i), h1]

/-- Lemma 2.1(3) in the dichotomy form `NormalizedLabeling.unit` asks for. -/
theorem cmmVec_unit (L : VectorLabeling V Lab H) (u : V) (i : Lab) :
    ‖cmmVec L u i‖ = 1 ∨ cmmVec L u i = 0 := by
  by_cases h : L.vec u i = 0
  · exact Or.inr (cmmVec_eq_zero L h)
  · exact Or.inl (norm_cmmVec_of_ne L h)

/-- **Lemma 2.1(4)**: distinct labels at a vertex stay orthogonal. -/
theorem inner_cmmVec_orthogonal (L : VectorLabeling V Lab H)
    (u : V) (i j : Lab) (hij : i ≠ j) : ⟪cmmVec L u i, cmmVec L u j⟫_ℝ = 0 := by
  rw [inner_cmmVec L, L.orthogonal u i j hij, zero_div]

/-- Normalized inner products never exceed `1`: they are `⟪uᵢ, v_j⟫/max(α,β)` with
`⟪uᵢ, v_j⟫ ≤ min(α,β)`.  (At a vanishing vector both sides are `0`.) -/
theorem inner_cmmVec_le_one (L : VectorLabeling V Lab H) (hfeas : SDPFeasible L)
    (u v : V) (i j : Lab) : ⟪cmmVec L u i, cmmVec L v j⟫_ℝ ≤ 1 := by
  rw [inner_cmmVec L]
  have hM : (0 : ℝ) ≤ max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) :=
    le_max_of_le_left (by positivity)
  rcases eq_or_lt_of_le hM with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]
    exact le_trans (hfeas.inner_le_normSq u v i j) (le_max_right _ _)

/-- Normalized inner products are nonnegative, from the SDP's constraint `⟪uᵢ, v_j⟫ ≥ 0`. -/
theorem inner_cmmVec_nonneg (L : VectorLabeling V Lab H) (u v : V) (i j : Lab) :
    0 ≤ ⟪cmmVec L u i, cmmVec L v j⟫_ℝ := by
  rw [inner_cmmVec L]
  exact div_nonneg (L.nonneg u v i j) (le_max_of_le_left (by positivity))

/-- Squared distances between two **non-zero** normalized vectors, in terms of the normalized
inner products. -/
theorem norm_sub_cmmVec_sq (L : VectorLabeling V Lab H) {u v : V} {i j : Lab}
    (hu : L.vec u i ≠ 0) (hv : L.vec v j ≠ 0) :
    ‖cmmVec L u i - cmmVec L v j‖ ^ 2
      = 2 - 2 * (⟪L.vec u i, L.vec v j⟫_ℝ / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)) := by
  rw [norm_sub_sq_eq, norm_cmmVec_of_ne L hu, norm_cmmVec_of_ne L hv, inner_cmmVec L]
  norm_num

/-- **Lemma 2.1(1) where the middle vector vanishes.** Then `ṽ_p = 0` and the claim is just
`‖ũᵢ − w̃_q‖² ≤ ‖ũᵢ‖² + ‖w̃_q‖²`, i.e. `⟪ũᵢ, w̃_q⟫ ≥ 0`. -/
theorem cmmVec_triangle_mid_zero (L : VectorLabeling V Lab H) {u w v : V} {i q p : Lab}
    (hv : L.vec v p = 0) :
    ‖cmmVec L u i - cmmVec L w q‖ ^ 2 ≤
      ‖cmmVec L u i - cmmVec L v p‖ ^ 2 + ‖cmmVec L v p - cmmVec L w q‖ ^ 2 := by
  rw [cmmVec_eq_zero L hv]
  simp only [sub_zero, zero_sub, norm_neg]
  rw [norm_sub_sq_eq]
  have := inner_cmmVec_nonneg L u w i q
  linarith

/-- **Lemma 2.1(1) where an outer vector vanishes.** Then the claim reduces to
`⟪ṽ_p, w̃_q⟫ ≤ 1`, which is `inner_cmmVec_le_one`. -/
theorem cmmVec_triangle_left_zero (L : VectorLabeling V Lab H) (hfeas : SDPFeasible L)
    {u w v : V} {i q p : Lab} (hu : L.vec u i = 0) (hv : L.vec v p ≠ 0) :
    ‖cmmVec L u i - cmmVec L w q‖ ^ 2 ≤
      ‖cmmVec L u i - cmmVec L v p‖ ^ 2 + ‖cmmVec L v p - cmmVec L w q‖ ^ 2 := by
  rw [cmmVec_eq_zero L hu]
  simp only [zero_sub, norm_neg]
  rw [norm_sub_sq_eq (cmmVec L v p) (cmmVec L w q), norm_cmmVec_of_ne L hv]
  have := inner_cmmVec_le_one L hfeas v w p q
  nlinarith

/-- **Lemma 2.1(1)**: the `ℓ₂²` triangle inequalities. Where all three vectors are non-zero
this uses the SDP's own triangle inequality, constraint (3), through `cmm_triangle_arith`; the
cases where a vector vanishes are the lemmas above. -/
theorem cmmVec_triangle (L : VectorLabeling V Lab H)
    (hfeas : SDPFeasible L) (u v w : V) (i p q : Lab) :
    ‖cmmVec L u i - cmmVec L w q‖ ^ 2 ≤
      ‖cmmVec L u i - cmmVec L v p‖ ^ 2 + ‖cmmVec L v p - cmmVec L w q‖ ^ 2 := by
  by_cases hv0 : L.vec v p = 0
  · exact cmmVec_triangle_mid_zero L hv0
  by_cases hu0 : L.vec u i = 0
  · exact cmmVec_triangle_left_zero L hfeas hu0 hv0
  by_cases hw0 : L.vec w q = 0
  · -- mirror image of `cmmVec_triangle_left_zero`, with the roles of `u` and `w` exchanged
    rw [cmmVec_eq_zero L hw0]
    simp only [sub_zero]
    rw [norm_sub_sq_eq (cmmVec L u i) (cmmVec L v p), norm_cmmVec_of_ne L hv0]
    have := inner_cmmVec_le_one L hfeas u v i p
    nlinarith
  rw [norm_sub_cmmVec_sq L hu0 hw0, norm_sub_cmmVec_sq L hu0 hv0,
    norm_sub_cmmVec_sq L hv0 hw0]
  have hα : (0 : ℝ) < ‖L.vec u i‖ ^ 2 := by
    have := norm_pos_iff.mpr hu0; positivity
  have hβ : (0 : ℝ) < ‖L.vec v p‖ ^ 2 := by
    have := norm_pos_iff.mpr hv0; positivity
  have hγ : (0 : ℝ) < ‖L.vec w q‖ ^ 2 := by
    have := norm_pos_iff.mpr hw0; positivity
  have hC0 : 0 ≤ ⟪L.vec u i, L.vec w q⟫_ℝ := L.nonneg u w i q
  have hAβ : ⟪L.vec u i, L.vec v p⟫_ℝ ≤ ‖L.vec v p‖ ^ 2 := hfeas.inner_le_normSq u v i p
  have hBβ : ⟪L.vec v p, L.vec w q⟫_ℝ ≤ ‖L.vec v p‖ ^ 2 := by
    have := hfeas.inner_le_normSq w v q p
    rwa [real_inner_comm] at this
  have htri := hfeas.inner_add_inner_le u v w i p q
  have := cmm_triangle_arith hα hβ hγ hC0 hAβ hBβ (by linarith)
  linarith

/-- **Lemma 2.1(5) where one of the two vectors vanishes.** The normalized distance is then
`1` and the bound is `2`, since `‖v_j − 0‖²/max(0, ‖v_j‖²) = 1`. -/
theorem cmmVec_dist_le_zero (L : VectorLabeling V Lab H) {u v : V} {i j : Lab}
    (hu : L.vec u i = 0) (hv : L.vec v j ≠ 0) :
    ‖cmmVec L v j - cmmVec L u i‖ ^ 2 ≤
      2 * ‖L.vec v j - L.vec u i‖ ^ 2 / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := by
  have hβ : (0 : ℝ) < ‖L.vec v j‖ ^ 2 := by
    have := norm_pos_iff.mpr hv; positivity
  rw [cmmVec_eq_zero L hu, sub_zero, hu, sub_zero, norm_cmmVec_of_ne L hv,
    show ‖(0 : H)‖ ^ 2 = 0 by simp, max_eq_right hβ.le, mul_div_assoc, div_self hβ.ne']
  norm_num

/-- **Lemma 2.1(5)**: squared distances grow by at most the factor `2/max(‖uᵢ‖², ‖v_j‖²)`. Uses
the SDP constraint (5) in the form `⟪uᵢ, v_j⟫ ≤ min(‖uᵢ‖², ‖v_j‖²)`. -/
theorem cmmVec_dist_le (L : VectorLabeling V Lab H)
    (hfeas : SDPFeasible L) (u v : V) (i j : Lab) :
    ‖cmmVec L v j - cmmVec L u i‖ ^ 2 ≤
      2 * ‖L.vec v j - L.vec u i‖ ^ 2 / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := by
  by_cases hu0 : L.vec u i = 0
  · by_cases hv0 : L.vec v j = 0
    · rw [cmmVec_eq_zero L hu0, cmmVec_eq_zero L hv0, hu0, hv0]
      simp
    · exact cmmVec_dist_le_zero L hu0 hv0
  by_cases hv0 : L.vec v j = 0
  · -- mirror image, with `max` and the subtraction the other way round
    have h := cmmVec_dist_le_zero L hv0 hu0
    rwa [max_comm (‖L.vec v j‖ ^ 2) (‖L.vec u i‖ ^ 2),
      show ‖L.vec u i - L.vec v j‖ ^ 2 = ‖L.vec v j - L.vec u i‖ ^ 2 by
        rw [← norm_neg, neg_sub],
      show ‖cmmVec L u i - cmmVec L v j‖ ^ 2 = ‖cmmVec L v j - cmmVec L u i‖ ^ 2 by
        rw [← norm_neg, neg_sub]] at h
  have hα : (0 : ℝ) < ‖L.vec u i‖ ^ 2 := by
    have := norm_pos_iff.mpr hu0; positivity
  have hM : (0 : ℝ) < max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := lt_max_of_lt_left hα
  -- `⟪v_j, uᵢ⟫ ≤ min(‖uᵢ‖², ‖v_j‖²)`, the two halves of constraint (5).
  have h1 : ⟪L.vec v j, L.vec u i⟫_ℝ ≤ ‖L.vec u i‖ ^ 2 := hfeas.inner_le_normSq v u j i
  have h2 : ⟪L.vec v j, L.vec u i⟫_ℝ ≤ ‖L.vec v j‖ ^ 2 := by
    have := hfeas.inner_le_normSq u v i j
    rwa [real_inner_comm] at this
  have hmin : ⟪L.vec v j, L.vec u i⟫_ℝ ≤ min (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := le_min h1 h2
  have hsum : min (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) + max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)
      = ‖L.vec u i‖ ^ 2 + ‖L.vec v j‖ ^ 2 := min_add_max _ _
  rw [norm_sub_cmmVec_sq L hv0 hu0, norm_sub_sq_eq,
    max_comm (‖L.vec v j‖ ^ 2) (‖L.vec u i‖ ^ 2), ← sub_nonneg]
  have hkey : 2 * (‖L.vec v j‖ ^ 2 + ‖L.vec u i‖ ^ 2 - 2 * ⟪L.vec v j, L.vec u i⟫_ℝ) /
        max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) -
      (2 - 2 * (⟪L.vec v j, L.vec u i⟫_ℝ / max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)))
      = 2 * (‖L.vec u i‖ ^ 2 + ‖L.vec v j‖ ^ 2 - ⟪L.vec v j, L.vec u i⟫_ℝ -
          max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2)) /
        max (‖L.vec u i‖ ^ 2) (‖L.vec v j‖ ^ 2) := by
    field_simp
    ring
  rw [hkey]
  apply div_nonneg _ hM.le
  linarith

/-! ## Lemma 2.1 -/

/-- **The normalized labeling produced by the construction**: the vectors `cmmVec L`, which satisfy
properties 1, 3 and 4 of Lemma 2.1 when `L` is SDP-feasible. -/
def cmmLabeling (L : VectorLabeling V Lab H)
    (hfeas : SDPFeasible L) : NormalizedLabeling V Lab (CMMSpace H) where
  vec := cmmVec L
  unit := cmmVec_unit L
  orthogonal := inner_cmmVec_orthogonal L
  triangle := cmmVec_triangle L hfeas

/-- `cmmLabeling L hfeas` is a normalization of `L`: properties 2 and 5 of Lemma 2.1. -/
theorem cmmLabeling_isNormalizationOf (L : VectorLabeling V Lab H)
    (hfeas : SDPFeasible L) : IsNormalizationOf (cmmLabeling L hfeas) L where
  inner_eq := inner_cmmVec L
  dist_le := cmmVec_dist_le L hfeas

end

end UniqueGames.Makarychev
