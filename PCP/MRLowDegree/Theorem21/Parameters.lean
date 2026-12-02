import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.Real.Sqrt
import PCP.MRLowDegree.FourthRoot
import PCP.MRLowDegree.Theorem21.Figure8
import PCP.MRLowDegree.ManifoldLDT.Theorem21Canonical

/-!
# Quantitative MR Theorem 21 parameter normalization

MR Theorem 21 states its field-size hypothesis as a lower bound on the
list-decoding parameter; in the form used here (`mrTheorem21DeltaLowerBound`),

`δ ≥ m (8 (1 / |K|)^(1/8) + 4 (m d / |F|)^(1/4))`.

The finite Lean statements use two more local consequences in the
nontrivial small-error regime:

* the Plotkin/Reed--Muller distance budget `d / |F| ≤ δ^2 / 4`;
* the forbidden `t₀ = 0` sampler loss `1 / |F| ≤ δ`.

This file proves those two consequences from the lower bound, together with their versions
for the paper's coefficient-`1` bound `mrTheorem21DeltaLowerBoundPaper`, the absorption of
the Figure 8 span-degeneracy loss, the canonical heavy Reed--Muller lists, and explicit
field-size floors under which the soundness errors are below `1`.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Codes Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Codes

noncomputable section

/-- The lower bound appearing in MR Theorems 1 and 2 (Moshkovitz–Raz, "Sub-Constant Error
Low Degree Test of Almost Linear Size"): the paper's error is
`ε = 2^7 m ((1 / |H|)^(1/8) + (m d / |F|)^(1/4))`, and here `ε = 2^7 · δ`.

The subfield term is an eighth root, as in the paper.  The two positive coefficients `8`
and `4` are kept (the paper has `1`).  Since for `r(x) ≥ 0` we have `8·r ≥ 1·r` and
`4·r ≥ 1·r`, this `δ` is term-by-term `≥` the paper's
`δ_paper = m·((1/|K|)^(1/8) + (m d/|F|)^(1/4))`; hence the formalized
`ε = 2^7·δ ≥ 2^7·δ_paper = ε_paper`.  Because the soundness conclusion has the shape
`γ − ε ≤ agreement`, a larger `ε` is a weaker (conservative) claim: the formalized theorem
never claims a smaller `ε` than the paper proves.  (With a fourth root in the subfield term,
`ε` would be strictly smaller than the paper's for `|K| > 2^24`, an over-claim.)
See `mrTheorem21DeltaLowerBoundPaper_le` for the inequality. -/
def mrTheorem21DeltaLowerBound
    (K F : Type*) [Fintype K] [Fintype F] (m d : ℕ) : ℝ :=
  (m : ℝ) *
    (8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))))

/-- The paper's exact `δ` (MR Theorems 1 and 2, with `ε = 2^7·δ_paper`):
`δ_paper = m·((1/|K|)^(1/8) + (m d/|F|)^(1/4))`, i.e. coefficient `1` on both
root terms. -/
def mrTheorem21DeltaLowerBoundPaper
    (K F : Type*) [Fintype K] [Fintype F] (m d : ℕ) : ℝ :=
  (m : ℝ) *
    (mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))))

/--
Faithfulness inequality: the formalized `δ` (with coefficients `8`, `4`) is at
least the paper's `δ_paper` (coefficients `1`, `1`).  Both use the same roots:
an eighth root for the `1/|K|` subfield term (MR Theorems 1 and 2, Lemma 9.1) and a fourth
root for the `m d/|F|` degree term.

Consequence: `ε = 2^7·δ ≥ 2^7·δ_paper = ε_paper`, and since the soundness
conclusion is `γ − ε ≤ agreement`, the formalized statement is conservative
(never claims a smaller `ε` than the paper proves). -/
theorem mrTheorem21DeltaLowerBoundPaper_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} :
    mrTheorem21DeltaLowerBoundPaper K F m d ≤
      mrTheorem21DeltaLowerBound K F m d := by
  unfold mrTheorem21DeltaLowerBoundPaper mrTheorem21DeltaLowerBound
  have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hF : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith [hK, hF, hm]

/--
The constant `2^7` in the Plane-vs-Point soundness error `2^7 m (...)` of MR Theorem 1; the
factor `m` is part of `mrTheorem21DeltaLowerBound`.
-/
abbrev mrPlanePointSoundnessConstant : ℝ := 128

/--
The explicit Subspace-vs-Point decoding constant of MR Theorem 2: the SpacePoint theorem
loses `3ε` after the Plane-vs-Point constant `2^7`.
-/
abbrev mrSubspacePointSoundnessConstant : ℝ := 3 * mrPlanePointSoundnessConstant

/--
The quartic field-size budget required by the formal Lemma 6.3/Chebyshev sampler argument.

The printed MR Theorem 21 lower bound controls the ordinary Reed--Muller distance and
zero-`t₀` losses.  The formalized sampler proof additionally needs
`64 * (1 / |K| + 1 / |F|) < ε^4`, where
`ε = 2^7 * mrTheorem21DeltaLowerBound`.
-/
def formalMR21SamplerQuarticFieldBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d : ℕ) : Prop :=
  64 * (1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) <
    (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d) ^ (4 : ℕ)

/--
Conservative threshold for MR Theorem 21: the maximum of the displayed lower bound
`mrTheorem21DeltaLowerBound` and a term that is `0` if the quartic sampler field budget
`formalMR21SamplerQuarticFieldBudget` holds and `2` otherwise.

When the quartic sampler field budget holds, this is just the displayed MR Theorem 21
threshold.  When that budget fails, the threshold is at least `2`, so no
soundness statement with `δ < 2` can use the printed
constants without the sampler side condition.
-/
def formalMR21DeltaLowerBound
    (K F : Type*) [Fintype K] [Fintype F] (m d : ℕ) : ℝ := by
  classical
  exact
    max (mrTheorem21DeltaLowerBound K F m d)
      (if formalMR21SamplerQuarticFieldBudget K F m d then 0 else 2)

/-- The conservative formal threshold always dominates the displayed MR Theorem 21 threshold. -/
theorem mrTheorem21DeltaLowerBound_le_formalMR21DeltaLowerBound
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} :
    mrTheorem21DeltaLowerBound K F m d ≤
      formalMR21DeltaLowerBound K F m d := by
  classical
  unfold formalMR21DeltaLowerBound
  exact le_max_left _ _

/-- Any `δ` above the conservative formal threshold is above the displayed MR Theorem 21
threshold. -/
theorem mrTheorem21DeltaLowerBound_le_of_formalMR21DeltaLowerBound_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} {δ : ℝ}
    (hδ_bound : formalMR21DeltaLowerBound K F m d ≤ δ) :
    mrTheorem21DeltaLowerBound K F m d ≤ δ :=
  (mrTheorem21DeltaLowerBound_le_formalMR21DeltaLowerBound
    (K := K) (F := F) (m := m) (d := d)).trans hδ_bound

/--
In the soundness range `δ < 2`, the conservative formal threshold forces the
quartic sampler field budget.
-/
theorem formalMR21SamplerQuarticFieldBudget_of_formalMR21DeltaLowerBound_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} {δ : ℝ}
    (hδ_lt_two : δ < 2)
    (hδ_bound : formalMR21DeltaLowerBound K F m d ≤ δ) :
    formalMR21SamplerQuarticFieldBudget K F m d := by
  classical
  by_contra hfield
  have htwo_le :
      (2 : ℝ) ≤ formalMR21DeltaLowerBound K F m d := by
    unfold formalMR21DeltaLowerBound
    calc
      (2 : ℝ) =
          (if formalMR21SamplerQuarticFieldBudget K F m d then 0 else 2) := by
            simp [hfield]
      _ ≤
          max (mrTheorem21DeltaLowerBound K F m d)
            (if formalMR21SamplerQuarticFieldBudget K F m d then 0 else 2) :=
            le_max_right _ _
  exact (not_lt_of_ge (htwo_le.trans hδ_bound)) hδ_lt_two

/--
Elementary square-root normalization: `4 sqrt a ≤ δ` is stronger than
`a ≤ δ² / 4`.
-/
theorem le_delta_sq_div_four_of_four_sqrt_le
    {a δ : ℝ} (ha_nonneg : 0 ≤ a) (hδ : 4 * Real.sqrt a ≤ δ) :
    a ≤ δ ^ (2 : ℕ) / 4 := by
  have hleft_nonneg : 0 ≤ 4 * Real.sqrt a := by
    positivity
  have hδ_nonneg : 0 ≤ δ := hleft_nonneg.trans hδ
  have hsquare : (4 * Real.sqrt a) ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) := by
    exact (sq_le_sq₀ hleft_nonneg hδ_nonneg).2 hδ
  rw [mul_pow, Real.sq_sqrt ha_nonneg] at hsquare
  nlinarith

/--
In the nontrivial bounded-error regime, the fourth-root degree term in MR's
lower bound dominates `4 sqrt(d / |F|)`.
-/
theorem four_sqrt_degree_div_card_le_mrTheorem21DeltaLowerBound_of_lt_two
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m)
    (hDelta_lt_two : mrTheorem21DeltaLowerBound K F m d < 2) :
    4 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤
      mrTheorem21DeltaLowerBound K F m d := by
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let u : ℝ := mrFourthRoot ((m : ℝ) * a)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hma_nonneg : 0 ≤ (m : ℝ) * a := by positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mrFourthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = (m : ℝ) * a := by
    dsimp [u]
    exact mrFourthRoot_pow_four hma_nonneg
  have hDelta_lower :
      4 * (m : ℝ) * u ≤ mrTheorem21DeltaLowerBound K F m d := by
    unfold mrTheorem21DeltaLowerBound
    dsimp [u, a]
    have hbase_nonneg :
        0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    nlinarith [hbase_nonneg, hm_one]
  have hu_le_one : u ≤ 1 := by
    have : 4 * (m : ℝ) * u < 2 :=
      lt_of_le_of_lt hDelta_lower hDelta_lt_two
    nlinarith [hm_one, hu_nonneg]
  have hma : a ≤ (m : ℝ) * a := by
    calc
      a = 1 * a := by ring
      _ ≤ (m : ℝ) * a := mul_le_mul_of_nonneg_right hm_one ha_nonneg
  have hsqrt : Real.sqrt a ≤ Real.sqrt ((m : ℝ) * a) :=
    Real.sqrt_le_sqrt hma
  have hsqrt_ma_le : Real.sqrt ((m : ℝ) * a) ≤ (m : ℝ) * u := by
    have hright_nonneg : 0 ≤ (m : ℝ) * u := by positivity
    have hsquare :
        (Real.sqrt ((m : ℝ) * a)) ^ (2 : ℕ) ≤
          ((m : ℝ) * u) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hma_nonneg]
      rw [← hu_pow]
      have hu_sq_le_one : u ^ (2 : ℕ) ≤ 1 := by
        have hraw :
            u ^ (2 : ℕ) ≤ (1 : ℝ) ^ (2 : ℕ) :=
          (sq_le_sq₀ hu_nonneg (by norm_num : 0 ≤ (1 : ℝ))).2 hu_le_one
        norm_num at hraw ⊢
        exact hraw
      have hu_four_le_sq : u ^ (4 : ℕ) ≤ u ^ (2 : ℕ) := by
        calc
          u ^ (4 : ℕ) = u ^ (2 : ℕ) * u ^ (2 : ℕ) := by ring
          _ ≤ 1 * u ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right hu_sq_le_one (sq_nonneg u)
          _ = u ^ (2 : ℕ) := by ring
      have hu_sq_le_m_sq_u_sq : u ^ (2 : ℕ) ≤ ((m : ℝ) * u) ^ (2 : ℕ) := by
        have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
          nlinarith
        calc
          u ^ (2 : ℕ) = 1 * u ^ (2 : ℕ) := by ring
          _ ≤ (m : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right hm_sq (sq_nonneg u)
          _ = ((m : ℝ) * u) ^ (2 : ℕ) := by ring
      exact hu_four_le_sq.trans hu_sq_le_m_sq_u_sq
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hright_nonneg).1 hsquare
  calc
    4 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ))
        = 4 * Real.sqrt a := by rfl
    _ ≤ 4 * Real.sqrt ((m : ℝ) * a) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ ≤ 4 * ((m : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hsqrt_ma_le (by norm_num)
    _ = 4 * (m : ℝ) * u := by ring
    _ ≤ mrTheorem21DeltaLowerBound K F m d := hDelta_lower

/--
MR's displayed lower bound implies the Plotkin field-size budget used by
the finite Reed--Muller heavy-list theorem.
-/
theorem degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hDelta_lt_two : mrTheorem21DeltaLowerBound K F m d < 2)
    (hδ : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 := by
  have ha_nonneg : 0 ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    positivity
  exact le_delta_sq_div_four_of_four_sqrt_le ha_nonneg
    ((four_sqrt_degree_div_card_le_mrTheorem21DeltaLowerBound_of_lt_two
      (K := K) (F := F) (m := m) (d := d) hm hDelta_lt_two).trans hδ)

/--
From the paper's (coefficient-1) lower bound, the fourth-root degree term
is bounded by `δ / m`:
`mrFourthRoot(m·d/|F|) ≤ δ / m`.
-/
theorem mrFourthRoot_degree_le_delta_div_m_of_mrTheorem21DeltaLowerBoundPaper_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hδ : mrTheorem21DeltaLowerBoundPaper K F m d ≤ δ) :
    mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) ≤ δ / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hmul : (m : ℝ) *
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) ≤ δ := by
    refine le_trans ?_ hδ
    unfold mrTheorem21DeltaLowerBoundPaper
    have hF : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith [hK, hF, hm_pos]
  rw [le_div_iff₀ hm_pos]
  linarith [hmul]

/--
Pure arithmetic step: `m·d/|F| ≤ (δ/m)^4` upgrades to `d/|F| ≤ δ²/4`
when `m ≥ 3` and `δ < 2`.  Indeed `d/|F| ≤ δ⁴/m⁵ ≤ δ²/4` because
`4·δ² < 16 ≤ 243 ≤ m⁵`.
-/
theorem degree_div_card_le_delta_sq_div_four_of_md_le_delta_div_m_pow_four
    {a δ : ℝ} {m : ℕ} (hm3 : 3 ≤ m)
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hbound : (m : ℝ) * a ≤ (δ / (m : ℝ)) ^ (4 : ℕ)) :
    a ≤ δ ^ (2 : ℕ) / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3)
  have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  -- `(δ/m)^4 = δ⁴ / m⁴`, so `m·a ≤ δ⁴/m⁴`, i.e. `a ≤ δ⁴/m⁵`.
  have hm4_pos : (0 : ℝ) < (m : ℝ) ^ (4 : ℕ) := by positivity
  have hpow : (δ / (m : ℝ)) ^ (4 : ℕ) = δ ^ (4 : ℕ) / (m : ℝ) ^ (4 : ℕ) := by
    rw [div_pow]
  rw [hpow] at hbound
  -- From `m·a ≤ δ⁴/m⁴`: `a ≤ δ⁴/m⁵`.
  have ha_le : a ≤ δ ^ (4 : ℕ) / (m : ℝ) ^ (5 : ℕ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ (5 : ℕ))]
    have hbound' : (m : ℝ) * a * (m : ℝ) ^ (4 : ℕ) ≤ δ ^ (4 : ℕ) := by
      rw [le_div_iff₀ hm4_pos] at hbound
      linarith [hbound]
    nlinarith [hbound', sq_nonneg ((m : ℝ) ^ (2 : ℕ))]
  -- `δ⁴/m⁵ ≤ δ²/4`: equivalent to `4·δ⁴ ≤ δ²·m⁵`, and since `δ⁴ = δ²·δ²`
  -- it suffices that `4·δ² ≤ m⁵`.
  refine ha_le.trans ?_
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ (5 : ℕ) := by positivity
  have hδ2_pos : 0 < δ ^ (2 : ℕ) := by positivity
  have hδ4 : δ ^ (4 : ℕ) = δ ^ (2 : ℕ) * δ ^ (2 : ℕ) := by ring
  have hδ2_lt : δ ^ (2 : ℕ) < 4 := by nlinarith [hδ_pos, hδ_lt_two]
  have hm5 : (243 : ℝ) ≤ (m : ℝ) ^ (5 : ℕ) := by
    have : (3 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hm3R 5
    norm_num at this ⊢
    linarith
  rw [div_le_div_iff₀ hm5_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hδ4]
  nlinarith [hδ2_pos, hδ2_lt, hm5]

/--
The paper's (coefficient-1) MR lower bound implies the Plotkin field-size
budget `d/|F| ≤ δ²/4` used by the finite Reed--Muller heavy-list theorem,
when `m ≥ 3` and `δ < 2`.
-/
theorem degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBoundPaper_le
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} {δ : ℝ}
    (hm3 : 3 ≤ m) (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ : mrTheorem21DeltaLowerBoundPaper K F m d ≤ δ) :
    (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  have hroot :
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) ≤ δ / (m : ℝ) :=
    mrFourthRoot_degree_le_delta_div_m_of_mrTheorem21DeltaLowerBoundPaper_le
      (K := K) (F := F) (m := m) (d := d) hm hδ
  have hma_nonneg : 0 ≤ (m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) := by positivity
  have hroot_nonneg :
      0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  -- Raise both sides to the 4th power.
  have hbound :
      (m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (δ / (m : ℝ)) ^ (4 : ℕ) := by
    have hpow :
        (mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))) ^ (4 : ℕ) ≤
          (δ / (m : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hroot_nonneg hroot 4
    rwa [mrFourthRoot_pow_four hma_nonneg] at hpow
  exact degree_div_card_le_delta_sq_div_four_of_md_le_delta_div_m_pow_four
    (a := (d : ℝ) / (Fintype.card F : ℝ)) (m := m)
    hm3 hδ_pos hδ_lt_two hbound

/--
For a finite field extension, the large-field `1 / |F|` loss is bounded by
the base-field term in MR's lower bound.
-/
theorem inv_card_extension_le_eight_sqrt_inv_card_base
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] :
    1 / (Fintype.card F : ℝ) ≤
      8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  have hcard_nat : Fintype.card K ≤ Fintype.card F := by
    exact Fintype.card_le_of_injective
      (algebraMap K F) (RingHom.injective (algebraMap K F))
  have hcardK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard : (Fintype.card K : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hcard_nat
  have hinv_le :
      1 / (Fintype.card F : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by
    exact one_div_le_one_div_of_le hcardK_pos hcard
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    have hge : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
    rw [div_le_iff₀ hcardK_pos]
    nlinarith
  have hx_le_sqrt :
      1 / (Fintype.card K : ℝ) ≤
        Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith [hx_le_one, hx_nonneg]
  have hsqrt_le :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) :=
      Real.sqrt_nonneg _
    nlinarith
  exact hinv_le.trans (hx_le_sqrt.trans hsqrt_le)

/--
Coefficient-1 version: for a finite field extension, the
large-field `1 / |F|` loss is bounded by the base-field square-root term in
the paper's lower bound, with no padding constant.
-/
theorem inv_card_extension_le_sqrt_inv_card_base
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] :
    1 / (Fintype.card F : ℝ) ≤
      Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  have hcard_nat : Fintype.card K ≤ Fintype.card F := by
    exact Fintype.card_le_of_injective
      (algebraMap K F) (RingHom.injective (algebraMap K F))
  have hcardK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard : (Fintype.card K : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hcard_nat
  have hinv_le :
      1 / (Fintype.card F : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by
    exact one_div_le_one_div_of_le hcardK_pos hcard
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    have hge : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
    rw [div_le_iff₀ hcardK_pos]
    nlinarith
  have hx_le_sqrt :
      1 / (Fintype.card K : ℝ) ≤
        Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith [hx_le_one, hx_nonneg]
  exact hinv_le.trans hx_le_sqrt

/--
For a finite field extension, the large-field `1 / |F|` loss is bounded by
the base-field eighth-root term in MR's lower bound.
-/
theorem inv_card_extension_le_eight_eighthRoot_inv_card_base
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] :
    1 / (Fintype.card F : ℝ) ≤
      8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have hsqrt := inv_card_extension_le_eight_sqrt_inv_card_base (K := K) (F := F)
  have hcardK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    have hge : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
    rw [div_le_iff₀ hcardK_pos]
    nlinarith
  -- `sqrt x ≤ mrFourthRoot x ≤ mrEighthRoot x` on `[0,1]`.
  have hroot_sqrt :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrFourthRoot (1 / (Fintype.card K : ℝ)) :=
    sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one
  have hroot_eighth :
      mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one
  exact hsqrt.trans
    (mul_le_mul_of_nonneg_left (hroot_sqrt.trans hroot_eighth) (by norm_num))

/--
Coefficient-1 version: for a finite field extension, the
large-field `1 / |F|` loss is bounded by the base-field eighth-root term in
the paper's lower bound, with no padding constant.
-/
theorem inv_card_extension_le_eighthRoot_inv_card_base
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] :
    1 / (Fintype.card F : ℝ) ≤
      mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have hsqrt := inv_card_extension_le_sqrt_inv_card_base (K := K) (F := F)
  have hcardK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    have hge : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
    rw [div_le_iff₀ hcardK_pos]
    nlinarith
  -- `sqrt x ≤ mrFourthRoot x ≤ mrEighthRoot x` on `[0,1]`.
  have hroot_sqrt :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrFourthRoot (1 / (Fintype.card K : ℝ)) :=
    sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one
  have hroot_eighth :
      mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one
  exact hsqrt.trans (hroot_sqrt.trans hroot_eighth)

/--
MR's displayed lower bound also absorbs the loss from the forbidden `t₀ = 0` slice of the
manifold sampler.
-/
theorem inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    {m d : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hδ : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    1 / (Fintype.card F : ℝ) ≤ δ := by
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  let term : ℝ :=
    8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
  have hbase := inv_card_extension_le_eight_eighthRoot_inv_card_base (K := K) (F := F)
  have hto_term :
      8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ term := by
    dsimp [term]
    have hnonneg :
        0 ≤ 4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) := by
      have hroot :
          0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
        mrFourthRoot_nonneg
      nlinarith
    nlinarith
  have hterm_nonneg : 0 ≤ term := by
    dsimp [term]
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hto_scale : term ≤ (m : ℝ) * term := by
    calc
      term = 1 * term := by ring
      _ ≤ (m : ℝ) * term := mul_le_mul_of_nonneg_right hm_one hterm_nonneg
  calc
    1 / (Fintype.card F : ℝ)
        ≤ 8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := hbase
    _ ≤ term := hto_term
    _ ≤ (m : ℝ) * term := hto_scale
    _ = mrTheorem21DeltaLowerBound K F m d := by
        rfl
    _ ≤ δ := hδ

/--
Coefficient-1 version: the paper's lower bound `mrTheorem21DeltaLowerBoundPaper` also
absorbs the loss from the forbidden `t₀ = 0` slice of the manifold sampler (no `8`/`4`
padding).
-/
theorem inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    {m d : ℕ} {δ : ℝ}
    (hm : 0 < m)
    (hδ : mrTheorem21DeltaLowerBoundPaper K F m d ≤ δ) :
    1 / (Fintype.card F : ℝ) ≤ δ := by
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  let term : ℝ :=
    mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
  have hbase := inv_card_extension_le_eighthRoot_inv_card_base (K := K) (F := F)
  have hto_term :
      mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ term := by
    dsimp [term]
    have hnonneg :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hterm_nonneg : 0 ≤ term := by
    dsimp [term]
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hto_scale : term ≤ (m : ℝ) * term := by
    calc
      term = 1 * term := by ring
      _ ≤ (m : ℝ) * term := mul_le_mul_of_nonneg_right hm_one hterm_nonneg
  calc
    1 / (Fintype.card F : ℝ)
        ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := hbase
    _ ≤ term := hto_term
    _ ≤ (m : ℝ) * term := hto_scale
    _ = mrTheorem21DeltaLowerBoundPaper K F m d := by
        rfl
    _ ≤ δ := hδ

/-- The base-field square-root term is dominated by MR's fourth-root lower bound. -/
theorem eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m) :
    8 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
      mrTheorem21DeltaLowerBound K F m d := by
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  let term : ℝ :=
    8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      have hge : (1 : ℝ) ≤ Fintype.card K := by
        exact_mod_cast Nat.succ_le_of_lt hcard_pos_nat
      rw [div_le_iff₀ hcard_pos]
      nlinarith
  -- `sqrt x ≤ mrFourthRoot x ≤ mrEighthRoot x` on `[0,1]`.
  have hsqrt_le_root :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    (sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one)
  have hto_term :
      8 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ term := by
    dsimp [term]
    have hto_root :
        8 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
          8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le_root (by norm_num)
    have hnonneg :
        0 ≤ 4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) := by
      have hroot :
          0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
        mrFourthRoot_nonneg
      nlinarith
    nlinarith [hto_root]
  have hterm_nonneg : 0 ≤ term := by
    dsimp [term]
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hto_scale : term ≤ (m : ℝ) * term := by
    calc
      term = 1 * term := by ring
      _ ≤ (m : ℝ) * term := mul_le_mul_of_nonneg_right hm_one hterm_nonneg
  calc
    8 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ term := hto_term
    _ ≤ (m : ℝ) * term := hto_scale
    _ = mrTheorem21DeltaLowerBound K F m d := by rfl

/-- Paper-tight analogue of `eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound`:
the base-field square-root term (with coefficient `1`, matching the paper) is
dominated by the paper's lower bound `mrTheorem21DeltaLowerBoundPaper`. -/
theorem sqrt_inv_card_base_le_mrTheorem21DeltaLowerBoundPaper
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m) :
    Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
      mrTheorem21DeltaLowerBoundPaper K F m d := by
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  let term : ℝ :=
    mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      have hge : (1 : ℝ) ≤ Fintype.card K := by
        exact_mod_cast Nat.succ_le_of_lt hcard_pos_nat
      rw [div_le_iff₀ hcard_pos]
      nlinarith
  -- `sqrt x ≤ mrFourthRoot x ≤ mrEighthRoot x` on `[0,1]`.
  have hsqrt_le_root :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    (sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one)
  have hto_term :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ term := by
    dsimp [term]
    have hnonneg :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith [hsqrt_le_root]
  have hterm_nonneg : 0 ≤ term := by
    dsimp [term]
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hto_scale : term ≤ (m : ℝ) * term := by
    calc
      term = 1 * term := by ring
      _ ≤ (m : ℝ) * term := mul_le_mul_of_nonneg_right hm_one hterm_nonneg
  calc
    Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ term := hto_term
    _ ≤ (m : ℝ) * term := hto_scale
    _ = mrTheorem21DeltaLowerBoundPaper K F m d := by rfl

/--
Coefficient-`2` sibling of `sqrt_inv_card_base_le_mrTheorem21DeltaLowerBoundPaper`,
needed to pair with `two_div_card_pow_pred_le_two_sqrt_inv_card` (whose own `2`
coefficient is unavoidable, sharp already at `|K| = 2`).  Valid whenever
`m ≥ 2`: the `m`-scaling slack in the paper bound (`term ≤ m * term`) absorbs
the extra factor of `2` for free once `m ≥ 2`.
-/
theorem two_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBoundPaper
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    2 * Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
      mrTheorem21DeltaLowerBoundPaper K F m d := by
  have hm_two : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let term : ℝ :=
    mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    by_cases hcard_zero : Fintype.card K = 0
    · simp [hcard_zero]
    · have hcard_pos_nat : 0 < Fintype.card K := Nat.pos_of_ne_zero hcard_zero
      have hcard_pos : (0 : ℝ) < Fintype.card K := by
        exact_mod_cast hcard_pos_nat
      have hge : (1 : ℝ) ≤ Fintype.card K := by
        exact_mod_cast Nat.succ_le_of_lt hcard_pos_nat
      rw [div_le_iff₀ hcard_pos]
      nlinarith
  have hsqrt_le_root :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    (sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one)
  have hto_term :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ term := by
    dsimp [term]
    have hnonneg :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith [hsqrt_le_root]
  have hterm_nonneg : 0 ≤ term := by
    dsimp [term]
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hto_scale : 2 * term ≤ (m : ℝ) * term :=
    mul_le_mul_of_nonneg_right hm_two hterm_nonneg
  calc
    2 * Real.sqrt (1 / (Fintype.card K : ℝ))
        ≤ 2 * term := mul_le_mul_of_nonneg_left hto_term (by norm_num)
    _ ≤ (m : ℝ) * term := hto_scale
    _ = mrTheorem21DeltaLowerBoundPaper K F m d := by rfl

/--
For `m ≥ 2`, the two-direction degeneracy term is bounded by the
base-field square-root term in MR's lower bound.
-/
theorem two_div_card_pow_pred_le_eight_sqrt_inv_card
    {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m) :
    2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
      8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hpow_ge :
      (Fintype.card K : ℝ) ≤ (Fintype.card K : ℝ) ^ (m - 1) := by
    simpa using pow_le_pow_right₀ hcard_ge_one (by omega : 1 ≤ m - 1)
  have htwo_div :
      2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
        2 / (Fintype.card K : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) hcard_pos hpow_ge
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hcard_pos]
    nlinarith
  have hx_le_sqrt :
      1 / (Fintype.card K : ℝ) ≤
        Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith [hx_le_one, hx_nonneg]
  have htwo :
      2 / (Fintype.card K : ℝ) ≤
        8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    have h2mul :
        2 * (1 / (Fintype.card K : ℝ)) ≤
          2 * Real.sqrt (1 / (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_left hx_le_sqrt (by norm_num)
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) :=
      Real.sqrt_nonneg _
    calc
      2 / (Fintype.card K : ℝ)
          = 2 * (1 / (Fintype.card K : ℝ)) := by ring
      _ ≤ 2 * Real.sqrt (1 / (Fintype.card K : ℝ)) := h2mul
      _ ≤ 8 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by nlinarith
  exact htwo_div.trans htwo

/--
For `m ≥ 2`, the two-direction degeneracy term is bounded by the
base-field square-root term in MR's lower bound, with the tight
coefficient `2` (no extra padding factor of `4`).
-/
theorem two_div_card_pow_pred_le_two_sqrt_inv_card
    {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m) :
    2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
      2 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hpow_ge :
      (Fintype.card K : ℝ) ≤ (Fintype.card K : ℝ) ^ (m - 1) := by
    simpa using pow_le_pow_right₀ hcard_ge_one (by omega : 1 ≤ m - 1)
  have htwo_div :
      2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
        2 / (Fintype.card K : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) hcard_pos hpow_ge
  have hx_nonneg : 0 ≤ 1 / (Fintype.card K : ℝ) := by
    positivity
  have hx_le_one : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hcard_pos]
    nlinarith
  have hx_le_sqrt :
      1 / (Fintype.card K : ℝ) ≤
        Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    rw [Real.le_sqrt hx_nonneg hx_nonneg]
    nlinarith [hx_le_one, hx_nonneg]
  have htwo :
      2 / (Fintype.card K : ℝ) ≤
        2 * Real.sqrt (1 / (Fintype.card K : ℝ)) := by
    have h2mul :
        2 * (1 / (Fintype.card K : ℝ)) ≤
          2 * Real.sqrt (1 / (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_left hx_le_sqrt (by norm_num)
    calc
      2 / (Fintype.card K : ℝ)
          = 2 * (1 / (Fintype.card K : ℝ)) := by ring
      _ ≤ 2 * Real.sqrt (1 / (Fintype.card K : ℝ)) := h2mul
  exact htwo_div.trans htwo

/--
For `m ≥ 3`, the three-vector ambient-span degeneracy term is at most
`1 / |F|`.
-/
theorem card_sq_div_card_pow_le_inv_card_of_three_le
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 3 ≤ m) :
    (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤
      1 / (Fintype.card F : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hpow_ge :
      (Fintype.card F : ℝ) ^ (3 : ℕ) ≤ (Fintype.card F : ℝ) ^ m :=
    pow_le_pow_right₀ hcard_ge_one hm
  have hdiv :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ (3 : ℕ) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow_ge
  have heq :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ (3 : ℕ) =
        1 / (Fintype.card F : ℝ) := by
    field_simp [ne_of_gt hcard_pos]
  exact hdiv.trans_eq heq

/--
The paper-form Figure 8 span-degeneracy loss is `O(δ)` under MR's displayed
Theorem 21 lower bound, in dimensions at least three.
-/
theorem manifoldSpanSurrogatePredBudget_le_three_delta_of_mrTheorem21DeltaLowerBound
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    {m d : ℕ} {δ : ℝ}
    (hm : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    2 / (Fintype.card K : ℝ) ^ (m - 1) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤
      3 * δ := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 3) hm
  have hK :
      2 / (Fintype.card K : ℝ) ^ (m - 1) ≤ δ := by
    exact
      (two_div_card_pow_pred_le_eight_sqrt_inv_card
        (K := K) (m := m) (by omega : 2 ≤ m)).trans
        ((eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound
          (K := K) (F := F) (m := m) (d := d) hm_pos).trans hδ_bound)
  have hF :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤ δ := by
    exact
      (card_sq_div_card_pow_le_inv_card_of_three_le
        (F := F) (m := m) hm).trans
        (inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
          (K := K) (F := F) (m := m) (d := d) hm_pos hδ_bound)
  have hδ_nonneg : 0 ≤ δ := by
    have hleft_nonneg :
        0 ≤ 2 / (Fintype.card K : ℝ) ^ (m - 1) := by
      positivity
    exact hleft_nonneg.trans hK
  nlinarith

/--
Tighter sibling of `manifoldSpanSurrogatePredBudget_le_three_delta_of_mrTheorem21DeltaLowerBound`:
the same padded (coefficient `8`/`4`) displayed MR lower bound already forces
each summand individually below `δ` (see `hK`/`hF` in that proof), so their
sum is below `2 * δ`, not just `3 * δ`.
-/
theorem manifoldSpanSurrogatePredBudget_le_two_delta_of_mrTheorem21DeltaLowerBound
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    {m d : ℕ} {δ : ℝ}
    (hm : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    2 / (Fintype.card K : ℝ) ^ (m - 1) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤
      2 * δ := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 3) hm
  have hK :
      2 / (Fintype.card K : ℝ) ^ (m - 1) ≤ δ := by
    exact
      (two_div_card_pow_pred_le_eight_sqrt_inv_card
        (K := K) (m := m) (by omega : 2 ≤ m)).trans
        ((eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound
          (K := K) (F := F) (m := m) (d := d) hm_pos).trans hδ_bound)
  have hF :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤ δ := by
    exact
      (card_sq_div_card_pow_le_inv_card_of_three_le
        (F := F) (m := m) hm).trans
        (inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
          (K := K) (F := F) (m := m) (d := d) hm_pos hδ_bound)
  linarith

/--
Paper-tight sibling of `manifoldSpanSurrogatePredBudget_le_two_delta_of_mrTheorem21DeltaLowerBound`:
the same `≤ 2 * δ` conclusion, but from the paper-tight
`mrTheorem21DeltaLowerBoundPaper` (coefficient `1`/`1`, no `8`/`4` padding).
-/
theorem manifoldSpanSurrogatePredBudget_le_two_delta_of_mrTheorem21DeltaLowerBoundPaper
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    {m d : ℕ} {δ : ℝ}
    (hm : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d ≤ δ) :
    2 / (Fintype.card K : ℝ) ^ (m - 1) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤
      2 * δ := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 3) hm
  have hK :
      2 / (Fintype.card K : ℝ) ^ (m - 1) ≤ δ := by
    exact
      (two_div_card_pow_pred_le_two_sqrt_inv_card
        (K := K) (m := m) (by omega : 2 ≤ m)).trans
        ((two_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBoundPaper
          (K := K) (F := F) (m := m) (d := d) (by omega : 2 ≤ m)).trans hδ_bound)
  have hF :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤ δ := by
    exact
      (card_sq_div_card_pow_le_inv_card_of_three_le
        (F := F) (m := m) hm).trans
        (inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le
          (K := K) (F := F) (m := m) (d := d) hm_pos hδ_bound)
  linarith

/--
Figure 8 reduction with the MR span-degeneracy term absorbed into the
displayed lower bound `mrTheorem21DeltaLowerBound ≤ δ`, at cost `3 * δ`.
-/
theorem figure8_bound_of_randomized_theorem21_and_mrTheorem21Parameters
    {K F Choice : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq K]
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {m d : ℕ} (hm : 3 ≤ m)
    {figureScore theoremBound δ : ℝ}
    (hcomparison :
      figureScore -
          eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
        Probability.avg detScore)
    (htheorem21 : ∀ c : Choice, detScore c ≤ theoremBound)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    figureScore ≤ theoremBound + 3 * δ := by
  have hfig :=
    figure8_bound_of_randomized_theorem21_and_manifoldSpanSurrogate_pred
      (K := K) (F := F) (Choice := Choice)
      detScore (m := m) (lt_of_lt_of_le (by norm_num : 0 < 3) hm)
      hcomparison htheorem21
  have hspan :=
    manifoldSpanSurrogatePredBudget_le_three_delta_of_mrTheorem21DeltaLowerBound
      (K := K) (F := F) (m := m) (d := d) hm hδ_bound
  linarith

/--
The canonical heavy Reed--Muller list under the MR Theorem 21 displayed
parameter bound.
-/
def mrTheorem21CanonicalHeavyList
    {K F : Type*} [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (B : ManifoldAmbient F m → F) {δ τ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    LowDegreeHeavyList (K := F) (n := m) B d τ :=
  lowDegreeHeavyListOfDegreeLtCard (K := F) (n := m) (d := d) B τ
    (degree_div_card_lt_one_of_le_delta_sq_div_four
      (F := F) (d := d) hδ_pos hδ_lt_two
      (degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d) hm
        (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound))

/--
The canonical heavy Reed--Muller list under the paper's (coefficient-1)
MR Theorem 21 parameter bound `mrTheorem21DeltaLowerBoundPaper`.

The list construction is identical to `mrTheorem21CanonicalHeavyList`; only the
threshold used to discharge the Plotkin `degree/|F| < 1` precondition
differs (the paper's coefficient-1 bound, requiring `3 ≤ m`).
-/
def mrTheorem21CanonicalHeavyListPaper
    {K F : Type*} [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (B : ManifoldAmbient F m → F) {δ τ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm3 : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d ≤ δ) :
    LowDegreeHeavyList (K := F) (n := m) B d τ :=
  lowDegreeHeavyListOfDegreeLtCard (K := F) (n := m) (d := d) B τ
    (degree_div_card_lt_one_of_le_delta_sq_div_four
      (F := F) (d := d) hδ_pos hδ_lt_two
      (degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBoundPaper_le
        (K := K) (F := F) (m := m) (d := d) hm3 hδ_pos hδ_lt_two hδ_bound))

/-- The candidate subtype of the canonical MR heavy list is finite. -/
instance instFintypeMrTheorem21CanonicalHeavyListCandidates
    {K F : Type*} [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (B : ManifoldAmbient F m → F) {δ τ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ) :
    Fintype (mrTheorem21CanonicalHeavyList
      (K := K) (F := F) (m := m) (d := d) (δ := δ) (τ := τ) B
      hδ_pos hδ_lt_two hm hδ_bound).candidates := by
  classical
  infer_instance

/--
MR Theorem 21 finite list-decoding certificate under the displayed lower bound
`mrTheorem21DeltaLowerBound ≤ δ`.

The input `E` is the Raz--Safra/MR extraction statement for the nonzero manifold sampler.
The finite Reed--Muller list construction, the Plotkin size bound, and the `t₀ = 0` sampler
loss are derived from the displayed MR lower bound on `δ`.
-/
def manifoldLDTTheorem21CertificateOfNonzeroExtractionCanonicalMRBound
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F]
    {m d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (fun R => manifoldLDTAccepts B A R ∧ R.1 ≠ 0) d τ)
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalHeavyList
          (K := K) (F := F) (m := m) (d := d) (δ := δ) (τ := τ) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F :=
  manifoldLDTTheorem21CertificateOfNonzeroExtractionPlotkinDelta
    (E := E)
    (H := mrTheorem21CanonicalHeavyList
      (K := K) (F := F) (m := m) (d := d) (δ := δ) (τ := τ) B
      hδ_pos hδ_lt_two hm hδ_bound)
    hδ_pos hε_pos hε_budget hδ_le_tau
    (degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d) hm
      (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound)
    (inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d) hm hδ_bound)

/--
Self-threshold version of `manifoldLDTTheorem21CertificateOfNonzeroExtractionCanonicalMRBound`.

This specializes it to the natural choices `τ = δ` and `ε = C * δ`, so the only substantive
input is the Raz--Safra/MR extraction statement at threshold `δ` for the nonzero manifold
sampler.
-/
def manifoldLDTTheorem21CertificateOfNonzeroExtractionCanonicalMRBoundSelfThreshold
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F]
    {m d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (fun R => manifoldLDTAccepts B A R ∧ R.1 ≠ 0) d δ)
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d ≤ δ)
    (hC_pos : 0 < C) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalHeavyList
          (K := K) (F := F) (m := m) (d := d) (δ := δ) (τ := δ) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F :=
  manifoldLDTTheorem21CertificateOfNonzeroExtractionCanonicalMRBound
    (K := K) (F := F) (m := m) (d := d) (B := B) (A := A)
    (δ := δ) (C := C) (ε := C * δ) (τ := δ)
    E hδ_pos hδ_lt_two hm hδ_bound
    (mul_pos hC_pos hδ_pos) le_rfl le_rfl

/-!
## Non-vacuity floors

The displayed soundness error `ε = mrPlanePointSoundnessConstant · Δ = 2⁷·Δ`
(`Δ = mrTheorem21DeltaLowerBound`) is only a meaningful bound when `ε < 1`;
the paper's Theorem 1/2 soundness statement `γ − ε ≤ agreement` is informative
exactly in that regime.  Since
`Δ = m·(8·(1/|K|)^(1/8) + 4·(m·d/|F|)^(1/4))` carries an overall factor of `m`,
no `m`-independent field floor can force `ε < 1`; the floors below are
`m`- (and `d`-)dependent non-vacuity thresholds.

The two floors are
* `|K| ≥ 2¹⁰⁴·m⁸ = (2¹³·m)⁸`, forcing the subfield eighth-root term
  `8·(1/|K|)^(1/8) ≤ 8/(2¹³·m)`;
* `|F| ≥ 2⁴⁸·m⁵·d = (2¹²·m)⁴·m·d`, forcing the degree fourth-root term
  `4·(m·d/|F|)^(1/4) ≤ 4/(2¹²·m)`.

Together they give `Δ ≤ m·(8/(2¹³·m) + 4/(2¹²·m)) = 1/1024 + 1/1024 = 1/512`,
hence `2⁷·Δ ≤ 1/4 < 1` and `3·2⁷·Δ ≤ 3/4 < 1`.
-/

set_option maxRecDepth 1024 in
/-- Eighth-root subfield term bound from the non-vacuity floor `|K| ≥ 2¹⁰⁴·m⁸`. -/
theorem mrEighthRoot_inv_card_le_of_floor
    {K : Type*} [Fintype K] {m : ℕ} (hm : 0 < m)
    (hK : ((2 : ℕ) ^ 104 * m ^ 8 : ℕ) ≤ Fintype.card K) :
    mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ 1 / ((2 : ℝ) ^ 13 * m) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcardR : ((2 : ℝ) ^ 104 * (m : ℝ) ^ 8) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast hK
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ 104 * (m : ℝ) ^ 8 := by positivity
  have hcardpos : (0 : ℝ) < (Fintype.card K : ℝ) := lt_of_lt_of_le hpowpos hcardR
  apply mrEighthRoot_le_of_le_pow_eight (by positivity) (by positivity)
  rw [div_pow, one_pow]
  rw [div_le_div_iff₀ hcardpos (by positivity)]
  have hrw : ((2 : ℝ) ^ 13 * (m : ℝ)) ^ 8 = (2 : ℝ) ^ 104 * (m : ℝ) ^ 8 := by ring
  rw [hrw, one_mul]
  linarith [hcardR]

/-- Fourth-root degree term bound from the non-vacuity floor `|F| ≥ 2⁴⁸·m⁵·d`. -/
theorem mrFourthRoot_degree_le_of_floor
    {F : Type*} [Fintype F] {m d : ℕ} (hm : 0 < m)
    (hF : ((2 : ℕ) ^ 48 * m ^ 5 * d : ℕ) ≤ Fintype.card F) :
    mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      1 / ((2 : ℝ) ^ 12 * m) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hcardF_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  have hcardR : ((2 : ℝ) ^ 48 * (m : ℝ) ^ 5 * (d : ℝ)) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast hF
  apply mrFourthRoot_le_of_le_pow_four (by positivity) (by positivity)
  -- Reduce to `m·d/|F| ≤ (1/(2¹²·m))⁴ = 1/(2⁴⁸·m⁴)`.
  rw [div_pow, one_pow]
  have hrw : ((2 : ℝ) ^ 12 * (m : ℝ)) ^ 4 = (2 : ℝ) ^ 48 * (m : ℝ) ^ 4 := by ring
  rw [hrw]
  by_cases hd : (d : ℝ) = 0
  · rw [hd, zero_div, mul_zero]; positivity
  · have hdpos : (0 : ℝ) < (d : ℝ) := lt_of_le_of_ne hdnn (Ne.symm hd)
    have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      have : (0 : ℝ) < (2 : ℝ) ^ 48 * (m : ℝ) ^ 5 * (d : ℝ) := by positivity
      linarith [hcardR]
    rw [← mul_div_assoc, div_le_div_iff₀ hFpos (by positivity)]
    -- `m·d·(2⁴⁸·m⁴) ≤ |F|·1`, i.e. `2⁴⁸·m⁵·d ≤ |F|`.
    have hexpand : (m : ℝ) * (d : ℝ) * ((2 : ℝ) ^ 48 * (m : ℝ) ^ 4)
        = (2 : ℝ) ^ 48 * (m : ℝ) ^ 5 * (d : ℝ) := by ring
    rw [hexpand, one_mul]
    exact hcardR

/-- The non-vacuity floors force `Δ = mrTheorem21DeltaLowerBound ≤ 1/512`. -/
theorem mrTheorem21DeltaLowerBound_le_of_floors
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m)
    (hK : ((2 : ℕ) ^ 104 * m ^ 8 : ℕ) ≤ Fintype.card K)
    (hF : ((2 : ℕ) ^ 48 * m ^ 5 * d : ℕ) ≤ Fintype.card F) :
    mrTheorem21DeltaLowerBound K F m d ≤ 1 / 512 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hw := mrEighthRoot_inv_card_le_of_floor (K := K) (m := m) hm hK
  have hu := mrFourthRoot_degree_le_of_floor (F := F) (m := m) (d := d) hm hF
  have hwnn : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hunn : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  unfold mrTheorem21DeltaLowerBound
  -- `m·(8w + 4u) ≤ m·(8/(2¹³ m) + 4/(2¹² m)) = 1/1024 + 1/1024 = 1/512`.
  have h8 : 8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ 8 / ((2 : ℝ) ^ 13 * m) := by
    have := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 8)
    calc 8 * mrEighthRoot (1 / (Fintype.card K : ℝ))
        ≤ 8 * (1 / ((2 : ℝ) ^ 13 * m)) := this
      _ = 8 / ((2 : ℝ) ^ 13 * m) := by ring
  have h4 : 4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
      ≤ 4 / ((2 : ℝ) ^ 12 * m) := by
    have := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)
    calc 4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)))
        ≤ 4 * (1 / ((2 : ℝ) ^ 12 * m)) := this
      _ = 4 / ((2 : ℝ) ^ 12 * m) := by ring
  have hsum : (8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))))
      ≤ 8 / ((2 : ℝ) ^ 13 * m) + 4 / ((2 : ℝ) ^ 12 * m) := by linarith
  have hmle : (m : ℝ) * (8 * mrEighthRoot (1 / (Fintype.card K : ℝ)) +
      4 * mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))))
      ≤ (m : ℝ) * (8 / ((2 : ℝ) ^ 13 * m) + 4 / ((2 : ℝ) ^ 12 * m)) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hmpos)
  have hcollapse : (m : ℝ) * (8 / ((2 : ℝ) ^ 13 * m) + 4 / ((2 : ℝ) ^ 12 * m))
      = 1 / 512 := by
    field_simp
    ring
  linarith [hmle, hcollapse.le, hcollapse.ge]

/-- The displayed plane-point soundness error is below `1` under the
non-vacuity floors: `2⁷·Δ ≤ 1/4 < 1`. -/
theorem mrPlanePointSoundnessError_lt_one_of_floors
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m)
    (hK : ((2 : ℕ) ^ 104 * m ^ 8 : ℕ) ≤ Fintype.card K)
    (hF : ((2 : ℕ) ^ 48 * m ^ 5 * d : ℕ) ≤ Fintype.card F) :
    mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d < 1 := by
  have hΔ := mrTheorem21DeltaLowerBound_le_of_floors (K := K) (F := F) hm hK hF
  unfold mrPlanePointSoundnessConstant
  nlinarith [hΔ]

/-- The displayed subspace-point soundness error is below `1` under the
non-vacuity floors: `3·2⁷·Δ ≤ 3/4 < 1`. -/
theorem mrSubspacePointSoundnessError_lt_one_of_floors
    {K F : Type*} [Fintype K] [Fintype F] {m d : ℕ} (hm : 0 < m)
    (hK : ((2 : ℕ) ^ 104 * m ^ 8 : ℕ) ≤ Fintype.card K)
    (hF : ((2 : ℕ) ^ 48 * m ^ 5 * d : ℕ) ≤ Fintype.card F) :
    mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d < 1 := by
  have hΔ := mrTheorem21DeltaLowerBound_le_of_floors (K := K) (F := F) hm hK hF
  unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant
  nlinarith [hΔ]

end

end
end PCP.MRLowDegree
