import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Wolff's q = 3 hypercontractivity parameter

Mossel's Theorem 3.17 (due to Wolff) gives the sharp `(2, q, η_q(α))`-hypercontractivity
parameter of a mean-zero random variable on a finite probability space whose smallest atom has
probability `α ≤ 1/2`. This file defines `η_q(α)` (`wolffEta`) and proves the elementary
`q = 3` arithmetic of Mossel's Proposition 3.18: the closed form
`η_3(α) = (A^(1/3) + A^(-1/3))^(-1/2)` with `A = (1 - α)/α`, the asymptotic equivalence
`η_3(α) ~ α^(1/6)` as `α → 0⁺`, and the two-sided estimate
`(1/2) α^(1/6) ≤ η_3(α) ≤ 2^(-1/2)` for `0 < α ≤ 1/2`. Wolff's hypercontractivity theorem itself
is not formalized here.
-/

namespace Invariance.Mossel

open Filter Asymptotics
open scoped Topology

noncomputable section

/-- The parameter `A = (1 - α) / α` from Mossel's Proposition 3.18. -/
def wolffA (α : ℝ) : ℝ :=
  (1 - α) / α

/-- The Hölder conjugate `q' = q / (q - 1)` in Mossel's Wolff formula. -/
def wolffConjugate (q : ℝ) : ℝ :=
  q / (q - 1)

/--
The sharp Wolff parameter from Mossel's Theorem 3.17:
`η_q(α) = ((A^(1/q') - A^(-1/q')) / (A^(1/q) - A^(-1/q)))^(-1/2)` with `A = (1 - α)/α` and
`1/q + 1/q' = 1`.

The displayed quotient in the paper is `0 / 0` at `α = 1 / 2`.
Wolff's equation (2.1) gives the continuous endpoint
`(q - 1)^(-1/2)`, which is included explicitly here.
-/
def wolffEta (q α : ℝ) : ℝ :=
  if α = 1 / 2 then
    (q - 1) ^ (-(1 / 2 : ℝ))
  else
    (((wolffA α) ^ (wolffConjugate q)⁻¹ -
          (wolffA α) ^ (-(wolffConjugate q)⁻¹)) /
        ((wolffA α) ^ q⁻¹ - (wolffA α) ^ (-q⁻¹))) ^
      (-(1 / 2 : ℝ))

@[simp] theorem wolffEta_half (q : ℝ) :
    wolffEta q (1 / 2) = (q - 1) ^ (-(1 / 2 : ℝ)) := by
  simp [wolffEta]

/--
The q = 3 Wolff parameter from Mossel's Proposition 3.18:
`η_3(α) = (A^(1/3) + A^(-1/3))^(-1/2)`.
-/
def wolffEta3 (α : ℝ) : ℝ :=
  ((wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ))) ^ (-(1 / 2 : ℝ))

/-- For `0 < α ≤ 1/2`, Mossel's all-`q` sharp parameter at `q = 3` equals `wolffEta3`. -/
theorem wolffEta_three_eq_wolffEta3 (α : ℝ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    wolffEta 3 α = wolffEta3 α := by
  rcases hhalf.lt_or_eq with hhalf | rfl
  · have hne : α ≠ 1 / 2 := ne_of_lt hhalf
    have hA : 0 < wolffA α := by
      unfold wolffA
      exact div_pos (by linarith) hα
    have hA1 : 1 < wolffA α := by
      unfold wolffA
      rw [one_lt_div hα]
      linarith
    have hpos :
        (wolffA α) ^ (-(1 / 3 : ℝ)) <
          (wolffA α) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hA1 (by norm_num)
    have hden :
        (wolffA α) ^ (1 / 3 : ℝ) -
          (wolffA α) ^ (-(1 / 3 : ℝ)) ≠ 0 := by
      linarith
    have htwo :
        (wolffA α) ^ (2 / 3 : ℝ) =
          (wolffA α) ^ (1 / 3 : ℝ) * (wolffA α) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hA]
      congr 1
      norm_num
    have hnegtwo :
        (wolffA α) ^ (-(2 / 3 : ℝ)) =
          (wolffA α) ^ (-(1 / 3 : ℝ)) * (wolffA α) ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hA]
      congr 1
      norm_num
    have hratio :
        ((wolffA α) ^ (2 / 3 : ℝ) -
            (wolffA α) ^ (-(2 / 3 : ℝ))) /
            ((wolffA α) ^ (1 / 3 : ℝ) -
              (wolffA α) ^ (-(1 / 3 : ℝ))) =
          (wolffA α) ^ (1 / 3 : ℝ) +
            (wolffA α) ^ (-(1 / 3 : ℝ)) := by
      rw [htwo, hnegtwo, div_eq_iff hden]
      ring
    simp only [wolffEta, hne, ite_false, wolffConjugate]
    norm_num
    rw [hratio]
    rfl
  · simp [wolffEta3, wolffA]
    norm_num

/--
The normalized factor `η_3(α) / α^(1/6)`, written as
`((1 - α)^(1/3) + α^(2/3) (1 - α)^(-1/3))^(-1/2)`; it appears in the proof that
`η_3(α) ~ α^(1/6)` in Mossel's Proposition 3.18.
-/
def wolffEta3AlphaScale (α : ℝ) : ℝ :=
  ((1 - α) ^ (1 / 3 : ℝ) + α ^ (2 / 3 : ℝ) * (1 - α) ^ (-(1 / 3 : ℝ))) ^
    (-(1 / 2 : ℝ))

theorem wolffA_pos {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    0 < wolffA α := by
  unfold wolffA
  exact div_pos (by linarith) hα

theorem wolffA_ge_one {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    1 ≤ wolffA α := by
  unfold wolffA
  rw [one_le_div hα]
  linarith

theorem wolffA_le_inv_alpha {α : ℝ} (hα : 0 < α) :
    wolffA α ≤ α⁻¹ := by
  unfold wolffA
  rw [div_eq_mul_inv]
  simpa using
    (mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1) (inv_nonneg.mpr hα.le))

theorem two_le_add_inv_of_pos {u : ℝ} (hu : 0 < u) :
    2 ≤ u + u⁻¹ := by
  have hnum : 0 ≤ (u - 1) ^ (2 : ℕ) / u := by positivity
  have hiden : u + u⁻¹ - 2 = (u - 1) ^ (2 : ℕ) / u := by
    field_simp [hu.ne']
    ring
  linarith

/--
For `0 < α < 1`, the denominator of `η_3` factors as
`A^(1/3) + A^(-1/3) = α^(-1/3) ((1 - α)^(1/3) + α^(2/3) (1 - α)^(-1/3))`; this is the step
behind the asymptotic statement in Mossel's Proposition 3.18.
-/
theorem wolffEta3_denominator_factor (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    (wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ)) =
      α ^ (-(1 / 3 : ℝ)) *
        ((1 - α) ^ (1 / 3 : ℝ) +
          α ^ (2 / 3 : ℝ) * (1 - α) ^ (-(1 / 3 : ℝ))) := by
  have h1m_nonneg : 0 ≤ 1 - α := by linarith
  have h1m_pos : 0 < 1 - α := by linarith
  have hα_nonneg : 0 ≤ α := le_of_lt hα
  have hα13_ne : α ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hα _)
  have h1m13_ne : (1 - α) ^ (1 / 3 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h1m_pos _)
  have hα23 : α ^ (2 / 3 : ℝ) = α ^ (1 / 3 : ℝ) * α ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hα]
    congr 1
    norm_num
  unfold wolffA
  rw [Real.div_rpow h1m_nonneg hα_nonneg]
  rw [Real.div_rpow h1m_nonneg hα_nonneg]
  rw [Real.rpow_neg hα_nonneg (1 / 3 : ℝ)]
  rw [Real.rpow_neg h1m_nonneg (1 / 3 : ℝ)]
  rw [hα23]
  field_simp [hα13_ne, h1m13_ne]

/--
For `0 < α < 1`, the exact q = 3 Wolff parameter divided by
`α^(1/6)` is the normalized scale factor used in the asymptotic proof of
Mossel's Proposition 3.18.
-/
theorem wolffEta3_div_alpha_rpow_eq_scale (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    wolffEta3 α / α ^ (1 / 6 : ℝ) = wolffEta3AlphaScale α := by
  have hα_nonneg : 0 ≤ α := le_of_lt hα
  have h1m_nonneg : 0 ≤ 1 - α := by linarith
  have hα16_pos : 0 < α ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hα _
  let b : ℝ :=
    (1 - α) ^ (1 / 3 : ℝ) + α ^ (2 / 3 : ℝ) * (1 - α) ^ (-(1 / 3 : ℝ))
  have hb_nonneg : 0 ≤ b := by
    unfold b
    exact add_nonneg (Real.rpow_nonneg h1m_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hα_nonneg _) (Real.rpow_nonneg h1m_nonneg _))
  unfold wolffEta3 wolffEta3AlphaScale
  rw [wolffEta3_denominator_factor α hα hα1]
  change
    (α ^ (-(1 / 3 : ℝ)) * b) ^ (-(1 / 2 : ℝ)) / α ^ (1 / 6 : ℝ) =
      b ^ (-(1 / 2 : ℝ))
  rw [Real.mul_rpow (Real.rpow_nonneg hα_nonneg _) hb_nonneg]
  rw [← Real.rpow_mul hα_nonneg]
  rw [show (-(1 / 3 : ℝ)) * (-(1 / 2 : ℝ)) = 1 / 6 by norm_num]
  field_simp [hα16_pos.ne']

theorem tendsto_real_rpow_const {ι : Type*} {l : Filter ι} {f : ι → ℝ} {x r : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hx : x ≠ 0 ∨ 0 ≤ r) :
    Tendsto (fun a => f a ^ r) l (𝓝 (x ^ r)) := by
  change Tendsto (((fun y : ℝ => y ^ r) ∘ f)) l (𝓝 (x ^ r))
  exact (Real.continuousAt_rpow_const x r hx).tendsto.comp hf

/--
The normalized q = 3 Wolff factor tends to `1` as `α → 0⁺`, the analytic step of the asymptotic
equivalence in Mossel's Proposition 3.18.
-/
theorem wolffEta3AlphaScale_tendsto_one :
    Tendsto wolffEta3AlphaScale (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hbase : Tendsto (fun α : ℝ => 1 - α) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid)
  have hbase13 : Tendsto (fun α : ℝ => (1 - α) ^ (1 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa [Real.one_rpow] using
      tendsto_real_rpow_const
        (f := fun α : ℝ => 1 - α) (x := (1 : ℝ)) (r := (1 / 3 : ℝ))
        hbase (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have halpha23 : Tendsto (fun α : ℝ => α ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.zero_rpow] using
      tendsto_real_rpow_const
        (f := fun α : ℝ => α) (x := (0 : ℝ)) (r := (2 / 3 : ℝ))
        hid (Or.inr (by norm_num : 0 ≤ (2 / 3 : ℝ)))
  have hbaseNeg13 : Tendsto (fun α : ℝ => (1 - α) ^ (-(1 / 3 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa [Real.one_rpow] using
      tendsto_real_rpow_const
        (f := fun α : ℝ => 1 - α) (x := (1 : ℝ)) (r := (-(1 / 3 : ℝ)))
        hbase (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have hinside : Tendsto
      (fun α : ℝ => (1 - α) ^ (1 / 3 : ℝ) +
        α ^ (2 / 3 : ℝ) * (1 - α) ^ (-(1 / 3 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using hbase13.add (halpha23.mul hbaseNeg13)
  unfold wolffEta3AlphaScale
  simpa [Real.one_rpow] using
    tendsto_real_rpow_const
      (f := fun α : ℝ =>
        (1 - α) ^ (1 / 3 : ℝ) +
          α ^ (2 / 3 : ℝ) * (1 - α) ^ (-(1 / 3 : ℝ)))
      (x := (1 : ℝ)) (r := (-(1 / 2 : ℝ)))
      hinside (Or.inl (by norm_num : (1 : ℝ) ≠ 0))

/--
Asymptotic equivalence from Mossel's Proposition 3.18:
`η_3(α) ~ α^(1/6)` as `α → 0⁺`.
-/
theorem wolffEta3_isEquivalent_alpha_one_sixth :
    (fun α : ℝ => wolffEta3 α) ~[𝓝[>] (0 : ℝ)] fun α : ℝ => α ^ (1 / 6 : ℝ) := by
  have heq :
      (fun α : ℝ => wolffEta3 α / α ^ (1 / 6 : ℝ))
        =ᶠ[𝓝[>] (0 : ℝ)]
      wolffEta3AlphaScale := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with α hα
    exact wolffEta3_div_alpha_rpow_eq_scale α hα.1 hα.2
  exact isEquivalent_of_tendsto_one
    ((tendsto_congr' heq).mpr wolffEta3AlphaScale_tendsto_one)

/--
Main estimate for the lower bound in Mossel's Proposition 3.18: for `0 < α ≤ 1/2`, the
denominator in the q = 3 Wolff parameter is at most `4 α^(-1/3)`.
-/
theorem wolffEta3_denominator_le_alpha (α : ℝ)
    (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    (wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ)) ≤
      4 * α ^ (-(1 / 3 : ℝ)) := by
  have hApos : 0 < wolffA α := wolffA_pos hα hhalf
  have hAge : 1 ≤ wolffA α := wolffA_ge_one hα hhalf
  have hαle1 : α ≤ 1 := by linarith
  have hterm1 : (wolffA α) ^ (1 / 3 : ℝ) ≤ α ^ (-(1 / 3 : ℝ)) := by
    calc
      (wolffA α) ^ (1 / 3 : ℝ) ≤ (α⁻¹) ^ (1 / 3 : ℝ) := by
        exact Real.rpow_le_rpow (le_of_lt hApos) (wolffA_le_inv_alpha hα)
          (by norm_num : 0 ≤ (1 / 3 : ℝ))
      _ = α ^ (-(1 / 3 : ℝ)) := by
        simpa using (Real.rpow_neg_eq_inv_rpow α (1 / 3 : ℝ)).symm
  have hterm2 : (wolffA α) ^ (-(1 / 3 : ℝ)) ≤ α ^ (-(1 / 3 : ℝ)) := by
    have hAterm : (wolffA α) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos hAge
        (by norm_num : (-(1 / 3 : ℝ)) ≤ 0)
    have hαterm : 1 ≤ α ^ (-(1 / 3 : ℝ)) := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hαle1
        (by norm_num : (-(1 / 3 : ℝ)) ≤ 0)
    exact hAterm.trans hαterm
  have hsum :
      (wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ)) ≤
        2 * α ^ (-(1 / 3 : ℝ)) := by
    linarith
  have hpow_nonneg : 0 ≤ α ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hα.le _
  have htwo_four : 2 * α ^ (-(1 / 3 : ℝ)) ≤ 4 * α ^ (-(1 / 3 : ℝ)) := by
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hpow_nonneg
  exact hsum.trans htwo_four

/--
Lower bound from Mossel's Proposition 3.18:
`(1/2) α^(1/6) ≤ η_3(α)` for `0 < α ≤ 1/2`.
-/
theorem wolffEta3_lower (α : ℝ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    (1 / 2) * α ^ (1 / 6 : ℝ) ≤ wolffEta3 α := by
  have hApos : 0 < wolffA α := wolffA_pos hα hhalf
  let s : ℝ := (wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ))
  have hs_pos : 0 < s := by
    have h1 : 0 < (wolffA α) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hApos _
    have h2 : 0 < (wolffA α) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hApos _
    exact add_pos h1 h2
  have hs_le : s ≤ 4 * α ^ (-(1 / 3 : ℝ)) := by
    simpa [s] using wolffEta3_denominator_le_alpha α hα hhalf
  have hmain :
      (4 * α ^ (-(1 / 3 : ℝ))) ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) := by
    exact Real.rpow_le_rpow_of_nonpos hs_pos hs_le
      (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hleft :
      (4 * α ^ (-(1 / 3 : ℝ))) ^ (-(1 / 2 : ℝ)) =
        (1 / 2) * α ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hα.le _)]
    rw [show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by norm_num]
    rw [← Real.rpow_mul hα.le]
    congr 1
    norm_num
  rw [hleft] at hmain
  unfold wolffEta3
  simpa [s] using hmain

/--
Upper bound from Mossel's Proposition 3.18:
`η_3(α) ≤ 2^(-1/2)` for `0 < α ≤ 1/2`.
-/
theorem wolffEta3_upper (α : ℝ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    wolffEta3 α ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hApos : 0 < wolffA α := wolffA_pos hα hhalf
  let u : ℝ := (wolffA α) ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hApos _
  have hneg : (wolffA α) ^ (-(1 / 3 : ℝ)) = u⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hApos)]
  have hsum :
      2 ≤ (wolffA α) ^ (1 / 3 : ℝ) + (wolffA α) ^ (-(1 / 3 : ℝ)) := by
    rw [hneg]
    simpa [u] using two_le_add_inv_of_pos hu
  unfold wolffEta3
  exact Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hsum
    (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)

/--
The two-sided estimate displayed in Mossel's Proposition 3.18:
`(1/2) α^(1/6) ≤ η_3(α) ≤ 2^(-1/2)` for `0 < α ≤ 1/2`.
The paper states it for `α ∈ [0, 1/2]`; the endpoint `α = 0` is excluded here because `A`
contains a division by `α`.
-/
theorem wolffEta3_bounds (α : ℝ) (hα : 0 < α) (hhalf : α ≤ 1 / 2) :
    (1 / 2) * α ^ (1 / 6 : ℝ) ≤ wolffEta3 α ∧
      wolffEta3 α ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
  ⟨wolffEta3_lower α hα hhalf, wolffEta3_upper α hα hhalf⟩

end

end Invariance.Mossel
