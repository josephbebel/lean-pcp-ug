import Boolean.Hypercontractivity.EntropyTensorization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Sqrt

namespace Boolean.Cube

noncomputable section

open Classical
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# Cube log-Sobolev inequality

The log-Sobolev inequality on the uniform cube (`cube_logSobolev`):
`Ent(f²) ≤ 2 ∑_i E[(f - E_i f)²]`. It combines

* entropy tensorization (`Ent_le_sum_entCond`, from
  `Boolean.Hypercontractivity.EntropyTensorization`);
* a sharp two-point log-Sobolev inequality on the fiber `{x, flipAt i x}` (`TwoPoint.core`,
  `gap_sq_le`), proved by convexity of an explicit function of `p ∈ [0,1]`.

The statement is in the form used in Gross's proof of the Bonami–Beckner hypercontractive
inequality.
-/

/-! ### A sharp two-point inequality -/

namespace TwoPoint

/-- The two-point comparison function `R(p) = (sqrt p - sqrt (1-p))^2 = 1 - 2*sqrt(p(1-p))`. -/
noncomputable def R (p : ℝ) : ℝ :=
  1 - 2 * Real.sqrt (p * (1 - p))

/-- The function `F(p) = R(p) - (log 2 + p log p + (1-p) log(1-p))`. It is convex on `[0,1]`,
symmetric under `p ↦ 1 - p` and vanishes at `1/2`, so `F ≥ 0` on `[0,1]`; this is the two-point
log-Sobolev inequality `core`. -/
noncomputable def F (p : ℝ) : ℝ :=
  R p - (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p))

/-- The derivative of `F` on `(0,1)`. -/
noncomputable def F' (p : ℝ) : ℝ :=
  ((2 * p - 1) / Real.sqrt (p * (1 - p))) - (Real.log p - Real.log (1 - p))

/-- The second derivative of `F` on `(0,1)`: `R(p) / (2 (p(1-p))^{3/2})`, nonnegative. -/
noncomputable def F'' (p : ℝ) : ℝ :=
  (R p) / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)))

lemma R_symm (p : ℝ) : R p = R (1 - p) := by
  simp only [R, sub_eq_add_neg, add_comm, neg_add_rev, neg_neg, add_left_comm, add_neg_cancel,
    add_zero, mul_comm]

lemma F_symm (p : ℝ) : F p = F (1 - p) := by
  unfold F
  rw [R_symm p]
  have hsub : 1 - (1 - p) = p := by ring
  simp only [add_comm, add_left_comm, hsub]

lemma F_half : F (1 / 2 : ℝ) = 0 := by
  unfold F R
  have hs : ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = (1 / 4 : ℝ) := by norm_num
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = (1 / 2 : ℝ) := by
    rw [hs]
    norm_num
  have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  have hinv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    -- `log(1/2) = log(2⁻¹) = -log 2`
    simp only [hinv, Real.log_inv]
  have hlog :
      Real.log 2 + (1 / 2 : ℝ) * Real.log (1 / 2) + (1 - (1 / 2 : ℝ)) * Real.log (1 - (1 / 2 : ℝ))
        = 0 := by
    rw [hhalf]
    calc
      Real.log 2 + (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2)
          = Real.log 2 + Real.log (1 / 2) := by ring
      _ = Real.log 2 + (-Real.log 2) := by simp only [one_div, Real.log_inv, add_neg_cancel]
      _ = 0 := by ring
  rw [hlog]
  rw [hsqrt]
  ring

lemma hasDerivAt_g (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * (1 - z)) (1 - 2 * x) x := by
  -- `d/dx (x(1-x)) = 1 - 2x`
  have h := (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
  refine (h.congr_deriv ?_ )
  simp [sub_eq_add_neg]
  ring

lemma sqrt_mul_one_sub_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sqrt (p * (1 - p)) ≠ 0 := by
  have hpos : 0 < p * (1 - p) := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    exact mul_pos hp0 this
  simpa using (Real.sqrt_ne_zero'.2 hpos)

lemma hasDerivAt_sqrt_g {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun z : ℝ => Real.sqrt (z * (1 - z)))
      ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p)))) p := by
  have hne : p * (1 - p) ≠ 0 := by
    have hpos : 0 < p * (1 - p) := by
      have : 0 < 1 - p := sub_pos.mpr hp1
      exact mul_pos hp0 this
    exact ne_of_gt hpos
  have hg : HasDerivAt (fun z : ℝ => z * (1 - z)) (1 - 2 * p) p := hasDerivAt_g p
  change HasDerivAt ((fun x : ℝ => Real.sqrt x) ∘ fun z : ℝ => z * (1 - z))
    ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p)))) p
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Real.hasDerivAt_sqrt hne).comp p hg

lemma hasDerivAt_R {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt R (F' p + (Real.log p - Real.log (1 - p))) p := by
  -- derivative of `R` is `(2p-1)/sqrt(p(1-p))`
  have hs := hasDerivAt_sqrt_g (p := p) hp0 hp1
  have hR : HasDerivAt R (0 - 2 * ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p))))) p := by
    change HasDerivAt ((fun _ : ℝ => 1) - fun y : ℝ => 2 * Real.sqrt (y * (1 - y)))
      (0 - 2 * ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p))))) p
    exact (hasDerivAt_const p 1).sub (hs.const_mul 2)
  have : (0 - 2 * ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p))))) =
      ((2 * p - 1) / Real.sqrt (p * (1 - p))) := by
    field_simp
    ring
  simpa [F', this] using hR

lemma hasDerivAt_F {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt F (F' p) p := by
  have hp0ne : p ≠ 0 := ne_of_gt hp0
  have hp1ne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hR' : HasDerivAt R ((2 * p - 1) / Real.sqrt (p * (1 - p))) p := by
    have h := hasDerivAt_R (p := p) hp0 hp1
    simpa [F'] using h
  -- derivative of `p * log p` and `(1-p) * log (1-p)`
  have hmul1 : HasDerivAt (fun z : ℝ => z * Real.log z) (Real.log p + 1) p :=
    Real.hasDerivAt_mul_log hp0ne
  have hmul2 :
      HasDerivAt (fun z : ℝ => (1 - z) * Real.log (1 - z)) (-(Real.log (1 - p) + 1)) p := by
    have hu : HasDerivAt (fun z : ℝ => 1 - z) (-1) p := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id p).const_sub (1 : ℝ)
    -- chain rule for `mul_log` at `1-p`
    have hcore : HasDerivAt (fun u : ℝ => u * Real.log u) (Real.log (1 - p) + 1) (1 - p) :=
      Real.hasDerivAt_mul_log hp1ne
    change HasDerivAt ((fun u : ℝ => u * Real.log u) ∘ HSub.hSub (1 : ℝ))
      (-(Real.log (1 - p) + 1)) p
    simpa [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using hcore.comp p hu
  -- assemble `F = R - (log 2 + mul_log p + mul_log (1-p))`
  have hL : HasDerivAt (fun z : ℝ => Real.log 2 + z * Real.log z + (1 - z) * Real.log (1 - z))
      (Real.log p - Real.log (1 - p)) p := by
    have hsum := (hasDerivAt_const p (Real.log 2)).add (hmul1.add hmul2)
    have : (0 + ((Real.log p + 1) + (-(Real.log (1 - p) + 1)))) = (Real.log p - Real.log (1 - p)) := by
      ring
    have hfun : (fun z : ℝ => Real.log 2 + z * Real.log z + (1 - z) * Real.log (1 - z)) =
        ((fun _ : ℝ => Real.log 2) +
          ((fun z : ℝ => z * Real.log z) + fun z : ℝ => (1 - z) * Real.log (1 - z))) := by
      ext z
      simp only [Pi.add_apply]
      ring_nf
    rw [hfun]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, this] using hsum
  have hF : HasDerivAt F (((2 * p - 1) / Real.sqrt (p * (1 - p))) - (Real.log p - Real.log (1 - p))) p := by
    change HasDerivAt (R - fun z : ℝ =>
      Real.log 2 + z * Real.log z + (1 - z) * Real.log (1 - z))
      (((2 * p - 1) / Real.sqrt (p * (1 - p))) - (Real.log p - Real.log (1 - p))) p
    exact hR'.sub hL
  simpa [F'] using hF

lemma hasDerivAt_R' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun z : ℝ => (2 * z - 1) / Real.sqrt (z * (1 - z)))
      (1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)))) p := by
  -- quotient rule with the key identity `4p(1-p) + (2p-1)^2 = 1`
  set n : ℝ → ℝ := fun z => 2 * z - 1
  set d : ℝ → ℝ := fun z => Real.sqrt (z * (1 - z))
  have hn : HasDerivAt n 2 p := by
    simpa [n] using (hasDerivAt_id p).const_mul 2
  have hd : HasDerivAt d ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p)))) p := by
    simpa [d] using hasDerivAt_sqrt_g (p := p) hp0 hp1
  have hd0 : d p ≠ 0 := by
    simpa [d] using sqrt_mul_one_sub_ne_zero (p := p) hp0 hp1
  have hquot : HasDerivAt (fun z : ℝ => n z / d z)
      ((2 * d p - n p * ((1 - 2 * p) / (2 * d p))) / (d p) ^ 2) p :=
    hn.div hd hd0
  have hsq : (d p) ^ 2 = p * (1 - p) := by
    have hpos : 0 ≤ p * (1 - p) := le_of_lt (mul_pos hp0 (sub_pos.mpr hp1))
    simpa [d] using (Real.sq_sqrt hpos)
  have hid : 4 * (p * (1 - p)) + (2 * p - 1) ^ 2 = (1 : ℝ) := by ring
  have hsimp :
      (2 * d p - n p * ((1 - 2 * p) / (2 * d p))) / (d p) ^ 2
        = 1 / (2 * (p * (1 - p)) * d p) := by
    have hsub : (1 - 2 * p) = -(2 * p - 1) := by ring
    set D : ℝ := d p
    have hD0 : D ≠ 0 := by simpa [D] using hd0
    have hD2 : D ^ 2 = p * (1 - p) := by simpa [D] using hsq
    have hidD : 4 * D ^ 2 + (2 * p - 1) ^ 2 = (1 : ℝ) := by
      simpa [hD2] using hid
    have hRHS : (1 / (2 * (p * (1 - p)) * d p)) = (1 / (2 * D ^ 3)) := by
      have hden : (2 * (p * (1 - p)) * d p) = (2 * D ^ 3) := by
        have hdpeq : d p = D := rfl
        rw [hdpeq]
        rw [hD2.symm]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hden]
    -- Reduce the LHS to `(4*D^2 + (2p-1)^2) / (2*D^3)`.
    calc
      (2 * d p - n p * ((1 - 2 * p) / (2 * d p))) / (d p) ^ 2
          = (2 * D - (2 * p - 1) * (-(2 * p - 1) / (2 * D))) / D ^ 2 := by
              simp only [mul_comm, sub_eq_add_neg, neg_add_rev, neg_neg, n, D]
      _ = (2 * D + (2 * p - 1) ^ 2 / (2 * D)) / D ^ 2 := by
              simp only [mul_comm, sub_eq_add_neg, neg_add_rev, neg_neg, div_eq_mul_inv,
                mul_inv_rev, mul_left_comm]
              ring
      _ = ((4 * D ^ 2 + (2 * p - 1) ^ 2) / (2 * D)) / D ^ 2 := by
              have h2D0 : (2 * D) ≠ 0 := by nlinarith [hD0]
              field_simp [h2D0]
              ring
      _ = (4 * D ^ 2 + (2 * p - 1) ^ 2) / (2 * D ^ 3) := by
              have h2D0 : (2 * D) ≠ 0 := by nlinarith [hD0]
              field_simp [h2D0, hD0]
      _ = 1 / (2 * D ^ 3) := by
              simp [hidD]
      _ = 1 / (2 * (p * (1 - p)) * d p) := by
              exact (Eq.symm hRHS)
  have hquot' :
      HasDerivAt (fun z : ℝ => n z / d z) (1 / (2 * (p * (1 - p)) * d p)) p :=
    hquot.congr_deriv hsimp
  simpa [n, d, div_eq_mul_inv] using hquot'

lemma hasDerivAt_F' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt F' (F'' p) p := by
  have hp0ne : p ≠ 0 := ne_of_gt hp0
  have hp1ne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hA : HasDerivAt (fun z : ℝ => (2 * z - 1) / Real.sqrt (z * (1 - z)))
      (1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)))) p :=
    hasDerivAt_R' (p := p) hp0 hp1
  have hlog1 : HasDerivAt (fun z : ℝ => Real.log z) (p⁻¹) p := Real.hasDerivAt_log hp0ne
  have hlog2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-(1 - p)⁻¹) p := by
    have hu : HasDerivAt (fun z : ℝ => 1 - z) (-1) p := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id p).const_sub (1 : ℝ)
    have h := (Real.hasDerivAt_log hp1ne).comp p hu
    change HasDerivAt (Real.log ∘ HSub.hSub (1 : ℝ)) (-(1 - p)⁻¹) p
    simpa [sub_eq_add_neg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hB : HasDerivAt (fun z : ℝ => Real.log z - Real.log (1 - z)) (p⁻¹ + (1 - p)⁻¹) p := by
    have h := HasDerivAt.sub hlog1 hlog2
    change HasDerivAt ((fun z : ℝ => Real.log z) - fun z : ℝ => Real.log (1 - z))
      (p⁻¹ + (1 - p)⁻¹) p
    exact h.congr_deriv (by ring)
  have hF' : HasDerivAt F' ((1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p))))
      - (p⁻¹ + (1 - p)⁻¹)) p := by
    change HasDerivAt
      ((fun z : ℝ => (2 * z - 1) / Real.sqrt (z * (1 - z))) -
        fun z : ℝ => Real.log z - Real.log (1 - z))
      ((1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)))) -
        (p⁻¹ + (1 - p)⁻¹)) p
    exact hA.sub hB
  have hs : p * (1 - p) ≠ 0 := ne_of_gt (mul_pos hp0 (sub_pos.mpr hp1))
  set s : ℝ := p * (1 - p)
  have hs' : s ≠ 0 := by simpa [s] using hs
  have hsum_inv : p⁻¹ + (1 - p)⁻¹ = 1 / s := by
    have hp0ne' : p ≠ 0 := ne_of_gt hp0
    have hp1ne' : (1 - p) ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    field_simp [s, hp0ne', hp1ne']
    ring
  have hderiv_eq :
      (1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p))) - (p⁻¹ + (1 - p)⁻¹))
        = (R p) / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p))) := by
    have hs_pos : 0 < s := by
      have : 0 < (1 - p) := sub_pos.mpr hp1
      simpa [s] using (mul_pos hp0 this)
    have hsqrt0 : Real.sqrt s ≠ 0 := by
      simpa using (Real.sqrt_ne_zero'.2 hs_pos)
    have hcombine :
        (1 / (2 * s * Real.sqrt s) - (1 / s))
          = (1 - 2 * Real.sqrt s) / (2 * s * Real.sqrt s) := by
      field_simp [hs', hsqrt0]
    calc
      (1 / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p))) - (p⁻¹ + (1 - p)⁻¹))
          = (1 / (2 * s * Real.sqrt s) - (p⁻¹ + (1 - p)⁻¹)) := by
              simp [s]
      _ = (1 / (2 * s * Real.sqrt s) - (1 / s)) := by
            simp [hsum_inv]
      _ = (1 - 2 * Real.sqrt s) / (2 * s * Real.sqrt s) := hcombine
      _ = (R p) / (2 * s * Real.sqrt s) := by simp [R, s]
      _ = (R p) / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p))) := by simp [s]
  have hF'' :
      HasDerivAt F' ((R p) / (2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)))) p :=
    hF'.congr_deriv hderiv_eq
  simpa [F''] using hF''

lemma sqrt_mul_one_sub_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.sqrt (p * (1 - p)) ≤ (1 / 2 : ℝ) := by
  have hmul_nonneg : 0 ≤ p * (1 - p) := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    exact mul_nonneg hp0 this
  have hmul_le : p * (1 - p) ≤ (1 / 4 : ℝ) := by
    -- `p(1-p) = 1/4 - (p-1/2)^2`
    have : p * (1 - p) = (1 / 4 : ℝ) - (p - 1 / 2) ^ 2 := by ring
    rw [this]
    have : 0 ≤ (p - 1 / 2) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith
  -- take square roots
  have : Real.sqrt (p * (1 - p)) ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_le_sqrt hmul_le
  simpa using (this.trans_eq (by norm_num : Real.sqrt (1 / 4 : ℝ) = (1 / 2 : ℝ)))

lemma F_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F := by
  -- second-derivative test for convexity on `[0,1]`
  have hD : Convex ℝ (Set.Icc (0 : ℝ) 1) := by
    simpa using (convex_Icc (𝕜 := ℝ) (0 : ℝ) (1 : ℝ))
  refine convexOn_of_hasDerivWithinAt2_nonneg (D := Set.Icc (0 : ℝ) 1) hD (f := F) (f' := F')
    (f'' := F'')
    (hf := ?_) (hf' := ?_) (hf'' := ?_) (hf''₀ := ?_)
  · -- `F` is continuous on ℝ (hence on `[0,1]`)
    have hcontR : Continuous R := by
      have hs : Continuous (fun p : ℝ => Real.sqrt (p * (1 - p))) :=
        (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))
      have hmul : Continuous (fun p : ℝ => (2 : ℝ) * Real.sqrt (p * (1 - p))) :=
        (continuous_const.mul hs)
      change Continuous ((fun _ : ℝ => 1) - fun p : ℝ => (2 : ℝ) * Real.sqrt (p * (1 - p)))
      exact continuous_const.sub hmul
    have hcontL : Continuous (fun p : ℝ =>
        Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
      have h1 : Continuous (fun p : ℝ => p * Real.log p) := Real.continuous_mul_log
      have h2 : Continuous (fun p : ℝ => (1 - p) * Real.log (1 - p)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      have hfun : (fun p : ℝ => Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) =
          ((fun _ : ℝ => Real.log 2) +
            ((fun p : ℝ => p * Real.log p) + fun p : ℝ => (1 - p) * Real.log (1 - p))) := by
        ext p
        simp only [Pi.add_apply]
        ring_nf
      rw [hfun]
      exact continuous_const.add (h1.add h2)
    have hcontF : Continuous F := by
      have hfun : F = (R - fun p : ℝ =>
          Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
        ext p
        rfl
      rw [hfun]
      exact hcontR.sub hcontL
    exact hcontF.continuousOn
  · -- first derivative on the interior `(0,1)`
    intro p hp
    have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using hp
    have hp0 : 0 < p := hp'.1
    have hp1 : p < 1 := hp'.2
    exact (hasDerivAt_F (p := p) hp0 hp1).hasDerivWithinAt
  · -- second derivative on the interior `(0,1)`
    intro p hp
    have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using hp
    have hp0 : 0 < p := hp'.1
    have hp1 : p < 1 := hp'.2
    exact (hasDerivAt_F' (p := p) hp0 hp1).hasDerivWithinAt
  · intro p hp
    have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using hp
    have hp0 : 0 ≤ p := le_of_lt hp'.1
    have hp1 : p ≤ 1 := le_of_lt hp'.2
    have hsqrt : Real.sqrt (p * (1 - p)) ≤ (1 / 2 : ℝ) := sqrt_mul_one_sub_le_half (p := p) hp0 hp1
    have hR : 0 ≤ R p := by
      -- `sqrt(p(1-p)) ≤ 1/2` implies `1 - 2*sqrt(p(1-p)) ≥ 0`
      have : 2 * Real.sqrt (p * (1 - p)) ≤ 1 := by nlinarith
      have hnonneg : 0 ≤ 1 - 2 * Real.sqrt (p * (1 - p)) := sub_nonneg.mpr this
      simpa [R] using hnonneg
    have hden_pos : 0 < 2 * (p * (1 - p)) * Real.sqrt (p * (1 - p)) := by
      have hpos : 0 < p * (1 - p) := mul_pos hp'.1 (sub_pos.mpr hp'.2)
      have hspos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hpos
      positivity
    have : 0 ≤ F'' p := by
      have := div_nonneg hR (le_of_lt hden_pos)
      simpa [F''] using this
    exact this

/-- The sharp two-point inequality: `log 2 + p log p + (1-p) log(1-p) ≤ R(p)` for `0 ≤ p ≤ 1`. -/
theorem core (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) ≤ R p := by
  -- By convexity + symmetry, `F p ≥ F(1/2) = 0`.
  have hconv := F_convexOn
  have hpD : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have h1pD : (1 - p) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith
  have hmid :
      F ((2 : ℝ)⁻¹ * p + (2 : ℝ)⁻¹ * (1 - p))
        ≤ (2 : ℝ)⁻¹ * F p + (2 : ℝ)⁻¹ * F (1 - p) :=
    hconv.2 hpD h1pD (by norm_num) (by norm_num) (by norm_num)
  have hmid' : F ((2 : ℝ)⁻¹) ≤ (F p + F (1 - p)) / 2 := by
    have harg : ((2 : ℝ)⁻¹ * p + (2 : ℝ)⁻¹ * (1 - p)) = (2 : ℝ)⁻¹ := by ring
    have hrhs :
        (2 : ℝ)⁻¹ * F p + (2 : ℝ)⁻¹ * F (1 - p) = (F p + F (1 - p)) / 2 := by
      ring
    simpa [harg, hrhs] using hmid
  have hsym : F (1 - p) = F p := (F_symm p).symm
  have hFp : 0 ≤ F p := by
    have hhalf : F ((2 : ℝ)⁻¹) = 0 := by simpa [one_div] using F_half
    have hnonneg : (0 : ℝ) ≤ (F p + F (1 - p)) / 2 := by
      simpa [hhalf] using hmid'
    have hnonneg' : (0 : ℝ) ≤ (F p + F p) / 2 := by
      simpa [hsym] using hnonneg
    have havg : (F p + F p) / 2 = F p := by ring
    simpa [havg] using hnonneg'
  have hFp' : 0 ≤ R p - (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
    simpa [F] using hFp
  exact sub_nonneg.mp hFp'

/-- `core` with `R(p)` written as `(√p - √(1-p))²`. -/
theorem core_sqrt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)
      ≤ (Real.sqrt p - Real.sqrt (1 - p)) ^ 2 := by
  have h := core p hp0 hp1
  -- rewrite `R p = (sqrt p - sqrt (1-p))^2` on `[0,1]`
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsqrt_mul : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) := by
    simpa [mul_assoc] using (Real.sqrt_mul hp0 (1 - p))
  have hsq₁ : (Real.sqrt p) ^ 2 = p := by
    simpa [pow_two] using (Real.sq_sqrt hp0)
  have hsq₂ : (Real.sqrt (1 - p)) ^ 2 = (1 - p) := by
    simpa [pow_two] using (Real.sq_sqrt hp1')
  have hsq :
      (Real.sqrt p - Real.sqrt (1 - p)) ^ 2 = 1 - 2 * Real.sqrt (p * (1 - p)) := by
    calc
      (Real.sqrt p - Real.sqrt (1 - p)) ^ 2
          = (Real.sqrt p) ^ 2 - 2 * (Real.sqrt p * Real.sqrt (1 - p)) + (Real.sqrt (1 - p)) ^ 2 := by
              ring
      _ = p - 2 * (Real.sqrt p * Real.sqrt (1 - p)) + (1 - p) := by
            simp [hsq₁, hsq₂]
      _ = 1 - 2 * (Real.sqrt p * Real.sqrt (1 - p)) := by ring
      _ = 1 - 2 * Real.sqrt (p * (1 - p)) := by simp [hsqrt_mul]
  have hR : R p = (Real.sqrt p - Real.sqrt (1 - p)) ^ 2 := by
    simp only [R, hsq]
  exact h.trans_eq hR

end TwoPoint

/-! ### From the two-point inequality to the cube log-Sobolev inequality -/

open TwoPoint

/-- The two-point log-Sobolev inequality: `gap (a²) (b²) ≤ (a - b)² / 2`. -/
lemma gap_sq_le (a b : ℝ) :
    gap (a ^ 2) (b ^ 2) ≤ (a - b) ^ 2 / 2 := by
  -- reduce to `a,b ≥ 0`
  set a' : ℝ := |a|
  set b' : ℝ := |b|
  have ha' : 0 ≤ a' := abs_nonneg a
  have hb' : 0 ≤ b' := abs_nonneg b
  have hab_sq : (a' - b') ^ 2 ≤ (a - b) ^ 2 := by
    have h' : |a' - b'| ≤ |a - b| := by
      simpa [a', b'] using (abs_abs_sub_abs_le_abs_sub a b)
    exact (sq_le_sq.2 h')
  have hgap_abs : gap (a ^ 2) (b ^ 2) = gap (a' ^ 2) (b' ^ 2) := by
    simp [a', b', pow_two]
  have hmain : gap (a' ^ 2) (b' ^ 2) ≤ (a' - b') ^ 2 / 2 := by
    -- if both are zero, it's trivial
    by_cases hsum : a' ^ 2 + b' ^ 2 = 0
    · have ha0 : a' = 0 := by nlinarith [hsum, sq_nonneg a', sq_nonneg b']
      have hb0 : b' = 0 := by nlinarith [hsum, sq_nonneg a', sq_nonneg b']
      simp [gap, ha0, hb0]
    · have hsum_pos : 0 < a' ^ 2 + b' ^ 2 := by
        have : 0 ≤ a' ^ 2 + b' ^ 2 := by nlinarith [sq_nonneg a', sq_nonneg b']
        exact lt_of_le_of_ne' this hsum
      set s : ℝ := a' ^ 2 + b' ^ 2
      set p : ℝ := (a' ^ 2) / s
      have hs : s ≠ 0 := ne_of_gt hsum_pos
      have hp0 : 0 ≤ p := by
        exact div_nonneg (sq_nonneg a') (le_of_lt hsum_pos)
      have hp1 : p ≤ 1 := by
        have : a' ^ 2 ≤ s := by dsimp [s]; nlinarith [sq_nonneg b']
        exact (div_le_one hsum_pos).2 this
      -- express `gap` in terms of `p`
      have hgap :
          gap (a' ^ 2) (b' ^ 2)
            = (s / 2) * (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
        have hs0 : s ≠ 0 := hs
        have hlog_s2 : Real.log (s / 2) = Real.log s - Real.log 2 := by
          simpa using (Real.log_div hs0 (by norm_num : (2 : ℝ) ≠ 0))
        have h1mp : 1 - p = b' ^ 2 / s := by
          -- `1 - a'^2/s = (s-a'^2)/s = b'^2/s`
          dsimp [p]
          field_simp [hs0]
          dsimp [s]
          ring
        by_cases ha0 : a' = 0
        · have ha2 : a' ^ 2 = 0 := by simp [ha0]
          have hs_eq : s = b' ^ 2 := by
            dsimp [s]
            simp [ha2]
          have hb2ne : b' ^ 2 ≠ 0 := by
            simpa [hs_eq] using hs0
          have hp_zero : p = 0 := by
            simp [p, ha2, hs_eq]
          have hlog_b2 : Real.log (b' ^ 2 / 2) = Real.log (b' ^ 2) - Real.log 2 := by
            simpa using (Real.log_div hb2ne (by norm_num : (2 : ℝ) ≠ 0))
          have hL :
              gap (a' ^ 2) (b' ^ 2)
                = (b' ^ 2 * Real.log (b' ^ 2)) / 2 - (b' ^ 2 / 2) * Real.log (b' ^ 2 / 2) := by
            unfold gap
            simp only [ha2, zero_mul, zero_add]
          have hR :
              (s / 2) * (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p))
                = (b' ^ 2 / 2) * Real.log 2 := by
            -- `p = 0`, so the middle term vanishes and `1 - p = 1`.
            simp [hs_eq, hp_zero]
          calc
            gap (a' ^ 2) (b' ^ 2)
                = (b' ^ 2 * Real.log (b' ^ 2)) / 2 - (b' ^ 2 / 2) * Real.log (b' ^ 2 / 2) := hL
            _ = (b' ^ 2 / 2) * Real.log 2 := by
                  rw [hlog_b2]
                  ring_nf
            _ = (s / 2) * (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
                  simpa [mul_comm, mul_left_comm, mul_assoc] using hR.symm
        · by_cases hb0 : b' = 0
          · have hb2 : b' ^ 2 = 0 := by simp [hb0]
            have hs_eq : s = a' ^ 2 := by
              dsimp [s]
              simp [hb2]
            have ha2ne : a' ^ 2 ≠ 0 := by
              simpa [hs_eq] using hs0
            have hp_one : p = 1 := by
              simp [p, hs_eq, ha2ne]
            have hlog_a2 : Real.log (a' ^ 2 / 2) = Real.log (a' ^ 2) - Real.log 2 := by
              simpa using (Real.log_div ha2ne (by norm_num : (2 : ℝ) ≠ 0))
            have hL :
                gap (a' ^ 2) (b' ^ 2)
                  = (a' ^ 2 * Real.log (a' ^ 2)) / 2 - (a' ^ 2 / 2) * Real.log (a' ^ 2 / 2) := by
              unfold gap
              simp only [hb2, zero_mul, add_zero]
            have hR :
                (s / 2) * (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p))
                  = (a' ^ 2 / 2) * Real.log 2 := by
              -- `p = 1`, so the last term vanishes and `p * log p = 0`.
              simp [hs_eq, hp_one]
            calc
              gap (a' ^ 2) (b' ^ 2)
                  = (a' ^ 2 * Real.log (a' ^ 2)) / 2 - (a' ^ 2 / 2) * Real.log (a' ^ 2 / 2) := hL
              _ = (a' ^ 2 / 2) * Real.log 2 := by
                    rw [hlog_a2]
                    ring_nf
              _ = (s / 2) * (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
                    simpa [mul_comm, mul_left_comm, mul_assoc] using hR.symm
          · -- the nondegenerate case: `a' ≠ 0` and `b' ≠ 0`
            have ha2ne : a' ^ 2 ≠ 0 := pow_ne_zero 2 ha0
            have hb2ne : b' ^ 2 ≠ 0 := pow_ne_zero 2 hb0
            have hlog_p : Real.log p = Real.log (a' ^ 2) - Real.log s := by
              simpa [p] using (Real.log_div ha2ne hs0)
            have hlog_1mp : Real.log (1 - p) = Real.log (b' ^ 2) - Real.log s := by
              simpa [h1mp] using (Real.log_div hb2ne hs0)
            unfold gap
            simp only [s]
            rw [hlog_s2, hlog_p, hlog_1mp, h1mp]
            dsimp [p]
            field_simp [hs0]
            dsimp [s]
            ring_nf
      -- `TwoPoint.core_sqrt`, scaled by `s / 2`
      have hcore := TwoPoint.core_sqrt (p := p) hp0 hp1
      have hs_nonneg : 0 ≤ s / 2 := by nlinarith [le_of_lt hsum_pos]
      have hmul := mul_le_mul_of_nonneg_left hcore hs_nonneg
      have hrhs :
          (s / 2) * (Real.sqrt p - Real.sqrt (1 - p)) ^ 2 = (a' - b') ^ 2 / 2 := by
        have hs_nonneg : 0 ≤ s := le_of_lt hsum_pos
        have hsqrt_sq : (Real.sqrt s) ^ 2 = s := by
          simpa [pow_two] using (Real.sq_sqrt hs_nonneg)
        have hsqrtp : Real.sqrt p = a' / Real.sqrt s := by
          calc
            Real.sqrt p = Real.sqrt (a' ^ 2 / s) := by simp [p]
            _ = Real.sqrt (a' ^ 2) / Real.sqrt s := by
                  simpa using (Real.sqrt_div (sq_nonneg a') s)
            _ = a' / Real.sqrt s := by
                  simp [Real.sqrt_sq ha']
        have hone_sub : 1 - p = (s - a' ^ 2) / s := by
          dsimp [p]
          field_simp [hs]
        have hone_sub' : 1 - p = b' ^ 2 / s := by
          have : s - a' ^ 2 = b' ^ 2 := by
            dsimp [s]
            ring
          simp only [hone_sub, this]
        have hsqrt1p : Real.sqrt (1 - p) = b' / Real.sqrt s := by
          calc
            Real.sqrt (1 - p) = Real.sqrt (b' ^ 2 / s) := by simp [hone_sub']
            _ = Real.sqrt (b' ^ 2) / Real.sqrt s := by
                  simpa using (Real.sqrt_div (sq_nonneg b') s)
            _ = b' / Real.sqrt s := by
                  simp [Real.sqrt_sq hb']
        calc
          (s / 2) * (Real.sqrt p - Real.sqrt (1 - p)) ^ 2
              = (s / 2) * (a' / Real.sqrt s - b' / Real.sqrt s) ^ 2 := by
                    simp [hsqrtp, hsqrt1p]
          _ = (s / 2) * ((a' - b') / Real.sqrt s) ^ 2 := by
                ring
          _ = (s / 2) * ((a' - b') ^ 2 / (Real.sqrt s) ^ 2) := by
                simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
          _ = (s / 2) * ((a' - b') ^ 2 / s) := by
                simp [hsqrt_sq]
          _ = (a' - b') ^ 2 / 2 := by
                field_simp [hs]
      have := (by simpa [hgap] using hmul : gap (a' ^ 2) (b' ^ 2) ≤ (s / 2) * (Real.sqrt p - Real.sqrt (1 - p)) ^ 2)
      exact this.trans_eq hrhs
  -- transfer back from `|a|,|b|`
  have : gap (a ^ 2) (b ^ 2) ≤ (a' - b') ^ 2 / 2 := by simpa [hgap_abs] using hmain
  exact this.trans (by
    have : (a' - b') ^ 2 / 2 ≤ (a - b) ^ 2 / 2 := by
      exact div_le_div_of_nonneg_right hab_sq (by norm_num : (0 : ℝ) ≤ 2)
    simpa using this)

omit [Fintype ι] in
/-- The conditional entropy of `f²` along coordinate `i` is at most `2 (f - E_i f)²` pointwise. -/
lemma entCond_sq_le (i : ι) (f : Ω ι → ℝ) :
    ∀ x, entCond (ι := ι) i (fun y => (f y) ^ 2) x ≤ 2 * (f x - C₁ i f x) ^ 2 := by
  intro x
  -- unfold the conditional entropy as a two-point gap
  have hgap : entCond (ι := ι) i (fun y => (f y) ^ 2) x =
      gap ((f x) ^ 2) ((f (flipAt i x)) ^ 2) := by
    simpa using (entCond_eq_gap (ι := ι) i (fun y => (f y) ^ 2) x)
  have h := gap_sq_le (f x) (f (flipAt i x))
  have hE :
      (f x - f (flipAt i x)) ^ 2 / 2 = 2 * (f x - C₁ i f x) ^ 2 := by
    simp [C₁, pow_two]
    ring
  calc
    entCond (ι := ι) i (fun y => (f y) ^ 2) x
        = gap ((f x) ^ 2) ((f (flipAt i x)) ^ 2) := hgap
    _ ≤ (f x - f (flipAt i x)) ^ 2 / 2 := h
    _ = 2 * (f x - C₁ i f x) ^ 2 := hE

/-- The log-Sobolev inequality on the uniform cube:
`Ent(f²) ≤ 2 ∑_i avg ((f - C₁ i f)²)`. -/
theorem cube_logSobolev (f : Ω ι → ℝ) :
    Ent (ι := ι) (fun x => (f x) ^ 2)
      ≤ 2 * ∑ i : ι, avg (fun x => (f x - C₁ i f x) ^ 2) := by
  have hu : ∀ x, 0 ≤ (fun x => (f x) ^ 2) x := by intro x; exact sq_nonneg (f x)
  have hten := Ent_le_sum_entCond (ι := ι) (u := fun x => (f x) ^ 2) hu
  have hcond :
      ∀ i : ι, avg (entCond (ι := ι) i (fun x => (f x) ^ 2))
        ≤ 2 * avg (fun x => (f x - C₁ i f x) ^ 2) := by
    intro i
    have := avg_le_avg (entCond_sq_le (ι := ι) i f)
    simpa [avg_mul_const] using this
  calc
    Ent (ι := ι) (fun x => (f x) ^ 2)
        ≤ ∑ i : ι, avg (entCond (ι := ι) i (fun x => (f x) ^ 2)) := hten
    _ ≤ ∑ i : ι, (2 * avg (fun x => (f x - C₁ i f x) ^ 2)) := by
          refine Finset.sum_le_sum ?_
          intro i _
          simpa using (hcond i)
    _ = 2 * ∑ i : ι, avg (fun x => (f x - C₁ i f x) ^ 2) := by
          simp [Finset.mul_sum]

end

