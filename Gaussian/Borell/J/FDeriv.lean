import Gaussian.Borell.J.Derivatives

/-!
# Fréchet differentiability of Borell's `J`

A function on `ℝ × ℝ` whose partial derivatives exist on an open set and are continuous at a
point `p` of it is Fréchet differentiable at `p` (`hasFDerivAt_of_partial_continuous`). Applied
to `J`, this gives `borellJ_hasFDerivAt` on the open unit square.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-- Distance bound for points along a segment: if `u ∈ [x, x + h.1]` and `‖h‖ < threshold`,
then `dist (u, y + h.2) (x, y) < threshold`. -/
lemma dist_segment_bound {x y : ℝ} {h : ℝ × ℝ} {u : ℝ} {threshold : ℝ}
    (hu : u ∈ Set.uIcc x (x + h.1)) (hnorm : ‖h‖ < threshold) :
    dist (u, y + h.2) (x, y) < threshold := by
  have hu_le : |u - x| ≤ |h.1| := by
    have := Set.abs_sub_left_of_mem_uIcc hu
    simp only [add_sub_cancel_left] at this
    exact this
  have hmax : max |u - x| |h.2| ≤ max |h.1| |h.2| := max_le_max hu_le le_rfl
  have hdist_le : dist (u, y + h.2) (x, y) ≤ ‖h‖ := by
    simp only [Prod.dist_eq, Real.dist_eq, Prod.norm_def, Real.norm_eq_abs, add_sub_cancel_left]
    exact hmax
  exact lt_of_le_of_lt hdist_le hnorm

/-- If `f : ℝ × ℝ → ℝ` has partial derivatives `fx`, `fy` at every point of an open set `s`, and
`fx`, `fy` are continuous at `p ∈ s`, then `f` has Fréchet derivative
`(h₁, h₂) ↦ fx p · h₁ + fy p · h₂` at `p`.

The `x`-increment is controlled by the mean value theorem and continuity of `fx`, the
`y`-increment by the derivative in `y` at `p`. -/
lemma hasFDerivAt_of_partial_continuous
    {f fx fy : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hs : IsOpen s) (hp : p ∈ s)
    (hx : ∀ q ∈ s, HasDerivAt (fun u => f (u, q.2)) (fx q) q.1)
    (hy : ∀ q ∈ s, HasDerivAt (fun v => f (q.1, v)) (fy q) q.2)
    (hfx : ContinuousAt fx p) (hfy : ContinuousAt fy p) :
    HasFDerivAt f
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  classical
  rcases p with ⟨x, y⟩
  have hball : ∃ r > 0, Metric.ball (x, y) r ⊆ s := by
    rcases (Metric.isOpen_iff.mp hs (x, y) hp) with ⟨r, hr_pos, hr⟩
    exact ⟨r, hr_pos, hr⟩
  obtain ⟨r, hr_pos, hr_subset⟩ := hball
  -- Use the little-o characterization of HasFDerivAt.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- The remainder term, split into x- and y-parts.
  have h12 :
      (fun h : ℝ × ℝ =>
        f (x + h.1, y + h.2) - f (x, y + h.2) - fx (x, y) * h.1) =o[nhds 0]
        fun h => h.1 := by
    refine (Asymptotics.isLittleO_iff.2 ?_)
    intro ε hε
    -- Continuity of fx controls variation in a small neighborhood.
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousAt_iff.mp hfx) ε hε
    have hδ_pos : 0 < min r δ₁ := lt_min hr_pos hδ₁_pos
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos) ?_
    intro h hh
    have hnorm : ‖h‖ < min r δ₁ := by
      have hdist : dist h 0 < min r δ₁ := by
        simpa [Metric.mem_ball] using hh
      simpa [dist_eq_norm] using hdist
    have hnorm_r : ‖h‖ < r := lt_of_lt_of_le hnorm (min_le_left _ _)
    have hnorm_δ : ‖h‖ < δ₁ := lt_of_lt_of_le hnorm (min_le_right _ _)
    -- Set up the mean value theorem on the segment in the x-direction.
    set seg : Set ℝ := Set.uIcc x (x + h.1)
    let g : ℝ → ℝ := fun u => f (u, y + h.2) - fx (x, y) * u
    have h_diff : ∀ u ∈ seg, DifferentiableAt ℝ g u := by
      intro u hu
      have hu' : u ∈ Set.uIcc x (x + h.1) := by simpa [seg] using hu
      have hu_dist : dist (u, y + h.2) (x, y) < r := dist_segment_bound hu' hnorm_r
      have hu_mem : (u, y + h.2) ∈ s := hr_subset (by simpa [Metric.mem_ball] using hu_dist)
      have hxu : HasDerivAt (fun u => f (u, y + h.2)) (fx (u, y + h.2)) u :=
        hx (u, y + h.2) hu_mem
      have hconst : HasDerivAt (fun u => fx (x, y) * u) (fx (x, y)) u := by
        simpa using (hasDerivAt_const_mul (fx (x, y)) (x := u))
      exact (hxu.sub hconst).differentiableAt
    have h_deriv_bound : ∀ u ∈ seg, ‖deriv g u‖ ≤ ε := by
      intro u hu
      have hu' : u ∈ Set.uIcc x (x + h.1) := by simpa [seg] using hu
      -- Get distance bound w.r.t. min r δ₁, then derive both < r and < δ₁
      have hu_dist_min : dist (u, y + h.2) (x, y) < min r δ₁ := dist_segment_bound hu' hnorm
      have hu_dist_r : dist (u, y + h.2) (x, y) < r :=
        lt_of_lt_of_le hu_dist_min (min_le_left _ _)
      have hu_dist_δ : dist (u, y + h.2) (x, y) < δ₁ :=
        lt_of_lt_of_le hu_dist_min (min_le_right _ _)
      have hu_mem : (u, y + h.2) ∈ s := hr_subset (by simpa [Metric.mem_ball] using hu_dist_r)
      have hxu : HasDerivAt (fun u => f (u, y + h.2)) (fx (u, y + h.2)) u :=
        hx (u, y + h.2) hu_mem
      have hconst : HasDerivAt (fun u => fx (x, y) * u) (fx (x, y)) u := by
        simpa using (hasDerivAt_const_mul (fx (x, y)) (x := u))
      have hderiv : deriv g u = fx (u, y + h.2) - fx (x, y) := by
        change deriv ((fun u => f (u, y + h.2)) - fun u => fx (x, y) * u) u =
          fx (u, y + h.2) - fx (x, y)
        exact (hxu.sub hconst).deriv
      have hfx_dist : dist (fx (u, y + h.2)) (fx (x, y)) < ε := hδ₁ hu_dist_δ
      have hfx_norm : ‖fx (u, y + h.2) - fx (x, y)‖ ≤ ε := by
        simpa [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using (le_of_lt hfx_dist)
      simpa [hderiv] using hfx_norm
    have h_mvt :=
      Convex.norm_image_sub_le_of_norm_deriv_le (s := seg) (f := g) (C := ε)
        h_diff h_deriv_bound (convex_uIcc x (x + h.1))
        (Set.left_mem_uIcc (a := x) (b := x + h.1))
        (Set.right_mem_uIcc (a := x) (b := x + h.1))
    -- Rewrite the mean value bound to the desired remainder.
    have h_main :
        ‖f (x + h.1, y + h.2) - f (x, y + h.2) - fx (x, y) * h.1‖ ≤ ε * ‖h.1‖ := by
      have heq : g (x + h.1) - g x = f (x + h.1, y + h.2) - f (x, y + h.2) - fx (x, y) * h.1 := by
        simp only [g]; ring
      rw [← heq]; convert h_mvt using 2
      simp [Real.norm_eq_abs]
    exact h_main
  have h2 :
      (fun h : ℝ × ℝ =>
        f (x, y + h.2) - f (x, y) - fy (x, y) * h.2) =o[nhds 0]
        fun h => h.2 := by
    -- Direct from the 1D derivative in the second coordinate.
    have hy' : HasDerivAt (fun v => f (x, v)) (fy (x, y)) y := hy (x, y) hp
    have h1 :
        (fun h : ℝ => f (x, y + h) - f (x, y) - fy (x, y) * h) =o[nhds (0 : ℝ)]
          fun h => h := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
        mul_assoc] using (hasDerivAt_iff_isLittleO_nhds_zero.mp hy')
    -- Lift to the product filter.
    have h2_prod :
        (fun h : ℝ × ℝ => f (x, y + h.2) - f (x, y) - fy (x, y) * h.2) =o[nhds (0 : ℝ) ×ˢ nhds (0 : ℝ)]
          fun h => h.2 := by
      change
        ((fun h : ℝ => f (x, y + h) - f (x, y) - fy (x, y) * h) ∘ Prod.snd)
          =o[nhds (0 : ℝ) ×ˢ nhds (0 : ℝ)] ((fun h : ℝ => h) ∘ Prod.snd)
      exact Asymptotics.IsLittleO.comp_snd (l := nhds (0 : ℝ)) (l' := nhds (0 : ℝ)) h1
    rw [nhds_prod_eq]; exact h2_prod
  have h12' :
      (fun h : ℝ × ℝ =>
        f (x + h.1, y + h.2) - f (x, y + h.2) - fx (x, y) * h.1) =o[nhds 0]
        fun h => h := by
    simpa using h12.trans_isBigO
      (Asymptotics.isBigO_fst_prod' (f' := fun h : ℝ × ℝ => h) (l := nhds 0))
  have h2' :
      (fun h : ℝ × ℝ =>
        f (x, y + h.2) - f (x, y) - fy (x, y) * h.2) =o[nhds 0]
        fun h => h := by
    simpa using h2.trans_isBigO
      (Asymptotics.isBigO_snd_prod' (f' := fun h : ℝ × ℝ => h) (l := nhds 0))
  -- Sum of the two little-o terms.
  have hsum :
      (fun h : ℝ × ℝ =>
        (f (x + h.1, y + h.2) - f (x, y + h.2) - fx (x, y) * h.1) +
        (f (x, y + h.2) - f (x, y) - fy (x, y) * h.2)) =o[nhds 0]
        fun h => h := by
    simpa using h12'.add h2'
  have hsum' :
      (fun h : ℝ × ℝ =>
        f (x + h.1, y + h.2) - f (x, y) - (fx (x, y) * h.1 + fy (x, y) * h.2)) =o[nhds 0]
        fun h => h := by
    convert hsum using 2; ring
  change
    (fun h : ℝ × ℝ =>
      f (x + h.1, y + h.2) - f (x, y) -
        (fx (x, y) * h.1 + fy (x, y) * h.2)) =o[nhds 0] fun h => h
  exact hsum'

/-- For `|ρ| < 1` and `x, y ∈ (0,1)`, `J(·, ·; ρ)` is Fréchet differentiable at `(x, y)`, with
partial derivatives `Φ((Φ⁻¹(y) - ρ Φ⁻¹(x))/√(1 - ρ²))` and `Φ((Φ⁻¹(x) - ρ Φ⁻¹(y))/√(1 - ρ²))`. -/
lemma borellJ_hasFDerivAt (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    HasFDerivAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
      (stdNormalCDF ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
        Real.sqrt (1 - ρ^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      stdNormalCDF ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
        Real.sqrt (1 - ρ^2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  -- The partial derivatives as functions on ℝ × ℝ
  let fx : ℝ × ℝ → ℝ := fun p =>
    stdNormalCDF ((stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
      Real.sqrt (1 - ρ^2))
  let fy : ℝ × ℝ → ℝ := fun p =>
    stdNormalCDF ((stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
      Real.sqrt (1 - ρ^2))
  have hx' : ∀ q ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
      HasDerivAt (fun u => borellJ u q.2 ρ) (fx q) q.1 := by
    intro q hq
    have hxq : 0 < q.1 ∧ q.1 < 1 := hq.1
    have hyq : 0 < q.2 ∧ q.2 < 1 := hq.2
    simpa [fx] using (borellJ_hasDerivAt_x q.1 q.2 ρ hρ hxq hyq)
  have hy' : ∀ q ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
      HasDerivAt (fun v => borellJ q.1 v ρ) (fy q) q.2 := by
    intro q hq
    have hxq : 0 < q.1 ∧ q.1 < 1 := hq.1
    have hyq : 0 < q.2 ∧ q.2 < 1 := hq.2
    simpa [fy] using (borellJ_hasDerivAt_y q.1 q.2 ρ hρ hxq hyq)
  have hfx : ContinuousAt fx (x, y) := by
    have hqx : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.1) (x, y) := by
      change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.1) (x, y)
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x, y))
        (hg := stdNormalQuantile_continuousAt hx.1 hx.2) (hf := continuousAt_fst)
    have hqy : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.2) (x, y) := by
      change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.2) (x, y)
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (x, y))
        (hg := stdNormalQuantile_continuousAt hy.1 hy.2) (hf := continuousAt_snd)
    have hnum : ContinuousAt
        (fun p : ℝ × ℝ => stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) (x, y) :=
      hqy.sub (hqx.const_mul ρ)
    have hdiv : ContinuousAt
        (fun p : ℝ × ℝ =>
          (stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
            Real.sqrt (1 - ρ^2)) (x, y) := hnum.div_const _
    change ContinuousAt (stdNormalCDF ∘ fun p : ℝ × ℝ =>
      (stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
        Real.sqrt (1 - ρ^2)) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ =>
        (stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
          Real.sqrt (1 - ρ^2)) (x := (x, y))
      (hg := stdNormalCDF_continuous.continuousAt) (hf := hdiv)
  have hfy : ContinuousAt fy (x, y) := by
    have hqx : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.1) (x, y) := by
      change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.1) (x, y)
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x, y))
        (hg := stdNormalQuantile_continuousAt hx.1 hx.2) (hf := continuousAt_fst)
    have hqy : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.2) (x, y) := by
      change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.2) (x, y)
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (x, y))
        (hg := stdNormalQuantile_continuousAt hy.1 hy.2) (hf := continuousAt_snd)
    have hnum : ContinuousAt
        (fun p : ℝ × ℝ => stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) (x, y) :=
      hqx.sub (hqy.const_mul ρ)
    have hdiv : ContinuousAt
        (fun p : ℝ × ℝ =>
          (stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
            Real.sqrt (1 - ρ^2)) (x, y) := hnum.div_const _
    change ContinuousAt (stdNormalCDF ∘ fun p : ℝ × ℝ =>
      (stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
        Real.sqrt (1 - ρ^2)) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ =>
        (stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
          Real.sqrt (1 - ρ^2)) (x := (x, y))
      (hg := stdNormalCDF_continuous.continuousAt) (hf := hdiv)
  have hmem : (x, y) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := ⟨hx, hy⟩
  simpa [fx, fy] using
    (hasFDerivAt_of_partial_continuous (s := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
      (hs := isOpen_Ioo.prod isOpen_Ioo) (hp := hmem)
      hx' hy' hfx hfy)


end Gaussian
