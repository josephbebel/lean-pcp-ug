import UniqueGames.EldanMoshkovitz.Slab.DoubleLimit
import UniqueGames.EldanMoshkovitz.Slab.EquatorialLimit
import Gaussian.Sphere.Transitivity
import Gaussian.Measure.Moments

/-!
# The two-slab limit for an arbitrary pair of normals

This file extends the codimension-two slab limit from the two coordinate normals to two nonzero,
non-collinear normals `x, y` (`tendsto_double_slab_integral_of_noncollinear`): with
`ρ = ⟨x/|x|, y/|y|⟩`, `ε⁻² 𝔼_θ [1{|⟨x,θ⟩| ≤ ε, |⟨y,θ⟩| ≤ ε} G(θ)]` tends to
`(2N/π) / (|x| |y| √(1 - ρ²))` times an equatorial average of `G` in a rotated frame.  The
angular test is kept as it is.  After an orthogonal change of frame, the two active Gaussian
coordinates are changed by the paper's two-dimensional affine map, whose Jacobian gives the
factor `1 / (|x| |y| √(1 - ρ²))`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-! ## The affine change of the two active Gaussian coordinates -/

lemma integral_comp_pair_affine {H : ℝ → ℝ → ℝ} {c a b δ ρ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (∫ s, ∫ t, H s t) =
      (c ^ 2 / (a * b * δ)) *
        ∫ u, ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
  have hca : 0 < c / a := div_pos hc ha
  have hcbδ : 0 < c / (b * δ) := div_pos hc (mul_pos hb hδ)
  have hinner : ∀ u : ℝ, ∫ t, H (c * (u / a)) t =
      (c / (b * δ)) * ∫ v,
        H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
    intro u
    let d : ℝ := -c * ρ * u / (a * δ)
    have hscale := Measure.integral_comp_mul_left
      (fun t : ℝ => H (c * (u / a)) (t + d)) (c / (b * δ))
    have htranslate :=
      (MeasureTheory.measurePreserving_add_right volume d).integral_comp
        (MeasurableEquiv.addRight d).measurableEmbedding
        (fun t : ℝ => H (c * (u / a)) t)
    have hscale' :
        ∫ v, H (c * (u / a)) ((c / (b * δ)) * v + d) =
          (b * δ / c) * ∫ t, H (c * (u / a)) (t + d) := by
      have h := hscale
      rw [abs_of_pos (inv_pos.mpr hcbδ)] at h
      simpa [smul_eq_mul, div_eq_mul_inv, inv_div] using h
    have htrans' : ∫ t, H (c * (u / a)) (t + d) =
        ∫ t, H (c * (u / a)) t := by
      simpa using htranslate
    rw [htrans'] at hscale'
    have harg : ∀ v : ℝ,
        (c / (b * δ)) * v + d =
          c * (v / (b * δ) - ρ * u / (a * δ)) := by
      intro v
      dsimp [d]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hδ]
      ring
    have hrewrite :
        (fun v : ℝ => H (c * (u / a)) ((c / (b * δ)) * v + d)) =
          (fun v : ℝ =>
            H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ)))) := by
      funext v
      rw [harg]
    rw [hrewrite] at hscale'
    calc
      ∫ t, H (c * (u / a)) t =
          (c / (b * δ)) * ((b * δ / c) * ∫ t, H (c * (u / a)) t) := by
              field_simp [ne_of_gt hc, ne_of_gt hb, ne_of_gt hδ]
      _ = (c / (b * δ)) * ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
            rw [hscale']
  have houter := Measure.integral_comp_mul_left
    (fun s : ℝ => ∫ t, H s t) (c / a)
  rw [abs_of_pos (inv_pos.mpr hca)] at houter
  have houter' : ∫ u, ∫ t, H (c * (u / a)) t =
      (a / c) * ∫ s, ∫ t, H s t := by
    calc
      ∫ u, ∫ t, H (c * (u / a)) t =
          ∫ u, ∫ t, H ((c / a) * u) t := by
            apply integral_congr_ae
            filter_upwards [] with u
            apply integral_congr_ae
            filter_upwards [] with t
            congr 1
            ring
      _ = (a / c) * ∫ s, ∫ t, H s t := by
            simpa [smul_eq_mul, div_eq_mul_inv, inv_div] using houter
  have hcoef : c / a * (c / (b * δ)) = c ^ 2 / (a * b * δ) := by
    field_simp [ne_of_gt hc, ne_of_gt ha, ne_of_gt hb, ne_of_gt hδ]
  calc
    ∫ s, ∫ t, H s t =
        (c / a) * (∫ u, ∫ t, H (c * (u / a)) t) := by
          rw [houter']
          field_simp [ne_of_gt hc, ne_of_gt ha]
    _ = (c / a) * ∫ u, (c / (b * δ)) * ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with u
          rw [hinner u]
    _ = ∫ u, (c / a) * ((c / (b * δ)) * ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ)))) := by
          symm
          exact integral_const_mul (c / a)
            (fun u : ℝ => (c / (b * δ)) * ∫ v,
              H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))))
    _ = ∫ u, (c ^ 2 / (a * b * δ)) * ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
          apply integral_congr_ae
          filter_upwards [] with u
          rw [← mul_assoc, hcoef]
    _ = (c ^ 2 / (a * b * δ)) *
        ∫ u, ∫ v,
          H (c * (u / a)) (c * (v / (b * δ) - ρ * u / (a * δ))) := by
          rw [integral_const_mul]

/-! ## The scaled pair condition -/

lemma scaled_coordinate_condition_general {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (u s t : ℝ) :
    |(Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
        (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * u)| ≤ ε ↔
      u ^ 2 ≤ 1 + ε ^ 2 * (s ^ 2 + t ^ 2) := by
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hr : 0 < radialNorm y := by
    change 0 < Real.sqrt (y ⬝ᵥ y)
    exact Real.sqrt_pos.2 hq
  have her : 0 < ε * radialNorm y := mul_pos hε hr
  have hr2 : radialNorm y ^ 2 = y ⬝ᵥ y := by
    simp [radialNorm]
    exact Real.sq_sqrt hq.le
  let D : ℝ := y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
      (ε * radialNorm y * t) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_nonneg (ε * radialNorm y * s),
      sq_nonneg (ε * radialNorm y * t)]
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hDsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
  have hrew :
      |(Real.sqrt D)⁻¹ * (ε * radialNorm y * u)| ≤ ε ↔
        ε * radialNorm y * |u| ≤ ε * Real.sqrt D := by
    rw [abs_mul, abs_inv, abs_of_pos hsqrt, abs_mul, abs_of_pos her]
    have hform :
        (Real.sqrt D)⁻¹ * (ε * radialNorm y * |u|) =
          (ε * radialNorm y * |u|) / Real.sqrt D := by
      rw [div_eq_mul_inv]
      ring
    rw [hform]
    exact div_le_iff₀ hsqrt
  have hrew2 :
      ε * radialNorm y * |u| ≤ ε * Real.sqrt D ↔
        radialNorm y * |u| ≤ Real.sqrt D := by
    constructor
    · intro h
      have h' : ε * (radialNorm y * |u|) ≤ ε * Real.sqrt D := by
        simpa [mul_assoc] using h
      exact le_of_mul_le_mul_left h' hε
    · intro h
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_left h hε.le)
  have hrew3 :
      radialNorm y * |u| ≤ Real.sqrt D ↔
        (radialNorm y * |u|) ^ 2 ≤ (Real.sqrt D) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (le_of_lt hr) (abs_nonneg u))
      (Real.sqrt_nonneg D)).symm
  have hrew4 :
      (radialNorm y * |u|) ^ 2 ≤ (Real.sqrt D) ^ 2 ↔
        u ^ 2 ≤ 1 + ε ^ 2 * (s ^ 2 + t ^ 2) := by
    rw [hDsq]
    dsimp [D]
    rw [mul_pow, sq_abs, ← hr2]
    constructor
    · intro h
      have h' : radialNorm y ^ 2 * u ^ 2 ≤
          radialNorm y ^ 2 * (1 + ε ^ 2 * (s ^ 2 + t ^ 2)) := by
        calc
          radialNorm y ^ 2 * u ^ 2 ≤
              radialNorm y ^ 2 + (ε * radialNorm y * s) ^ 2 +
                (ε * radialNorm y * t) ^ 2 := h
          _ = radialNorm y ^ 2 * (1 + ε ^ 2 * (s ^ 2 + t ^ 2)) := by ring
      exact le_of_mul_le_mul_left h' (sq_pos_of_pos hr)
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (radialNorm y))
      calc
        radialNorm y ^ 2 * u ^ 2 ≤
            radialNorm y ^ 2 * (1 + ε ^ 2 * (s ^ 2 + t ^ 2)) := h'
        _ = radialNorm y ^ 2 + (ε * radialNorm y * s) ^ 2 +
              (ε * radialNorm y * t) ^ 2 := by ring
  rw [show (Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
          (ε * radialNorm y * t) ^ 2)) = Real.sqrt D by rfl]
  exact hrew.trans (hrew2.trans (hrew3.trans hrew4))

lemma scaled_pair_condition {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε a b δ ρ : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (u v : ℝ) :
    (|a * normalizePi
        (doubleExtendLast y
          (ε * radialNorm y * (u / a))
          (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
        (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * normalizePi
          (doubleExtendLast y
            (ε * radialNorm y * (u / a))
            (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
          (Fin.castSucc (Fin.last N)) +
        δ * normalizePi
          (doubleExtendLast y
            (ε * radialNorm y * (u / a))
            (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
          (Fin.last (N + 1)))| ≤ ε) ↔
      (u ^ 2 ≤ 1 + ε ^ 2 *
          ((u / a) ^ 2 + (v / (b * δ) - ρ * u / (a * δ)) ^ 2) ∧
        v ^ 2 ≤ 1 + ε ^ 2 *
          ((u / a) ^ 2 + (v / (b * δ) - ρ * u / (a * δ)) ^ 2)) := by
  let s : ℝ := u / a
  let t : ℝ := v / (b * δ) - ρ * u / (a * δ)
  have hleft :
      |a * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
          (ε * radialNorm y * t)) (Fin.castSucc (Fin.last N))| ≤ ε ↔
        |(Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
            (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * u)| ≤ ε := by
    rw [normalizePi_doubleExtendLast_secondLast]
    dsimp [s]
    field_simp [ne_of_gt ha]
  have hright :
      |b * (ρ * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
          (ε * radialNorm y * t)) (Fin.castSucc (Fin.last N)) +
        δ * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
          (ε * radialNorm y * t)) (Fin.last (N + 1)))| ≤ ε ↔
        |(Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
            (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * v)| ≤ ε := by
    have hnum :
        b * (ρ * (ε * radialNorm y * s) +
          δ * (ε * radialNorm y * t)) = ε * radialNorm y * v := by
      dsimp [s, t]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hδ]; ring
    rw [normalizePi_doubleExtendLast_secondLast,
      normalizePi_doubleExtendLast_last]
    have hinner :
        b * (ρ * ((Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
            (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * s)) +
          δ * ((Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
            (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * t))) =
        (Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
          (ε * radialNorm y * t) ^ 2))⁻¹ * (ε * radialNorm y * v) := by
      calc
        _ = (Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * s) ^ 2 +
            (ε * radialNorm y * t) ^ 2))⁻¹ *
            (b * (ρ * (ε * radialNorm y * s) +
              δ * (ε * radialNorm y * t))) := by ring
        _ = _ := by rw [hnum]
    rw [hinner]
  rw [show (ε * radialNorm y * (u / a)) = ε * radialNorm y * s by rfl,
    show (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))) =
      ε * radialNorm y * t by rfl, hleft, hright,
    scaled_coordinate_condition_general hy hε u s t,
    scaled_coordinate_condition_general hy hε v s t]

/-- Pointwise limit, for a fixed tail `y`, of the slab integrand after the two-coordinate affine
change of variables, as `ε → 0⁺`, at every `(u, v)` with `|u| ≠ 1` and `|v| ≠ 1`. -/

lemma tendsto_double_pair_scaled_integrand {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G)
    {y : Fin N → ℝ} (hy : y ≠ 0)
    {Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ}
    {a b δ ρ : ℝ} (hεa : 0 < a) (hεb : 0 < b) (hδ : 0 < δ)
    (u v : ℝ) (hu : |u| ≠ 1) (hv : |v| ≠ 1) :
    Tendsto
      (fun ε : ℝ =>
        gaussianPDFReal 0 1 (ε * radialNorm y * (u / a)) *
          (gaussianPDFReal 0 1
              (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))) *
            (if
              |a * normalizePi (doubleExtendLast y
                  (ε * radialNorm y * (u / a))
                  (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                  (Fin.castSucc (Fin.last N))| ≤ ε ∧
              |b * (ρ * normalizePi (doubleExtendLast y
                    (ε * radialNorm y * (u / a))
                    (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                    (Fin.castSucc (Fin.last N)) +
                  δ * normalizePi (doubleExtendLast y
                    (ε * radialNorm y * (u / a))
                    (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                    (Fin.last (N + 1)))| ≤ ε
             then G (Q *ᵥ normalizePi (doubleExtendLast y
                  (ε * radialNorm y * (u / a))
                  (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ)))))
             else 0)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          (if |u| ≤ 1 ∧ |v| ≤ 1 then
            G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)) else 0)))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let s : ℝ := u / a
  let t : ℝ := v / (b * δ) - ρ * u / (a * δ)
  let C : ℝ → Prop := fun ε =>
    |a * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
        (ε * radialNorm y * t)) (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
          (ε * radialNorm y * t)) (Fin.castSucc (Fin.last N)) +
        δ * normalizePi (doubleExtendLast y (ε * radialNorm y * s)
          (ε * radialNorm y * t)) (Fin.last (N + 1)))| ≤ ε
  have hCeq : ∀ ε : ℝ, 0 < ε →
      (C ε ↔ (u ^ 2 ≤ 1 + ε ^ 2 * (s ^ 2 + t ^ 2) ∧
        v ^ 2 ≤ 1 + ε ^ 2 * (s ^ 2 + t ^ 2))) := by
    intro ε hε
    dsimp [C]
    simpa [s, t] using
      (scaled_pair_condition (y := y) hy hε hεa hεb hδ u v)
  have hterm : Tendsto (fun ε : ℝ => ε ^ 2 * (s ^ 2 + t ^ 2)) l (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun ε : ℝ => ε ^ 2) l (𝓝 (0 : ℝ)) := by
      have h := hid.pow 2
      norm_num at h
      exact h
    have h := hpow.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => s ^ 2 + t ^ 2) l (𝓝 (s ^ 2 + t ^ 2)))
    simpa using h
  have hpos : ∀ᶠ ε in l, 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε
  have hindicator : Tendsto (fun ε : ℝ => if C ε then (1 : ℝ) else 0) l
      (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0)) := by
    have hcases_u : |u| < 1 ∨ 1 < |u| := lt_or_gt_of_ne hu
    have hcases_v : |v| < 1 ∨ 1 < |v| := lt_or_gt_of_ne hv
    have hzero_u {hu2 : 1 < u ^ 2} : ∀ᶠ ε in l, ¬ C ε := by
      have hsmall : ∀ᶠ ε in l, ε ^ 2 * (s ^ 2 + t ^ 2) < u ^ 2 - 1 :=
        hterm.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [hpos, hsmall] with ε hε hs
      intro hC
      have hsc := (hCeq ε hε).mp hC
      nlinarith [hsc.1]
    have hzero_v {hv2 : 1 < v ^ 2} : ∀ᶠ ε in l, ¬ C ε := by
      have hsmall : ∀ᶠ ε in l, ε ^ 2 * (s ^ 2 + t ^ 2) < v ^ 2 - 1 :=
        hterm.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [hpos, hsmall] with ε hε hs
      intro hC
      have hsc := (hCeq ε hε).mp hC
      nlinarith [hsc.2]
    have htrue {hu_lt : |u| < 1} {hv_lt : |v| < 1} :
        ∀ᶠ ε in l, C ε := by
      have hu2 : u ^ 2 < 1 := by
        have h := (sq_lt_sq (a := u) (b := (1 : ℝ))).2 (by simpa using hu_lt)
        simpa using h
      have hv2 : v ^ 2 < 1 := by
        have h := (sq_lt_sq (a := v) (b := (1 : ℝ))).2 (by simpa using hv_lt)
        simpa using h
      have hsmall_u : ∀ᶠ ε in l, ε ^ 2 * (s ^ 2 + t ^ 2) < 1 - u ^ 2 :=
        hterm.eventually (eventually_lt_nhds (by linarith))
      have hsmall_v : ∀ᶠ ε in l, ε ^ 2 * (s ^ 2 + t ^ 2) < 1 - v ^ 2 :=
        hterm.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [hpos, hsmall_u, hsmall_v] with ε hε hs_u hs_v
      apply (hCeq ε hε).2
      constructor <;> nlinarith
    rcases hcases_u with hu_lt | hu_gt
    · rcases hcases_v with hv_lt | hv_gt
      · have htarget : (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0) = 1 := by
          simp [le_of_lt hu_lt, le_of_lt hv_lt]
        rw [htarget]
        have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1) :=
          tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [htrue (hu_lt := hu_lt) (hv_lt := hv_lt)] with ε hε
        simp [hε]
      · have hv2 : 1 < v ^ 2 := by
          have h := (sq_lt_sq (a := (1 : ℝ)) (b := v)).2 (by simpa using hv_gt)
          simpa using h
        have htarget : (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0) = 0 := by
          simp [not_le_of_gt hv_gt]
        rw [htarget]
        have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [hzero_v (hv2 := hv2)] with ε hε
        simp [hε]
    · have hu2 : 1 < u ^ 2 := by
        have h := (sq_lt_sq (a := (1 : ℝ)) (b := u)).2 (by simpa using hu_gt)
        simpa using h
      have htarget : (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0) = 0 := by
        simp [not_le_of_gt hu_gt]
      rw [htarget]
      have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
      refine hconst.congr' ?_
      filter_upwards [hzero_u (hu2 := hu2)] with ε hε
      simp [hε]
  have hpath := tendsto_normalizePi_doubleExtendLast_scaled hy s t
  have hQcont : Continuous (fun z : Fin (N + 2) → ℝ => Q *ᵥ z) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hrotpath : Tendsto
      (fun ε : ℝ => Q *ᵥ normalizePi (doubleExtendLast y
        (ε * radialNorm y * s) (ε * radialNorm y * t))) l
      (𝓝 (Q *ᵥ equatorialEmbedding2 N (normalizePi y))) := by
    have h := (hQcont.continuousAt : ContinuousAt
      (fun z : Fin (N + 2) → ℝ => Q *ᵥ z)
      (equatorialEmbedding2 N (normalizePi y))).tendsto.comp hpath
    simpa [Function.comp_def, l] using h
  have hGpath := (hG.continuousAt : ContinuousAt G
      (Q *ᵥ equatorialEmbedding2 N (normalizePi y))).tendsto.comp hrotpath
  let hpdf0 : Tendsto (fun z : ℝ => gaussianPDFReal 0 1 z) (𝓝 (0 : ℝ))
      (𝓝 p0) := by
    have hcont : Continuous (fun z : ℝ => gaussianPDFReal 0 1 z) := by
      unfold gaussianPDFReal
      fun_prop
    have h := (hcont.continuousAt : ContinuousAt
      (fun z : ℝ => gaussianPDFReal 0 1 z) (0 : ℝ))
    simpa [p0, Gaussian.gaussianPDFReal_standard_eq] using h.tendsto
  have hargu : Tendsto (fun ε : ℝ => ε * radialNorm y * s) l (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hid.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => radialNorm y * s) l (𝓝 (radialNorm y * s)))
    simpa [mul_assoc] using h
  have hargt : Tendsto (fun ε : ℝ => ε * radialNorm y * t) l (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := hid.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => radialNorm y * t) l (𝓝 (radialNorm y * t)))
    simpa [mul_assoc] using h
  have hpdfs := hpdf0.comp hargu
  have hpdft := hpdf0.comp hargt
  have hfactor : Tendsto (fun ε : ℝ =>
      if C ε then G (Q *ᵥ normalizePi (doubleExtendLast y
        (ε * radialNorm y * s) (ε * radialNorm y * t))) else 0) l
      (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then
        G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)) else 0)) := by
    have hI : Tendsto (fun ε : ℝ => if C ε then (1 : ℝ) else 0) l
        (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0)) := hindicator
    have hprod := hI.mul hGpath
    simpa [C, mul_ite] using hprod
  have hfull := hpdfs.mul (hpdft.mul hfactor)
  simpa [s, t, C, p0, l] using hfull

/-- Limit, for a fixed tail `y`, of the double integral over the two active coordinates after the
affine change of variables, by dominated convergence. -/

theorem tendsto_double_pair_scaled_integral {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G)
    {y : Fin N → ℝ} (hy : y ≠ 0)
    {Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ}
    (hQ : IsCoIsometry Q) {a b δ ρ : ℝ}
    (hεa : 0 < a) (hεb : 0 < b) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ => ∫ u, ∫ v,
        gaussianPDFReal 0 1 (ε * radialNorm y * (u / a)) *
          (gaussianPDFReal 0 1
              (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))) *
            (if
              |a * normalizePi (doubleExtendLast y
                  (ε * radialNorm y * (u / a))
                  (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                  (Fin.castSucc (Fin.last N))| ≤ ε ∧
              |b * (ρ * normalizePi (doubleExtendLast y
                    (ε * radialNorm y * (u / a))
                    (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                    (Fin.castSucc (Fin.last N)) +
                  δ * normalizePi (doubleExtendLast y
                    (ε * radialNorm y * (u / a))
                    (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ))))
                    (Fin.last (N + 1)))| ≤ ε
             then G (Q *ᵥ normalizePi (doubleExtendLast y
                  (ε * radialNorm y * (u / a))
                  (ε * radialNorm y * (v / (b * δ) - ρ * u / (a * δ)))))
             else 0)) ∂volume ∂volume)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (4 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let Ccond : ℝ → (ℝ × ℝ) → Prop := fun ε z =>
    |a * normalizePi (doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
        (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
            (Fin.castSucc (Fin.last N)) +
        δ * normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
            (Fin.last (N + 1)))| ≤ ε
  let f : ℝ → (ℝ × ℝ) → ℝ := fun ε z =>
    gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
      (gaussianPDFReal 0 1
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
        (if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0))
  let g : (ℝ × ℝ) → ℝ := fun z =>
    p0 * (p0 * (if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then
      G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)) else 0))
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hraw : ∀ ε : ℝ, Continuous (fun z : ℝ × ℝ =>
      doubleExtendLast y (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ)))) := by
    intro ε
    let c : ℝ := ε * radialNorm y
    have hmap : Continuous (fun z : ℝ × ℝ =>
        (z.1 / a, z.2 / (b * δ) - ρ * z.1 / (a * δ))) := by
      fun_prop
    have h := (continuous_doubleExtendLast_pair y c).comp hmap
    simpa [c, Function.comp_def] using h
  have hfmeas : ∀ ε : ℝ, AEStronglyMeasurable (f ε) μbox := by
    intro ε
    have hnorm : Measurable (fun z : ℝ × ℝ =>
        normalizePi (doubleExtendLast y (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) :=
      measurable_normalizePi.comp (hraw ε).measurable
    have hleft : Measurable (fun z : ℝ × ℝ =>
        a * normalizePi (doubleExtendLast y (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
          (Fin.castSucc (Fin.last N))) :=
      measurable_const.mul ((measurable_pi_apply (Fin.castSucc (Fin.last N))).comp hnorm)
    have hright : Measurable (fun z : ℝ × ℝ =>
        b * (ρ * normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
            (Fin.castSucc (Fin.last N)) +
          δ * normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
            (Fin.last (N + 1)))) := by
      fun_prop
    have hcond : MeasurableSet {z : ℝ × ℝ | Ccond ε z} := by
      exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hright) measurable_const)
    have hQnorm : Measurable (fun z : ℝ × ℝ => Q *ᵥ
        normalizePi (doubleExtendLast y (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) := by
      exact (measurable_mulVec Q).comp hnorm
    have hite : Measurable (fun z : ℝ × ℝ =>
        if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0) :=
      Measurable.ite hcond (hG.measurable.comp hQnorm) measurable_const
    have hargu : Measurable (fun z : ℝ × ℝ =>
        ε * radialNorm y * (z.1 / a)) := by
      fun_prop
    have hargv : Measurable (fun z : ℝ × ℝ =>
        ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) := by
      fun_prop
    have hpdfu := (measurable_gaussianPDFReal 0 1).comp hargu
    have hpdfv := (measurable_gaussianPDFReal 0 1).comp hargv
    change AEStronglyMeasurable (fun z : ℝ × ℝ =>
      gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
        (gaussianPDFReal 0 1
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
          (if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0))) μbox
    have h := (hpdfu.mul (hpdfv.mul hite)).aestronglyMeasurable (μ := μbox)
    convert h using 1
    funext z
    rfl
  have hfbound : ∀ ε : ℝ, ∀ z : ℝ × ℝ, ‖f ε z‖ ≤ C * p0 ^ 2 := by
    intro ε z
    have hGz : ‖if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
        (ε * radialNorm y * (z.1 / a))
        (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0‖ ≤ C := by
      by_cases hc : Ccond ε z
      · simp only [ite_eq_left hc]
        have hbound := hGb (Q *ᵥ doubleExtendLast y
          (ε * radialNorm y * (z.1 / a))
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))
        rw [normalizePi_mulVec hQ] at hbound
        simpa [Real.norm_eq_abs] using hbound
      · simp only [ite_eq_right hc, norm_zero]
        exact hC
    have hpdfu : gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * (z.1 / a))
    have hpdfv : gaussianPDFReal 0 1
        (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * (z.1 / a))
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hinner : gaussianPDFReal 0 1
          (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
          ‖if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
            (ε * radialNorm y * (z.1 / a))
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0‖ ≤ p0 * C := by
      exact mul_le_mul hpdfv hGz (norm_nonneg _) hp0
    calc
      ‖f ε z‖ = gaussianPDFReal 0 1 (ε * radialNorm y * (z.1 / a)) *
          (gaussianPDFReal 0 1
            (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
            ‖if Ccond ε z then G (Q *ᵥ normalizePi (doubleExtendLast y
              (ε * radialNorm y * (z.1 / a))
              (ε * radialNorm y * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) else 0‖) := by
              rw [norm_mul, norm_mul]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfunonneg]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfvnonneg]
      _ ≤ p0 * (p0 * C) :=
        mul_le_mul hpdfu hinner
          (mul_nonneg hpdfvnonneg (norm_nonneg _)) hp0
      _ = C * p0 ^ 2 := by ring
  have hbound : ∀ᶠ ε in l, ∀ᵐ z ∂μbox, ‖f ε z‖ ≤ C * p0 ^ 2 := by
    filter_upwards [] with ε
    filter_upwards [] with z
    exact hfbound ε z
  have hDint : Integrable (fun _ : ℝ × ℝ => C * p0 ^ 2) μbox := by
    exact integrable_const _
  have hlim : ∀ᵐ z ∂μbox, Tendsto (fun ε => f ε z) l (𝓝 (g z)) := by
    have hb : ∀ᵐ z ∂μbox, |z.1| ≠ 1 ∧ |z.2| ≠ 1 := by
      simpa [μbox] using ae_double_box_away_from_boundary
    filter_upwards [hb] with z hz
    have h := tendsto_double_pair_scaled_integrand (Q := Q) (ρ := ρ)
      hG hy hεa hεb hδ
      z.1 z.2 hz.1 hz.2
    simpa [f, g, Ccond, l, p0] using h
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ => C * p0 ^ 2)
    (by filter_upwards [] with ε; exact hfmeas ε)
    hbound hDint hlim
  have hcalc : ∫ z, g z ∂μbox =
      4 * p0 ^ 2 * G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)) := by
    calc
      ∫ z, g z ∂μbox =
          ∫ z, if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then
            p0 * (p0 * G (Q *ᵥ equatorialEmbedding2 N (normalizePi y))) else 0 ∂μbox := by
              apply integral_congr_ae
              filter_upwards [] with z
              by_cases hz : |z.1| ≤ 1 ∧ |z.2| ≤ 1 <;> simp [g, hz]
      _ = 4 * (p0 * (p0 * G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)))) :=
        integral_unit_square_in_box _
      _ = 4 * p0 ^ 2 * G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)) := by ring
  have hDCT' : Tendsto (fun ε => ∫ z, f ε z ∂μbox) l
      (𝓝 (4 * p0 ^ 2 * G (Q *ᵥ equatorialEmbedding2 N (normalizePi y)))) := by
    simpa [hcalc] using hDCT
  have hκ : 0 ≤
      (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 + 2 * (1 / (b * δ)) ^ 2 := by
    positivity
  have hst : ∀ u v : ℝ,
      (u / a) ^ 2 + (v / (b * δ) - ρ * u / (a * δ)) ^ 2 ≤
        ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 + 2 * (1 / (b * δ)) ^ 2) *
          (u ^ 2 + v ^ 2) := by
    intro u v
    have hsq : (v / (b * δ) - ρ * u / (a * δ)) ^ 2 ≤
        2 * (v / (b * δ)) ^ 2 + 2 * (ρ * u / (a * δ)) ^ 2 := by
      nlinarith [sq_nonneg (v / (b * δ) + ρ * u / (a * δ))]
    calc
      (u / a) ^ 2 + (v / (b * δ) - ρ * u / (a * δ)) ^ 2 ≤
          (u / a) ^ 2 + 2 * (v / (b * δ)) ^ 2 +
            2 * (ρ * u / (a * δ)) ^ 2 := by linarith
      _ = ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2) * u ^ 2 +
          2 * (1 / (b * δ)) ^ 2 * v ^ 2 := by ring
      _ ≤ ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
          2 * (1 / (b * δ)) ^ 2) * (u ^ 2 + v ^ 2) := by
        have h1 : 0 ≤ (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 := by positivity
        have h2 : 0 ≤ 2 * (1 / (b * δ)) ^ 2 := by positivity
        nlinarith [mul_nonneg h1 (sq_nonneg v), mul_nonneg h2 (sq_nonneg u)]
  have hκterm : Tendsto (fun ε : ℝ => ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 + 2 * (1 / (b * δ)) ^ 2)) l (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun ε : ℝ => ε ^ 2) l (𝓝 (0 : ℝ)) := by
      have h := hid.pow 2
      norm_num at h
      exact h
    have h := hpow.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) l
      (𝓝 ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 + 2 * (1 / (b * δ)) ^ 2)))
    simpa using h
  have hsmall : ∀ᶠ ε in l, ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 + 2 * (1 / (b * δ)) ^ 2) < 1 / 4 :=
    hκterm.eventually (eventually_lt_nhds (by norm_num))
  have hsupport : ∀ {ε : ℝ} {z : ℝ × ℝ}, 0 < ε →
      ε ^ 2 * ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4 → f ε z ≠ 0 →
        |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
    intro ε z hε hεsmall hne
    by_cases hc : Ccond ε z
    · have hsc := (scaled_pair_condition (y := y) hy hε hεa hεb hδ z.1 z.2).mp (by
        simpa [Ccond] using hc)
      have hmul := mul_le_mul_of_nonneg_left (hst z.1 z.2) (sq_nonneg ε)
      have hsum : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := by
        by_cases hsumpos : 0 < z.1 ^ 2 + z.2 ^ 2
        · have hqmul := mul_lt_mul_of_pos_right hεsmall hsumpos
          nlinarith [hmul, hqmul, hsc.1, hsc.2]
        · have hsumzero : z.1 ^ 2 + z.2 ^ 2 = 0 := le_antisymm (le_of_not_gt hsumpos)
            (by positivity)
          linarith
      have hu2 : z.1 ^ 2 ≤ 4 := by
        nlinarith only [hsum, sq_nonneg z.2]
      have hv2 : z.2 ^ 2 ≤ 4 := by
        nlinarith only [hsum, sq_nonneg z.1]
      constructor
      · nlinarith [hu2, sq_abs z.1]
      · nlinarith [hv2, sq_abs z.2]
    · have hfzero : f ε z = 0 := by
        simp only [f, ite_eq_right hc, mul_zero]
      exact (hne hfzero).elim
  have heq : ∀ᶠ ε in l,
      (∫ z, f ε z ∂μbox) = ∫ u, ∫ v, f ε (u, v) ∂volume ∂volume := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεsmall hε
    have hint : Integrable (f ε) μbox := by
      refine (integrable_const (C * p0 ^ 2)).mono' (hfmeas ε) ?_
      filter_upwards [] with z
      exact hfbound ε z
    have hbox := integral_box_supported hint (fun z hne =>
      hsupport hε hεsmall hne)
    simpa [f, Ccond, μbox] using hbox.symm
  have hfinal := hDCT'.congr' heq
  simpa [f, Ccond, p0, l] using hfinal

/-- Polar factorization for the quadratic radial weight produced by the two-slab limit:
`∫⁻ G(y/|y|) |y|² dγ(y) = (∫⁻ |y|² dγ) · ∫⁻ G dσ`, with `σ` the uniform law on the sphere. -/

theorem lintegral_normalizePi_mul_radialNorm_sq_eq
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ 2) ∂(gaussianPi N) =
      (∫⁻ y, ENNReal.ofReal (radialNorm y ^ 2) ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let R : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (radialNorm y ^ 2)
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hR : Measurable R :=
    ENNReal.measurable_ofReal.comp (measurable_radialNorm.pow_const 2)
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hmp := measurePreserving_mulVec hQT
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      simp [R, radialNorm_mulVec hQT]
    have hcomp : ∀ y : Fin N → ℝ,
        W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y := by
      intro y
      simp [W]
      rw [hnorm]
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            exact (hcomp y).symm
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      exact normalizePi_mulVec (isCoIsometry_transpose hQ) y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    simp only [haarSphereAvg, R]
    exact congrArg (fun a => a * ENNReal.ofReal (radialNorm y ^ 2))
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ 2) ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

lemma integrable_normalizePi_mul_radialNorm_sq {N : ℕ}
    {G : (Fin N → ℝ) → ℝ} (hG : Continuous G) :
    Integrable (fun y : Fin N → ℝ => G (normalizePi y) * radialNorm y ^ 2)
      (gaussianPi N) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hmeas : Measurable (fun y : Fin N → ℝ =>
      G (normalizePi y) * radialNorm y ^ 2) :=
    (hG.measurable.comp measurable_normalizePi).mul
      (measurable_radialNorm.pow_const 2)
  have hrad := integrable_radialNorm_sq_gaussianPi (N := N)
  have hmajor : Integrable (fun y : Fin N → ℝ => C * radialNorm y ^ 2)
      (gaussianPi N) := hrad.const_mul C
  refine hmajor.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [] with y
  calc
    ‖G (normalizePi y) * radialNorm y ^ 2‖ =
        ‖G (normalizePi y)‖ * radialNorm y ^ 2 := by
          rw [norm_mul]
          congr 1
          simp [Real.norm_eq_abs]
    _ ≤ C * radialNorm y ^ 2 :=
      mul_le_mul_of_nonneg_right (hGb y) (sq_nonneg _)

theorem integral_normalizePi_mul_radialNorm_sq_of_nonneg
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) (hG_nonneg : ∀ x, 0 ≤ G x) :
    ∫ y, G (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) =
      (∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  have hWmeas : Measurable (fun y : Fin N → ℝ =>
      G (normalizePi y) * radialNorm y ^ 2) :=
    (hG.measurable.comp measurable_normalizePi).mul
      (measurable_radialNorm.pow_const 2)
  have hWnonneg : ∀ᵐ y ∂(gaussianPi N),
      0 ≤ G (normalizePi y) * radialNorm y ^ 2 :=
    ae_of_all _ (fun y => mul_nonneg (hG_nonneg _) (sq_nonneg _))
  have hWint := integrable_normalizePi_mul_radialNorm_sq hG
  have hGsmeas : Measurable G := hG.measurable
  have hGsint := integrable_sphereLaw_continuous hN hG
  have hlin := lintegral_normalizePi_mul_radialNorm_sq_eq hN
    (G := fun θ => ENNReal.ofReal (G θ)) (ENNReal.measurable_ofReal.comp hGsmeas)
  have hprod : ∀ y : Fin N → ℝ,
      ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ 2) =
        ENNReal.ofReal (G (normalizePi y)) *
          ENNReal.ofReal (radialNorm y ^ 2) := by
    intro y
    rw [ENNReal.ofReal_mul (hG_nonneg _)]
  have hleft :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ 2
          ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ 2)
          ∂(gaussianPi N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hWint hWnonneg
  have hrad := integrable_radialNorm_sq_gaussianPi (N := N)
  have hrad_nonneg : 0 ≤ ∫ y, radialNorm y ^ 2 ∂(gaussianPi N) :=
    integral_nonneg_of_ae (ae_of_all _ (fun y => sq_nonneg (radialNorm y)))
  have hrad_of :
      ENNReal.ofReal (∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) =
        ∫⁻ y, ENNReal.ofReal (radialNorm y ^ 2) ∂(gaussianPi N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrad
      (ae_of_all _ (fun y => sq_nonneg (radialNorm y)))
  have hGs_nonneg : ∀ᵐ θ ∂(sphereLaw N), 0 ≤ G θ :=
    ae_of_all _ hG_nonneg
  have hGs_of :
      ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) =
        ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGsint hGs_nonneg
  have hGsint_nonneg : 0 ≤ ∫ θ, G θ ∂(sphereLaw N) :=
    integral_nonneg_of_ae hGs_nonneg
  have hmain_nonneg :
      0 ≤ ∫ y, G (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) :=
    integral_nonneg_of_ae hWnonneg
  have hEq :
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ 2
          ∂(gaussianPi N)) =
        ENNReal.ofReal
          ((∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
    calc
      ENNReal.ofReal (∫ y, G (normalizePi y) * radialNorm y ^ 2
          ∂(gaussianPi N)) =
          ∫⁻ y, ENNReal.ofReal (G (normalizePi y) * radialNorm y ^ 2)
            ∂(gaussianPi N) := hleft
      _ = (∫⁻ y, ENNReal.ofReal (radialNorm y ^ 2) ∂(gaussianPi N)) *
          ∫⁻ θ, ENNReal.ofReal (G θ) ∂(sphereLaw N) := by
            simp_rw [hprod]
            exact hlin
      _ = ENNReal.ofReal (∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) *
          ENNReal.ofReal (∫ θ, G θ ∂(sphereLaw N)) := by
            rw [hrad_of, hGs_of]
      _ = ENNReal.ofReal
          ((∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) *
            ∫ θ, G θ ∂(sphereLaw N)) := by
            rw [ENNReal.ofReal_mul hrad_nonneg]
  exact (ENNReal.ofReal_eq_ofReal_iff hmain_nonneg
    (mul_nonneg hrad_nonneg hGsint_nonneg)).mp hEq

/-- Polar factorization for a continuous real `G`:
`𝔼_γ [G(y/|y|) |y|²] = 𝔼_γ |y|² · 𝔼_σ G`, with `σ` the uniform law on the sphere. -/
theorem integral_normalizePi_mul_radialNorm_sq_eq
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) :
    ∫ y, G (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) =
      (∫ y, radialNorm y ^ 2 ∂(gaussianPi N)) *
        ∫ θ, G θ ∂(sphereLaw N) := by
  let Gp : (Fin N → ℝ) → ℝ := fun θ => max (G θ) 0
  let Gm : (Fin N → ℝ) → ℝ := fun θ => max (-G θ) 0
  have hGp : Continuous Gp := by
    dsimp [Gp]
    fun_prop
  have hGm : Continuous Gm := by
    dsimp [Gm]
    fun_prop
  have hGp_nonneg : ∀ x, 0 ≤ Gp x := by
    intro x
    exact le_max_right _ _
  have hGm_nonneg : ∀ x, 0 ≤ Gm x := by
    intro x
    exact le_max_right _ _
  have hp := integral_normalizePi_mul_radialNorm_sq_of_nonneg hN hGp hGp_nonneg
  have hm := integral_normalizePi_mul_radialNorm_sq_of_nonneg hN hGm hGm_nonneg
  have hGpW := integrable_normalizePi_mul_radialNorm_sq hGp
  have hGmW := integrable_normalizePi_mul_radialNorm_sq hGm
  have hGs := integrable_sphereLaw_continuous hN hG
  have hGps : Integrable Gp (sphereLaw N) := by
    dsimp [Gp]
    exact hGs.pos_part
  have hGms : Integrable Gm (sphereLaw N) := by
    dsimp [Gm]
    exact hGs.neg_part
  have hsplit : ∀ x, G x = Gp x - Gm x := by
    intro x
    dsimp [Gp, Gm]
    by_cases hx : 0 ≤ G x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : G x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hgauss :
      ∫ y, G (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) =
        ∫ y, Gp (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) -
          ∫ y, Gm (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) := by
    calc
      ∫ y, G (normalizePi y) * radialNorm y ^ 2 ∂(gaussianPi N) =
          ∫ y, (Gp (normalizePi y) * radialNorm y ^ 2 -
            Gm (normalizePi y) * radialNorm y ^ 2) ∂(gaussianPi N) := by
              congr 1
              funext y
              rw [hsplit]
              ring
      _ = _ := integral_sub hGpW hGmW
  have hsphere :
      ∫ θ, G θ ∂(sphereLaw N) =
        ∫ θ, Gp θ ∂(sphereLaw N) - ∫ θ, Gm θ ∂(sphereLaw N) := by
    calc
      ∫ θ, G θ ∂(sphereLaw N) =
          ∫ θ, (Gp θ - Gm θ) ∂(sphereLaw N) := by
            congr 1
            funext θ
            exact hsplit θ
      _ = _ := integral_sub hGps hGms
  rw [hgauss, hp, hm, hsphere]
  ring

/-- Every coordinate of a standard Gaussian vector has second moment `1`; summed over coordinates
this gives the dimension factor in the codimension-two limit. -/

lemma integral_coord_sq_gaussianPi {N : ℕ} (i : Fin N) :
    ∫ y : Fin N → ℝ, y i ^ 2 ∂(gaussianPi N) = 1 := by
  have hmeas : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have h : (∫ y : Fin N → ℝ, (fun x : ℝ => x ^ 2) (y i) ∂(gaussianPi N)) =
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
    simpa [gaussianPi] using
      (MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin N => gaussianReal 0 1)
        (i := i) (f := fun x : ℝ => x ^ 2)
        hmeas.aestronglyMeasurable)
  rw [show (fun y : Fin N → ℝ => y i ^ 2) =
      (fun y => (fun x : ℝ => x ^ 2) (y i)) by rfl]
  rw [h]
  exact Gaussian.gaussian_moments.2

lemma integral_radialNorm_sq_gaussianPi_eq_nat {N : ℕ} :
    ∫ y : Fin N → ℝ, radialNorm y ^ 2 ∂(gaussianPi N) = N := by
  have hcoord : ∀ i : Fin N,
      ∫ y : Fin N → ℝ, y i ^ 2 ∂(gaussianPi N) = 1 :=
    fun i => integral_coord_sq_gaussianPi i
  have hint : ∀ i : Fin N, Integrable (fun y : Fin N → ℝ => y i ^ 2)
      (gaussianPi N) := by
    intro i
    exact (Gaussian.integrable_coord_abs_pow_gaussianPi i 2).congr
      (Filter.Eventually.of_forall (fun y => by simp [sq_abs]))
  have hsum := MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin N))
      (fun i _ => hint i)
  have heq : (fun y : Fin N → ℝ => radialNorm y ^ 2) =
      (fun y => ∑ i : Fin N, y i ^ 2) := by
    funext y
    rw [radialNorm, Real.sq_sqrt]
    · simp [dotProduct, pow_two]
    · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
  rw [heq, hsum]
  simp [hcoord]

/-- The two-slab limit for non-collinear normals.  Let `x, y ∈ ℝ^{N+2}` be nonzero with
`ρ = ⟨x/|x|, y/|y|⟩` satisfying `ρ² < 1`, and `G` continuous.  There is a co-isometry `Q` with
`Q e_N = x/|x|` and `Q (stdPair ρ) = y/|y|` such that, as `ε → 0⁺`,
`ε⁻² 𝔼_θ [1{|⟨x,θ⟩| ≤ ε, |⟨y,θ⟩| ≤ ε} G(θ)]`, with `θ` uniform on the sphere, tends to
`(2N/π) / (|x| |y| √(1 - ρ²)) · 𝔼_θ G(Qθ)`, with `θ` uniform on the codimension-two coordinate
equator. -/

theorem tendsto_double_slab_integral_of_noncollinear
    {N : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) :
    ∃ Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q ∧
      Q *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
      Q *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
          (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
      Tendsto
        (fun ε : ℝ =>
          (1 / ε ^ 2) * ∫ θ,
            (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (((2 * (N : ℝ) / Real.pi) /
          (radialNorm x * radialNorm y *
            Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
          ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N))) := by
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let m : Fin (N + 2) := Fin.last (N + 1)
  let a : ℝ := radialNorm x
  let b : ℝ := radialNorm y
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hlm : l ≠ m := by
    dsimp [l, m]
    exact Fin.castSucc_ne_last (Fin.last N)
  have hunitx : normalizePi x ⬝ᵥ normalizePi x = 1 :=
    dotProduct_self_normalizePi hx
  have hunity : normalizePi y ⬝ᵥ normalizePi y = 1 :=
    dotProduct_self_normalizePi hy
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hρle : ρ ^ 2 ≤ 1 := le_of_lt hρsq
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hapos : 0 < a := by
    dsimp [a, radialNorm]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hbpos : 0 < b := by
    dsimp [b, radialNorm]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hy)
  obtain ⟨Q, hQ, hQl, hQy⟩ :=
    Gaussian.exists_orthogonal_mulVec_stdPair hunitx hunity hlm
  have hQcont : Continuous (fun φ : Fin (N + 2) → ℝ => Q *ᵥ φ) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (continuous_apply j))
  let GQ : (Fin (N + 2) → ℝ) → ℝ := fun φ => G (Q *ᵥ φ)
  have hGQ : Continuous GQ := by
    dsimp [GQ]
    exact hG.comp hQcont
  have hdecompx : a • normalizePi x = x := by
    funext i
    simp only [a, radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hdecompy : b • normalizePi y = y := by
    funext i
    simp only [b, radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hdotx : ∀ φ : Fin (N + 2) → ℝ,
      x ⬝ᵥ (Q *ᵥ φ) = a * φ l := by
    intro φ
    calc
      x ⬝ᵥ (Q *ᵥ φ) = (a • normalizePi x) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecompx]
      _ = a * (normalizePi x ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = a * ((Q *ᵥ Pi.single l (1 : ℝ)) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQl]
      _ = a * ((Pi.single l (1 : ℝ)) ⬝ᵥ φ) := by
        rw [Gaussian.dotProduct_mulVec_mulVec hQ]
      _ = a * φ l := by rw [Gaussian.single_dotProduct_one]
  have hdoty : ∀ φ : Fin (N + 2) → ℝ,
      y ⬝ᵥ (Q *ᵥ φ) = b * (ρ * φ l + δ * φ m) := by
    intro φ
    calc
      y ⬝ᵥ (Q *ᵥ φ) = (b • normalizePi y) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecompy]
      _ = b * (normalizePi y ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = b * ((Q *ᵥ Gaussian.stdPair ρ l m) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQy]
      _ = b * (Gaussian.stdPair ρ l m ⬝ᵥ φ) := by
        rw [Gaussian.dotProduct_mulVec_mulVec hQ]
      _ = b * (ρ * φ l + δ * φ m) := by
        simp [Gaussian.stdPair, δ, smul_eq_mul]
  let A : ℝ → (Fin (N + 2) → ℝ) → ℝ := fun ε θ =>
    if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0
  have hAmeas : ∀ ε : ℝ, Measurable (A ε) := by
    intro ε
    have hxm : Measurable (fun θ : Fin (N + 2) → ℝ => x ⬝ᵥ θ) := by
      simpa [dotProduct_comm] using (measurable_dotProduct_right x)
    have hym : Measurable (fun θ : Fin (N + 2) → ℝ => y ⬝ᵥ θ) := by
      simpa [dotProduct_comm] using (measurable_dotProduct_right y)
    have hc : MeasurableSet {θ : Fin (N + 2) → ℝ |
        |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε} := by
      exact (measurableSet_le (measurable_abs.comp hxm) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hym) measurable_const)
    exact Measurable.ite hc hG.measurable measurable_const
  have hAint : ∀ ε : ℝ, Integrable (A ε) (sphereLaw (N + 2)) := by
    intro ε
    have hGint := integrable_sphereLaw_continuous (N := N + 2) (by omega) hG
    refine hGint.norm.mono' (hAmeas ε).aestronglyMeasurable ?_
    filter_upwards [] with θ
    by_cases hc : |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε
    · simp [A, hc]
    · simp [A, hc]
  let Ccond : ℝ → (Fin (N + 2) → ℝ) → Prop := fun ε φ =>
    |a * φ l| ≤ ε ∧ |b * (ρ * φ l + δ * φ m)| ≤ ε
  let D : ℝ → (Fin (N + 2) → ℝ) → ℝ := fun ε φ =>
    if Ccond ε φ then GQ φ else 0
  have hDmeas : ∀ ε : ℝ, Measurable (D ε) := by
    intro ε
    have hleft : Measurable (fun φ : Fin (N + 2) → ℝ => a * φ l) :=
      measurable_const.mul (measurable_pi_apply l)
    have hright : Measurable (fun φ : Fin (N + 2) → ℝ =>
        b * (ρ * φ l + δ * φ m)) := by
      fun_prop
    have hc : MeasurableSet {φ : Fin (N + 2) → ℝ | Ccond ε φ} := by
      exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hright) measurable_const)
    exact Measurable.ite hc hGQ.measurable measurable_const
  have hDint : ∀ ε : ℝ, Integrable (D ε) (sphereLaw (N + 2)) := by
    intro ε
    have hGQint := integrable_sphereLaw_continuous (N := N + 2) (by omega) hGQ
    refine hGQint.norm.mono' (hDmeas ε).aestronglyMeasurable ?_
    filter_upwards [] with φ
    by_cases hc : Ccond ε φ
    · simp [D, hc]
    · simp [D, hc]
  have hsource : ∀ ε : ℝ,
      ∫ θ, A ε θ ∂(sphereLaw (N + 2)) =
        ∫ φ, D ε φ ∂(sphereLaw (N + 2)) := by
    intro ε
    have hrot := integral_comp_mulVec_sphereLaw hQ
      (G := A ε) (hAmeas ε)
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with φ
    dsimp [A, D, Ccond, GQ]
    rw [hdotx φ, hdoty φ]
  let J : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    ∫ s, ∫ t, D ε (normalizePi (doubleExtendLast y s t))
      ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
  have hsource' : ∀ ε : ℝ,
      ∫ θ, A ε θ ∂(sphereLaw (N + 2)) = ∫ y, J ε y ∂(gaussianPi N) := by
    intro ε
    rw [hsource ε]
    have h := integral_sphereLaw_double_reindex (N := N) (F := D ε) (hDint ε)
    simpa [J] using h
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let B : ℝ → (Fin N → ℝ) → (ℝ × ℝ) → ℝ := fun ε y₀ z =>
    gaussianPDFReal 0 1 (ε * radialNorm y₀ * (z.1 / a)) *
      (gaussianPDFReal 0 1
          (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
        D ε (normalizePi (doubleExtendLast y₀
          (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ))))))
  let K : ℝ → (Fin N → ℝ) → ℝ := fun ε y₀ =>
    ∫ u, ∫ v, B ε y₀ (u, v) ∂volume ∂volume
  let F : ℝ → (Fin N → ℝ) → ℝ := fun ε y₀ => (1 / ε ^ 2) * J ε y₀
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hGQ
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hraw : ∀ ε : ℝ, ∀ y₀ : Fin N → ℝ,
      Continuous (fun z : ℝ × ℝ =>
        doubleExtendLast y₀ (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ)))) := by
    intro ε y₀
    let c : ℝ := ε * radialNorm y₀
    have hmap : Continuous (fun z : ℝ × ℝ =>
        (z.1 / a, z.2 / (b * δ) - ρ * z.1 / (a * δ))) := by
      fun_prop
    have h := (continuous_doubleExtendLast_pair y₀ c).comp hmap
    simpa [c, Function.comp_def] using h
  have hBmeas : ∀ ε : ℝ, ∀ y₀ : Fin N → ℝ,
      AEStronglyMeasurable (B ε y₀) μbox := by
    intro ε y₀
    have hnorm : Measurable (fun z : ℝ × ℝ =>
        normalizePi (doubleExtendLast y₀ (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ))))) :=
      measurable_normalizePi.comp (hraw ε y₀).measurable
    have hDpath : Measurable (fun z : ℝ × ℝ => D ε
        (normalizePi (doubleExtendLast y₀ (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))) :=
      (hDmeas ε).comp hnorm
    have hargu : Measurable (fun z : ℝ × ℝ =>
        ε * radialNorm y₀ * (z.1 / a)) := by
      fun_prop
    have hargv : Measurable (fun z : ℝ × ℝ =>
        ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) := by
      fun_prop
    have hpdfu := (measurable_gaussianPDFReal 0 1).comp hargu
    have hpdfv := (measurable_gaussianPDFReal 0 1).comp hargv
    have h := (hpdfu.mul (hpdfv.mul hDpath)).aestronglyMeasurable (μ := μbox)
    have heq : B ε y₀ =
        (fun z : ℝ × ℝ => gaussianPDFReal 0 1
          (ε * radialNorm y₀ * (z.1 / a))) *
        ((fun z : ℝ × ℝ => gaussianPDFReal 0 1
            (ε * radialNorm y₀ *
              (z.2 / (b * δ) - ρ * z.1 / (a * δ)))) *
          (fun z : ℝ × ℝ => D ε
            (normalizePi (doubleExtendLast y₀
              (ε * radialNorm y₀ * (z.1 / a))
              (ε * radialNorm y₀ *
                (z.2 / (b * δ) - ρ * z.1 / (a * δ))))))) := by
      funext z
      rfl
    rw [heq]
    simpa [Function.comp_def] using h
  have hBbound : ∀ ε : ℝ, ∀ y₀ : Fin N → ℝ, ∀ z : ℝ × ℝ,
      ‖B ε y₀ z‖ ≤ C * p0 ^ 2 := by
    intro ε y₀ z
    have hDz : ‖D ε (normalizePi (doubleExtendLast y₀
          (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))‖ ≤ C := by
      by_cases hc : Ccond ε (normalizePi (doubleExtendLast y₀
          (ε * radialNorm y₀ * (z.1 / a))
          (ε * radialNorm y₀ *
            (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))
      · simp only [D, hc]
        exact hGb _
      · simp [D, hc, hC]
    have hpdfu : gaussianPDFReal 0 1
        (ε * radialNorm y₀ * (z.1 / a)) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y₀ * (z.1 / a))
    have hpdfv : gaussianPDFReal 0 1
        (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y₀ * (z.1 / a))
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ)))
    have hinner : gaussianPDFReal 0 1
          (ε * radialNorm y₀ * (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
          ‖D ε (normalizePi (doubleExtendLast y₀
            (ε * radialNorm y₀ * (z.1 / a))
            (ε * radialNorm y₀ *
              (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))‖ ≤ p0 * C := by
      exact mul_le_mul hpdfv hDz (norm_nonneg _) hp0
    calc
      ‖B ε y₀ z‖ = gaussianPDFReal 0 1
          (ε * radialNorm y₀ * (z.1 / a)) *
          (gaussianPDFReal 0 1
            (ε * radialNorm y₀ *
              (z.2 / (b * δ) - ρ * z.1 / (a * δ))) *
            ‖D ε (normalizePi (doubleExtendLast y₀
              (ε * radialNorm y₀ * (z.1 / a))
              (ε * radialNorm y₀ *
                (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))‖) := by
              rw [norm_mul, norm_mul]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfunonneg]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfvnonneg]
      _ ≤ p0 * (p0 * C) :=
        mul_le_mul hpdfu hinner
          (mul_nonneg hpdfvnonneg (norm_nonneg _)) hp0
      _ = C * p0 ^ 2 := by ring
  have hBsupport : ∀ {ε : ℝ} {y₀ : Fin N → ℝ} {z : ℝ × ℝ},
      0 < ε →
        ε ^ 2 * ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
          2 * (1 / (b * δ)) ^ 2) < 1 / 4 →
        y₀ ≠ 0 → B ε y₀ z ≠ 0 →
        |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
    intro ε y₀ z hε hsmall hy₀ hne
    by_contra hz
    by_cases hc : Ccond ε (normalizePi (doubleExtendLast y₀
        (ε * radialNorm y₀ * (z.1 / a))
        (ε * radialNorm y₀ *
          (z.2 / (b * δ) - ρ * z.1 / (a * δ)))))
    · have hs := (scaled_pair_condition (y := y₀) (a := a) (b := b)
          (δ := δ) (ρ := ρ) hy₀ hε hapos hbpos hδ z.1 z.2).mp (by
            simpa [Ccond] using hc)
      have hκ : 0 ≤
          (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
            2 * (1 / (b * δ)) ^ 2 := by
        positivity
      have hst : (z.1 / a) ^ 2 +
          (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
          ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
            2 * (1 / (b * δ)) ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
        have hsq : (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
            2 * (z.2 / (b * δ)) ^ 2 +
              2 * (ρ * z.1 / (a * δ)) ^ 2 := by
          nlinarith [sq_nonneg (z.2 / (b * δ) + ρ * z.1 / (a * δ))]
        calc
          (z.1 / a) ^ 2 +
              (z.2 / (b * δ) - ρ * z.1 / (a * δ)) ^ 2 ≤
              (z.1 / a) ^ 2 + 2 * (z.2 / (b * δ)) ^ 2 +
                2 * (ρ * z.1 / (a * δ)) ^ 2 := by linarith
          _ = ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2) * z.1 ^ 2 +
              2 * (1 / (b * δ)) ^ 2 * z.2 ^ 2 := by ring
          _ ≤ ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
              2 * (1 / (b * δ)) ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
            have h1 : 0 ≤ (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 := by positivity
            have h2 : 0 ≤ 2 * (1 / (b * δ)) ^ 2 := by positivity
            nlinarith [mul_nonneg h1 (sq_nonneg z.2),
              mul_nonneg h2 (sq_nonneg z.1)]
      have hmul := mul_le_mul_of_nonneg_left hst (sq_nonneg ε)
      have hsum : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := by
        by_cases hsumpos : 0 < z.1 ^ 2 + z.2 ^ 2
        · have hqmul := mul_lt_mul_of_pos_right hsmall hsumpos
          nlinarith only [hmul, hqmul, hs.1, hs.2,
            sq_nonneg z.1, sq_nonneg z.2]
        · have hsumzero : z.1 ^ 2 + z.2 ^ 2 = 0 :=
            le_antisymm (le_of_not_gt hsumpos) (by positivity)
          linarith
      have hu2 : z.1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg z.2]
      have hv2 : z.2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg z.1]
      have huabs : |z.1| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith only [hu2, sq_abs z.1]
      have hvabs : |z.2| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith only [hv2, sq_abs z.2]
      exact hz ⟨huabs, hvabs⟩
    · have hzero : B ε y₀ z = 0 := by
        simp [B, D, hc]
      exact (hne hzero).elim
  have hboxmass : μbox.real Set.univ = 16 := by
    change ENNReal.toReal
      (((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))) Set.univ) = 16
    rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ by
      ext z
      simp]
    rw [Measure.prod_prod]
    rw [ENNReal.toReal_mul]
    rw [Measure.restrict_apply_univ]
    rw [Real.volume_Icc]
    norm_num
  let lε : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have hκterm : Tendsto (fun ε : ℝ => ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2)) lε (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) lε (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun ε : ℝ => ε ^ 2) lε (𝓝 (0 : ℝ)) := by
      have h := hid.pow 2
      norm_num at h
      exact h
    have h := hpow.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => (1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) lε
      (𝓝 ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2)))
    simpa using h
  have hsmall : ∀ᶠ ε in lε, ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4 :=
    hκterm.eventually (eventually_lt_nhds (by norm_num))
  have hscale : ∀ {ε : ℝ} {y₀ : Fin N → ℝ}, y₀ ≠ 0 → 0 < ε →
      J ε y₀ = ((ε * radialNorm y₀) ^ 2 / (a * b * δ)) * K ε y₀ := by
    intro ε y₀ hy₀ hε
    let Hpair : ℝ → ℝ → ℝ := fun s t =>
      gaussianPDFReal 0 1 s *
        (gaussianPDFReal 0 1 t *
          D ε (normalizePi (doubleExtendLast y₀ s t)))
    have hradpos : 0 < radialNorm y₀ := by
      dsimp [radialNorm]
      exact Real.sqrt_pos.2 (dotProduct_self_pos hy₀)
    have hpair := integral_comp_pair_affine (H := Hpair)
      (c := ε * radialNorm y₀) (a := a) (b := b) (δ := δ) (ρ := ρ)
      (mul_pos hε hradpos) hapos hbpos hδ
    calc
      J ε y₀ = ∫ s, ∫ t, Hpair s t ∂volume ∂volume := by
        simpa [J, Hpair] using
          (integral_gaussian_prod_density
            (H := fun s t => D ε (normalizePi (doubleExtendLast y₀ s t))))
      _ = ((ε * radialNorm y₀) ^ 2 / (a * b * δ)) *
          ∫ u, ∫ v, Hpair (ε * radialNorm y₀ * (u / a))
            (ε * radialNorm y₀ *
              (v / (b * δ) - ρ * u / (a * δ))) ∂volume ∂volume := hpair
      _ = ((ε * radialNorm y₀) ^ 2 / (a * b * δ)) * K ε y₀ := by
        rfl
  have hFeq : ∀ {ε : ℝ} {y₀ : Fin N → ℝ}, y₀ ≠ 0 → 0 < ε →
      F ε y₀ = (radialNorm y₀ ^ 2 / (a * b * δ)) * K ε y₀ := by
    intro ε y₀ hy₀ hε
    dsimp [F]
    rw [hscale hy₀ hε]
    field_simp [ne_of_gt hε, ne_of_gt hapos, ne_of_gt hbpos, ne_of_gt hδ]
  have hKbound : ∀ {ε : ℝ} {y₀ : Fin N → ℝ}, 0 < ε →
      ε ^ 2 * ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4 → y₀ ≠ 0 →
      ‖K ε y₀‖ ≤ 16 * C * p0 ^ 2 := by
    intro ε y₀ hε hεsmall hy₀
    have hint : Integrable (B ε y₀) μbox := by
      refine (integrable_const (C * p0 ^ 2)).mono' (hBmeas ε y₀) ?_
      filter_upwards [] with z
      exact hBbound ε y₀ z
    have hbox := integral_box_supported hint (fun z hne =>
      hBsupport hε hεsmall hy₀ hne)
    have hbox' : K ε y₀ = ∫ z, B ε y₀ z ∂μbox := by
      simpa [K] using hbox
    rw [hbox']
    calc
      ‖∫ z, B ε y₀ z ∂μbox‖ ≤ C * p0 ^ 2 * μbox.real Set.univ :=
        norm_integral_le_of_norm_le_const (by
          filter_upwards [] with z
          exact hBbound ε y₀ z)
      _ = 16 * C * p0 ^ 2 := by
        rw [hboxmass]
        ring
  have hdenpos : 0 < a * b * δ := mul_pos (mul_pos hapos hbpos) hδ
  have hFbound : ∀ᶠ ε in lε, ∀ᵐ y₀ ∂(gaussianPi N),
      ‖F ε y₀‖ ≤ (16 * C * p0 ^ 2 / (a * b * δ)) * radialNorm y₀ ^ 2 := by
    have hpos : ∀ᶠ ε in lε, 0 < ε := self_mem_nhdsWithin
    filter_upwards [hsmall, hpos] with ε hεsmall hε
    filter_upwards [ae_ne_zero_gaussianPi hN] with y₀ hy₀
    have hfac : 0 ≤ radialNorm y₀ ^ 2 / (a * b * δ) :=
      div_nonneg (sq_nonneg _) (le_of_lt hdenpos)
    rw [hFeq hy₀ hε, norm_mul, Real.norm_eq_abs, abs_of_nonneg hfac]
    calc
      (radialNorm y₀ ^ 2 / (a * b * δ)) * ‖K ε y₀‖ ≤
          (radialNorm y₀ ^ 2 / (a * b * δ)) * (16 * C * p0 ^ 2) :=
        mul_le_mul_of_nonneg_left (hKbound hε hεsmall hy₀) hfac
      _ = (16 * C * p0 ^ 2 / (a * b * δ)) * radialNorm y₀ ^ 2 := by
        ring
  have hmajor : Integrable
      (fun y₀ : Fin N → ℝ =>
        (16 * C * p0 ^ 2 / (a * b * δ)) * radialNorm y₀ ^ 2)
      (gaussianPi N) := by
    simpa using
      (integrable_radialNorm_sq_gaussianPi (N := N)).const_mul
        (16 * C * p0 ^ 2 / (a * b * δ))
  have hJmeas : ∀ ε : ℝ, AEStronglyMeasurable (J ε) (gaussianPi N) := by
    intro ε
    have hpath : Measurable (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)) := by
      have h := (measurePreserving_doubleNormalize N).measurable
      simpa [Function.comp_def] using h
    have hA : AEStronglyMeasurable
        (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
          D ε (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
        (((gaussianPi N).prod (gaussianReal 0 1)).prod
          (gaussianReal 0 1)) := by
      exact ((hDmeas ε).comp hpath).aestronglyMeasurable
        (μ := ((gaussianPi N).prod (gaussianReal 0 1)).prod
          (gaussianReal 0 1))
    have hq := hA.integral_prod_right'
    have hr := hq.integral_prod_right'
    simpa [J, Prod.fst, Prod.snd] using hr
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (gaussianPi N) := by
    intro ε
    have h := (hJmeas ε).const_mul (1 / ε ^ 2)
    simpa [F] using h
  have hKlim : ∀ᵐ y₀ ∂(gaussianPi N),
      Tendsto (fun ε : ℝ => K ε y₀) lε
        (𝓝 (4 * p0 ^ 2 * GQ
          (equatorialEmbedding2 N (normalizePi y₀)))) := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y₀ hy₀
    have h := tendsto_double_pair_scaled_integral
      (N := N) (G := G) (y := y₀) (Q := Q)
      (a := a) (b := b) (δ := δ) (ρ := ρ)
      hG hy₀ hQ hapos hbpos hδ
    simpa [K, B, D, Ccond, GQ, p0, l, m, lε] using h
  let H : (Fin N → ℝ) → ℝ := fun z =>
    GQ (equatorialEmbedding2 N z)
  let L : (Fin N → ℝ) → ℝ := fun y₀ =>
    (4 * p0 ^ 2 / (a * b * δ)) *
      (H (normalizePi y₀) * radialNorm y₀ ^ 2)
  have hH : Continuous H := by
    dsimp [H]
    have hinner : Continuous (equatorialEmbedding N (Fin.last N)) := by
      exact continuous_const.finInsertNth (Fin.last N) continuous_id
    have houter : Continuous
        (equatorialEmbedding (N + 1) (Fin.last (N + 1))) := by
      exact continuous_const.finInsertNth (Fin.last (N + 1)) continuous_id
    have hemb : Continuous (equatorialEmbedding2 N) := by
      have hcomp := houter.comp hinner
      convert hcomp using 1
      funext z
      rfl
    exact hGQ.comp hemb
  have hlim : ∀ᵐ y₀ ∂(gaussianPi N),
      Tendsto (fun ε : ℝ => F ε y₀) lε (𝓝 (L y₀)) := by
    filter_upwards [ae_ne_zero_gaussianPi hN, hKlim] with y₀ hy₀ hk
    have hconst : Tendsto (fun _ : ℝ => radialNorm y₀ ^ 2 / (a * b * δ)) lε
        (𝓝 (radialNorm y₀ ^ 2 / (a * b * δ))) := tendsto_const_nhds
    have hprod := hconst.mul hk
    have heq : ∀ᶠ ε in lε,
        F ε y₀ = (radialNorm y₀ ^ 2 / (a * b * δ)) * K ε y₀ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hFeq hy₀ hε
    have heq' : ∀ᶠ ε in lε,
        (radialNorm y₀ ^ 2 / (a * b * δ)) * K ε y₀ = F ε y₀ := by
      filter_upwards [heq] with ε hε
      exact hε.symm
    have hfinal := hprod.congr' heq'
    convert hfinal using 1; dsimp [L, H]; ring_nf
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun y₀ : Fin N → ℝ =>
      (16 * C * p0 ^ 2 / (a * b * δ)) * radialNorm y₀ ^ 2)
    (by filter_upwards [] with ε; exact hFmeas ε)
    hFbound hmajor hlim
  have hGeq : ∫ θ, H θ ∂(sphereLaw N) =
      ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N) := by
    have h := integral_equatorialLaw2 (N := N)
      (g := fun θ => G (Q *ᵥ θ))
      ((hG.comp hQcont).measurable.aestronglyMeasurable)
    simpa [H, GQ] using h.symm
  have hangular := integral_normalizePi_mul_radialNorm_sq_eq hN hH
  have hrad := integral_radialNorm_sq_gaussianPi_eq_nat (N := N)
  have hangular' : ∫ y₀, H (normalizePi y₀) * radialNorm y₀ ^ 2
        ∂(gaussianPi N) =
      (N : ℝ) * ∫ θ, H θ ∂(sphereLaw N) := by
    calc
      ∫ y₀, H (normalizePi y₀) * radialNorm y₀ ^ 2
          ∂(gaussianPi N) =
          (∫ y₀, radialNorm y₀ ^ 2 ∂(gaussianPi N)) *
            ∫ θ, H θ ∂(sphereLaw N) := hangular
      _ = (N : ℝ) * ∫ θ, H θ ∂(sphereLaw N) := by rw [hrad]
  have hp0const : 4 * p0 ^ 2 * (N : ℝ) = 2 * (N : ℝ) / Real.pi := by
    dsimp [p0]
    have hs : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      Real.sqrt_ne_zero'.2 (by positivity)
    field_simp [hne, Real.pi_ne_zero]
    rw [hs]
    ring
  have hLcalc : ∫ y₀, L y₀ ∂(gaussianPi N) =
      ((2 * (N : ℝ) / Real.pi) / (a * b * δ)) *
        ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N) := by
    calc
      ∫ y₀, L y₀ ∂(gaussianPi N) =
          (4 * p0 ^ 2 / (a * b * δ)) *
              ∫ y₀, H (normalizePi y₀) * radialNorm y₀ ^ 2
              ∂(gaussianPi N) := by
            dsimp [L]
            rw [integral_const_mul]
      _ = (4 * p0 ^ 2 / (a * b * δ)) *
          ((N : ℝ) * ∫ θ, H θ ∂(sphereLaw N)) := by
            rw [hangular']
      _ = ((2 * (N : ℝ) / Real.pi) / (a * b * δ)) *
          ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N) := by
            rw [hGeq]
            calc
              (4 * p0 ^ 2 / (a * b * δ)) *
                  ((N : ℝ) * ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N)) =
                  ((4 * p0 ^ 2 * (N : ℝ)) / (a * b * δ)) *
                    ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N) := by ring
              _ = ((2 * (N : ℝ) / Real.pi) / (a * b * δ)) *
                    ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N) := by
                rw [hp0const]
  have hEq : ∀ ε : ℝ,
      (1 / ε ^ 2) * ∫ θ, A ε θ ∂(sphereLaw (N + 2)) =
        ∫ y₀, F ε y₀ ∂(gaussianPi N) := by
    intro ε
    rw [hsource' ε]
    calc
      (1 / ε ^ 2) * ∫ y₀, J ε y₀ ∂(gaussianPi N) =
          ∫ y₀, (1 / ε ^ 2) * J ε y₀ ∂(gaussianPi N) := by
            symm
            exact integral_const_mul (μ := gaussianPi N) (1 / ε ^ 2) (J ε)
      _ = ∫ y₀, F ε y₀ ∂(gaussianPi N) := by rfl
  have hEq' : ∀ᶠ ε in lε,
      (∫ y₀, F ε y₀ ∂(gaussianPi N)) =
        (1 / ε ^ 2) * ∫ θ, A ε θ ∂(sphereLaw (N + 2)) := by
    filter_upwards [] with ε
    exact (hEq ε).symm
  have hfinal := hDCT.congr' hEq'
  rw [hLcalc] at hfinal
  refine ⟨Q, hQ, hQl, hQy, ?_⟩
  simpa [A, lε] using hfinal

end
end UniqueGames.EldanMoshkovitz
