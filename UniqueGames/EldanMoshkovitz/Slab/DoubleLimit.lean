import UniqueGames.EldanMoshkovitz.Slab.CoordinateLimit
import UniqueGames.EldanMoshkovitz.Slab.DoubleEquator

/-!
# The two-coordinate sphere slab limit

Proposition 6.2.2 of Eldan–Moshkovitz uses a limit over two small slabs before the
projected-Hermite kernel is specialized.  This file realizes the uniform law on the sphere
`S^{N+1}` as a normalized Gaussian with two distinguished coordinates appended to a Gaussian tail
(`integral_sphereLaw_double_reindex`) and proves the limit for the two coordinate slabs
(`tendsto_double_coordinate_slab_integral`).  The two slab conditions are treated simultaneously,
not by iterating a one-slab limit.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-! ## The two-coordinate Gaussian realization -/

/-- The vector `(y, s, t) ∈ ℝ^{N+2}` obtained by appending two coordinates to `y ∈ ℝ^N`. -/
def doubleExtendLast {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) : Fin (N + 2) → ℝ :=
  Slice.HarmonicDecomp.extendLast (Slice.HarmonicDecomp.extendLast y s) t

lemma dotProduct_doubleExtendLast {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) :
    doubleExtendLast y s t ⬝ᵥ doubleExtendLast y s t =
      y ⬝ᵥ y + s ^ 2 + t ^ 2 := by
  simp [doubleExtendLast, dotProduct_extendLast]

@[simp] lemma doubleExtendLast_apply_last {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) :
    doubleExtendLast y s t (Fin.last (N + 1)) = t := by
  simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]

@[simp] lemma doubleExtendLast_apply_secondLast {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) :
    doubleExtendLast y s t (Fin.castSucc (Fin.last N)) = s := by
  simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]

lemma normalizePi_doubleExtendLast_zero {N : ℕ} (y : Fin N → ℝ) :
    normalizePi (doubleExtendLast y 0 0) = equatorialEmbedding2 N (normalizePi y) := by
  change normalizePi
      (Slice.HarmonicDecomp.extendLast
        (Slice.HarmonicDecomp.extendLast y 0) 0) =
    equatorialEmbedding (N + 1) (Fin.last (N + 1))
      (equatorialEmbedding N (Fin.last N) (normalizePi y))
  rw [normalizePi_extendLast_zero (y := Slice.HarmonicDecomp.extendLast y 0)]
  rw [normalizePi_extendLast_zero (y := y)]

lemma normalizePi_doubleExtendLast_last {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) :
    normalizePi (doubleExtendLast y s t) (Fin.last (N + 1)) =
      (Real.sqrt (y ⬝ᵥ y + s ^ 2 + t ^ 2))⁻¹ * t := by
  rw [normalizePi]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_doubleExtendLast]
  simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]

lemma normalizePi_doubleExtendLast_secondLast {N : ℕ} (y : Fin N → ℝ) (s t : ℝ) :
    normalizePi (doubleExtendLast y s t) (Fin.castSucc (Fin.last N)) =
      (Real.sqrt (y ⬝ᵥ y + s ^ 2 + t ^ 2))⁻¹ * s := by
  rw [normalizePi]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_doubleExtendLast]
  simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]

/-- The two slab conditions after the radial scaling of the appended coordinates. -/

lemma scaled_double_coordinate_condition {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    |(Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * u) ^ 2 +
          (ε * radialNorm y * v) ^ 2))⁻¹ * (ε * radialNorm y * u)| ≤ ε ↔
      u ^ 2 ≤ 1 + ε ^ 2 * (u ^ 2 + v ^ 2) := by
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hr : 0 < radialNorm y := by
    change 0 < Real.sqrt (y ⬝ᵥ y)
    exact Real.sqrt_pos.2 hq
  have her : 0 < ε * radialNorm y := mul_pos hε hr
  have hr2 : radialNorm y ^ 2 = y ⬝ᵥ y := by
    simp [radialNorm]
    exact Real.sq_sqrt hq.le
  let D : ℝ := y ⬝ᵥ y + (ε * radialNorm y * u) ^ 2 +
      (ε * radialNorm y * v) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_nonneg (ε * radialNorm y * u),
      sq_nonneg (ε * radialNorm y * v)]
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
        u ^ 2 ≤ 1 + ε ^ 2 * (u ^ 2 + v ^ 2) := by
    rw [hDsq]
    dsimp [D]
    rw [mul_pow, sq_abs, ← hr2]
    constructor
    · intro h
      have h' : radialNorm y ^ 2 * u ^ 2 ≤
          radialNorm y ^ 2 * (1 + ε ^ 2 * (u ^ 2 + v ^ 2)) := by
        calc
          radialNorm y ^ 2 * u ^ 2 ≤
              radialNorm y ^ 2 + (ε * radialNorm y * u) ^ 2 +
                (ε * radialNorm y * v) ^ 2 := h
          _ = radialNorm y ^ 2 * (1 + ε ^ 2 * (u ^ 2 + v ^ 2)) := by ring
      exact le_of_mul_le_mul_left h' (sq_pos_of_pos hr)
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (radialNorm y))
      calc
        radialNorm y ^ 2 * u ^ 2 ≤
            radialNorm y ^ 2 * (1 + ε ^ 2 * (u ^ 2 + v ^ 2)) := h'
        _ = radialNorm y ^ 2 + (ε * radialNorm y * u) ^ 2 +
              (ε * radialNorm y * v) ^ 2 := by ring
  rw [show (Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * u) ^ 2 +
          (ε * radialNorm y * v) ^ 2)) = Real.sqrt D by rfl]
  exact hrew.trans (hrew2.trans (hrew3.trans hrew4))

lemma double_slab_condition_scaled {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    (|normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε) ↔
      (u ^ 2 ≤ 1 + ε ^ 2 * (u ^ 2 + v ^ 2) ∧
        v ^ 2 ≤ 1 + ε ^ 2 * (u ^ 2 + v ^ 2)) := by
  rw [normalizePi_doubleExtendLast_last, normalizePi_doubleExtendLast_secondLast]
  constructor
  · intro h
    constructor
    · exact (scaled_double_coordinate_condition hy hε u v).mp h.2
    · have hlast :
          |(Real.sqrt (y ⬝ᵥ y + (ε * radialNorm y * v) ^ 2 +
            (ε * radialNorm y * u) ^ 2))⁻¹ *
              (ε * radialNorm y * v)| ≤ ε := by
          convert h.1 using 1; ring_nf
      have hv := (scaled_double_coordinate_condition hy hε v u).mp hlast
      simpa [add_comm] using hv
  · intro h
    constructor
    · have hv : v ^ 2 ≤ 1 + ε ^ 2 * (v ^ 2 + u ^ 2) := by
        simpa [add_comm] using h.2
      have hlast := (scaled_double_coordinate_condition hy hε v u).mpr hv
      convert hlast using 1; ring_nf
    · exact (scaled_double_coordinate_condition hy hε u v).mpr h.1

lemma double_slab_scaled_support {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) (u v : ℝ)
    (hcond :
      |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε) :
    |u| ≤ 2 ∧ |v| ≤ 2 := by
  have hscaled := (double_slab_condition_scaled hy hε u v).mp hcond
  have hsum :
      (1 - 2 * ε ^ 2) * (u ^ 2 + v ^ 2) ≤ 2 := by
    nlinarith [hscaled.1, hscaled.2]
  have hdenhalf : (1 / 2 : ℝ) < 1 - 2 * ε ^ 2 := by
    have hepsq : ε ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hε.le (by norm_num)).2 hεhalf
    nlinarith
  have hprod : 0 ≤ (u ^ 2 + v ^ 2) * (1 - 2 * ε ^ 2 - 1 / 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hsum' : u ^ 2 + v ^ 2 ≤ 4 := by
    nlinarith [hsum, hprod]
  have hu2 : u ^ 2 ≤ 4 := by nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ 4 := by nlinarith [sq_nonneg u]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 2)).mp
    norm_num
    exact hu2
  · apply (sq_le_sq₀ (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 2)).mp
    norm_num
    exact hv2

/-- The path `ε ↦ (y, ε|y|u, ε|y|v)` is continuous; at `ε = 0` it lies on the codimension-two
equator. -/

lemma continuous_doubleExtendLast_scaled {N : ℕ} (y : Fin N → ℝ) (u v : ℝ) :
    Continuous (fun ε : ℝ =>
      doubleExtendLast y (ε * radialNorm y * u) (ε * radialNorm y * v)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ ?_ i
  · have h :=
      (((continuous_id : Continuous (id : ℝ → ℝ)).mul
        (continuous_const : Continuous (fun _ : ℝ => radialNorm y))).mul
          (continuous_const : Continuous (fun _ : ℝ => v)))
    convert h using 1
    funext a
    simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · have h :=
        (((continuous_id : Continuous (id : ℝ → ℝ)).mul
          (continuous_const : Continuous (fun _ : ℝ => radialNorm y))).mul
            (continuous_const : Continuous (fun _ : ℝ => u)))
      convert h using 1
      funext a
      simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]
    · intro i
      have h := (continuous_const : Continuous (fun _ : ℝ => y i))
      convert h using 1
      funext a
      simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]

lemma tendsto_normalizePi_doubleExtendLast_scaled
    {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0) (u v : ℝ) :
    Tendsto (fun ε : ℝ =>
      normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (equatorialEmbedding2 N (normalizePi y))) := by
  have hq : 0 < y ⬝ᵥ y := dotProduct_self_pos hy
  have hx0 : doubleExtendLast y 0 0 ≠ 0 := by
    intro hx
    have hz := congrArg (fun z : Fin (N + 2) → ℝ => z ⬝ᵥ z) hx
    rw [dotProduct_doubleExtendLast] at hz
    have hyzero : y ⬝ᵥ y = 0 := by simpa using hz
    exact hy (dotProduct_self_eq_zero.mp hyzero)
  have hdot : Continuous (fun x : Fin (N + 2) → ℝ => x ⬝ᵥ x) := by
    fun_prop
  have hsqrt : Continuous (fun x : Fin (N + 2) → ℝ => Real.sqrt (x ⬝ᵥ x)) :=
    Real.continuous_sqrt.comp hdot
  have hsqrt0 : Real.sqrt (doubleExtendLast y 0 0 ⬝ᵥ
      doubleExtendLast y 0 0) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (by
      simpa [dotProduct_doubleExtendLast] using hq)
  have hnorm : ContinuousAt (normalizePi : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
      (doubleExtendLast y 0 0) := by
    unfold normalizePi
    exact hsqrt.continuousAt.inv₀ hsqrt0 |>.smul continuousAt_id
  have hext := continuous_doubleExtendLast_scaled y u v
  have hpath0 := (hext.continuousAt (x := (0 : ℝ))).tendsto
  have hpath : Tendsto
      (fun ε : ℝ => doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v))
      (𝓝 (0 : ℝ)) (𝓝 (doubleExtendLast y 0 0)) := by
    simpa using hpath0
  have hnormpath : Tendsto
      (fun ε : ℝ => normalizePi
        (doubleExtendLast y (ε * radialNorm y * u)
          (ε * radialNorm y * v)))
      (𝓝 (0 : ℝ)) (𝓝 (normalizePi (doubleExtendLast y 0 0))) :=
    hnorm.tendsto.comp hpath
  simpa [normalizePi_doubleExtendLast_zero] using
    (tendsto_nhdsWithin_of_tendsto_nhds hnormpath)

/-- Away from the two boundary circles `|u| = 1` and `|v| = 1`, the rescaled slab indicator
converges as `ε → 0⁺`. -/

lemma double_slab_indicator_tendsto
    {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0) (u v : ℝ)
    (hu : |u| ≠ 1) (hv : |v| ≠ 1) :
    Tendsto
      (fun ε : ℝ =>
        if
            |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
              (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
            |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
              (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε
        then 1 else 0)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0)) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let C : ℝ → Prop := fun ε =>
    |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε
  have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun ε : ℝ => ε ^ 2) l (𝓝 (0 : ℝ)) := by
    have h := hid.pow 2
    norm_num at h
    exact h
  have hterm : Tendsto (fun ε : ℝ => ε ^ 2 * (u ^ 2 + v ^ 2)) l (𝓝 (0 : ℝ)) := by
    have h := hpow.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => u ^ 2 + v ^ 2) l (𝓝 (u ^ 2 + v ^ 2)))
    simpa using h
  have hpos : ∀ᶠ ε in l, 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε
  have hcases_u : |u| < 1 ∨ 1 < |u| := lt_or_gt_of_ne hu
  have hcases_v : |v| < 1 ∨ 1 < |v| := lt_or_gt_of_ne hv
  have hzero_u {hu2 : 1 < u ^ 2} : ∀ᶠ ε in l, ¬ C ε := by
    have hsmall : ∀ᶠ ε in l, ε ^ 2 * (u ^ 2 + v ^ 2) < u ^ 2 - 1 :=
      hterm.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos, hsmall] with ε hε hs
    intro hC
    have hsc := (double_slab_condition_scaled hy hε u v).mp hC
    nlinarith [hsc.1]
  have hzero_v {hv2 : 1 < v ^ 2} : ∀ᶠ ε in l, ¬ C ε := by
    have hsmall : ∀ᶠ ε in l, ε ^ 2 * (u ^ 2 + v ^ 2) < v ^ 2 - 1 :=
      hterm.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos, hsmall] with ε hε hs
    intro hC
    have hsc := (double_slab_condition_scaled hy hε u v).mp hC
    nlinarith [hsc.2]
  have htrue {hu_lt : |u| < 1} {hv_lt : |v| < 1} :
      ∀ᶠ ε in l, C ε := by
    have hu2 : u ^ 2 < 1 := by
      have h := (sq_lt_sq (a := u) (b := (1 : ℝ))).2 (by simpa using hu_lt)
      simpa using h
    have hv2 : v ^ 2 < 1 := by
      have h := (sq_lt_sq (a := v) (b := (1 : ℝ))).2 (by simpa using hv_lt)
      simpa using h
    have hsmall_u : ∀ᶠ ε in l, ε ^ 2 * (u ^ 2 + v ^ 2) < 1 - u ^ 2 :=
      hterm.eventually (eventually_lt_nhds (by linarith))
    have hsmall_v : ∀ᶠ ε in l, ε ^ 2 * (u ^ 2 + v ^ 2) < 1 - v ^ 2 :=
      hterm.eventually (eventually_lt_nhds (by linarith))
    filter_upwards [hpos, hsmall_u, hsmall_v] with ε hε hs_u hs_v
    apply (double_slab_condition_scaled hy hε u v).2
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
      simp [C, hε]
    · have hv2 : 1 < v ^ 2 := by
        have h := (sq_lt_sq (a := (1 : ℝ)) (b := v)).2 (by simpa using hv_gt)
        simpa using h
      have htarget : (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0) = 0 := by
        simp [not_le_of_gt hv_gt]
      rw [htarget]
      have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
      refine hconst.congr' ?_
      filter_upwards [hzero_v (hv2 := hv2)] with ε hε
      simp [C, hε]
  · have hu2 : 1 < u ^ 2 := by
      have h := (sq_lt_sq (a := (1 : ℝ)) (b := u)).2 (by simpa using hu_gt)
      simpa using h
    have htarget : (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0) = 0 := by
      simp [not_le_of_gt hu_gt]
    rw [htarget]
    have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [hzero_u (hu2 := hu2)] with ε hε
    simp [C, hε]

/-! ## The measure-preserving reindex -/

/-- The map `((y, s), t) ↦ (y, s, t)` carries `γ^N ⊗ γ ⊗ γ` to `γ^{N+2}`. -/
theorem measurePreserving_doubleExtendLast (N : ℕ) :
    MeasurePreserving
      (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        doubleExtendLast p.1.1 p.1.2 p.2)
      (((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
      (gaussianPi (N + 2)) := by
  have hmN : MeasurePreserving (Gaussian.splitLast N).symm
      ((gaussianPi N).prod (gaussianReal 0 1)) (gaussianPi (N + 1)) := by
    refine ⟨(Gaussian.splitLast N).symm.measurable, ?_⟩
    simpa using Gaussian.gaussianPi_map_splitLast_symm N
  have hmN1 : MeasurePreserving (Gaussian.splitLast (N + 1)).symm
      ((gaussianPi (N + 1)).prod (gaussianReal 0 1))
      (gaussianPi (N + 1 + 1)) := by
    refine ⟨(Gaussian.splitLast (N + 1)).symm.measurable, ?_⟩
    simpa using Gaussian.gaussianPi_map_splitLast_symm (N + 1)
  have hmprod := hmN.prod (MeasurePreserving.id (gaussianReal 0 1))
  have hcomp := hmN1.comp hmprod
  refine ⟨?_, ?_⟩
  · simpa [doubleExtendLast, Function.comp_def,
      Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]
      using hcomp.measurable
  · simpa [doubleExtendLast, Function.comp_def,
      Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]
      using hcomp.map_eq

/-- The map `((y, s), t) ↦ (y, s, t) / |(y, s, t)|` carries `γ^N ⊗ γ ⊗ γ` to the uniform law on
the sphere. -/
theorem measurePreserving_doubleNormalize (N : ℕ) :
    MeasurePreserving
      (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        normalizePi (doubleExtendLast p.1.1 p.1.2 p.2))
      (((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
      (sphereLaw (N + 2)) := by
  have hext := measurePreserving_doubleExtendLast N
  refine ⟨measurable_normalizePi.comp hext.measurable, ?_⟩
  rw [sphereLaw]
  change Measure.map (normalizePi ∘
      (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        doubleExtendLast p.1.1 p.1.2 p.2))
      (((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) =
    Measure.map normalizePi (gaussianPi (N + 2))
  rw [← Measure.map_map measurable_normalizePi hext.measurable, hext.map_eq]

/-- The integral of an integrable `F` over the sphere `S^{N+1}` equals the iterated integral of
`F((y, s, t)/|(y, s, t)|)` over `y ∼ γ^N` and two independent standard Gaussians `s, t`. -/

theorem integral_sphereLaw_double_reindex
    {N : ℕ} {F : (Fin (N + 2) → ℝ) → ℝ}
    (hF : Integrable F (sphereLaw (N + 2))) :
    (∫ θ, F θ ∂(sphereLaw (N + 2))) =
      ∫ y : Fin N → ℝ, ∫ s : ℝ, ∫ t : ℝ,
        F (normalizePi (doubleExtendLast y s t))
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
  have hm := measurePreserving_doubleNormalize N
  have hcompNorm :
      Integrable
        (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
          F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
        (((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
    have hi := (hm.integrable_comp hF.aestronglyMeasurable).mpr hF
    simpa [Function.comp_def] using hi
  have hprodOuter := MeasureTheory.integral_prod
    (μ := (gaussianPi N).prod (gaussianReal 0 1))
    (ν := gaussianReal 0 1)
    (f := fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
      F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
    hcompNorm
  have hq : Integrable
      (fun q : (Fin N → ℝ) × ℝ =>
        ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
          ∂(gaussianReal 0 1))
      ((gaussianPi N).prod (gaussianReal 0 1)) := by
    simpa only [Prod.fst, Prod.snd] using hcompNorm.integral_prod_left
  have hprodInner := MeasureTheory.integral_prod
    (μ := gaussianPi N)
    (ν := gaussianReal 0 1)
    (f := fun q : (Fin N → ℝ) × ℝ =>
      ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
        ∂(gaussianReal 0 1))
    hq
  have hprodOuter' :
      (∫ p : ((Fin N → ℝ) × ℝ) × ℝ,
        F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2))
          ∂(((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))) =
      ∫ q : (Fin N → ℝ) × ℝ,
        ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
          ∂(gaussianReal 0 1) ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
    simpa only [Prod.fst, Prod.snd] using hprodOuter
  calc
    (∫ θ, F θ ∂(sphereLaw (N + 2))) =
        ∫ p : ((Fin N → ℝ) × ℝ) × ℝ,
          F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2))
            ∂(((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
      have hFmap : AEStronglyMeasurable F
          ((((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)).map
            (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
              normalizePi (doubleExtendLast p.1.1 p.1.2 p.2))) := by
        rw [hm.map_eq]
        exact hF.aestronglyMeasurable
      have hmap := integral_map
        (μ := ((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
        (φ := fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
          normalizePi (doubleExtendLast p.1.1 p.1.2 p.2))
        hm.measurable.aemeasurable hFmap
      rw [hm.map_eq] at hmap
      simpa only [Function.comp_apply] using hmap
    _ = ∫ q : (Fin N → ℝ) × ℝ,
        ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
          ∂(gaussianReal 0 1) ∂((gaussianPi N).prod (gaussianReal 0 1)) :=
      hprodOuter'
    _ = ∫ y : Fin N → ℝ, ∫ s : ℝ, ∫ t : ℝ,
        F (normalizePi (doubleExtendLast y s t))
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      calc
        _ = ∫ y : Fin N → ℝ,
            ∫ s : ℝ,
              ∫ t : ℝ, F (normalizePi (doubleExtendLast (y, s).1 (y, s).2 t))
                ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) ∂(gaussianPi N) :=
          hprodInner
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with y
          apply integral_congr_ae
          filter_upwards [] with s
          rfl

/-! ## The simultaneous affine scaling step -/

/-- Two-dimensional Lebesgue scaling, kept separate from the limiting argument. -/
lemma integral_comp_scale_prod {H : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    (∫ s, ∫ t, H s t) =
      c ^ 2 * ∫ u, ∫ v, H (c * u) (c * v) := by
  have hinner : ∀ s : ℝ, ∫ v, H s (c * v) =
      (1 / c) * ∫ t, H s t := by
    intro s
    have h := Measure.integral_comp_mul_left (fun t : ℝ => H s t) c
    simpa [smul_eq_mul, abs_of_pos hc, div_eq_mul_inv] using h
  have houter :
      ∫ u, (∫ v, H (c * u) (c * v)) =
        (1 / c) * ∫ s, (∫ v, H s (c * v)) := by
    have h := Measure.integral_comp_mul_left
      (fun s : ℝ => ∫ v, H s (c * v)) c
    simpa [smul_eq_mul, abs_of_pos hc, div_eq_mul_inv] using h
  symm
  calc
    c ^ 2 * ∫ u, ∫ v, H (c * u) (c * v) =
        c ^ 2 * (∫ u, (∫ v, H (c * u) (c * v))) := by rfl
    _ = c ^ 2 * ((1 / c) * ∫ s, (∫ v, H s (c * v))) := by rw [houter]
    _ = c * ∫ s, (∫ v, H s (c * v)) := by
      field_simp [ne_of_gt hc]
    _ = c * ∫ s, ((1 / c) * ∫ t, H s t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with s
      rw [hinner s]
    _ = ∫ s, ∫ t, H s t := by
      rw [integral_const_mul]
      field_simp [ne_of_gt hc]

/-! ## Measurability and integrability for the scaled two-slab integrand -/

lemma continuous_doubleExtendLast_pair {N : ℕ} (y : Fin N → ℝ) (c : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      doubleExtendLast y (c * z.1) (c * z.2)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ ?_ i
  · have h := (continuous_const : Continuous (fun _ : ℝ × ℝ => c)).mul
        (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2))
    convert h using 1
    funext z
    simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · have h := (continuous_const : Continuous (fun _ : ℝ × ℝ => c)).mul
          (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1))
      convert h using 1
      funext z
      simp [doubleExtendLast, Slice.HarmonicDecomp.extendLast]
    · intro i
      simpa [doubleExtendLast, Slice.HarmonicDecomp.extendLast] using
        (continuous_const : Continuous (fun _ : ℝ × ℝ => y i))

lemma measurable_double_scaled_integrand {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G)
    (y : Fin N → ℝ) (ε : ℝ) :
    Measurable (fun z : ℝ × ℝ =>
      gaussianPDFReal 0 1 (ε * radialNorm y * z.1) *
        (gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
          (if (abs (normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
                  (ε * radialNorm y * z.2)) (Fin.last (N + 1))) ≤ ε ∧
              abs (normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
                  (ε * radialNorm y * z.2))
                (Fin.castSucc (Fin.last N))) ≤ ε)
            then G (normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
                  (ε * radialNorm y * z.2))) else 0))) := by
  let c : ℝ := ε * radialNorm y
  have hraw : Measurable (fun z : ℝ × ℝ =>
      doubleExtendLast y (c * z.1) (c * z.2)) :=
    (continuous_doubleExtendLast_pair y c).measurable
  have hnorm : Measurable (fun z : ℝ × ℝ =>
      normalizePi (doubleExtendLast y (c * z.1) (c * z.2))) :=
    measurable_normalizePi.comp hraw
  have hcond : MeasurableSet {z : ℝ × ℝ |
      abs (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
          (Fin.last (N + 1))) ≤ ε ∧
        abs (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
          (Fin.castSucc (Fin.last N))) ≤ ε} := by
    exact (measurableSet_le
      (measurable_abs.comp
        ((measurable_pi_apply (Fin.last (N + 1))).comp hnorm))
      measurable_const).inter
      (measurableSet_le
        (measurable_abs.comp
          ((measurable_pi_apply (Fin.castSucc (Fin.last N))).comp hnorm))
        measurable_const)
  have hite : Measurable (fun z : ℝ × ℝ =>
      if abs (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
          (Fin.last (N + 1))) ≤ ε ∧
          abs (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))
            (Fin.castSucc (Fin.last N))) ≤ ε
        then G (normalizePi (doubleExtendLast y (c * z.1) (c * z.2))) else 0) :=
    Measurable.ite hcond (hG.measurable.comp hnorm) measurable_const
  have hpdf1 : Measurable (fun z : ℝ × ℝ =>
      gaussianPDFReal 0 1 (c * z.1)) :=
    (measurable_gaussianPDFReal 0 1).comp
      ((measurable_const : Measurable (fun _ : ℝ × ℝ => c)).mul measurable_fst)
  have hpdf2 : Measurable (fun z : ℝ × ℝ =>
      gaussianPDFReal 0 1 (c * z.2)) :=
    (measurable_gaussianPDFReal 0 1).comp
      ((measurable_const : Measurable (fun _ : ℝ × ℝ => c)).mul measurable_snd)
  exact hpdf1.mul (hpdf2.mul hite)

lemma measurable_double_coordinate_slab {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) (ε : ℝ) :
    Measurable (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
      if |normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)
          (Fin.last (N + 1))| ≤ ε ∧
         |normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)
          (Fin.castSucc (Fin.last N))| ≤ ε
      then G (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)) else 0) := by
  have hnorm : Measurable (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
      normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)) := by
    have h := (measurePreserving_doubleNormalize N).measurable
    simpa [Function.comp_def] using h
  have hcond : MeasurableSet {p : ((Fin N → ℝ) × ℝ) × ℝ |
      |normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)
          (Fin.last (N + 1))| ≤ ε ∧
        |normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)
          (Fin.castSucc (Fin.last N))| ≤ ε} := by
    exact (measurableSet_le
      (measurable_abs.comp
        ((measurable_pi_apply (Fin.last (N + 1))).comp hnorm))
      measurable_const).inter
      (measurableSet_le
        (measurable_abs.comp
          ((measurable_pi_apply (Fin.castSucc (Fin.last N))).comp hnorm))
        measurable_const)
  exact Measurable.ite hcond (hG.measurable.comp hnorm) measurable_const

lemma integrable_double_coordinate_slab {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) (ε : ℝ) :
    Integrable
      (fun θ : Fin (N + 2) → ℝ =>
        if |θ (Fin.last (N + 1))| ≤ ε ∧
            |θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0)
      (sphereLaw (N + 2)) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hcond : MeasurableSet {θ : Fin (N + 2) → ℝ |
      |θ (Fin.last (N + 1))| ≤ ε ∧
        |θ (Fin.castSucc (Fin.last N))| ≤ ε} := by
    exact (measurableSet_le
      (measurable_abs.comp (measurable_pi_apply (Fin.last (N + 1))))
      measurable_const).inter
      (measurableSet_le
        (measurable_abs.comp
          (measurable_pi_apply (Fin.castSucc (Fin.last N))))
        measurable_const)
  have hmeas : Measurable (fun θ : Fin (N + 2) → ℝ =>
      if |θ (Fin.last (N + 1))| ≤ ε ∧
          |θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0) :=
    Measurable.ite hcond hG.measurable measurable_const
  refine integrable_of_ae_bound (C := C) hmeas ?_
  rw [sphereLaw, ae_map_iff measurable_normalizePi.aemeasurable]
  · filter_upwards [] with x
    by_cases hc :
        |normalizePi x (Fin.last (N + 1))| ≤ ε ∧
          |normalizePi x (Fin.castSucc (Fin.last N))| ≤ ε
    · simp [hc]
      exact hGb x
    · simp [hc, hC]
  · exact measurableSet_le hmeas.norm measurable_const

lemma integral_gaussian_prod_density {H : ℝ → ℝ → ℝ} :
    (∫ s, ∫ t, H s t ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)) =
      ∫ s, ∫ t,
        gaussianPDFReal 0 1 s * (gaussianPDFReal 0 1 t * H s t)
          ∂volume ∂volume := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_const_mul]

lemma integral_gaussian_prod_density_scale {H : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    (∫ s, ∫ t, H s t ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)) =
      c ^ 2 * ∫ u, ∫ v,
        gaussianPDFReal 0 1 (c * u) *
          (gaussianPDFReal 0 1 (c * v) * H (c * u) (c * v))
          ∂volume ∂volume := by
  rw [integral_gaussian_prod_density]
  exact integral_comp_scale_prod (H := fun s t =>
    gaussianPDFReal 0 1 s * (gaussianPDFReal 0 1 t * H s t)) hc

lemma integrable_radialNorm_sq_gaussianPi {N : ℕ} :
    Integrable (fun y : Fin N → ℝ => radialNorm y ^ 2) (gaussianPi N) := by
  have hsum : Integrable (fun y : Fin N → ℝ => ∑ i : Fin N, |y i| ^ (2 : ℝ))
      (gaussianPi N) :=
    Gaussian.integrable_sum_coord_rpow_gaussianPi (n := N) (m := 2) (by norm_num)
  have heq : (fun y : Fin N → ℝ => radialNorm y ^ 2) =
      (fun y : Fin N → ℝ => ∑ i : Fin N, |y i| ^ (2 : ℝ)) := by
    funext y
    rw [radialNorm, Real.sq_sqrt]
    · simp [dotProduct, pow_two]
    · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
  rw [heq]
  exact hsum

lemma ae_double_box_away_from_boundary :
    ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))),
      |z.1| ≠ 1 ∧ |z.2| ≠ 1 := by
  let μbox := (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  have hone : ∀ᵐ u ∂(volume.restrict (Set.Icc (-2 : ℝ) 2)), |u| ≠ 1 := by
    have h1 := Measure.ae_ne (volume.restrict (Set.Icc (-2 : ℝ) 2)) (1 : ℝ)
    have hm1 := Measure.ae_ne (volume.restrict (Set.Icc (-2 : ℝ) 2)) (-1 : ℝ)
    filter_upwards [h1, hm1] with u hu1 hum1 hu
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with h | h
    · exact hu1 h
    · exact hum1 (by simpa using h)
  have hset : MeasurableSet {z : ℝ × ℝ | |z.1| ≠ 1 ∧ |z.2| ≠ 1} := by
    have h : MeasurableSet {u : ℝ | |u| ≠ 1} :=
      (measurableSet_eq_fun measurable_abs measurable_const).compl
    exact (h.preimage measurable_fst).inter (h.preimage measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [hone] with u hu
  filter_upwards [hone] with v hv
  exact ⟨hu, hv⟩

lemma integral_box_supported {f : ℝ × ℝ → ℝ}
    (hfint : Integrable f
      ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))))
    (hsupp : ∀ z, f z ≠ 0 → |z.1| ≤ 2 ∧ |z.2| ≤ 2) :
    (∫ u, ∫ v, f (u, v) ∂volume ∂volume) =
      ∫ z, f z ∂((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))) := by
  let I : Set ℝ := Set.Icc (-2 : ℝ) 2
  let μbox := (volume.restrict I).prod (volume.restrict I)
  have hI : MeasurableSet I := by simp [I]
  have hinner : ∀ u : ℝ,
      MeasureTheory.integral (μ := volume.restrict I) (fun v : ℝ => f (u, v)) =
        MeasureTheory.integral (μ := volume) (fun v : ℝ => f (u, v)) := by
    intro u
    calc
      MeasureTheory.integral (μ := volume.restrict I) (fun v : ℝ => f (u, v)) =
          MeasureTheory.integral (μ := volume)
            (Set.indicator I (fun v : ℝ => f (u, v))) := by
              symm
              exact MeasureTheory.integral_indicator (μ := volume) (s := I)
                (f := fun v : ℝ => f (u, v)) hI
      _ = MeasureTheory.integral (μ := volume) (fun v : ℝ => f (u, v)) := by
        apply integral_congr_ae
        filter_upwards [] with v
        by_cases hv : v ∈ I
        · simp [Set.indicator_of_mem hv]
        · have hz : f (u, v) = 0 := by
            by_contra hne
            have hs := hsupp (u, v) hne
            have hv' : v ∈ I := by
              simpa [I, Set.mem_Icc] using (abs_le.mp hs.2)
            exact hv hv'
          simp [Set.indicator, hv, hz]
  have houter_restrict : ∀ u : ℝ, u ∉ I →
      MeasureTheory.integral (μ := volume.restrict I) (fun v : ℝ => f (u, v)) = 0 := by
    intro u hu
    rw [hinner u]
    have hz : ∀ v : ℝ, f (u, v) = 0 := by
      intro v
      by_contra hne
      have hs := hsupp (u, v) hne
      have hu' : u ∈ I := by
        simpa [I, Set.mem_Icc] using (abs_le.mp hs.1)
      exact hu hu'
    have hz' : (fun v : ℝ => f (u, v)) = 0 := by
      funext v
      simp [hz v]
    rw [hz']
    simp
  have houter_restrict_eq :
      MeasureTheory.integral (μ := volume) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) =
        MeasureTheory.integral (μ := volume.restrict I) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) := by
    calc
      MeasureTheory.integral (μ := volume) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) =
          MeasureTheory.integral (μ := volume)
            (Set.indicator I (fun u : ℝ =>
              MeasureTheory.integral (μ := volume.restrict I)
                (fun v : ℝ => f (u, v)))) := by
              apply integral_congr_ae
              filter_upwards [] with u
              by_cases hu : u ∈ I
              · simp [Set.indicator_of_mem hu]
              · simp [Set.indicator, hu, houter_restrict u hu]
      _ = MeasureTheory.integral (μ := volume.restrict I) (fun u : ℝ =>
            MeasureTheory.integral (μ := volume.restrict I)
              (fun v : ℝ => f (u, v))) := by
        exact MeasureTheory.integral_indicator (μ := volume) (s := I)
          (f := fun u : ℝ => MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) hI
  have hprod :
      MeasureTheory.integral (μ := μbox) f =
        MeasureTheory.integral (μ := volume.restrict I) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) := by
    have h := MeasureTheory.integral_prod
      (μ := volume.restrict I) (ν := volume.restrict I) (f := f) hfint
    simpa [μbox, Prod.fst, Prod.snd] using h
  calc
    (∫ u, ∫ v, f (u, v) ∂volume ∂volume) =
        MeasureTheory.integral (μ := volume) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) := by
          apply integral_congr_ae
          filter_upwards [] with u
          exact (hinner u).symm
    _ = MeasureTheory.integral (μ := volume.restrict I) (fun u : ℝ =>
          MeasureTheory.integral (μ := volume.restrict I)
            (fun v : ℝ => f (u, v))) := houter_restrict_eq
    _ = ∫ z, f z ∂μbox := hprod.symm

lemma integral_unit_square_in_box (A : ℝ) :
    (∫ z : ℝ × ℝ,
      if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then A else 0
      ∂((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2)))) = 4 * A := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hfun : (fun z : ℝ × ℝ =>
      if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then A else 0) =
      S.indicator (fun _ : ℝ × ℝ => A) := by
    funext z
    by_cases hz : |z.1| ≤ 1 ∧ |z.2| ≤ 1
    · have hzS : z ∈ S := by
        rw [Set.mem_prod]
        constructor
        · simpa only [Set.mem_Icc] using (abs_le.mp hz.1)
        · simpa only [Set.mem_Icc] using (abs_le.mp hz.2)
      simp [hz, Set.indicator, hzS]
    · have hzS : z ∉ S := by
        intro h
        have h' := Set.mem_prod.mp h
        apply hz
        constructor
        · exact abs_le.2 (by simpa only [Set.mem_Icc] using h'.1)
        · exact abs_le.2 (by simpa only [Set.mem_Icc] using h'.2)
      simp [hz, Set.indicator, hzS]
  rw [hfun, MeasureTheory.integral_indicator hS]
  rw [MeasureTheory.integral_const]
  change (((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))).restrict S).real univ • A = 4 * A
  have hmeasure :
      ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Set.Icc (-2 : ℝ) 2))) S = 4 := by
    dsimp [S]
    rw [Measure.prod_prod]
    rw [Measure.restrict_apply measurableSet_Icc]
    rw [show Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (-2 : ℝ) 2 = Set.Icc (-1 : ℝ) 1 by
      ext x
      simp only [mem_inter_iff, Set.mem_Icc]
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, by constructor <;> linarith [h.1, h.2]⟩]
    rw [Real.volume_Icc]
    norm_num
  simp [Measure.real, hmeasure]

lemma tendsto_double_scaled_integrand {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G)
    {y : Fin N → ℝ} (hy : y ≠ 0) (u v : ℝ)
    (hu : |u| ≠ 1) (hv : |v| ≠ 1) :
    Tendsto
      (fun ε : ℝ =>
        gaussianPDFReal 0 1 (ε * radialNorm y * u) *
          (gaussianPDFReal 0 1 (ε * radialNorm y * v) *
            (if
              |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
              |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε
             then G (normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v))) else 0)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          (if |u| ≤ 1 ∧ |v| ≤ 1 then
            G (equatorialEmbedding2 N (normalizePi y)) else 0)))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hid : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hargu : Tendsto (fun ε : ℝ => ε * radialNorm y * u) l (𝓝 (0 : ℝ)) := by
    have h := hid.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => radialNorm y * u) l (𝓝 (radialNorm y * u)))
    simpa [mul_assoc] using h
  have hargv : Tendsto (fun ε : ℝ => ε * radialNorm y * v) l (𝓝 (0 : ℝ)) := by
    have h := hid.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => radialNorm y * v) l (𝓝 (radialNorm y * v)))
    simpa [mul_assoc] using h
  have hpdf0 : Tendsto (fun z : ℝ => gaussianPDFReal 0 1 z) (𝓝 (0 : ℝ))
      (𝓝 p0) := by
    have hcont : Continuous (fun z : ℝ => gaussianPDFReal 0 1 z) := by
      unfold gaussianPDFReal
      fun_prop
    have h := (hcont.continuousAt : ContinuousAt
      (fun z : ℝ => gaussianPDFReal 0 1 z) (0 : ℝ))
    simpa [p0, Gaussian.gaussianPDFReal_standard_eq] using h.tendsto
  have hpdfu := hpdf0.comp hargu
  have hpdfv := hpdf0.comp hargv
  have hpath := tendsto_normalizePi_doubleExtendLast_scaled hy u v
  have hGpath := hG.continuousAt.tendsto.comp hpath
  have hindicator := double_slab_indicator_tendsto hy u v hu hv
  let C : ℝ → Prop := fun ε =>
    |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
        (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε
  have hfactor : Tendsto (fun ε : ℝ =>
      if C ε then G (normalizePi (doubleExtendLast y
        (ε * radialNorm y * u) (ε * radialNorm y * v))) else 0) l
      (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then
        G (equatorialEmbedding2 N (normalizePi y)) else 0)) := by
    have hI : Tendsto (fun ε : ℝ => if C ε then (1 : ℝ) else 0) l
        (𝓝 (if |u| ≤ 1 ∧ |v| ≤ 1 then (1 : ℝ) else 0)) := by
      simpa [C] using hindicator
    have hprod := hI.mul hGpath
    simpa [C, mul_ite] using hprod
  have hfull := hpdfu.mul (hpdfv.mul hfactor)
  simpa [p0] using hfull

/-- Limit, for a fixed tail `y ≠ 0`, of the rescaled double integral over the two appended
coordinates: as `ε → 0⁺` it tends to `4 (2π)⁻¹ G(y/|y|)`, with `y/|y|` embedded in the
codimension-two equator. -/
theorem tendsto_double_scaled_integral {N : ℕ}
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    Tendsto
      (fun ε : ℝ => ∫ u, ∫ v,
        gaussianPDFReal 0 1 (ε * radialNorm y * u) *
          (gaussianPDFReal 0 1 (ε * radialNorm y * v) *
            (if
              |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v)) (Fin.last (N + 1))| ≤ ε ∧
              |normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v)) (Fin.castSucc (Fin.last N))| ≤ ε
             then G (normalizePi (doubleExtendLast y (ε * radialNorm y * u)
                  (ε * radialNorm y * v))) else 0))
          ∂volume ∂volume)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (4 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        G (equatorialEmbedding2 N (normalizePi y)))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let Ccond : ℝ → (ℝ × ℝ) → Prop := fun ε z =>
    |normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
        (ε * radialNorm y * z.2)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
        (ε * radialNorm y * z.2)) (Fin.castSucc (Fin.last N))| ≤ ε
  let f : ℝ → (ℝ × ℝ) → ℝ := fun ε z =>
    gaussianPDFReal 0 1 (ε * radialNorm y * z.1) *
      (gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
        (if Ccond ε z then G (normalizePi (doubleExtendLast y
          (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0))
  let g : (ℝ × ℝ) → ℝ := fun z =>
    p0 * (p0 * (if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then
      G (equatorialEmbedding2 N (normalizePi y)) else 0))
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hfmeas : ∀ ε : ℝ, AEStronglyMeasurable (f ε) μbox := by
    intro ε
    have h := (measurable_double_scaled_integrand hG y ε).aestronglyMeasurable
      (μ := μbox)
    simpa [f, Ccond] using h
  have hfbound : ∀ ε : ℝ, ∀ z : ℝ × ℝ, ‖f ε z‖ ≤ C * p0 ^ 2 := by
    intro ε z
    have hGz : ‖if Ccond ε z then G (normalizePi (doubleExtendLast y
        (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖ ≤ C := by
      by_cases hc : Ccond ε z
      · simp [hc]
        exact hGb _
      · simp [hc, hC]
    have hpdfu : gaussianPDFReal 0 1 (ε * radialNorm y * z.1) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * z.1)
    have hpdfv : gaussianPDFReal 0 1 (ε * radialNorm y * z.2) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * z.2)
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * z.1)
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * z.2)
    have hinner : gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
          ‖if Ccond ε z then G (normalizePi (doubleExtendLast y
            (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖ ≤ p0 * C := by
      exact mul_le_mul hpdfv hGz (norm_nonneg _) hp0
    calc
      ‖f ε z‖ = gaussianPDFReal 0 1 (ε * radialNorm y * z.1) *
          (gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
            ‖if Ccond ε z then G (normalizePi (doubleExtendLast y
              (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖) := by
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
    have h := tendsto_double_scaled_integrand hG hy z.1 z.2 hz.1 hz.2
    simpa [f, g, Ccond, l, p0] using h
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ => C * p0 ^ 2)
    (by filter_upwards [] with ε; exact hfmeas ε)
    hbound hDint hlim
  have hcalc : ∫ z, g z ∂μbox =
      4 * p0 ^ 2 * G (equatorialEmbedding2 N (normalizePi y)) := by
    calc
      ∫ z, g z ∂μbox =
          ∫ z, if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then
            p0 * (p0 * G (equatorialEmbedding2 N (normalizePi y))) else 0 ∂μbox := by
              apply integral_congr_ae
              filter_upwards [] with z
              by_cases hz : |z.1| ≤ 1 ∧ |z.2| ≤ 1 <;> simp [g, hz]
      _ = 4 * (p0 * (p0 * G (equatorialEmbedding2 N (normalizePi y)))) :=
        integral_unit_square_in_box _
      _ = 4 * p0 ^ 2 * G (equatorialEmbedding2 N (normalizePi y)) := by ring
  have hDCT' : Tendsto (fun ε => ∫ z, f ε z ∂μbox) l
      (𝓝 (4 * p0 ^ 2 * G (equatorialEmbedding2 N (normalizePi y)))) := by
    simpa [hcalc] using hDCT
  have hhalf : Set.Ioo (0 : ℝ) (1 / 2) ∈ l := by
    refine mem_nhdsWithin.2 ⟨Set.Iio (1 / 2), isOpen_Iio, ?_, ?_⟩
    · exact mem_Iio.2 (by norm_num)
    · intro ε hε
      exact ⟨hε.2, hε.1⟩
  have heq : ∀ᶠ ε in l,
      (∫ z, f ε z ∂μbox) =
        ∫ u, ∫ v, f ε (u, v) ∂volume ∂volume := by
    filter_upwards [hhalf] with ε hε
    have hsupport : ∀ z, f ε z ≠ 0 → |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
      intro z hne
      by_contra hz
      by_cases hc : Ccond ε z
      · have hs := double_slab_scaled_support hy hε.1 hε.2 z.1 z.2 (by
          simpa [Ccond] using hc)
        exact hz hs
      · simp [f, Ccond, hc] at hne
    have hfint : Integrable (f ε) μbox := by
      refine (integrable_const (C * p0 ^ 2)).mono' (hfmeas ε) ?_
      filter_upwards [] with z
      exact hfbound ε z
    have hbox := integral_box_supported hfint hsupport
    simpa [f, Ccond, μbox] using hbox.symm
  have hfinal := hDCT'.congr' heq
  simpa [f, p0, l] using hfinal

/-- The two-coordinate slab limit: for continuous `G` on `ℝ^{N+2}`,
`ε⁻² 𝔼_θ [1{|θ_{N+1}| ≤ ε, |θ_N| ≤ ε} G(θ)]`, with `θ` uniform on the sphere, tends as `ε → 0⁺` to
`𝔼_y [4 (2π)⁻¹ |y|² G(y/|y|)]`, with `y ∼ γ^N` and `y/|y|` embedded in the codimension-two
equator. -/
theorem tendsto_double_coordinate_slab_integral {N : ℕ} (hN : 0 < N)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        (1 / ε ^ 2) * ∫ θ,
          (if |θ (Fin.last (N + 1))| ≤ ε ∧
              |θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∫ y,
        4 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * radialNorm y ^ 2 *
          G (equatorialEmbedding2 N (normalizePi y)) ∂(gaussianPi N))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let μbox : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Icc (-2 : ℝ) 2)).prod
      (volume.restrict (Set.Icc (-2 : ℝ) 2))
  let A : ℝ → (Fin (N + 2) → ℝ) → ℝ := fun ε θ =>
    if |θ (Fin.last (N + 1))| ≤ ε ∧
        |θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0
  let Ccond : ℝ → (Fin N → ℝ) → (ℝ × ℝ) → Prop := fun ε y z =>
    |normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
        (ε * radialNorm y * z.2)) (Fin.last (N + 1))| ≤ ε ∧
      |normalizePi (doubleExtendLast y (ε * radialNorm y * z.1)
        (ε * radialNorm y * z.2)) (Fin.castSucc (Fin.last N))| ≤ ε
  let B : ℝ → (Fin N → ℝ) → (ℝ × ℝ) → ℝ := fun ε y z =>
    gaussianPDFReal 0 1 (ε * radialNorm y * z.1) *
      (gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
        (if Ccond ε y z then G (normalizePi (doubleExtendLast y
          (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0))
  let J : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    ∫ s, ∫ t,
      A ε (normalizePi (doubleExtendLast y s t))
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
  let K : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    ∫ u, ∫ v, B ε y (u, v) ∂volume ∂volume
  let F : ℝ → (Fin N → ℝ) → ℝ := fun ε y => (1 / ε ^ 2) * J ε y
  let L : (Fin N → ℝ) → ℝ := fun y =>
    4 * p0 ^ 2 * radialNorm y ^ 2 *
      G (equatorialEmbedding2 N (normalizePi y))
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hp0 : 0 ≤ p0 := by
    dsimp [p0]
    positivity
  have hJmeas : ∀ ε : ℝ, AEStronglyMeasurable (J ε) (gaussianPi N) := by
    intro ε
    have hA : AEStronglyMeasurable
        (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
          A ε (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
        (((gaussianPi N).prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
      have h := (measurable_double_coordinate_slab hG ε).aestronglyMeasurable
        (μ := ((gaussianPi N).prod (gaussianReal 0 1)).prod
          (gaussianReal 0 1))
      simpa [A, Function.comp_def] using h
    have hq := hA.integral_prod_right'
    have hr := hq.integral_prod_right'
    simpa [J, Prod.fst, Prod.snd] using hr
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (gaussianPi N) := by
    intro ε
    have h := (hJmeas ε).const_mul (1 / ε ^ 2)
    simpa [F] using h
  have hBmeas : ∀ ε : ℝ, ∀ y : Fin N → ℝ,
      AEStronglyMeasurable (B ε y) μbox := by
    intro ε y
    have h := (measurable_double_scaled_integrand hG y ε).aestronglyMeasurable
      (μ := μbox)
    simpa [B, Ccond] using h
  have hBbound : ∀ ε : ℝ, ∀ y : Fin N → ℝ, ∀ z : ℝ × ℝ,
      ‖B ε y z‖ ≤ C * p0 ^ 2 := by
    intro ε y z
    have hGz : ‖if Ccond ε y z then G (normalizePi (doubleExtendLast y
        (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖ ≤ C := by
      by_cases hc : Ccond ε y z
      · simp [hc]
        exact hGb _
      · simp [hc, hC]
    have hpdfu : gaussianPDFReal 0 1 (ε * radialNorm y * z.1) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * z.1)
    have hpdfv : gaussianPDFReal 0 1 (ε * radialNorm y * z.2) ≤ p0 := by
      simpa [p0] using gaussianPDFReal_standard_le_at_zero
        (ε * radialNorm y * z.2)
    have hpdfunonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * z.1)
    have hpdfvnonneg := gaussianPDFReal_nonneg 0 1
      (ε * radialNorm y * z.2)
    have hinner : gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
          ‖if Ccond ε y z then G (normalizePi (doubleExtendLast y
            (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖ ≤ p0 * C := by
      exact mul_le_mul hpdfv hGz (norm_nonneg _) hp0
    calc
      ‖B ε y z‖ = gaussianPDFReal 0 1 (ε * radialNorm y * z.1) *
          (gaussianPDFReal 0 1 (ε * radialNorm y * z.2) *
            ‖if Ccond ε y z then G (normalizePi (doubleExtendLast y
              (ε * radialNorm y * z.1) (ε * radialNorm y * z.2))) else 0‖) := by
              rw [norm_mul, norm_mul]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfunonneg]
              rw [Real.norm_eq_abs, abs_of_nonneg hpdfvnonneg]
      _ ≤ p0 * (p0 * C) :=
        mul_le_mul hpdfu hinner
          (mul_nonneg hpdfvnonneg (norm_nonneg _)) hp0
      _ = C * p0 ^ 2 := by ring
  have hBsupport : ∀ {ε : ℝ} {y : Fin N → ℝ} {z : ℝ × ℝ},
      0 < ε → ε < 1 / 2 → y ≠ 0 → B ε y z ≠ 0 →
        |z.1| ≤ 2 ∧ |z.2| ≤ 2 := by
    intro ε y z hε hεhalf hy hne
    by_contra hz
    by_cases hc : Ccond ε y z
    · have hs := double_slab_scaled_support hy hε hεhalf z.1 z.2 (by
        simpa [Ccond] using hc)
      exact hz hs
    · simp [B, Ccond, hc] at hne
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
  have hscale : ∀ {ε : ℝ} {y : Fin N → ℝ}, y ≠ 0 → 0 < ε →
      J ε y = (ε * radialNorm y) ^ 2 * K ε y := by
    intro ε y hy hε
    have hc : 0 < ε * radialNorm y := by
      exact mul_pos hε (by
        change 0 < Real.sqrt (y ⬝ᵥ y)
        exact Real.sqrt_pos.2 (dotProduct_self_pos hy))
    have h := integral_gaussian_prod_density_scale
      (H := fun s t => A ε (normalizePi (doubleExtendLast y s t))) hc
    simpa [J, K, A, B, Ccond] using h
  have hFeq : ∀ {ε : ℝ} {y : Fin N → ℝ}, y ≠ 0 → 0 < ε →
      F ε y = radialNorm y ^ 2 * K ε y := by
    intro ε y hy hε
    dsimp [F]
    rw [hscale hy hε]
    field_simp [ne_of_gt hε]
  have hKbound : ∀ {ε : ℝ} {y : Fin N → ℝ}, 0 < ε → ε < 1 / 2 →
      y ≠ 0 → ‖K ε y‖ ≤ 16 * C * p0 ^ 2 := by
    intro ε y hε hεhalf hy
    have hint : Integrable (B ε y) μbox := by
      refine (integrable_const (C * p0 ^ 2)).mono' (hBmeas ε y) ?_
      filter_upwards [] with z
      exact hBbound ε y z
    have hbox := integral_box_supported hint (fun z hne =>
      hBsupport hε hεhalf hy hne)
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := μbox) (f := B ε y) (C := C * p0 ^ 2) (by
        filter_upwards [] with z
        exact hBbound ε y z)
    calc
      ‖K ε y‖ = ‖∫ z, B ε y z ∂μbox‖ := by
        rw [show K ε y = ∫ z, B ε y z ∂μbox by simpa [K] using hbox]
      _ ≤ (C * p0 ^ 2) * μbox.real Set.univ := hnorm
      _ = 16 * C * p0 ^ 2 := by rw [hboxmass]; ring
  have hhalf : Set.Ioo (0 : ℝ) (1 / 2) ∈ l := by
    refine mem_nhdsWithin.2 ⟨Set.Iio (1 / 2), isOpen_Iio, ?_, ?_⟩
    · exact mem_Iio.2 (by norm_num)
    · intro ε hε
      exact ⟨hε.2, hε.1⟩
  have hFbound : ∀ᶠ ε in l, ∀ᵐ y ∂(gaussianPi N),
      ‖F ε y‖ ≤ 16 * C * p0 ^ 2 * radialNorm y ^ 2 := by
    filter_upwards [hhalf] with ε hε
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    rw [hFeq hy hε.1, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    calc
      radialNorm y ^ 2 * ‖K ε y‖ ≤
          radialNorm y ^ 2 * (16 * C * p0 ^ 2) :=
        mul_le_mul_of_nonneg_left (hKbound hε.1 hε.2 hy) (sq_nonneg _)
      _ = 16 * C * p0 ^ 2 * radialNorm y ^ 2 := by ring
  have hmajor : Integrable (fun y : Fin N → ℝ =>
      16 * C * p0 ^ 2 * radialNorm y ^ 2) (gaussianPi N) := by
    convert (integrable_radialNorm_sq_gaussianPi (N := N)).const_mul
      (16 * C * p0 ^ 2) using 1
  have hlim : ∀ᵐ y ∂(gaussianPi N), Tendsto (fun ε => F ε y) l (𝓝 (L y)) := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hscaled := tendsto_double_scaled_integral hG hy
    have hprod := (tendsto_const_nhds : Tendsto (fun _ : ℝ => radialNorm y ^ 2)
        l (𝓝 (radialNorm y ^ 2))).mul hscaled
    have heq : ∀ᶠ ε in l, F ε y = radialNorm y ^ 2 * K ε y := by
      filter_upwards [eventually_mem_nhdsWithin] with ε hε
      exact hFeq hy hε
    have heq' : ∀ᶠ ε in l, radialNorm y ^ 2 * K ε y = F ε y := by
      filter_upwards [heq] with ε hε
      exact hε.symm
    have hfinal := hprod.congr' heq'
    simpa [F, K, B, Ccond, L, p0, l, mul_assoc, mul_left_comm, mul_comm] using hfinal
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun y : Fin N → ℝ => 16 * C * p0 ^ 2 * radialNorm y ^ 2)
    (by filter_upwards [] with ε; exact hFmeas ε)
    hFbound hmajor hlim
  have hEq : ∀ ε : ℝ,
      (1 / ε ^ 2) * ∫ θ, A ε θ ∂(sphereLaw (N + 2)) =
        ∫ y, F ε y ∂(gaussianPi N) := by
    intro ε
    have hsource := integral_sphereLaw_double_reindex
      (N := N) (F := A ε) (integrable_double_coordinate_slab hG ε)
    have hsource' : ∫ θ, A ε θ ∂(sphereLaw (N + 2)) = ∫ y, J ε y ∂(gaussianPi N) := by
      simpa [A, J] using hsource
    rw [hsource']
    calc
      (1 / ε ^ 2) * ∫ y, J ε y ∂(gaussianPi N) =
          ∫ y, (1 / ε ^ 2) * J ε y ∂(gaussianPi N) := by
            symm
            exact integral_const_mul (μ := gaussianPi N) (1 / ε ^ 2) (J ε)
      _ = ∫ y, F ε y ∂(gaussianPi N) := by rfl
  have hfinal := hDCT.congr'
    (Filter.Eventually.of_forall (fun ε => (hEq ε).symm))
  simpa [A, L, p0, l, mul_assoc, mul_left_comm, mul_comm] using hfinal

end
end UniqueGames.EldanMoshkovitz
