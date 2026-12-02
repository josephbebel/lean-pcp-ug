import UniqueGames.KhotMoshkovitz.Reduction

/-!
# The one-dimensional boundary estimate

Source: Khot–Moshkovitz, *Candidate Hard Unique Game*, §4, Lemma 4.1.

`UniqueGames.KhotMoshkovitz.Reduction` identifies rejection of the low-boundary test with
disagreement of the interval function on two correlated `N(0,n)` variables `(S,S')`.
`interval_ne_imp_distInt_le` shows that disagreement forces `dist(S, ℤ) ≤ |S' − S|`.
`gaussianReal_distInt_le_measure_le` bounds the `N(0,v)` measure of the `r`-neighbourhood of the
integers by `9r`, uniformly in `v ≥ 1`. Combining this with Markov's inequality for `|S|` gives
the rejection bound `24 √(αn)` of `oneDim_reject_le`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

noncomputable section

/-! ## Distance to the integers -/

/-- The distance from a real number to the nearest integer. -/
def distInt (z : ℝ) : ℝ := |z - round z|

theorem distInt_nonneg (z : ℝ) : 0 ≤ distInt z := abs_nonneg _

theorem distInt_le_of_int (z : ℝ) (k : ℤ) : distInt z ≤ |z - k| := round_le z k

theorem distInt_eq_min (z : ℝ) : distInt z = min (Int.fract z) (1 - Int.fract z) :=
  abs_sub_round_eq_min z

theorem measurable_distInt : Measurable distInt := by
  have : distInt = fun z : ℝ => min (Int.fract z) (1 - Int.fract z) := funext distInt_eq_min
  rw [this]
  exact measurable_fract.min (measurable_const.sub measurable_fract)

/-- A disagreement of the interval function forces an integer between the two points.

If `interval s ≠ interval s'` then `⌊s⌋ ≠ ⌊s'⌋`, so some integer lies weakly between `s` and
`s'`, and in particular `s` is within `|s' − s|` of the integers. -/
theorem interval_ne_imp_distInt_le {s s' : ℝ} (h : interval s ≠ interval s') :
    distInt s ≤ |s' - s| := by
  have hfloor : ⌊s⌋ ≠ ⌊s'⌋ := by
    intro hEq
    exact h (by unfold interval; rw [hEq])
  rcases le_total s s' with hle | hle
  · -- `⌊s'⌋` lies in `(s, s']`
    have hmono : ⌊s⌋ ≤ ⌊s'⌋ := Int.floor_le_floor hle
    have hlt : ⌊s⌋ < ⌊s'⌋ := lt_of_le_of_ne hmono hfloor
    have hs : s < (⌊s'⌋ : ℝ) := by
      have h1 : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
      have h2 : (⌊s⌋ : ℝ) + 1 ≤ (⌊s'⌋ : ℝ) := by exact_mod_cast hlt
      linarith
    have hs' : (⌊s'⌋ : ℝ) ≤ s' := Int.floor_le s'
    calc distInt s ≤ |s - (⌊s'⌋ : ℝ)| := distInt_le_of_int s ⌊s'⌋
      _ = (⌊s'⌋ : ℝ) - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      _ ≤ s' - s := by linarith
      _ ≤ |s' - s| := le_abs_self _
  · -- `⌊s⌋` lies in `(s', s]`
    have hs' : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
    have hmono : ⌊s'⌋ ≤ ⌊s⌋ := Int.floor_le_floor hle
    have hlt : ⌊s'⌋ < ⌊s⌋ := lt_of_le_of_ne hmono (Ne.symm hfloor)
    have hs : s' < (⌊s⌋ : ℝ) := by
      have h1 : s' < (⌊s'⌋ : ℝ) + 1 := Int.lt_floor_add_one s'
      have h2 : (⌊s'⌋ : ℝ) + 1 ≤ (⌊s⌋ : ℝ) := by exact_mod_cast hlt
      linarith
    calc distInt s ≤ |s - (⌊s⌋ : ℝ)| := distInt_le_of_int s ⌊s⌋
      _ = s - (⌊s⌋ : ℝ) := abs_of_nonneg (by linarith)
      _ ≤ s - s' := by linarith
      _ ≤ |s' - s| := by rw [abs_sub_comm]; exact le_abs_self _

/-- The `±1`-valued disagreement indicator: `(1 − uv)/2` is `1` when `u ≠ v` and `0` when
`u = v`, for `u, v ∈ {−1, 1}`. -/
theorem one_sub_interval_mul_interval_le_one (s s' : ℝ) :
    (1 - interval s * interval s') / 2 ≤ 1 := by
  have h1 : interval s = 1 ∨ interval s = -1 := by
    unfold interval; by_cases h : Even ⌊s⌋ <;> simp [h]
  have h2 : interval s' = 1 ∨ interval s' = -1 := by
    unfold interval; by_cases h : Even ⌊s'⌋ <;> simp [h]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem one_sub_interval_mul_interval_nonneg (s s' : ℝ) :
    0 ≤ (1 - interval s * interval s') / 2 := by
  have h1 : interval s = 1 ∨ interval s = -1 := by
    unfold interval; by_cases h : Even ⌊s⌋ <;> simp [h]
  have h2 : interval s' = 1 ∨ interval s' = -1 := by
    unfold interval; by_cases h : Even ⌊s'⌋ <;> simp [h]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- If the two interval values agree then the disagreement indicator vanishes. -/
theorem one_sub_interval_mul_interval_eq_zero {s s' : ℝ} (h : interval s = interval s') :
    (1 - interval s * interval s') / 2 = 0 := by
  rw [← h]
  rw [interval_sq]
  norm_num

/-! ## Two elementary Gaussian moment facts -/

theorem integrable_abs_gaussianReal (v : NNReal) :
    Integrable (fun s : ℝ => |s|) (gaussianReal 0 v) :=
  (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 1)).abs

theorem integrable_sq_gaussianReal (v : NNReal) :
    Integrable (fun s : ℝ => s ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 2).integrable_sq

/-- The second moment of `N(0, v)` is `v`. -/
theorem integral_sq_gaussianReal (v : NNReal) :
    ∫ s, s ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_eq_integral (measurable_id'.aemeasurable)] at h
  simpa using h

/-- `E|S| ≤ √v` for `S ∼ N(0, v)`, by the AM–GM bound `2σ|s| ≤ σ² + s²`. -/
theorem integral_abs_gaussianReal_le (v : NNReal) :
    ∫ s, |s| ∂(gaussianReal 0 v) ≤ Real.sqrt (v : ℝ) := by
  rcases eq_or_lt_of_le (v.coe_nonneg) with hv | hv
  · -- degenerate case: `N(0,0) = δ₀`
    have hv0 : v = 0 := by
      apply NNReal.eq; simpa using hv.symm
    subst hv0
    rw [gaussianReal_zero_var]
    simp
  · set σ := Real.sqrt (v : ℝ) with hσ
    have hσpos : 0 < σ := Real.sqrt_pos.mpr hv
    have hσsq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
    have hpt : ∀ s : ℝ, |s| ≤ (σ + s ^ 2 / σ) / 2 := by
      intro s
      have hs : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      have key : σ + |s| ^ 2 / σ - |s| * 2 = (σ - |s|) ^ 2 / σ := by
        field_simp; ring
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), hs, ← sub_nonneg, key]
      positivity
    calc ∫ s, |s| ∂(gaussianReal 0 v)
        ≤ ∫ s, (σ + s ^ 2 / σ) / 2 ∂(gaussianReal 0 v) := by
          refine integral_mono (integrable_abs_gaussianReal v) ?_
            hpt
          exact (((integrable_const σ).add
            ((integrable_sq_gaussianReal v).div_const σ)).div_const 2)
      _ = (σ + (v : ℝ) / σ) / 2 := by
          rw [integral_div, integral_add (integrable_const σ)
            ((integrable_sq_gaussianReal v).div_const σ), integral_div,
            integral_sq_gaussianReal v]
          simp
      _ = σ := by
          field_simp
          nlinarith [hσsq, hσpos]

/-- Markov's inequality for `|S|`, `S ∼ N(0, v)`. -/
theorem gaussianReal_abs_ge_measure_le (v : NNReal) {R : ℝ} (hR : 0 < R) :
    (gaussianReal 0 v).real {s : ℝ | R ≤ |s|} ≤ Real.sqrt (v : ℝ) / R := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := gaussianReal 0 v) (f := fun s : ℝ => |s|)
    (Filter.Eventually.of_forall (fun s => abs_nonneg s)) (integrable_abs_gaussianReal v) R
  have h2 : R * (gaussianReal 0 v).real {s : ℝ | R ≤ |s|} ≤ Real.sqrt (v : ℝ) :=
    le_trans hmarkov (integral_abs_gaussianReal_le v)
  rw [le_div_iff₀ hR, mul_comm]
  exact h2

/-! ## The lattice estimate

The Gaussian measure of the `r`-neighbourhood of the integer lattice is `O(r)`, uniformly in the
variance once the variance is at least `1`.

The case `r ≥ 1/2` is trivial (a probability is at most `1 ≤ 9r`). The case `r < 1/2` is
`gaussianReal_distInt_le_measure_le_of_lt_half`, proved below.

The proof. Write `I k = latticeBand r k = [k−r, k+r]`, and attach to each `k : ℤ` the cell
`J k = latticeCell r k`, namely `[k−1/2, k−r)` for `k ≥ 1` and `[k+r, k+1/2)` for `k ≤ 0`.
Let `φ_v` be the `N(0,v)` density. Then `{distInt ≤ r} = ⋃ₖ I k` (`distInt_le_iff_exists_int`),
while the `J k` are pairwise disjoint (`x ∈ J k` determines `⌊2x⌋ = latticeCellIndex k`, and that
index determines `k`), so `∑ₖ ν (J k) = ν (⋃ₖ J k) ≤ 1`. It therefore suffices to prove the local
comparison

    ν (I k) ≤ 8 r · ν (J k)   for every `k : ℤ` and every `0 ≤ r < 1/5`,

after which `ν {distInt ≤ r} ≤ ∑ₖ ν (I k) ≤ 8r · ∑ₖ ν (J k) ≤ 8r ≤ 9r`; the remaining range
`1/5 ≤ r` is covered by `1 ≤ 5r ≤ 9r`. The local comparison follows from unimodality of `φ_v`
(`gaussianPDFReal_le_of_abs_le`: `φ_v x ≤ φ_v y` whenever `|y| ≤ |x|`): for `k ≥ 1`, `φ_v` is
decreasing on `[k−1/2, k+r]`, so `ν (I k) ≤ 2r · φ_v(k−r)` while `ν (J k) ≥ (1/2 − r) · φ_v(k−r)`,
and `2r ≤ 8r(1/2 − r)` for `r < 1/4`; `k ≤ −1` is symmetric. For `k = 0` one uses
`ν (I 0) ≤ 2r φ_v(0)` and `ν (J 0) ≥ (1/2 − r) φ_v(1/2)` together with
`φ_v(1/2) = φ_v(0)·e^{−1/(8v)} ≥ (7/8) φ_v(0)` for `v ≥ 1` (`gaussianPDFReal_half_ge`, from
`1 + x ≤ eˣ`), and `2r ≤ 8r(1/2 − r)(7/8)` for `r < 1/5`. -/

/-- The `r`-neighbourhood of `ℤ` is exactly `⋃ₖ [k − r, k + r]`. -/
theorem distInt_le_iff_exists_int {s r : ℝ} :
    distInt s ≤ r ↔ ∃ k : ℤ, |s - (k : ℝ)| ≤ r := by
  constructor
  · intro h
    exact ⟨round s, h⟩
  · rintro ⟨k, hk⟩
    exact le_trans (distInt_le_of_int s k) hk

/-! ### Density-level tools

Unimodality of the centred Gaussian density, and the lower bound `φ_v(1/2) ≥ (7/8) φ_v(0)` for
`v ≥ 1`. -/

theorem nnreal_ne_zero_of_one_le {v : NNReal} (hv : 1 ≤ (v : ℝ)) : v ≠ 0 := by
  intro h
  rw [h] at hv
  norm_num at hv

/-- Unimodality of the centred Gaussian density: `φ_v x ≤ φ_v y` as soon as `|y| ≤ |x|`. -/
theorem gaussianPDFReal_le_of_abs_le {v : NNReal} (hv : 0 < (v : ℝ)) {x y : ℝ}
    (h : |y| ≤ |x|) : gaussianPDFReal 0 v x ≤ gaussianPDFReal 0 v y := by
  have hsq : y ^ 2 ≤ x ^ 2 := by
    have hx := sq_abs x
    have hy := sq_abs y
    nlinarith [abs_nonneg y, abs_nonneg x]
  have h2v : (0 : ℝ) < 2 * (v : ℝ) := by linarith
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_div_iff_of_pos_right h2v]
  linarith

/-- `φ_v(1/2) ≥ (7/8) φ_v(0)` for variance `v ≥ 1`, from `1 + x ≤ eˣ`. -/
theorem gaussianPDFReal_half_ge {v : NNReal} (hv : 1 ≤ (v : ℝ)) :
    7 / 8 * gaussianPDFReal 0 v 0 ≤ gaussianPDFReal 0 v (1 / 2) := by
  have hv0 : (0 : ℝ) < v := by linarith
  have hexp : (7 : ℝ) / 8 ≤ Real.exp (-((1 : ℝ) / 2 - 0) ^ 2 / (2 * (v : ℝ))) := by
    have h1 := Real.add_one_le_exp (-((1 : ℝ) / 2 - 0) ^ 2 / (2 * (v : ℝ)))
    have h2 : ((1 : ℝ) / 2 - 0) ^ 2 / (2 * (v : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (v : ℝ))]
      nlinarith
    have h3 : -(((1 : ℝ) / 2 - 0) ^ 2 / (2 * (v : ℝ)))
        = -((1 : ℝ) / 2 - 0) ^ 2 / (2 * (v : ℝ)) := by ring
    linarith [h3 ▸ h1]
  simp only [gaussianPDFReal]
  have hc : (0 : ℝ) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  have h0 : Real.exp (-((0 : ℝ) - 0) ^ 2 / (2 * (v : ℝ))) = 1 := by norm_num
  rw [h0]
  nlinarith

/-! ### Measures of intervals against the density -/

theorem gaussianReal_real_eq_setIntegral {v : NNReal} (hv : v ≠ 0) (S : Set ℝ) :
    (gaussianReal 0 v).real S = ∫ x in S, gaussianPDFReal 0 v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv S,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]

theorem gaussianReal_real_le_of_pdf_le {v : NNReal} (hv : v ≠ 0) {S : Set ℝ}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) {M : ℝ}
    (hM : ∀ x ∈ S, gaussianPDFReal 0 v x ≤ M) :
    (gaussianReal 0 v).real S ≤ (volume S).toReal * M := by
  rw [gaussianReal_real_eq_setIntegral hv]
  calc ∫ x in S, gaussianPDFReal 0 v x ≤ ∫ _ in S, M :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
          (integrableOn_const hfin) hS hM
    _ = (volume S).toReal * M := by rw [setIntegral_const, smul_eq_mul, measureReal_def]

theorem le_gaussianReal_real_of_le_pdf {v : NNReal} (hv : v ≠ 0) {S : Set ℝ}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) {m : ℝ}
    (hm : ∀ x ∈ S, m ≤ gaussianPDFReal 0 v x) :
    (volume S).toReal * m ≤ (gaussianReal 0 v).real S := by
  rw [gaussianReal_real_eq_setIntegral hv]
  calc (volume S).toReal * m = ∫ _ in S, m := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
    _ ≤ ∫ x in S, gaussianPDFReal 0 v x :=
        setIntegral_mono_on (integrableOn_const hfin)
          (integrable_gaussianPDFReal 0 v).integrableOn hS hm

theorem gaussianReal_real_Icc_le {v : NNReal} (hv : v ≠ 0) {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Set.Icc a b, gaussianPDFReal 0 v x ≤ M) :
    (gaussianReal 0 v).real (Set.Icc a b) ≤ (b - a) * M := by
  have h := gaussianReal_real_le_of_pdf_le hv measurableSet_Icc (by rw [Real.volume_Icc]; simp) hM
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h

theorem le_gaussianReal_real_Ico {v : NNReal} (hv : v ≠ 0) {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Set.Ico a b, m ≤ gaussianPDFReal 0 v x) :
    (b - a) * m ≤ (gaussianReal 0 v).real (Set.Ico a b) := by
  have h := le_gaussianReal_real_of_le_pdf hv measurableSet_Ico (by rw [Real.volume_Ico]; simp) hm
  rwa [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at h

/-! ### The bands and their cells -/

/-- The `r`-band around the integer `k`: `[k − r, k + r]`. -/
def latticeBand (r : ℝ) (k : ℤ) : Set ℝ := Set.Icc ((k : ℝ) - r) ((k : ℝ) + r)

/-- The cell attached to `k`: a half-open interval of length `1/2 − r` adjacent to
`latticeBand r k`, on the side towards the origin when `k ≠ 0` (and on the right when `k = 0`).
For `k ≠ 0` the density is at least `φ_v` of the band's near endpoint throughout it. These cells
are pairwise disjoint (`pairwise_disjoint_latticeCell`). -/
def latticeCell (r : ℝ) (k : ℤ) : Set ℝ :=
  if 1 ≤ k then Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) - r)
  else Set.Ico ((k : ℝ) + r) ((k : ℝ) + 1 / 2)

/-- The value of `⌊2x⌋` for `x ∈ latticeCell r k` (`floor_two_mul_of_mem_latticeCell`): `2k − 1`
for `k ≥ 1` and `2k` for `k ≤ 0`. -/
def latticeCellIndex (k : ℤ) : ℤ := if 1 ≤ k then 2 * k - 1 else 2 * k

theorem measurableSet_latticeCell (r : ℝ) (k : ℤ) : MeasurableSet (latticeCell r k) := by
  unfold latticeCell
  split_ifs <;> exact measurableSet_Ico

theorem setOf_distInt_le_eq_iUnion (r : ℝ) :
    {s : ℝ | distInt s ≤ r} = ⋃ k : ℤ, latticeBand r k := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, latticeBand, Set.mem_Icc,
    distInt_le_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    rw [abs_le] at hk
    exact ⟨k, by linarith [hk.1], by linarith [hk.2]⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Membership in `latticeCell r k` pins down `⌊2x⌋`. -/
theorem floor_two_mul_of_mem_latticeCell {r : ℝ} (hr : 0 ≤ r) {k : ℤ} {x : ℝ}
    (hx : x ∈ latticeCell r k) : ⌊2 * x⌋ = latticeCellIndex k := by
  unfold latticeCell at hx
  unfold latticeCellIndex
  split_ifs at hx ⊢ with h
  · rw [Set.mem_Ico] at hx
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Set.mem_Ico] at hx
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem pairwise_disjoint_latticeCell {r : ℝ} (hr : 0 ≤ r) :
    Pairwise (Function.onFun Disjoint (latticeCell r)) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have h1 := floor_two_mul_of_mem_latticeCell hr hx
  have h2 := floor_two_mul_of_mem_latticeCell hr hx'
  rw [h1] at h2
  apply hkk'
  unfold latticeCellIndex at h2
  split_ifs at h2 <;> omega

/-! ### The local comparison `ν (I k) ≤ 8 r · ν (J k)` -/

theorem measureReal_latticeBand_le_pos {v : NNReal} (hv1 : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hr5 : r < 1 / 5) {k : ℤ} (hk : 1 ≤ k) :
    (gaussianReal 0 v).real (latticeBand r k)
      ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r k) := by
  have hvpos : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := nnreal_ne_zero_of_one_le hv1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set p := gaussianPDFReal 0 v ((k : ℝ) - r) with hp
  have hppos : 0 ≤ p := gaussianPDFReal_nonneg _ _ _
  have hband : (gaussianReal 0 v).real (latticeBand r k) ≤ 2 * r * p := by
    have h := gaussianReal_real_Icc_le (a := (k : ℝ) - r) (b := (k : ℝ) + r) hv0 (by linarith)
      (M := p) ?_
    · rw [show ((k : ℝ) + r) - ((k : ℝ) - r) = 2 * r by ring] at h
      exact h
    · intro x hx
      rw [Set.mem_Icc] at hx
      refine gaussianPDFReal_le_of_abs_le hvpos ?_
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - r),
        abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x)]
      linarith [hx.1]
  have hcell : (1 / 2 - r) * p ≤ (gaussianReal 0 v).real (latticeCell r k) := by
    rw [show latticeCell r k = Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) - r) from ite_eq_left hk]
    have h := le_gaussianReal_real_Ico (a := (k : ℝ) - 1 / 2) (b := (k : ℝ) - r) hv0
      (by linarith) (m := p) ?_
    · rw [show ((k : ℝ) - r) - ((k : ℝ) - 1 / 2) = 1 / 2 - r by ring] at h
      exact h
    · intro x hx
      rw [Set.mem_Ico] at hx
      refine gaussianPDFReal_le_of_abs_le hvpos ?_
      rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - r)]
      linarith [hx.2]
  have h1 : 8 * r * ((1 / 2 - r) * p) ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r k) :=
    mul_le_mul_of_nonneg_left hcell (by linarith)
  have h2 : 0 ≤ r * p * (2 - 8 * r) := mul_nonneg (mul_nonneg hr hppos) (by linarith)
  nlinarith [hband, h1, h2]

theorem measureReal_latticeBand_le_neg {v : NNReal} (hv1 : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hr5 : r < 1 / 5) {k : ℤ} (hk : k ≤ -1) :
    (gaussianReal 0 v).real (latticeBand r k)
      ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r k) := by
  have hvpos : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := nnreal_ne_zero_of_one_le hv1
  have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  set p := gaussianPDFReal 0 v ((k : ℝ) + r) with hp
  have hppos : 0 ≤ p := gaussianPDFReal_nonneg _ _ _
  have hband : (gaussianReal 0 v).real (latticeBand r k) ≤ 2 * r * p := by
    have h := gaussianReal_real_Icc_le (a := (k : ℝ) - r) (b := (k : ℝ) + r) hv0 (by linarith)
      (M := p) ?_
    · rw [show ((k : ℝ) + r) - ((k : ℝ) - r) = 2 * r by ring] at h
      exact h
    · intro x hx
      rw [Set.mem_Icc] at hx
      refine gaussianPDFReal_le_of_abs_le hvpos ?_
      rw [abs_of_nonpos (by linarith : (k : ℝ) + r ≤ 0),
        abs_of_nonpos (by linarith [hx.2] : x ≤ 0)]
      linarith [hx.2]
  have hcell : (1 / 2 - r) * p ≤ (gaussianReal 0 v).real (latticeCell r k) := by
    rw [show latticeCell r k = Set.Ico ((k : ℝ) + r) ((k : ℝ) + 1 / 2) from ite_eq_right (by omega)]
    have h := le_gaussianReal_real_Ico (a := (k : ℝ) + r) (b := (k : ℝ) + 1 / 2) hv0
      (by linarith) (m := p) ?_
    · rw [show ((k : ℝ) + 1 / 2) - ((k : ℝ) + r) = 1 / 2 - r by ring] at h
      exact h
    · intro x hx
      rw [Set.mem_Ico] at hx
      refine gaussianPDFReal_le_of_abs_le hvpos ?_
      rw [abs_of_nonpos (by linarith [hx.2] : x ≤ 0),
        abs_of_nonpos (by linarith : (k : ℝ) + r ≤ 0)]
      linarith [hx.1]
  have h1 : 8 * r * ((1 / 2 - r) * p) ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r k) :=
    mul_le_mul_of_nonneg_left hcell (by linarith)
  have h2 : 0 ≤ r * p * (2 - 8 * r) := mul_nonneg (mul_nonneg hr hppos) (by linarith)
  nlinarith [hband, h1, h2]

theorem measureReal_latticeBand_le_zero {v : NNReal} (hv1 : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hr5 : r < 1 / 5) :
    (gaussianReal 0 v).real (latticeBand r 0)
      ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r 0) := by
  have hvpos : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := nnreal_ne_zero_of_one_le hv1
  set p := gaussianPDFReal 0 v 0 with hp
  have hppos : 0 ≤ p := gaussianPDFReal_nonneg _ _ _
  have hband : (gaussianReal 0 v).real (latticeBand r 0) ≤ 2 * r * p := by
    have h := gaussianReal_real_Icc_le (a := ((0 : ℤ) : ℝ) - r) (b := ((0 : ℤ) : ℝ) + r) hv0
      (by push_cast; linarith) (M := p) ?_
    · rw [show (((0 : ℤ) : ℝ) + r) - (((0 : ℤ) : ℝ) - r) = 2 * r by push_cast; ring] at h
      exact h
    · intro x _
      refine gaussianPDFReal_le_of_abs_le hvpos ?_
      simp
  have hcell : (1 / 2 - r) * (7 / 8 * p) ≤ (gaussianReal 0 v).real (latticeCell r 0) := by
    rw [show latticeCell r 0 = Set.Ico (((0 : ℤ) : ℝ) + r) (((0 : ℤ) : ℝ) + 1 / 2) from
      ite_eq_right (by omega)]
    have h := le_gaussianReal_real_Ico (a := ((0 : ℤ) : ℝ) + r) (b := ((0 : ℤ) : ℝ) + 1 / 2) hv0
      (by push_cast; linarith) (m := 7 / 8 * p) ?_
    · rw [show ((((0 : ℤ) : ℝ) + 1 / 2) - (((0 : ℤ) : ℝ) + r)) = 1 / 2 - r by push_cast; ring] at h
      exact h
    · intro x hx
      rw [Set.mem_Ico] at hx
      push_cast at hx
      refine le_trans (gaussianPDFReal_half_ge hv1) (gaussianPDFReal_le_of_abs_le hvpos ?_)
      rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [hx.2]
  have h1 : 8 * r * ((1 / 2 - r) * (7 / 8 * p))
      ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r 0) :=
    mul_le_mul_of_nonneg_left hcell (by linarith)
  have h2 : 0 ≤ r * p * (3 / 2 - 7 * r) := mul_nonneg (mul_nonneg hr hppos) (by linarith)
  nlinarith [hband, h1, h2]

theorem measureReal_latticeBand_le {v : NNReal} (hv1 : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hr5 : r < 1 / 5) (k : ℤ) :
    (gaussianReal 0 v).real (latticeBand r k)
      ≤ 8 * r * (gaussianReal 0 v).real (latticeCell r k) := by
  rcases lt_trichotomy k 0 with h | h | h
  · exact measureReal_latticeBand_le_neg hv1 hr hr5 (by omega)
  · subst h
    exact measureReal_latticeBand_le_zero hv1 hr hr5
  · exact measureReal_latticeBand_le_pos hv1 hr hr5 (by omega)

/-- The local comparison, in `ℝ≥0∞` so that it can be summed over `k`. -/
theorem measure_latticeBand_le {v : NNReal} (hv1 : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hr5 : r < 1 / 5) (k : ℤ) :
    gaussianReal 0 v (latticeBand r k)
      ≤ ENNReal.ofReal (8 * r) * gaussianReal 0 v (latticeCell r k) := by
  have hreal := measureReal_latticeBand_le hv1 hr hr5 k
  rw [measureReal_def, measureReal_def] at hreal
  have e1 : gaussianReal 0 v (latticeBand r k)
      = ENNReal.ofReal ((gaussianReal 0 v (latticeBand r k)).toReal) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e2 : gaussianReal 0 v (latticeCell r k)
      = ENNReal.ofReal ((gaussianReal 0 v (latticeCell r k)).toReal) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [e1, e2, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The summed form: for `0 ≤ r < 1/5` the whole `r`-neighbourhood of `ℤ` has measure `≤ 8r`. -/
theorem gaussianReal_distInt_le_measure_le_of_lt_fifth (v : NNReal) (hv : 1 ≤ (v : ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (hr5 : r < 1 / 5) :
    gaussianReal 0 v {s : ℝ | distInt s ≤ r} ≤ ENNReal.ofReal (8 * r) :=
  calc gaussianReal 0 v {s : ℝ | distInt s ≤ r}
      = gaussianReal 0 v (⋃ k : ℤ, latticeBand r k) := by rw [setOf_distInt_le_eq_iUnion]
    _ ≤ ∑' k : ℤ, gaussianReal 0 v (latticeBand r k) := measure_iUnion_le _
    _ ≤ ∑' k : ℤ, ENNReal.ofReal (8 * r) * gaussianReal 0 v (latticeCell r k) :=
        ENNReal.tsum_le_tsum (fun k => measure_latticeBand_le hv hr hr5 k)
    _ = ENNReal.ofReal (8 * r) * ∑' k : ℤ, gaussianReal 0 v (latticeCell r k) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (8 * r) * gaussianReal 0 v (⋃ k : ℤ, latticeCell r k) := by
        rw [measure_iUnion (pairwise_disjoint_latticeCell hr) (measurableSet_latticeCell r)]
    _ ≤ ENNReal.ofReal (8 * r) * 1 := by
        gcongr
        exact prob_le_one
    _ = ENNReal.ofReal (8 * r) := mul_one _

/-- For `v ≥ 1` and `0 ≤ r < 1/2`, the `N(0,v)` measure of the `r`-neighbourhood of `ℤ` is at most
`9r`. -/
theorem gaussianReal_distInt_le_measure_le_of_lt_half (v : NNReal) (hv : 1 ≤ (v : ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (hr2 : r < 1 / 2) :
    (gaussianReal 0 v).real {s : ℝ | distInt s ≤ r} ≤ 9 * r := by
  rcases lt_or_ge r (1 / 5) with hsmall | hbig
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (gaussianReal_distInt_le_measure_le_of_lt_fifth v hv hr hsmall)
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    rw [measureReal_def]
    linarith
  · -- a probability is at most `1 ≤ 5r ≤ 9r`
    have h1 : (gaussianReal 0 v).real {s : ℝ | distInt s ≤ r} ≤ 1 := measureReal_le_one
    linarith

/-- The lattice estimate. Uniformly in the variance `v ≥ 1`, the `N(0,v)` measure of the
`r`-neighbourhood of `ℤ` is at most `9r`. -/
theorem gaussianReal_distInt_le_measure_le (v : NNReal) (hv : 1 ≤ (v : ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {s : ℝ | distInt s ≤ r} ≤ 9 * r := by
  rcases lt_or_ge r (1 / 2) with hsmall | hbig
  · exact gaussianReal_distInt_le_measure_le_of_lt_half v hv hr hsmall
  · -- a probability is at most `1 ≤ 5r`
    have h1 : (gaussianReal 0 v).real {s : ℝ | distInt s ≤ r} ≤ 1 := measureReal_le_one
    linarith

/-! ## Assembling the one-dimensional bound -/

theorem measurable_disagree (α c t : ℝ) :
    Measurable (fun s : ℝ => (1 - interval s * interval ((1 - α) * s + c * t)) / 2) :=
  ((measurable_const.sub (measurable_interval.mul
    (measurable_interval.comp ((measurable_id.const_mul (1 - α)).add_const (c * t)))))).div_const 2

theorem integrable_disagree (v : NNReal) (α c t : ℝ) :
    Integrable (fun s : ℝ => (1 - interval s * interval ((1 - α) * s + c * t)) / 2)
      (gaussianReal 0 v) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_disagree α c t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_interval_mul_interval_nonneg _ _)]
  exact one_sub_interval_mul_interval_le_one _ _

/-- Pointwise catching of a disagreement.  If `interval s ≠ interval s'` with
`s' = (1−α)s + ct`, then either `|s|` is large or `s` is close to the integers. -/
theorem disagree_le_indicators {α c R s t : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    (1 - interval s * interval ((1 - α) * s + c * t)) / 2
      ≤ (if R ≤ |s| then (1 : ℝ) else 0)
        + (if distInt s ≤ α * R + c * |t| then (1 : ℝ) else 0) := by
  by_cases hdis : interval s = interval ((1 - α) * s + c * t)
  · rw [one_sub_interval_mul_interval_eq_zero hdis]
    positivity
  · have hd : distInt s ≤ |((1 - α) * s + c * t) - s| := interval_ne_imp_distInt_le hdis
    have hsplit : |((1 - α) * s + c * t) - s| ≤ α * |s| + c * |t| := by
      have : ((1 - α) * s + c * t) - s = c * t - α * s := by ring
      rw [this]
      calc |c * t - α * s| ≤ |c * t| + |α * s| := abs_sub _ _
        _ = c * |t| + α * |s| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hα]
        _ = α * |s| + c * |t| := by ring
    rcases le_total |s| R with hle | hle
    · have hbound : distInt s ≤ α * R + c * |t| := by
        have : α * |s| ≤ α * R := by exact mul_le_mul_of_nonneg_left hle hα
        linarith
      rw [ite_eq_left hbound]
      have h1 : (0 : ℝ) ≤ if R ≤ |s| then (1 : ℝ) else 0 := by
        by_cases h : R ≤ |s| <;> simp [h]
      have := one_sub_interval_mul_interval_le_one s ((1 - α) * s + c * t)
      linarith
    · rw [ite_eq_left hle]
      have h2 : (0 : ℝ) ≤ if distInt s ≤ α * R + c * |t| then (1 : ℝ) else 0 := by
        by_cases h : distInt s ≤ α * R + c * |t| <;> simp [h]
      have := one_sub_interval_mul_interval_le_one s ((1 - α) * s + c * t)
      linarith

/-! ### Integrating the two indicator bounds -/

theorem measurableSet_abs_ge (R : ℝ) : MeasurableSet {s : ℝ | R ≤ |s|} :=
  measurableSet_le measurable_const continuous_abs.measurable

theorem measurableSet_distInt_le (r : ℝ) : MeasurableSet {s : ℝ | distInt s ≤ r} :=
  measurableSet_le measurable_distInt measurable_const

theorem ite_one_eq_indicator {P : ℝ → Prop} [DecidablePred P] :
    (fun s : ℝ => if P s then (1 : ℝ) else 0) = {s : ℝ | P s}.indicator (fun _ => (1 : ℝ)) := by
  funext s
  rw [Set.indicator_apply]
  rfl

theorem integrable_ite_one (v : NNReal) {P : ℝ → Prop} [DecidablePred P]
    (hS : MeasurableSet {s : ℝ | P s}) :
    Integrable (fun s : ℝ => if P s then (1 : ℝ) else 0) (gaussianReal 0 v) := by
  rw [ite_one_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator hS

theorem integral_ite_one (v : NNReal) {P : ℝ → Prop} [DecidablePred P]
    (hS : MeasurableSet {s : ℝ | P s}) :
    ∫ s, (if P s then (1 : ℝ) else 0) ∂(gaussianReal 0 v)
      = (gaussianReal 0 v).real {s : ℝ | P s} := by
  rw [ite_one_eq_indicator, integral_indicator_const _ hS, smul_eq_mul, mul_one]

/-- The inner (one-variable) estimate. For each fixed `t`, the `s`-average of the
disagreement indicator is at most `√v / R + 9 (αR + c|t|)`. -/
theorem integral_disagree_le (v : NNReal) (hv : 1 ≤ (v : ℝ)) {α c R t : ℝ}
    (hα : 0 ≤ α) (hc : 0 ≤ c) (hR : 0 < R) :
    ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v)
      ≤ Real.sqrt (v : ℝ) / R + 9 * (α * R + c * |t|) := by
  have hr0 : 0 ≤ α * R + c * |t| := by positivity
  have hmono : ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v)
      ≤ ∫ s, ((if R ≤ |s| then (1 : ℝ) else 0)
          + (if distInt s ≤ α * R + c * |t| then (1 : ℝ) else 0))
        ∂(gaussianReal 0 v) := by
    refine integral_mono (integrable_disagree v α c t)
      ((integrable_ite_one v (measurableSet_abs_ge R)).add
        (integrable_ite_one v (measurableSet_distInt_le (α * R + c * |t|)))) (fun s => ?_)
    exact disagree_le_indicators hα hc
  have hsum : ∫ s, ((if R ≤ |s| then (1 : ℝ) else 0)
        + (if distInt s ≤ α * R + c * |t| then (1 : ℝ) else 0))
      ∂(gaussianReal 0 v)
      = (gaussianReal 0 v).real {s : ℝ | R ≤ |s|}
        + (gaussianReal 0 v).real {s : ℝ | distInt s ≤ α * R + c * |t|} := by
    rw [integral_add (integrable_ite_one v (measurableSet_abs_ge R))
      (integrable_ite_one v (measurableSet_distInt_le (α * R + c * |t|))),
      integral_ite_one v (measurableSet_abs_ge R),
      integral_ite_one v (measurableSet_distInt_le (α * R + c * |t|))]
  rw [hsum] at hmono
  refine hmono.trans (add_le_add (gaussianReal_abs_ge_measure_le v hR)
    (gaussianReal_distInt_le_measure_le v hv hr0))

/-! ### The outer integral -/

theorem measurable_pairDisagree (α c : ℝ) :
    Measurable (fun ts : ℝ × ℝ =>
      (1 - interval ts.2 * interval ((1 - α) * ts.2 + c * ts.1)) / 2) :=
  (measurable_const.sub ((measurable_interval.comp measurable_snd).mul
    (measurable_interval.comp ((measurable_snd.const_mul (1 - α)).add
      (measurable_fst.const_mul c))))).div_const 2

/-- The two-variable estimate: averaging `integral_disagree_le` over `t ∼ N(0, v)` bounds the
double integral of the disagreement indicator by `√v / R + 9αR + 9c√v`. -/
theorem integral_integral_disagree_le (v : NNReal) (hv : 1 ≤ (v : ℝ)) {α c R : ℝ}
    (hα : 0 ≤ α) (hc : 0 ≤ c) (hR : 0 < R) :
    ∫ t, (∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v))
        ∂(gaussianReal 0 v)
      ≤ Real.sqrt (v : ℝ) / R + 9 * (α * R) + 9 * c * Real.sqrt (v : ℝ) := by
  have hOuterMeas : Measurable (fun t : ℝ =>
      ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v)) :=
    (measurable_pairDisagree α c).stronglyMeasurable.integral_prod_right'.measurable
  have hOuterInt : Integrable (fun t : ℝ =>
      ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v))
      (gaussianReal 0 v) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hOuterMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    have hnn : 0 ≤ ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2
        ∂(gaussianReal 0 v) :=
      integral_nonneg (fun s => one_sub_interval_mul_interval_nonneg _ _)
    have hle : ∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2
        ∂(gaussianReal 0 v) ≤ 1 := by
      have := integral_mono (integrable_disagree v α c t) (integrable_const (1 : ℝ))
        (fun s => one_sub_interval_mul_interval_le_one s ((1 - α) * s + c * t))
      simpa using this
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hBoundInt : Integrable (fun t : ℝ =>
      Real.sqrt (v : ℝ) / R + 9 * (α * R + c * |t|)) (gaussianReal 0 v) :=
    (integrable_const _).add
      (((integrable_const (α * R)).add
        ((integrable_abs_gaussianReal v).const_mul c)).const_mul 9)
  calc ∫ t, (∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v))
        ∂(gaussianReal 0 v)
      ≤ ∫ t, (Real.sqrt (v : ℝ) / R + 9 * (α * R + c * |t|)) ∂(gaussianReal 0 v) := by
        exact integral_mono hOuterInt hBoundInt
          (fun t => integral_disagree_le v hv hα hc hR)
    _ = Real.sqrt (v : ℝ) / R + 9 * (α * R) + 9 * c * ∫ t, |t| ∂(gaussianReal 0 v) := by
        have hrw : (fun t : ℝ => Real.sqrt (v : ℝ) / R + 9 * (α * R + c * |t|))
            = fun t : ℝ => (Real.sqrt (v : ℝ) / R + 9 * (α * R)) + (9 * c) * |t| := by
          funext t; ring
        rw [hrw, integral_add (integrable_const _)
          ((integrable_abs_gaussianReal v).const_mul (9 * c)), integral_const_mul,
          integral_const]
        simp
    _ ≤ Real.sqrt (v : ℝ) / R + 9 * (α * R) + 9 * c * Real.sqrt (v : ℝ) := by
        have := integral_abs_gaussianReal_le v
        nlinarith [hc, Real.sqrt_nonneg ((v : ℝ))]

/-! ### From the stability integral to the disagreement integral -/

theorem abs_interval_mul_interval_le_one (a b : ℝ) : |interval a * interval b| ≤ 1 := by
  rw [abs_mul]
  calc |interval a| * |interval b| ≤ 1 * 1 :=
        mul_le_mul (interval_abs_le_one a) (interval_abs_le_one b) (abs_nonneg _) zero_le_one
    _ = 1 := by norm_num

theorem measurable_pairF (α c : ℝ) :
    Measurable (fun st : ℝ × ℝ => interval st.1 * interval ((1 - α) * st.1 + c * st.2)) :=
  (measurable_interval.comp measurable_fst).mul
    (measurable_interval.comp ((measurable_fst.const_mul (1 - α)).add
      (measurable_snd.const_mul c)))

theorem integrable_F_right (v : NNReal) (α c s : ℝ) :
    Integrable (fun t : ℝ => interval s * interval ((1 - α) * s + c * t)) (gaussianReal 0 v) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
    (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs]; exact abs_interval_mul_interval_le_one _ _))
  exact (measurable_const.mul (measurable_interval.comp
    (measurable_const.add (measurable_id.const_mul c)))).aestronglyMeasurable

theorem measurable_innerF (v : NNReal) (α c : ℝ) :
    Measurable (fun s : ℝ =>
      ∫ t, interval s * interval ((1 - α) * s + c * t) ∂(gaussianReal 0 v)) :=
  (measurable_pairF α c).stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_innerF (v : NNReal) (α c : ℝ) :
    Integrable (fun s : ℝ =>
      ∫ t, interval s * interval ((1 - α) * s + c * t) ∂(gaussianReal 0 v))
      (gaussianReal 0 v) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_innerF v α c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => ?_))
  rw [Real.norm_eq_abs]
  have := integral_mono (integrable_F_right v α c s) (integrable_const (1 : ℝ))
    (fun t => (abs_le.mp (abs_interval_mul_interval_le_one s ((1 - α) * s + c * t))).2)
  have h2 := integral_mono (integrable_const (-1 : ℝ)) (integrable_F_right v α c s)
    (fun t => (abs_le.mp (abs_interval_mul_interval_le_one s ((1 - α) * s + c * t))).1)
  have hone : ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 v) = 1 := by simp
  have hnegone : ∫ _ : ℝ, (-1 : ℝ) ∂(gaussianReal 0 v) = -1 := by simp
  rw [hone] at this
  rw [hnegone] at h2
  exact abs_le.mpr ⟨h2, this⟩

/-- Rewriting the (correlated) stability integral as the double integral of the disagreement
indicator, with the two variables swapped so that the `s`-integral is innermost. -/
theorem reject_eq_integral_disagree (v : NNReal) (α c : ℝ) :
    (1 - ∫ s, (∫ t, interval s * interval ((1 - α) * s + c * t) ∂(gaussianReal 0 v))
        ∂(gaussianReal 0 v)) / 2
      = ∫ t, (∫ s, (1 - interval s * interval ((1 - α) * s + c * t)) / 2
          ∂(gaussianReal 0 v)) ∂(gaussianReal 0 v) := by
  -- the disagreement indicator is integrable on the product
  have hGprod : Integrable
      (Function.uncurry fun s t : ℝ => (1 - interval s * interval ((1 - α) * s + c * t)) / 2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall (fun st => ?_))
    · exact ((measurable_const.sub (measurable_pairF α c)).div_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Function.uncurry_apply_pair,
        abs_of_nonneg (one_sub_interval_mul_interval_nonneg _ _)]
      exact one_sub_interval_mul_interval_le_one _ _
  have hswap := integral_integral_swap
    (f := fun s t : ℝ => (1 - interval s * interval ((1 - α) * s + c * t)) / 2) hGprod
  rw [← hswap]
  -- inner: pull the constant out
  have hinner : ∀ s : ℝ,
      ∫ t, (1 - interval s * interval ((1 - α) * s + c * t)) / 2 ∂(gaussianReal 0 v)
        = (1 - ∫ t, interval s * interval ((1 - α) * s + c * t) ∂(gaussianReal 0 v)) / 2 := by
    intro s
    rw [integral_div, integral_sub (integrable_const (1 : ℝ)) (integrable_F_right v α c s)]
    simp
  simp only [hinner]
  rw [integral_div, integral_sub (integrable_const (1 : ℝ)) (integrable_innerF v α c)]
  simp

/-! ### The one-dimensional form of Lemma 4.1 -/

theorem sqrt_two_le : Real.sqrt 2 ≤ 1.5 := by
  rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) by
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.5)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem noise_coeff_le (α : ℝ) :
    Real.sqrt (1 - (1 - α) ^ 2) ≤ Real.sqrt 2 * Real.sqrt α := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])

/-- The one-dimensional form of Khot–Moshkovitz Lemma 4.1.

For `S, S'` a `(1−α)`-correlated pair of `N(0,n)` variables, the probability that
`interval S ≠ interval S'` is at most `24 √(αn)`. -/
theorem oneDim_reject_le (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) :
    (1 - ∫ s, (∫ t, interval s * interval ((1 - α) * s
        + Real.sqrt (1 - (1 - α) ^ 2) * t) ∂(gaussianReal 0 (n : NNReal)))
          ∂(gaussianReal 0 (n : NNReal))) / 2
      ≤ 24 * Real.sqrt (α * n) := by
  have hvR : (((n : NNReal) : NNReal) : ℝ) = (n : ℝ) := by simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  set R := Real.sqrt n / Real.sqrt α with hRdef
  have hRpos : 0 < R := div_pos (by linarith) hsa
  set c := Real.sqrt (1 - (1 - α) ^ 2) with hcdef
  have hcnn : 0 ≤ c := Real.sqrt_nonneg _
  have hv : 1 ≤ (((n : NNReal) : NNReal) : ℝ) := by rw [hvR]; exact hn1
  rw [reject_eq_integral_disagree (n : NNReal) α c]
  refine le_trans (integral_integral_disagree_le (n : NNReal) hv hα0.le hcnn hRpos) ?_
  rw [hvR]
  -- numeric assembly
  have h1 : Real.sqrt n / R = Real.sqrt α := by
    rw [hRdef]
    field_simp
  have h2 : α * R = Real.sqrt α * Real.sqrt n := by
    rw [hRdef]
    have hα : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
    field_simp
    nlinarith [hα, hsa]
  have h3 : c ≤ Real.sqrt 2 * Real.sqrt α := noise_coeff_le α
  have h5 : Real.sqrt (α * n) = Real.sqrt α * Real.sqrt n := Real.sqrt_mul hα0.le _
  rw [h1, h2, h5]
  have hsnn : (0 : ℝ) ≤ Real.sqrt n := by linarith
  have hc15 : c ≤ 1.5 * Real.sqrt α := by nlinarith [sqrt_two_le, hsa, h3]
  have hA : Real.sqrt α ≤ Real.sqrt α * Real.sqrt n := by nlinarith [hsa, hsn]
  have hB : 9 * c * Real.sqrt n ≤ 13.5 * (Real.sqrt α * Real.sqrt n) := by
    nlinarith [hc15, hsnn]
  linarith

end

end UniqueGames.KhotMoshkovitz
