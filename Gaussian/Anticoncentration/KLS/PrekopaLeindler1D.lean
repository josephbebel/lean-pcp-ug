import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.CompletePartialOrder

/-!
# One-dimensional Prékopa–Leindler

The Prékopa–Leindler inequality on `ℝ` for `ℝ≥0∞`-valued functions (`pl1_ennreal`). The proof goes
through the one-dimensional Brunn–Minkowski inequality for measurable sets (via compact
approximation and translation), the level-set argument for functions normalized to have
supremum `1`, the case of bounded functions, and truncation of general `ℝ≥0∞`-valued functions.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Pointwise

noncomputable section

namespace PL

/-- Brunn–Minkowski for nonempty compact subsets of `ℝ`: `|A| + |B| ≤ |A + B|`. -/
theorem volume_add_ge_of_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a, haA, hamax⟩ := hA.exists_isMaxOn hAne continuousOn_id
  obtain ⟨b, hbB, hbmin⟩ := hB.exists_isMinOn hBne continuousOn_id
  have h1 : (fun x => x + b) '' A ⊆ A + B := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hbB, rfl⟩
  have h2 : (fun x => a + x) '' B ⊆ A + B := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨a, haA, x, hx, rfl⟩
  have hm2 : MeasurableSet ((fun x => a + x) '' B) := by
    exact (hB.image (by fun_prop : Continuous fun x : ℝ => a + x)).isClosed.measurableSet
  have hinter : (fun x => x + b) '' A ∩ (fun x => a + x) '' B ⊆ {a + b} := by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have hx' : x ≤ a := hamax hx
    have hy' : b ≤ y := hbmin hy
    simp only [mem_singleton_iff]
    linarith
  have hnull : volume ((fun x => x + b) '' A ∩ (fun x => a + x) '' B) = 0 :=
    measure_mono_null hinter (by simp)
  have hunion := measure_union_add_inter (μ := volume) ((fun x => x + b) '' A) hm2
  rw [hnull, add_zero] at hunion
  have e1 : volume ((fun x => x + b) '' A) = volume A := by
    simp [Set.image_add_right]
  have e2 : volume ((fun x => a + x) '' B) = volume B := by
    simp [Set.image_add_left]
  calc volume A + volume B = volume ((fun x => x + b) '' A ∪ (fun x => a + x) '' B) := by
        rw [hunion, e1, e2]
    _ ≤ volume (A + B) := measure_mono (union_subset h1 h2)

theorem volume_smul_real (r : ℝ) (hr : 0 < r) (A : Set ℝ) :
    volume (r • A) = ENNReal.ofReal r * volume A := by
  rw [Measure.addHaar_smul]
  simp [abs_of_pos hr]

/-- Brunn–Minkowski for nonempty measurable `A, B ⊆ ℝ`: if `s • A + t • B ⊆ S` with `s, t > 0`,
then `s |A| + t |B| ≤ |S|`. -/
theorem volume_ge_of_sumset {A B S : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hS : s • A + t • B ⊆ S) :
    ENNReal.ofReal s * volume A + ENNReal.ofReal t * volume B ≤ volume S := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have key : ∀ K L : Set ℝ, K ⊆ A → IsCompact K → L ⊆ B → IsCompact L →
      ENNReal.ofReal s * volume K + ENNReal.ofReal t * volume L ≤ volume S := by
    intro K L hKA hK hLB hL
    have hK' : IsCompact (K ∪ {a0}) := hK.union isCompact_singleton
    have hL' : IsCompact (L ∪ {b0}) := hL.union isCompact_singleton
    have hsub : s • (K ∪ {a0}) + t • (L ∪ {b0}) ⊆ S := by
      refine subset_trans ?_ hS
      exact add_subset_add (smul_set_mono (union_subset hKA (singleton_subset_iff.2 ha0)))
        (smul_set_mono (union_subset hLB (singleton_subset_iff.2 hb0)))
    have hc1 : IsCompact (s • (K ∪ {a0})) := hK'.smul s
    have hc2 : IsCompact (t • (L ∪ {b0})) := hL'.smul t
    have hne1 : (s • (K ∪ {a0})).Nonempty := ⟨s * a0, a0, by simp, rfl⟩
    have hne2 : (t • (L ∪ {b0})).Nonempty := ⟨t * b0, b0, by simp, rfl⟩
    have := volume_add_ge_of_compact hc1 hc2 hne1 hne2
    rw [volume_smul_real s hs, volume_smul_real t ht] at this
    calc ENNReal.ofReal s * volume K + ENNReal.ofReal t * volume L
        ≤ ENNReal.ofReal s * volume (K ∪ {a0}) + ENNReal.ofReal t * volume (L ∪ {b0}) := by
          gcongr <;> simp
      _ ≤ volume (s • (K ∪ {a0}) + t • (L ∪ {b0})) := by
          simpa [volume_smul_real s hs, volume_smul_real t ht] using this
      _ ≤ volume S := measure_mono hsub
  have hsup : ∀ C : Set ℝ, MeasurableSet C →
      volume C = ⨆ K : {K : Set ℝ // K ⊆ C ∧ IsCompact K}, volume K.1 := by
    intro C hC
    refine le_antisymm ?_ (iSup_le fun K => measure_mono K.2.1)
    rw [hC.measure_eq_iSup_isCompact volume]
    exact iSup_le fun K => iSup_le fun hK => iSup_le fun hKc =>
      le_iSup (fun K : {K : Set ℝ // K ⊆ C ∧ IsCompact K} => volume K.1) ⟨K, hK, hKc⟩
  have : Nonempty {K : Set ℝ // K ⊆ A ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  have : Nonempty {K : Set ℝ // K ⊆ B ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [hsup A hA, hsup B hB, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun K L => ?_
  exact key K.1 L.1 K.2.1 K.2.2 L.2.1 L.2.2

/-- The level-set step of one-dimensional Prékopa–Leindler: if `0 ≤ f, g ≤ 1` both have supremum
`1` and `f x ^ s * g y ^ t ≤ h (s x + t y)`, then `s ∫ f + t ∫ g ≤ ∫ h`. -/
theorem pl1_normalized {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x)
    (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1)
    (fsup : ∀ u < 1, ∃ x, u < f x) (gsup : ∀ u < 1, ∃ x, u < g x)
    (hineq : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) :
    ENNReal.ofReal s * (∫⁻ x, ENNReal.ofReal (f x)) +
        ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal (g x)) ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  have hF : ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ u in Ioi (0 : ℝ), volume {a | u < f a} :=
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall f0) hf.aemeasurable
  have hG : ∫⁻ x, ENNReal.ofReal (g x) = ∫⁻ u in Ioi (0 : ℝ), volume {a | u < g a} :=
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall g0) hg.aemeasurable
  have hH : ∫⁻ x, ENNReal.ofReal (h x) = ∫⁻ u in Ioi (0 : ℝ), volume {a | u < h a} :=
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hh.aemeasurable
  rw [hF, hG, hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_lintegral_add _ _) ?_
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := hu
  by_cases hu1 : 1 ≤ u
  · have e1 : {a | u < f a} = ∅ := by
      ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (f1 a).trans hu1
    have e2 : {a | u < g a} = ∅ := by
      ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (g1 a).trans hu1
    simp [e1, e2]
  · push Not at hu1
    obtain ⟨x0, hx0⟩ := fsup u hu1
    obtain ⟨y0, hy0⟩ := gsup u hu1
    refine volume_ge_of_sumset (hf measurableSet_Ioi) (hg measurableSet_Ioi) ⟨x0, hx0⟩ ⟨y0, hy0⟩
      hs ht ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
    have h1 : u ^ s < f x ^ s := Real.rpow_lt_rpow hu0.le hx hs
    have h2 : u ^ t < g y ^ t := Real.rpow_lt_rpow hu0.le hy ht
    have h3 : u = u ^ s * u ^ t := by rw [← Real.rpow_add hu0, hst, Real.rpow_one]
    calc u = u ^ s * u ^ t := h3
      _ < f x ^ s * g y ^ t := mul_lt_mul'' h1 h2 (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)
      _ ≤ h (s * x + t * y) := hineq x y

/-- Weighted AM–GM in `ℝ≥0∞`: `a^s b^t ≤ s a + t b` for `s, t > 0` with `s + t = 1`. -/
theorem ennreal_geom_le_arith {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (a b : ENNReal) :
    a ^ s * b ^ t ≤ ENNReal.ofReal s * a + ENNReal.ofReal t * b := by
  have hs' : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have ht' : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  by_cases ha : a = ⊤
  · simp [ha, ENNReal.mul_top hs']
  by_cases hb : b = ⊤
  · simp [hb, ENNReal.mul_top ht']
  lift a to NNReal using ha
  lift b to NNReal using hb
  have h := Real.geom_mean_le_arith_mean2_weighted hs.le ht.le a.2 b.2 hst
  have e1 : ((a : ENNReal)) ^ s = ENNReal.ofReal ((a : ℝ) ^ s) := by
    rw [← ENNReal.coe_rpow_of_nonneg a hs.le, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]
  have e2 : ((b : ENNReal)) ^ t = ENNReal.ofReal ((b : ℝ) ^ t) := by
    rw [← ENNReal.coe_rpow_of_nonneg b ht.le, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal]
  rw [e1, e2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg a) s)]
  calc ENNReal.ofReal ((a : ℝ) ^ s * (b : ℝ) ^ t) ≤ ENNReal.ofReal (s * a + t * b) :=
        ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal s * a + ENNReal.ofReal t * b := by
        rw [ENNReal.ofReal_add (mul_nonneg hs.le (NNReal.coe_nonneg a)) (mul_nonneg ht.le (NNReal.coe_nonneg b)),
          ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul ht.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]

theorem lintegral_ofReal_div_const (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (f x / c) = ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (f x) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]

/-- One-dimensional Prékopa–Leindler for bounded nonnegative real-valued functions `f, g`. -/
theorem pl1_bounded {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x)
    {Cf Cg : ℝ} (hCf : ∀ x, f x ≤ Cf) (hCg : ∀ x, g x ≤ Cg)
    (hineq : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ s * (∫⁻ x, ENNReal.ofReal (g x)) ^ t ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  by_cases hfz : ∀ x, f x = 0
  · have : ∫⁻ x, ENNReal.ofReal (f x) = 0 := by simp [hfz]
    rw [this, ENNReal.zero_rpow_of_pos hs]; simp
  by_cases hgz : ∀ x, g x = 0
  · have : ∫⁻ x, ENNReal.ofReal (g x) = 0 := by simp [hgz]
    rw [this, ENNReal.zero_rpow_of_pos ht]; simp
  push Not at hfz hgz
  obtain ⟨x1, hx1⟩ := hfz
  obtain ⟨y1, hy1⟩ := hgz
  have hbf : BddAbove (Set.range f) := ⟨Cf, by rintro _ ⟨x, rfl⟩; exact hCf x⟩
  have hbg : BddAbove (Set.range g) := ⟨Cg, by rintro _ ⟨x, rfl⟩; exact hCg x⟩
  set Mf := ⨆ x, f x with hMf
  set Mg := ⨆ x, g x with hMg
  have hfM : ∀ x, f x ≤ Mf := fun x => le_ciSup hbf x
  have hgM : ∀ x, g x ≤ Mg := fun x => le_ciSup hbg x
  have hMfpos : 0 < Mf := lt_of_lt_of_le (lt_of_le_of_ne (f0 x1) (Ne.symm hx1)) (hfM x1)
  have hMgpos : 0 < Mg := lt_of_lt_of_le (lt_of_le_of_ne (g0 y1) (Ne.symm hy1)) (hgM y1)
  have hMfs : 0 < Mf ^ s := Real.rpow_pos_of_pos hMfpos s
  have hMgt : 0 < Mg ^ t := Real.rpow_pos_of_pos hMgpos t
  have hpos : 0 < Mf ^ s * Mg ^ t := mul_pos hMfs hMgt
  have key := pl1_normalized hs ht hst (f := fun x => f x / Mf) (g := fun x => g x / Mg)
    (h := fun z => h z / (Mf ^ s * Mg ^ t)) (hf.div_const Mf) (hg.div_const Mg)
    (hh.div_const _) (fun x => div_nonneg (f0 x) hMfpos.le) (fun x => div_nonneg (g0 x) hMgpos.le)
    (fun x => div_nonneg (h0 x) hpos.le)
    (fun x => (div_le_one hMfpos).2 (hfM x)) (fun x => (div_le_one hMgpos).2 (hgM x))
    (fun u hu => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show u * Mf < ⨆ x, f x from by
        rw [← hMf]; nlinarith)
      exact ⟨x, (lt_div_iff₀ hMfpos).2 hx⟩)
    (fun u hu => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show u * Mg < ⨆ x, g x from by
        rw [← hMg]; nlinarith)
      exact ⟨x, (lt_div_iff₀ hMgpos).2 hx⟩)
    (fun x y => by
      show (f x / Mf) ^ s * (g y / Mg) ^ t ≤ h (s * x + t * y) / (Mf ^ s * Mg ^ t)
      rw [Real.div_rpow (f0 x) hMfpos.le, Real.div_rpow (g0 y) hMgpos.le,
        div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hineq x y) hpos.le)
  rw [lintegral_ofReal_div_const f hMfpos, lintegral_ofReal_div_const g hMgpos,
    lintegral_ofReal_div_const h hpos] at key
  set A := ∫⁻ x, ENNReal.ofReal (f x)
  set B := ∫⁻ x, ENNReal.ofReal (g x)
  set C := ∫⁻ x, ENNReal.ofReal (h x)
  have hAM := ennreal_geom_le_arith hs ht hst (ENNReal.ofReal Mf⁻¹ * A) (ENNReal.ofReal Mg⁻¹ * B)
  have h1 := hAM.trans key
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ ht.le] at h1
  have e1 : ENNReal.ofReal Mf⁻¹ ^ s = ENNReal.ofReal (Mf ^ s)⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hMfpos.le) hs.le, Real.inv_rpow hMfpos.le]
  have e2 : ENNReal.ofReal Mg⁻¹ ^ t = ENNReal.ofReal (Mg ^ t)⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hMgpos.le) ht.le, Real.inv_rpow hMgpos.le]
  have e3 : ENNReal.ofReal (Mf ^ s * Mg ^ t)⁻¹ =
      ENNReal.ofReal (Mf ^ s)⁻¹ * ENNReal.ofReal (Mg ^ t)⁻¹ := by
    rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 hMfs.le)]
  rw [e1, e2, e3] at h1
  have hc0 : ENNReal.ofReal (Mf ^ s)⁻¹ * ENNReal.ofReal (Mg ^ t)⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 hMfs)).ne' (ENNReal.ofReal_pos.2 (inv_pos.2 hMgt)).ne'
  have hcT : ENNReal.ofReal (Mf ^ s)⁻¹ * ENNReal.ofReal (Mg ^ t)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h2 : (ENNReal.ofReal (Mf ^ s)⁻¹ * ENNReal.ofReal (Mg ^ t)⁻¹) * (A ^ s * B ^ t) ≤
      (ENNReal.ofReal (Mf ^ s)⁻¹ * ENNReal.ofReal (Mg ^ t)⁻¹) * C := by
    calc _ = (ENNReal.ofReal (Mf ^ s)⁻¹ * A ^ s) * (ENNReal.ofReal (Mg ^ t)⁻¹ * B ^ t) := by ring
      _ ≤ _ := h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hcT).1 h2

/-- Truncation of an `ℝ≥0∞`-valued function to height `N` on `[-N, N]`. -/
def trunc (f : ℝ → ENNReal) (N : ℕ) : ℝ → ENNReal :=
  (Icc (-(N : ℝ)) N).indicator (fun x => min (f x) N)

theorem measurable_trunc {f : ℝ → ENNReal} (hf : Measurable f) (N : ℕ) :
    Measurable (trunc f N) :=
  (hf.min measurable_const).indicator measurableSet_Icc

theorem trunc_le {f : ℝ → ENNReal} (N : ℕ) (x : ℝ) : trunc f N x ≤ f x := by
  unfold trunc
  by_cases hx : x ∈ Icc (-(N : ℝ)) N
  · simp [hx]
  · simp [hx]

theorem trunc_le_nat {f : ℝ → ENNReal} (N : ℕ) (x : ℝ) : trunc f N x ≤ N := by
  unfold trunc
  by_cases hx : x ∈ Icc (-(N : ℝ)) N
  · simp [hx]
  · simp [hx]

theorem trunc_mono {f : ℝ → ENNReal} {N M : ℕ} (h : N ≤ M) (x : ℝ) :
    trunc f N x ≤ trunc f M x := by
  unfold trunc
  by_cases hx : x ∈ Icc (-(N : ℝ)) N
  · have hxM : x ∈ Icc (-(M : ℝ)) M := by
      have : (N : ℝ) ≤ M := by exact_mod_cast h
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [indicator_of_mem hx, indicator_of_mem hxM]
    exact min_le_min le_rfl (by exact_mod_cast h)
  · simp [hx]

theorem iSup_trunc (f : ℝ → ENNReal) (x : ℝ) : ⨆ N : ℕ, trunc f N x = f x := by
  refine le_antisymm (iSup_le fun N => trunc_le N x) ?_
  by_cases hfx : f x = ⊤
  · rw [hfx, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max |x| (r : ℝ))
    have hxN : x ∈ Icc (-(N : ℝ)) N :=
      ⟨by linarith [neg_abs_le x, le_max_left |x| (r : ℝ)],
        by linarith [le_abs_self x, le_max_left |x| (r : ℝ)]⟩
    refine le_trans ?_ (le_iSup _ N)
    simp only [trunc, indicator_of_mem hxN, hfx, le_top, min_eq_right]
    exact_mod_cast (le_max_right |x| (r : ℝ)).trans hN
  · lift f x to NNReal using hfx with a ha
    obtain ⟨N, hN⟩ := exists_nat_ge (max |x| (a : ℝ))
    have hxN : x ∈ Icc (-(N : ℝ)) N :=
      ⟨by linarith [neg_abs_le x, le_max_left |x| (a : ℝ)],
        by linarith [le_abs_self x, le_max_left |x| (a : ℝ)]⟩
    refine le_trans ?_ (le_iSup _ N)
    simp only [trunc, indicator_of_mem hxN, ← ha]
    refine le_min le_rfl ?_
    exact_mod_cast (le_max_right |x| (a : ℝ)).trans hN

theorem tendsto_lintegral_trunc {f : ℝ → ENNReal} (hf : Measurable f) :
    Filter.Tendsto (fun N : ℕ => ∫⁻ x, trunc f N x) Filter.atTop (nhds (∫⁻ x, f x)) := by
  have hmono : Monotone fun N : ℕ => ∫⁻ x, trunc f N x := fun N M h =>
    lintegral_mono fun x => trunc_mono h x
  have := lintegral_iSup (μ := volume) (fun N : ℕ => measurable_trunc hf N)
    (fun N M h x => trunc_mono h x)
  simp only [iSup_trunc] at this
  rw [this]
  exact tendsto_atTop_iSup hmono

/-- One-dimensional Prékopa–Leindler with `f` and `g` replaced by their truncations `trunc · N`. -/
theorem pl1_trunc {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hineq : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) (N : ℕ) :
    (∫⁻ x, trunc f N x) ^ s * (∫⁻ x, trunc g N x) ^ t ≤ ∫⁻ x, h x := by
  have hNtop : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hfN : ∀ x, ENNReal.ofReal (trunc f N x).toReal = trunc f N x := fun x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hNtop (trunc_le_nat N x))
  have hgN : ∀ x, ENNReal.ofReal (trunc g N x).toReal = trunc g N x := fun x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hNtop (trunc_le_nat N x))
  have hhN : ∀ z, ENNReal.ofReal (min (h z) N).toReal = min (h z) N := fun z =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hNtop (min_le_right _ _))
  have key := pl1_bounded hs ht hst (f := fun x => (trunc f N x).toReal)
    (g := fun x => (trunc g N x).toReal) (h := fun z => (min (h z) N).toReal)
    (measurable_trunc hf N).ennreal_toReal (measurable_trunc hg N).ennreal_toReal
    (hh.min measurable_const).ennreal_toReal (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_nonneg) (fun x => ENNReal.toReal_nonneg)
    (Cf := N) (Cg := N)
    (fun x => by
      have := ENNReal.toReal_mono hNtop (trunc_le_nat (f := f) N x)
      simpa using this)
    (fun x => by
      have := ENNReal.toReal_mono hNtop (trunc_le_nat (f := g) N x)
      simpa using this)
    (fun x y => by
      have h1 : trunc f N x ^ s * trunc g N y ^ t ≤ h (s * x + t * y) :=
        (mul_le_mul' (ENNReal.rpow_le_rpow (trunc_le N x) hs.le)
          (ENNReal.rpow_le_rpow (trunc_le N y) ht.le)).trans (hineq x y)
      have h2 : trunc f N x ^ s * trunc g N y ^ t ≤ (N : ENNReal) := by
        calc trunc f N x ^ s * trunc g N y ^ t ≤ (N : ENNReal) ^ s * (N : ENNReal) ^ t :=
              mul_le_mul' (ENNReal.rpow_le_rpow (trunc_le_nat N x) hs.le)
                (ENNReal.rpow_le_rpow (trunc_le_nat N y) ht.le)
          _ = (N : ENNReal) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ hs.le ht.le, hst, ENNReal.rpow_one]
      have h3 := le_min h1 h2
      have h4 := ENNReal.toReal_mono (ne_top_of_le_ne_top hNtop (min_le_right _ _)) h3
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h4
      exact h4)
  rw [lintegral_congr hfN, lintegral_congr hgN, lintegral_congr hhN] at key
  exact key.trans (lintegral_mono fun z => min_le_left _ _)

/-- One-dimensional Prékopa–Leindler for `ℝ≥0∞`-valued functions: for `s, t > 0` with `s + t = 1`
and measurable `f, g, h` with `f x ^ s * g y ^ t ≤ h (s x + t y)`, `(∫⁻ f)^s (∫⁻ g)^t ≤ ∫⁻ h`. -/
theorem pl1_ennreal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hineq : ∀ x y, f x ^ s * g y ^ t ≤ h (s * x + t * y)) :
    (∫⁻ x, f x) ^ s * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  by_cases hA : ∫⁻ x, f x = 0
  · rw [hA, ENNReal.zero_rpow_of_pos hs]; simp
  by_cases hB : ∫⁻ x, g x = 0
  · rw [hB, ENNReal.zero_rpow_of_pos ht]; simp
  have hA' := tendsto_lintegral_trunc hf
  have hB' := tendsto_lintegral_trunc hg
  have hAs : Filter.Tendsto (fun N : ℕ => (∫⁻ x, trunc f N x) ^ s) Filter.atTop
      (nhds ((∫⁻ x, f x) ^ s)) :=
    ((ENNReal.continuous_rpow_const (y := s)).tendsto _).comp hA'
  have hBt : Filter.Tendsto (fun N : ℕ => (∫⁻ x, trunc g N x) ^ t) Filter.atTop
      (nhds ((∫⁻ x, g x) ^ t)) :=
    ((ENNReal.continuous_rpow_const (y := t)).tendsto _).comp hB'
  have hAs0 : (∫⁻ x, f x) ^ s ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hA h1
    · linarith
  have hBt0 : (∫⁻ x, g x) ^ t ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hB h1
    · linarith
  have hprod := ENNReal.Tendsto.mul hAs (Or.inl hAs0) hBt (Or.inl hBt0)
  exact le_of_tendsto' hprod fun N => pl1_trunc hs ht hst hf hg hh hineq N

end PL

end

end CarberyWright
end
end Gaussian
