import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.PrekopaLeindler
import Gaussian.Anticoncentration.KLS.Maximizer
import Gaussian.Anticoncentration.KLS.Cuts
import Gaussian.Anticoncentration.KLS.LogAffineMin
import Gaussian.Anticoncentration.KLS.LineMeasure
import Gaussian.Anticoncentration.KLS.TiltParameter

/-!
# An indecomposable measure on a line has a log-affine density

Let `ν = (f dτ).map (lineMap p v)` be admissible and indecomposable (`Indecomposable`), with `f`
log-concave, positive on `(a, b)` and zero outside, and `∫ (g - c) dν = 0`; the structure
`TiltCtx` collects these hypotheses. Cut `f` by the exponential `q = (f x₀ / 2) e^{α (τ - x₀)}` at
the midpoint `x₀` of `(a, b)`: the pieces `f ∧ q` and `(f - q)₊` are log-concave, and the
intermediate value theorem in `α` (`TiltSetup.exists_tilt_zero`) gives a cut where both pieces
have `∫ (g - c) = 0`. Indecomposability then forces `f ∧ q` to be proportional to `f`, so `f` is
log-affine on `(a, b)` (`Indecomposable.logAffine`).
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Filter Topology

noncomputable section


/-- The linear functional `z ↦ ∑ z i * v i`. -/
def dotLin {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i * v i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_assoc]

theorem dotLin_lineMap {n : ℕ} (p v : Fin n → ℝ) (τ : ℝ) :
    dotLin v (lineMap p v τ) = dotLin v p + τ * ∑ i, v i * v i := by
  simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, lineMap, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem sum_mul_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i * v i := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩

theorem continuous_dotLin {n : ℕ} (v : Fin n → ℝ) : Continuous (dotLin v) :=
  LinearMap.continuous_of_finiteDimensional _

/-- The hypotheses on a measure `ν = (f dτ).map (lineMap p v)` on a line (`v ≠ 0`): `f` is
measurable and log-concave, positive on `(a, b)` with `a < b` and zero outside; `ν` is
`Admissible K g c` and `Indecomposable K g c` for a compact `K` and continuous `g`; and
`∫ (g - c) dν = 0`. -/
structure TiltCtx {n : ℕ} (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (c : ℝ)
    (p v : Fin n → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  hg : Continuous g
  hK : IsCompact K
  hv : v ≠ 0
  hab : a < b
  hfm : Measurable f
  hf : IsLogConcaveFunR f
  hpos : ∀ x ∈ Ioo a b, 0 < f x
  hzero : ∀ x, x ∉ Ioo a b → f x = 0
  hν : Admissible K g c (lineMeas p v f)
  hind : Indecomposable K g c (lineMeas p v f)
  hδ : ∫ x, (g x - c) ∂(lineMeas p v f) = 0

namespace TiltCtx

variable {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ} {p v : Fin n → ℝ}
  {a b : ℝ} {f : ℝ → ℝ}

theorem f0 (h : TiltCtx K g c p v a b f) : ∀ x, 0 ≤ f x := h.hf.1

theorem lintegral_eq_one (h : TiltCtx K g c p v a b f) : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  have := h.hν.1.measure_univ
  rw [lineMeas_apply p v f MeasurableSet.univ, preimage_univ, dens_univ] at this
  exact this

theorem integrable (h : TiltCtx K g c p v a b f) : Integrable f := by
  refine ⟨h.hfm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x => Real.enorm_of_nonneg (h.f0 x)
  simp_rw [this, h.lintegral_eq_one]
  exact ENNReal.one_lt_top

theorem integral_eq_one (h : TiltCtx K g c p v a b f) : ∫ x, f x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h.f0)
    h.hfm.aestronglyMeasurable, h.lintegral_eq_one]
  simp

/-- The integrand `u τ = g (lineMap p v τ) - c`. -/
def u (_ : TiltCtx K g c p v a b f) : ℝ → ℝ := fun τ => g (lineMap p v τ) - c

theorem hGc (h : TiltCtx K g c p v a b f) : Continuous fun x => g x - c :=
  h.hg.sub continuous_const

theorem u_cont (h : TiltCtx K g c p v a b f) : Continuous h.u :=
  (h.hg.comp (continuous_lineMap p v)).sub continuous_const

theorem integral_fu (h : TiltCtx K g c p v a b f) : ∫ τ, f τ * h.u τ = 0 := by
  have := h.hδ
  rw [integral_lineMeas p v h.hfm h.f0 h.hGc] at this
  exact this

theorem tiltSetup (h : TiltCtx K g c p v a b f) {A : ℝ} (hA : 0 < A) :
    TiltSetup f h.u a b A :=
  ⟨h.hfm, h.integrable, h.f0, h.hzero, h.u_cont, hA⟩

/-- `∫ f u` over `Ioi x₀` is nonzero: otherwise the cut at `lineMap p v x₀` would split `ν` into two
admissible pieces. -/
theorem Phi_ne_zero (h : TiltCtx K g c p v a b f) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    (∫ τ in Ioi x₀, f τ * h.u τ) ≠ 0 := by
  intro h0
  have hN := sum_mul_self_pos h.hv
  set N := ∑ i, v i * v i with hNdef
  set ℓ := dotLin v with hℓ
  set s := ℓ (lineMap p v x₀) with hs
  have hpre : ∀ τ, ℓ (lineMap p v τ) = ℓ p + τ * N := fun τ => dotLin_lineMap p v τ
  have hsτ : s = ℓ p + x₀ * N := hpre x₀
  have hmeas_ge : MeasurableSet {x | s ≤ ℓ x} :=
    (isClosed_le continuous_const (continuous_dotLin v)).measurableSet
  have hmeas_le : MeasurableSet {x | ℓ x ≤ s} :=
    (isClosed_le (continuous_dotLin v) continuous_const).measurableSet
  have hmeas_eq : MeasurableSet {x | ℓ x = s} :=
    (isClosed_eq (continuous_dotLin v) continuous_const).measurableSet
  have pre_ge : lineMap p v ⁻¹' {x | s ≤ ℓ x} = Ici x₀ := by
    ext τ
    simp only [mem_preimage, mem_ofPred_eq, mem_Ici, hpre, hsτ]
    constructor
    · intro hh; nlinarith
    · intro hh; nlinarith
  have pre_le : lineMap p v ⁻¹' {x | ℓ x ≤ s} = Iic x₀ := by
    ext τ
    simp only [mem_preimage, mem_ofPred_eq, mem_Iic, hpre, hsτ]
    constructor
    · intro hh; nlinarith
    · intro hh; nlinarith
  have pre_eq : lineMap p v ⁻¹' {x | ℓ x = s} = {x₀} := by
    ext τ
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, hpre, hsτ]
    constructor
    · intro hh
      have : (τ - x₀) * N = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd h1 hN.ne'
    · intro hh; rw [hh]
  have hnull : lineMeas p v f {x | ℓ x = s} = 0 := by
    rw [lineMeas_apply p v f hmeas_eq, pre_eq]
    exact dens_singleton f x₀
  have hpos₁ : 0 < lineMeas p v f {x | s ≤ ℓ x} := by
    rw [lineMeas_apply p v f hmeas_ge, pre_ge]
    refine lt_of_lt_of_le (dens_pos_of_pos (S := Ioo x₀ b) h.hfm measurableSet_Ioo ?_ ?_)
      (measure_mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self))
    · simp [hx₀.2]
    · intro x hx; exact h.hpos x ⟨hx₀.1.trans hx.1, hx.2⟩
  have hpos₂ : 0 < lineMeas p v f {x | ℓ x ≤ s} := by
    rw [lineMeas_apply p v f hmeas_le, pre_le]
    refine lt_of_lt_of_le (dens_pos_of_pos (S := Ioo a x₀) h.hfm measurableSet_Ioo ?_ ?_)
      (measure_mono (Ioo_subset_Iio_self.trans Iio_subset_Iic_self))
    · simp [hx₀.1]
    · intro x hx; exact h.hpos x ⟨hx.1, hx.2.trans hx₀.2⟩
  have hint : Integrable (fun τ => f τ * h.u τ) := (h.tiltSetup one_pos).integrable_mul
  have e1 : ∫ x in {x | s ≤ ℓ x}, (g x - c) ∂(lineMeas p v f) = 0 := by
    rw [setIntegral_lineMeas p v h.hfm h.f0 h.hGc hmeas_ge, pre_ge]
    have : (∫ τ in Ici x₀, f τ * (g (lineMap p v τ) - c)) = ∫ τ in Ioi x₀, f τ * h.u τ :=
      (setIntegral_congr_set Ioi_ae_eq_Ici).symm
    rw [this, h0]
  have e2 : ∫ x in {x | ℓ x ≤ s}, (g x - c) ∂(lineMeas p v f) = 0 := by
    rw [setIntegral_lineMeas p v h.hfm h.f0 h.hGc hmeas_le, pre_le]
    have := integral_Iic_of_total hint h.integral_fu x₀
    rw [h0, neg_zero] at this
    exact this
  exact h.hind.cut h.hν h.hg h.hK ℓ s hnull hpos₁ hpos₂ ⟨e1.ge, e2.ge⟩


end TiltCtx

namespace TiltCtx

variable {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ} {p v : Fin n → ℝ}
  {a b : ℝ} {f : ℝ → ℝ}

theorem integrable_le (h : TiltCtx K g c p v a b f) {f₁ : ℝ → ℝ} (hm : Measurable f₁)
    (h0 : ∀ x, 0 ≤ f₁ x) (hle : ∀ x, f₁ x ≤ f x) : Integrable f₁ :=
  h.integrable.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hle x)

theorem integrable_mul_u (h : TiltCtx K g c p v a b f) {f₁ : ℝ → ℝ} (hm : Measurable f₁)
    (h0 : ∀ x, 0 ≤ f₁ x) (hle : ∀ x, f₁ x ≤ f x) : Integrable (fun τ => f₁ τ * h.u τ) := by
  obtain ⟨M, hM0, hM⟩ := (h.tiltSetup one_pos).exists_bound_u
  refine (h.integrable.const_mul M).mono' (hm.aestronglyMeasurable.mul h.u_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Real.norm_of_nonneg (h0 τ)]
  exact (mul_le_mul_of_nonneg_right (hle τ) (norm_nonneg _)).trans (hM τ)

/-- The normalized piece `m⁻¹ • (f₁ dτ).map (lineMap p v)` is admissible. -/
theorem piece_admissible (h : TiltCtx K g c p v a b f) {f₁ : ℝ → ℝ} (hm : Measurable f₁)
    (h0 : ∀ x, 0 ≤ f₁ x) (hle : ∀ x, f₁ x ≤ f x) (hlc : IsLogConcaveFunR f₁)
    (hpos : 0 < ∫ x, f₁ x) (hzero : ∫ τ, f₁ τ * h.u τ = 0) :
    Admissible K g c (ENNReal.ofReal (∫ x, f₁ x)⁻¹ • lineMeas p v f₁) := by
  set m := ∫ x, f₁ x with hmdef
  have hi : Integrable f₁ := h.integrable_le hm h0 hle
  have hlin : lineMeas p v f₁ univ = ENNReal.ofReal m := by
    rw [lineMeas_apply p v f₁ MeasurableSet.univ, preimage_univ, dens_univ, hmdef,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
  have hmne : ENNReal.ofReal m⁻¹ ≠ 0 := by simp [hpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.smul_apply, hlin, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  · have hKc : MeasurableSet Kᶜ := h.hK.isClosed.measurableSet.compl
    have h1 : lineMeas p v f₁ Kᶜ ≤ lineMeas p v f Kᶜ := by
      rw [lineMeas_apply p v f₁ hKc, lineMeas_apply p v f hKc,
        dens_apply (measurable_lineMap p v hKc), dens_apply (measurable_lineMap p v hKc)]
      exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
    have h2 : lineMeas p v f Kᶜ = 0 := h.hν.2.1
    have h3 : lineMeas p v f₁ Kᶜ = 0 := nonpos_iff_eq_zero.1 (h2 ▸ h1)
    rw [Measure.smul_apply, smul_eq_mul, h3, mul_zero]
  · have h1 : IsLogConcaveMeasure (dens f₁) :=
      isLogConcaveMeasure_withDensity_real f₁ hlc hm
    have h2 : IsLogConcaveMeasure (lineMeas p v f₁) :=
      (isLogConcaveMeasure_map_lineMap_iff p v h.hv (dens f₁)).mp h1
    exact h2.smul hmne ENNReal.ofReal_ne_top
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hpos.le), smul_eq_mul,
      integral_lineMeas p v hm h0 h.hg]
    have hi2 : Integrable (fun τ => f₁ τ * h.u τ) := h.integrable_mul_u hm h0 hle
    have : ∫ τ, f₁ τ * g (lineMap p v τ) = ∫ τ, (f₁ τ * h.u τ + c * f₁ τ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      simp only [TiltCtx.u]; ring
    rw [this, integral_add hi2 (hi.const_mul c), integral_const_mul, hzero, zero_add, ← hmdef]
    have hcc : m⁻¹ * (c * m) = c := by field_simp
    rw [hcc]

theorem ofReal_mul_ofReal_inv {m : ℝ} (hm : 0 < m) :
    ENNReal.ofReal m * ENNReal.ofReal m⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul hm.le, mul_inv_cancel₀ hm.ne', ENNReal.ofReal_one]

/-- If `f = f₁ + f₂` splits into two log-concave pieces with `∫ f_i u = 0`, indecomposability forces
`f₁ = (∫ f₁) f` a.e. -/
theorem split_proportional (h : TiltCtx K g c p v a b f) {f₁ : ℝ → ℝ} (f₁m : Measurable f₁)
    (f₁0 : ∀ x, 0 ≤ f₁ x) (f₁le : ∀ x, f₁ x ≤ f x) (f₁lc : IsLogConcaveFunR f₁)
    (f₂lc : IsLogConcaveFunR (fun τ => f τ - f₁ τ)) (m1pos : 0 < ∫ x, f₁ x)
    (m2pos : 0 < ∫ x, (f x - f₁ x)) (I1 : ∫ τ, f₁ τ * h.u τ = 0) :
    ∀ᵐ τ ∂(volume : Measure ℝ), f₁ τ = (∫ x, f₁ x) * f τ := by
  set f₂ : ℝ → ℝ := fun τ => f τ - f₁ τ with hf₂
  have f₂m : Measurable f₂ := h.hfm.sub f₁m
  have f₂0 : ∀ x, 0 ≤ f₂ x := fun x => sub_nonneg.2 (f₁le x)
  have f₂le : ∀ x, f₂ x ≤ f x := fun x => by simp only [hf₂]; linarith [f₁0 x]
  have hi₁ : Integrable f₁ := h.integrable_le f₁m f₁0 f₁le
  have hi₂ : Integrable f₂ := h.integrable_le f₂m f₂0 f₂le
  have I2 : ∫ τ, f₂ τ * h.u τ = 0 := by
    have e : (fun τ => f₂ τ * h.u τ) = fun τ => f τ * h.u τ - f₁ τ * h.u τ := by
      funext τ; simp only [hf₂]; ring
    rw [e, integral_sub (h.tiltSetup one_pos).integrable_mul (h.integrable_mul_u f₁m f₁0 f₁le),
      h.integral_fu, I1, sub_zero]
  set m₁ := ∫ x, f₁ x with hm₁
  set m₂ := ∫ x, f₂ x with hm₂
  have hsum : m₁ + m₂ = 1 := by
    rw [hm₁, hm₂, ← integral_add hi₁ hi₂, ← h.integral_eq_one]
    congr 1; funext x; simp only [hf₂]; ring
  have hm₂' : m₂ = ∫ x, (f x - f₁ x) := rfl
  have m2pos' : 0 < m₂ := m2pos
  have hP₁ := h.piece_admissible f₁m f₁0 f₁le f₁lc m1pos I1
  have hP₂ := h.piece_admissible f₂m f₂0 f₂le f₂lc m2pos' I2
  set ν₁ : Measure (Fin n → ℝ) := ENNReal.ofReal m₁⁻¹ • lineMeas p v f₁ with hν₁
  set ν₂ : Measure (Fin n → ℝ) := ENNReal.ofReal m₂⁻¹ • lineMeas p v f₂ with hν₂
  have hdec : lineMeas p v f = lineMeas p v f₁ + lineMeas p v f₂ := by
    have : f = fun x => f₁ x + f₂ x := by funext x; simp only [hf₂]; ring
    conv_lhs => rw [this]
    exact lineMeas_add p v f₁m f₁0 f₂0
  have hmix : lineMeas p v f =
      ENNReal.ofReal m₁ • ν₁ + ENNReal.ofReal (1 - m₁) • ν₂ := by
    have h1 : 1 - m₁ = m₂ := by linarith
    rw [h1, hν₁, hν₂, smul_smul, smul_smul, ofReal_mul_ofReal_inv m1pos,
      ofReal_mul_ofReal_inv m2pos', one_smul, one_smul, hdec]
  have hlt : m₁ < 1 := by linarith
  have heq : ν₁ = ν₂ := h.hind ν₁ ν₂ m₁ m1pos hlt hP₁ hP₂ hmix
  have hν : lineMeas p v f = ν₁ := by
    rw [hmix, ← heq, ← add_smul, ← ENNReal.ofReal_add m1pos.le (by linarith)]
    have : m₁ + (1 - m₁) = 1 := by ring
    rw [this, ENNReal.ofReal_one, one_smul]
  have h2 : lineMeas p v f₁ = lineMeas p v (fun x => m₁ * f x) := by
    rw [lineMeas_smul p v m1pos.le, hν, hν₁, smul_smul, ofReal_mul_ofReal_inv m1pos, one_smul]
  have h3 := dens_eq_of_lineMeas_eq p v h.hv h2
  unfold dens at h3
  have hfin : ∫⁻ x, ENNReal.ofReal (f₁ x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ x, ENNReal.ofReal (f x)) ?_ ?_
    · rw [h.lintegral_eq_one]; exact ENNReal.one_ne_top
    · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (f₁le x)
  have h4 := (withDensity_eq_iff (ENNReal.measurable_ofReal.comp f₁m).aemeasurable
    (ENNReal.measurable_ofReal.comp (h.hfm.const_mul m₁)).aemeasurable hfin).1 h3
  filter_upwards [h4] with τ hτ
  exact (ENNReal.ofReal_eq_ofReal_iff (f₁0 τ) (mul_nonneg m1pos.le (h.f0 τ))).1 hτ

theorem sub_tiltMin (f : ℝ → ℝ) (A x₀ α τ : ℝ) :
    f τ - tiltMin f A x₀ α τ = max (f τ - A * Real.exp (α * (τ - x₀))) 0 := by
  unfold tiltMin
  rcases le_total (f τ) (A * Real.exp (α * (τ - x₀))) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- Under `TiltCtx`, `f` is log-affine on `(a, b)`: `f x = k e^{γ x}` there for some `k > 0` and
`γ`. -/
theorem logAffine (h : TiltCtx K g c p v a b f) :
    ∃ (k γ : ℝ), 0 < k ∧ ∀ x ∈ Ioo a b, f x = k * Real.exp (γ * x) := by
  set x₀ : ℝ := (a + b) / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo a b := ⟨by linarith [h.hab], by linarith [h.hab]⟩
  have hfx₀ := h.hpos x₀ hx₀
  set A : ℝ := f x₀ / 2 with hAdef
  have hA0 : 0 < A := by positivity
  obtain ⟨α, hα⟩ := (h.tiltSetup hA0).exists_tilt_zero x₀ h.integral_fu (h.Phi_ne_zero hx₀)
  set q : ℝ → ℝ := fun τ => A * Real.exp (α * (τ - x₀)) with hq
  have hqc : Continuous q := by simp only [hq]; fun_prop
  have hq0 : ∀ τ, 0 < q τ := fun τ => by simp only [hq]; positivity
  set f₁ : ℝ → ℝ := fun τ => tiltMin f A x₀ α τ with hf₁
  have f₁eq : f₁ = fun τ => min (f τ) (q τ) := rfl
  have f₁m : Measurable f₁ := by rw [f₁eq]; exact h.hfm.min hqc.measurable
  have f₁0 : ∀ x, 0 ≤ f₁ x := tiltMin_nonneg h.f0 hA0.le x₀ α
  have f₁le : ∀ x, f₁ x ≤ f x := tiltMin_le A x₀ α
  have f₁lc : IsLogConcaveFunR f₁ := isLogConcaveFunR_min h.hf (isLogConcaveFunR_exp_affine hA0 α x₀)
  have f₂lc : IsLogConcaveFunR (fun τ => f τ - f₁ τ) := by
    have : (fun τ => f τ - f₁ τ) = fun τ => max (f τ - A * Real.exp (α * (τ - x₀))) 0 :=
      funext fun τ => sub_tiltMin f A x₀ α τ
    rw [this]
    exact isLogConcaveFunR_sub_exp_affine h.hf hA0 α x₀
  have hi₁ : Integrable f₁ := h.integrable_le f₁m f₁0 f₁le
  -- positivity of the two masses
  have m1pos : 0 < ∫ x, f₁ x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => f₁0 x) hi₁]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo a b) (fun x hx => ?_))
    · simp [h.hab]
    · exact (lt_min (h.hpos x hx) (hq0 x)).ne'
  have m2pos : 0 < ∫ x, (f x - f₁ x) := by
    have f₂m : Measurable fun x => f x - f₁ x := h.hfm.sub f₁m
    have hi₂ : Integrable fun x => f x - f₁ x := h.integrable.sub hi₁
    rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (f₁le x)) hi₂]
    have hcont : ContinuousAt f x₀ :=
      (isLogConcaveFunR_continuousOn_Ioo h.hf h.hpos).continuousAt (Ioo_mem_nhds hx₀.1 hx₀.2)
    have hev : ∀ᶠ y in 𝓝 x₀, q y < f y :=
      hqc.continuousAt.eventually_lt hcont (by simp only [hq, hAdef]; simp; linarith)
    refine lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume hev) (measure_mono fun y hy => ?_)
    have hy' : q y < f y := hy
    have : f y - f₁ y = f y - q y := by
      simp only [f₁eq, min_eq_right hy'.le]
    simp only [Function.mem_support, this]
    linarith
  have hae := h.split_proportional f₁m f₁0 f₁le f₁lc f₂lc m1pos m2pos hα
  set m₁ := ∫ x, f₁ x with hm₁
  have hlt : m₁ < 1 := by
    have : ∫ x, (f x - f₁ x) = 1 - m₁ := by
      rw [integral_sub h.integrable hi₁, h.integral_eq_one]
    linarith
  -- on `(a, b)`: `f = q / m₁` a.e.
  have hqeq : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), f τ = q τ / m₁ := by
    refine ae_restrict_of_ae_restrict_of_subset (subset_refl _) ?_
    have h1 : ∀ᵐ τ ∂(volume.restrict (Ioo a b)), f₁ τ = m₁ * f τ := ae_restrict_of_ae hae
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
    have hfτ := h.hpos τ hτm
    have hqτ : q τ < f τ := by
      by_contra hcon
      push Not at hcon
      have : f₁ τ = f τ := by simp only [f₁eq, min_eq_left hcon]
      nlinarith
    have : f₁ τ = q τ := by simp only [f₁eq, min_eq_right hqτ.le]
    rw [this] at hτ
    field_simp
    linarith
  have hEq := Measure.eqOn_open_of_ae_eq (μ := volume) hqeq isOpen_Ioo
    (isLogConcaveFunR_continuousOn_Ioo h.hf h.hpos)
    ((hqc.div_const m₁).continuousOn)
  refine ⟨A / m₁ * Real.exp (-(α * x₀)), α, by have := m1pos; positivity, fun τ hτ => ?_⟩
  rw [hEq hτ]
  simp only [hq]
  rw [show α * (τ - x₀) = α * τ + -(α * x₀) by ring, Real.exp_add]
  ring

end TiltCtx

/-- An indecomposable admissible measure `ν = (f dτ).map (lineMap p v)` on a line, with `f`
log-concave, positive exactly on `(a, b)` and `∫ (g - c) dν = 0`, has a log-affine density: there
are `k > 0` and `γ` with `f x = k e^{γ x}` on `(a, b)`. -/
theorem Indecomposable.logAffine {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hg : Continuous g) (hK : IsCompact K) (p v : Fin n → ℝ) (hv : v ≠ 0) (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hf : IsLogConcaveFunR f)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f x) (hzero : ∀ x, x ∉ Set.Ioo a b → f x = 0)
    (ν : Measure (Fin n → ℝ))
    (hνdef : ν = ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))).map
      (lineMap p v))
    (hν : Admissible K g c ν) (hind : Indecomposable K g c ν) (hδ : ∫ x, (g x - c) ∂ν = 0) :
    ∃ (k γ : ℝ), 0 < k ∧ ∀ x ∈ Set.Ioo a b, f x = k * Real.exp (γ * x) := by
  subst hνdef
  exact (TiltCtx.mk hg hK hv hab hfm hf hpos hzero hν hind hδ).logAffine

end

end CarberyWright
end
end Gaussian
