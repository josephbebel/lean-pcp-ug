import Boolean.FKN.Bonami

/-!
# Anticoncentration for low-degree Boolean functions

The anticoncentration half of the Friedgut–Kalai–Naor (FKN) theorem, following O'Donnell,
*Analysis of Boolean Functions*.

The two main results are:

* `paley_zygmund`: the Paley–Zygmund inequality `Pr[Y ≥ t·𝔼Y] ≥ (1-t)²(𝔼Y)²/𝔼[Y²]` for a
  real function `Y` with positive mean on the uniform Boolean cube;
* `low_deg_anticonc`: if `f` has degree `≤ k` (`k ≥ 1`) and `V = 𝔼[(f - μ)²] > 0`, then
  `|f - μ| ≥ (1/2)√V` on at least a `(1/16)·(1/9)^{k-1}` fraction of the cube. The proof applies
  Paley–Zygmund to `g²` for `g = (f - μ)/√V`, with the Bonami bound `𝔼[g⁴] ≤ 9^k`.

Both are stated in terms of `expect` from `Boolean.FKN.CubeFourier`, where
`Pr[event] = expect (fun x => if event x then 1 else 0)`.
-/

namespace Boolean
section
namespace FKN

open scoped BigOperators
open Boolean.CubeFourier
open Boolean.Bonami

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Basic properties of `expect` -/

/-- Monotonicity of `expect`. -/
theorem expect_mono {g h : (I → Bool) → ℝ} (hgh : ∀ s, g s ≤ h s) :
    expect g ≤ expect h := by
  unfold expect
  have hcard : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by rw [card_cube]; positivity
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => hgh s)) hcard.le

/-- `expect` of a pointwise-nonnegative function is nonnegative. -/
theorem expect_nonneg {g : (I → Bool) → ℝ} (hg : ∀ s, 0 ≤ g s) :
    0 ≤ expect g := by
  unfold expect
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => hg s)
  · rw [card_cube]; positivity

/-- An indicator's `expect` (i.e. a probability) is at most `1`. -/
theorem expect_indicator_le_one (p : (I → Bool) → Prop) [DecidablePred p] :
    expect (fun s => if p s then (1 : ℝ) else 0) ≤ 1 := by
  have hle : expect (fun s => if p s then (1 : ℝ) else 0)
      ≤ expect (fun _ : I → Bool => (1 : ℝ)) := by
    apply expect_mono
    intro s; by_cases h : p s <;> simp [h]
  rwa [expect_const] at hle

/-! ### Paley–Zygmund (second-moment anticoncentration) -/

/-- The indicator squared equals the indicator. -/
theorem indicator_sq (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ^ 2 = if P then (1 : ℝ) else 0 := by
  by_cases h : P <;> simp [h]

omit [Fintype I] [DecidableEq I] in
/-- Pointwise split: `Y = Y·1_{Y < c} + Y·1_{c ≤ Y}`. -/
theorem split_pointwise (Y : (I → Bool) → ℝ) (c : ℝ) (s : I → Bool) :
    Y s = Y s * (if Y s < c then (1 : ℝ) else 0)
            + Y s * (if c ≤ Y s then (1 : ℝ) else 0) := by
  by_cases h : Y s < c
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

omit [Fintype I] [DecidableEq I] in
/-- On the "small" part, `Y·1_{Y < c} ≤ c` whenever `c ≥ 0`. -/
theorem small_part_le (Y : (I → Bool) → ℝ) (c : ℝ) (hc : 0 ≤ c) (s : I → Bool) :
    Y s * (if Y s < c then (1 : ℝ) else 0) ≤ c := by
  by_cases h : Y s < c
  · simp only [h, ite_eq_left, mul_one]; exact h.le
  · simp [h]; exact hc

/-- **Paley–Zygmund inequality.** For a real function `Y` on the uniform cube with positive mean
and `t ∈ [0,1]`: `(1-t)²·(𝔼Y)²/𝔼[Y²] ≤ Pr[Y ≥ t·𝔼Y]`. -/
theorem paley_zygmund (Y : (I → Bool) → ℝ)
    (hmean : 0 < expect Y) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 * (expect Y) ^ 2 / expect (fun s => (Y s) ^ 2)
      ≤ expect (fun s => if t * expect Y ≤ Y s then (1 : ℝ) else 0) := by
  set μ := expect Y with hμ
  set E2 := expect (fun s => (Y s) ^ 2) with hE2
  set P := expect (fun s => if t * μ ≤ Y s then (1 : ℝ) else 0) with hP
  -- `𝔼[Y²] ≥ 0`; the case `𝔼[Y²] = 0` is handled separately at the end.
  have hE2nonneg : 0 ≤ E2 := by
    rw [hE2]; exact expect_nonneg (fun s => sq_nonneg (Y s))
  -- the lower-bound chain: (1-t)·μ ≤ 𝔼[Y·1_E]
  have hsplit : μ = expect (fun s => Y s * (if Y s < t * μ then (1 : ℝ) else 0))
      + expect (fun s => Y s * (if t * μ ≤ Y s then (1 : ℝ) else 0)) := by
    rw [hμ, ← expect_add]
    apply congrArg
    funext s
    exact split_pointwise Y (t * μ) s
  have htμ : 0 ≤ t * μ := mul_nonneg ht0 hmean.le
  have hsmall : expect (fun s => Y s * (if Y s < t * μ then (1 : ℝ) else 0)) ≤ t * μ := by
    have : expect (fun s => Y s * (if Y s < t * μ then (1 : ℝ) else 0))
        ≤ expect (fun _ : I → Bool => t * μ) := by
      apply expect_mono; intro s; exact small_part_le Y (t * μ) htμ s
    rwa [expect_const] at this
  have hbig : (1 - t) * μ ≤ expect (fun s => Y s * (if t * μ ≤ Y s then (1 : ℝ) else 0)) := by
    have := hsplit
    nlinarith [hsmall, this]
  -- Cauchy–Schwarz: 𝔼[Y·1_E] ≤ √(E2)·√(P) ⟹ (𝔼[Y·1_E])² ≤ E2·P
  have hCS : (expect (fun s => Y s * (if t * μ ≤ Y s then (1 : ℝ) else 0))) ^ 2 ≤ E2 * P := by
    have h := expect_mul_sq_le Y (fun s => if t * μ ≤ Y s then (1 : ℝ) else 0)
    -- 𝔼[(1_E)²] = P
    have hPeq : expect (fun s => (if t * μ ≤ Y s then (1 : ℝ) else 0) ^ 2) = P := by
      rw [hP]; apply congrArg; funext s; exact indicator_sq _
    rw [hPeq] at h
    rw [hE2]
    exact h
  -- (1-t)μ ≥ 0, so ((1-t)μ)² ≤ (𝔼[Y·1_E])² ≤ E2·P
  have h1t : 0 ≤ 1 - t := by linarith
  have hsq : ((1 - t) * μ) ^ 2 ≤ E2 * P := by
    have hbig0 : 0 ≤ (1 - t) * μ := mul_nonneg h1t hmean.le
    nlinarith [hbig, hbig0, hCS]
  -- conclude: (1-t)²μ²/E2 ≤ P
  rcases eq_or_lt_of_le hE2nonneg with hE0 | hE0
  · -- `𝔼[Y²] = 0`: the left side is a division by `0`, hence `0 ≤ P`.
    rw [← hE0, div_zero]
    rw [hP]; exact expect_nonneg (fun s => by positivity)
  · rw [div_le_iff₀ hE0]
    nlinarith [hsq]

/-! ### Fourier coefficients under affine reparametrization

Subtracting a constant only affects the `∅` coefficient; scaling by a constant
scales every coefficient.  Hence `g := (f - μ)/√V` has degree `≤ k` whenever
`f` does and `k ≥ 1` (so that all sets of size `> k` are nonempty). -/

/-- `fourierCoeff` of a scalar multiple. -/
theorem fourierCoeff_const_mul (c : ℝ) (f : (I → Bool) → ℝ) (α : Finset I) :
    fourierCoeff (fun s => c * f s) α = c * fourierCoeff f α := by
  unfold fourierCoeff
  rw [← expect_const_mul]
  apply congrArg; funext s; ring

/-- Subtracting a constant only changes the `∅` Fourier coefficient. -/
theorem fourierCoeff_sub_const (c : ℝ) (f : (I → Bool) → ℝ) (α : Finset I)
    (hα : α ≠ ∅) :
    fourierCoeff (fun s => f s - c) α = fourierCoeff f α := by
  unfold fourierCoeff
  rw [show (fun s => (f s - c) * chiB α s)
        = (fun s => f s * chiB α s + (-(c * chiB α s))) from by funext s; ring]
  rw [Bonami.expect_add (fun s => f s * chiB α s) (fun s => -(c * chiB α s))]
  rw [show (fun s => -(c * chiB α s)) = (fun s => (-c) * chiB α s) from by funext s; ring]
  -- the constant term vanishes: 𝔼[(-c)·χ_α] = (-c)·𝔼[χ_α] = (-c)·[α=∅] = 0
  have hchi0 : expect (fun s => chiB α s) = 0 := by
    have h := expect_chiB_mul_chiB α (∅ : Finset I)
    rw [ite_eq_right hα] at h
    rw [show (fun s => chiB α s) = (fun s => chiB α s * chiB (∅ : Finset I) s) from by
      funext s; rw [chiB_empty, mul_one]]
    exact h
  have hzero : expect (fun s => (-c) * chiB α s) = 0 := by
    rw [expect_const_mul, hchi0, mul_zero]
  rw [hzero, add_zero]

/-- If `f` has degree `≤ k` with `k ≥ 1`, then `c·(f - μ)` has degree `≤ k`. -/
theorem degLE_affine (k : ℕ) (c μ : ℝ) (f : (I → Bool) → ℝ)
    (hf : ∀ α : Finset I, k < α.card → fourierCoeff f α = 0)
    (α : Finset I) (hα : k < α.card) :
    fourierCoeff (fun s => c * (f s - μ)) α = 0 := by
  have hne : α ≠ ∅ := by
    intro h; rw [h] at hα; simp at hα
  rw [show (fun s => c * (f s - μ)) = (fun s => c * ((fun t => f t - μ) s)) from rfl]
  rw [fourierCoeff_const_mul]
  rw [fourierCoeff_sub_const μ f α hne, hf α hα, mul_zero]

/-! ### Low-degree anticoncentration -/

/-- The normalized centred function `g = (f - μ)/√V`. -/
private noncomputable def gNorm (f : (I → Bool) → ℝ) (μ V : ℝ) : (I → Bool) → ℝ :=
  fun s => (1 / Real.sqrt V) * (f s - μ)

omit [Fintype I] [DecidableEq I] in
/-- `g²` equals `(f-μ)²/V`. -/
private theorem gNorm_sq (f : (I → Bool) → ℝ) (μ V : ℝ) (hV : 0 < V) (s : I → Bool) :
    (gNorm f μ V s) ^ 2 = (f s - μ) ^ 2 / V := by
  unfold gNorm
  have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  field_simp
  nlinarith [hsq]

/-- `𝔼[g²] = 1`. -/
private theorem expect_gNorm_sq (f : (I → Bool) → ℝ) (μ V : ℝ) (hV : 0 < V)
    (hVdef : V = expect (fun s => (f s - μ) ^ 2)) :
    expect (fun s => (gNorm f μ V s) ^ 2) = 1 := by
  rw [show (fun s => (gNorm f μ V s) ^ 2) = (fun s => (1 / V) * (f s - μ) ^ 2) from by
    funext s; rw [gNorm_sq f μ V hV]; ring]
  rw [expect_const_mul, ← hVdef]
  field_simp

omit [Fintype I] [DecidableEq I] in
/-- The event equivalence `(1/4)·1 ≤ g x²  ↔  (1/2)√V ≤ |f x − μ|`. -/
private theorem gNorm_event_iff (f : (I → Bool) → ℝ) (μ V : ℝ) (hV : 0 < V) (s : I → Bool) :
    ((1 / 4 : ℝ) * 1 ≤ (gNorm f μ V s) ^ 2) ↔ (1 / 2) * Real.sqrt V ≤ |f s - μ| := by
  rw [gNorm_sq f μ V hV, mul_one]
  have hsv : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  have hsvnn : 0 ≤ Real.sqrt V := Real.sqrt_nonneg V
  constructor
  · intro h
    -- 1/4 ≤ (f-μ)²/V ⟹ V/4 ≤ (f-μ)² ⟹ (√V/2)² ≤ |f-μ|²
    have hV4 : V / 4 ≤ (f s - μ) ^ 2 := by
      rw [le_div_iff₀ hV] at h; nlinarith [h]
    have habs : ((1 / 2) * Real.sqrt V) ^ 2 ≤ |f s - μ| ^ 2 := by
      rw [sq_abs]; nlinarith [hsv, hV4]
    have h1 : 0 ≤ (1 / 2) * Real.sqrt V := by positivity
    nlinarith [habs, abs_nonneg (f s - μ), h1, sq_nonneg (|f s - μ| - (1/2)*Real.sqrt V)]
  · intro h
    have habs : ((1 / 2) * Real.sqrt V) ^ 2 ≤ |f s - μ| ^ 2 := by
      have h1 : 0 ≤ (1 / 2) * Real.sqrt V := by positivity
      nlinarith [h, abs_nonneg (f s - μ), h1]
    rw [sq_abs] at habs
    rw [le_div_iff₀ hV]; nlinarith [habs, hsv]

/-- The constant identity `(3/4)²/9^k = (1/16)·(1/9)^{k-1}` for `k ≥ 1`. -/
private theorem const_identity (k : ℕ) (hk : 1 ≤ k) :
    (1 - (1/4 : ℝ)) ^ 2 * 1 ^ 2 / (9 : ℝ) ^ k = (1 / 16) * (1 / 9 : ℝ) ^ (k - 1) := by
  have hkeq : k = (k - 1) + 1 := by omega
  rw [hkeq, pow_succ]
  have h9 : (9 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  rw [div_pow]
  field_simp
  ring

/-- `𝔼[g⁴] ≥ 1` (from `𝔼[g²] = 1` and Cauchy–Schwarz), hence positive. -/
private theorem expect_gNorm_pow4_ge_one (g : (I → Bool) → ℝ)
    (h2 : expect (fun s => (g s) ^ 2) = 1) :
    1 ≤ expect (fun s => (g s) ^ 4) := by
  -- 1 = 𝔼[g²] = 𝔼[g²·1] ≤ √(𝔼[g⁴])·√(𝔼[1]) ⟹ 1 ≤ 𝔼[g⁴]
  have hCS := expect_mul_sq_le (fun s => (g s) ^ 2) (fun _ : I → Bool => (1 : ℝ))
  have e1 : expect (fun s => (g s) ^ 2 * (1 : ℝ)) = 1 := by
    rw [show (fun s => (g s) ^ 2 * (1 : ℝ)) = (fun s => (g s) ^ 2) from by funext s; ring]
    exact h2
  have e2 : expect (fun s => ((g s) ^ 2) ^ 2) = expect (fun s => (g s) ^ 4) := by
    apply congrArg; funext s; ring
  have e3 : expect (fun _ : I → Bool => (1 : ℝ) ^ 2) = 1 := by
    rw [show (fun _ : I → Bool => (1 : ℝ) ^ 2) = (fun _ : I → Bool => (1 : ℝ)) from by
      funext s; ring]
    exact expect_const 1
  rw [e1, e2, e3, mul_one] at hCS
  nlinarith [hCS]

/-- **Low-degree anticoncentration.** Let `f` have degree `≤ k` (`k ≥ 1`), let `μ` be any real
number and `V = 𝔼[(f - μ)²] > 0`. Then at least a `(1/16)·(1/9)^{k-1}` fraction of the cube has
`|f - μ| ≥ (1/2)√V`. -/
theorem low_deg_anticonc (f : (I → Bool) → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ α : Finset I, k < α.card → fourierCoeff f α = 0)
    (μ : ℝ)
    (V : ℝ) (hVdef : V = expect (fun s => (f s - μ) ^ 2)) (hV : 0 < V) :
    (1 / 16) * (1 / 9 : ℝ) ^ (k - 1)
      ≤ expect (fun s => if (1 / 2) * Real.sqrt V ≤ |f s - μ| then (1 : ℝ) else 0) := by
  set g := gNorm f μ V with hg
  -- 𝔼[g²] = 1
  have hg2 : expect (fun s => (g s) ^ 2) = 1 := expect_gNorm_sq f μ V hV hVdef
  -- g has degree ≤ k
  have hgdeg : ∀ α : Finset I, k < α.card → fourierCoeff g α = 0 := by
    intro α hα
    rw [hg, show gNorm f μ V = (fun s => (1 / Real.sqrt V) * (f s - μ)) from rfl]
    exact degLE_affine k (1 / Real.sqrt V) μ f hdeg α hα
  -- Bonami: 𝔼[g⁴] ≤ 9^k
  have hbonami : expect (fun s => (g s) ^ 4) ≤ 9 ^ k * (expect (fun s => (g s) ^ 2)) ^ 2 :=
    Bonami.bonami g k hgdeg
  rw [hg2] at hbonami
  simp only [one_pow, mul_one] at hbonami
  -- 𝔼[g⁴] ≥ 1 > 0
  have hg4pos : 1 ≤ expect (fun s => (g s) ^ 4) := expect_gNorm_pow4_ge_one g hg2
  -- Paley–Zygmund on Y = g², t = 1/4
  have hmean : 0 < expect (fun s => (g s) ^ 2) := by rw [hg2]; norm_num
  have hpz := paley_zygmund (fun s => (g s) ^ 2) hmean (1/4) (by norm_num) (by norm_num)
  -- rewrite 𝔼Y = 1, 𝔼[Y²] = 𝔼[g⁴]
  rw [hg2] at hpz
  have hY2 : expect (fun s => ((g s) ^ 2) ^ 2) = expect (fun s => (g s) ^ 4) := by
    apply congrArg; funext s; ring
  rw [hY2] at hpz
  -- bound LHS below by (1/16)(1/9)^{k-1}
  have hlb : (1 / 16) * (1 / 9 : ℝ) ^ (k - 1)
      ≤ (1 - (1/4 : ℝ)) ^ 2 * 1 ^ 2 / expect (fun s => (g s) ^ 4) := by
    rw [← const_identity k hk]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hg4pos]) hbonami
  -- the event indicator equality
  have hevent : expect (fun s => if (1/4 : ℝ) * 1 ≤ (g s) ^ 2 then (1 : ℝ) else 0)
      = expect (fun s => if (1 / 2) * Real.sqrt V ≤ |f s - μ| then (1 : ℝ) else 0) := by
    apply congrArg; funext s
    rw [hg]
    by_cases h : (1 / 2) * Real.sqrt V ≤ |f s - μ|
    · rw [ite_eq_left ((gNorm_event_iff f μ V hV s).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h ((gNorm_event_iff f μ V hV s).mp hc)), ite_eq_right h]
  rw [hevent] at hpz
  linarith [hlb, hpz]

end FKN
end
end Boolean
