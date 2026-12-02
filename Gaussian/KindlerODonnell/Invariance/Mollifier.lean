import Mathlib

/-!
# A scaled smooth surrogate for `|t|`

`exists_abs_mollifier`: for every `0 < l ≤ 1` there is a `C⁴` function `ψ` with
`|ψ - |·|| ≤ l`, `|ψ'| ≤ B`, and `|ψ^{(j)}| ≤ B / l^{j-1}` for `j = 2, 3, 4`, with an absolute
constant `B` (the proof takes `B = 12`). It is the mollifier used in the proof of `invariance_abs`
(`Gaussian.KindlerODonnell.Invariance.Basic`), at scale `l = (B'^k τ)^{1/4}` with `B'` the
constant of that theorem.

The witness is `ψ t = √(l² + t²)`, whose derivatives are
`t / S`, `l² / S³`, `-3 l² t / S⁵`, `3 l² (4 t² - l²) / S⁷` with `S = √(l² + t²) ≥ max l |t|`.
-/

noncomputable section

namespace Gaussian.KindlerODonnell.Cube.InvTools

/-- `S t = √(l² + t²)`. -/
private def mS (l t : ℝ) : ℝ := Real.sqrt (l ^ 2 + t ^ 2)

private lemma mS_pos {l : ℝ} (hl : 0 < l) (t : ℝ) : 0 < mS l t :=
  Real.sqrt_pos.2 (by positivity)

private lemma mS_sq {l : ℝ} (t : ℝ) : mS l t ^ 2 = l ^ 2 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_le_mS {l : ℝ} (t : ℝ) : |t| ≤ mS l t :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg l])

private lemma l_le_mS {l : ℝ} (t : ℝ) : l ≤ mS l t :=
  (le_abs_self l).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg t]))

private lemma mS_le {l : ℝ} (hl : 0 < l) (t : ℝ) : mS l t ≤ |t| + l := by
  have h0 : 0 ≤ |t| + l := by positivity
  rw [mS, Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  have h1 := sq_abs t
  have h2 : 0 ≤ |t| * l := mul_nonneg (abs_nonneg t) hl.le
  nlinarith

private lemma hasDerivAt_mS {l : ℝ} (hl : 0 < l) (t : ℝ) :
    HasDerivAt (mS l) (t / mS l t) t := by
  have h1 : HasDerivAt (fun x : ℝ => l ^ 2 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (l ^ 2)
  have h2 := h1.sqrt (by positivity)
  unfold mS
  convert h2 using 1
  have := mS_pos hl t
  unfold mS at this
  field_simp

private lemma hasDerivAt_d1 {l : ℝ} (hl : 0 < l) (t : ℝ) :
    HasDerivAt (fun x => x / mS l x) (l ^ 2 / mS l t ^ 3) t := by
  have hS := mS_pos hl t
  have h : HasDerivAt (fun x => x / mS l x) _ t :=
    (hasDerivAt_id t).div (hasDerivAt_mS hl t) hS.ne'
  refine h.congr_deriv ?_
  have hsq := mS_sq (l := l) t
  simp only [id]
  field_simp
  rw [hsq]
  ring

private lemma hasDerivAt_d2 {l : ℝ} (hl : 0 < l) (t : ℝ) :
    HasDerivAt (fun x => l ^ 2 / mS l x ^ 3) (-3 * l ^ 2 * t / mS l t ^ 5) t := by
  have hS := mS_pos hl t
  have hp : HasDerivAt (fun x => mS l x ^ 3) _ t := (hasDerivAt_mS hl t).pow 3
  have h : HasDerivAt (fun x => l ^ 2 / mS l x ^ 3) _ t :=
    (hasDerivAt_const t (l ^ 2)).div hp (pow_ne_zero 3 hS.ne')
  refine h.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_d3 {l : ℝ} (hl : 0 < l) (t : ℝ) :
    HasDerivAt (fun x => -3 * l ^ 2 * x / mS l x ^ 5)
      (3 * l ^ 2 * (4 * t ^ 2 - l ^ 2) / mS l t ^ 7) t := by
  have hS := mS_pos hl t
  have hp : HasDerivAt (fun x => mS l x ^ 5) _ t := (hasDerivAt_mS hl t).pow 5
  have hn : HasDerivAt (fun x => -3 * l ^ 2 * x) _ t := (hasDerivAt_id t).const_mul (-3 * l ^ 2)
  have h : HasDerivAt (fun x => -3 * l ^ 2 * x / mS l x ^ 5) _ t :=
    hn.div hp (pow_ne_zero 5 hS.ne')
  refine h.congr_deriv ?_
  have hsq := mS_sq (l := l) t
  have : l ^ 2 = mS l t ^ 2 - t ^ 2 := by rw [hsq]; ring
  field_simp
  rw [this]
  ring

private lemma iteratedDeriv_mS {l : ℝ} (hl : 0 < l) :
    deriv (mS l) = (fun x => x / mS l x) ∧
    iteratedDeriv 2 (mS l) = (fun x => l ^ 2 / mS l x ^ 3) ∧
    iteratedDeriv 3 (mS l) = (fun x => -3 * l ^ 2 * x / mS l x ^ 5) ∧
    iteratedDeriv 4 (mS l) = (fun x => 3 * l ^ 2 * (4 * x ^ 2 - l ^ 2) / mS l x ^ 7) := by
  have e1 : deriv (mS l) = fun x => x / mS l x :=
    funext fun x => (hasDerivAt_mS hl x).deriv
  have e2 : iteratedDeriv 2 (mS l) = fun x => l ^ 2 / mS l x ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
    exact funext fun x => (hasDerivAt_d1 hl x).deriv
  have e3 : iteratedDeriv 3 (mS l) = fun x => -3 * l ^ 2 * x / mS l x ^ 5 := by
    rw [iteratedDeriv_succ, e2]
    exact funext fun x => (hasDerivAt_d2 hl x).deriv
  have e4 : iteratedDeriv 4 (mS l) =
      fun x => 3 * l ^ 2 * (4 * x ^ 2 - l ^ 2) / mS l x ^ 7 := by
    rw [iteratedDeriv_succ, e3]
    exact funext fun x => (hasDerivAt_d3 hl x).deriv
  exact ⟨e1, e2, e3, e4⟩

private lemma pow_le_mS_pow {l : ℝ} (hl : 0 < l) (t : ℝ) (k : ℕ) : l ^ k ≤ mS l t ^ k :=
  pow_le_pow_left₀ hl.le (l_le_mS t) k

private lemma bound1 {l : ℝ} (hl : 0 < l) (t : ℝ) : |t / mS l t| ≤ 12 := by
  have hS := mS_pos hl t
  rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
  linarith [abs_le_mS (l := l) t]

private lemma bound2 {l : ℝ} (hl : 0 < l) (t : ℝ) : |l ^ 2 / mS l t ^ 3| ≤ 12 / l := by
  have hS := mS_pos hl t
  have h3 := pow_le_mS_pow hl t 3
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hl]
  have : l ^ 2 * l = l ^ 3 := by ring
  linarith [pow_pos hS 3]

private lemma bound3 {l : ℝ} (hl : 0 < l) (t : ℝ) :
    |-3 * l ^ 2 * t / mS l t ^ 5| ≤ 12 / l ^ 2 := by
  have hS := mS_pos hl t
  have h4 := pow_le_mS_pow hl t 4
  have ht := abs_le_mS (l := l) t
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < mS l t ^ 5),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e : |-3 * l ^ 2 * t| = 3 * l ^ 2 * |t| := by
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-3:ℝ) < 0), abs_of_nonneg (sq_nonneg l)]
    ring
  rw [e]
  have h5 : l ^ 4 * |t| ≤ mS l t ^ 4 * mS l t :=
    mul_le_mul h4 ht (abs_nonneg _) (by positivity)
  have e1 : 3 * l ^ 2 * |t| * l ^ 2 = 3 * (l ^ 4 * |t|) := by ring
  have e2 : mS l t ^ 4 * mS l t = mS l t ^ 5 := by ring
  rw [e1]
  linarith [pow_pos hS 5]

private lemma bound4 {l : ℝ} (hl : 0 < l) (t : ℝ) :
    |3 * l ^ 2 * (4 * t ^ 2 - l ^ 2) / mS l t ^ 7| ≤ 12 / l ^ 3 := by
  have hS := mS_pos hl t
  have h5 := pow_le_mS_pow hl t 5
  have hsq := mS_sq (l := l) t
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < mS l t ^ 7),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e : |3 * l ^ 2 * (4 * t ^ 2 - l ^ 2)| ≤ 12 * l ^ 2 * mS l t ^ 2 := by
    rw [hsq, abs_le]
    have h1 : 0 ≤ l ^ 4 := by positivity
    have h2 : 0 ≤ l ^ 2 * t ^ 2 := by positivity
    constructor <;> linarith
  have h7 : 12 * l ^ 2 * mS l t ^ 2 * l ^ 3 ≤ 12 * mS l t ^ 7 := by
    have h := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 12 * mS l t ^ 2)
    have e1 : 12 * l ^ 2 * mS l t ^ 2 * l ^ 3 = 12 * mS l t ^ 2 * l ^ 5 := by ring
    have e2 : 12 * mS l t ^ 7 = 12 * mS l t ^ 2 * mS l t ^ 5 := by ring
    rw [e1, e2]
    exact h
  have h8 := mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ l ^ 3)
  linarith

/-- A `C⁴` uniform approximation of `|·|` at scale `l`: there is `B > 0` such that for every
`0 < l ≤ 1` some `C⁴` function `ψ` satisfies `|ψ t - |t|| ≤ l`, `|ψ'| ≤ B`, `|ψ''| ≤ B / l`,
`|ψ'''| ≤ B / l²` and `|ψ''''| ≤ B / l³` (witness `ψ t = √(l² + t²)`, `B = 12`). -/
theorem exists_abs_mollifier : ∃ B : ℝ, 0 < B ∧ ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ ψ : ℝ → ℝ,
    ContDiff ℝ 4 ψ ∧ (∀ t, |ψ t - (|t|)| ≤ l) ∧ (∀ t, |deriv ψ t| ≤ B) ∧
    (∀ t, |iteratedDeriv 2 ψ t| ≤ B / l) ∧ (∀ t, |iteratedDeriv 3 ψ t| ≤ B / l ^ 2) ∧
    (∀ t, |iteratedDeriv 4 ψ t| ≤ B / l ^ 3) := by
  refine ⟨12, by norm_num, fun l hl _ => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := iteratedDeriv_mS hl
  refine ⟨mS l, ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold mS
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity
  · rw [abs_le]
    constructor <;> linarith [abs_le_mS (l := l) t, mS_le hl t]
  · rw [e1]; exact bound1 hl t
  · rw [e2]; exact bound2 hl t
  · rw [e3]; exact bound3 hl t
  · rw [e4]; exact bound4 hl t

end Gaussian.KindlerODonnell.Cube.InvTools
