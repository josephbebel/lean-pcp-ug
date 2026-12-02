import Invariance.FKMW.Applications.FourthMoment.LevelPoly
import Invariance.FKMW.Applications.FourthMoment.Binomial
import Slice.Harmonic.NormComparison
import Slice.Harmonic.Gaussian.Measure
import Boolean.Cube.MonomialCoeff
import Slice.Harmonic.Extension.DegreeBound
import Slice.Harmonic.Polynomial.Restrict
import Slice.Harmonic.L2Orthogonality
import Invariance.FKMW.Applications.Defs
import Boolean.KindlerSafra.FourthMoment

/-!
# The low-degree fourth-moment bound on the slice, uniformly in the density

**Theorem** (`slice_fourth_moment_uniform`).  For `p₀ ∈ (0, 1/2]` and `d` there is `K = K(p₀, d)`
such that every `u : Slice n r → ℝ` of degree `≤ d` on a slice with `p₀ ≤ r/n ≤ 1 - p₀` satisfies
`E[u⁴] ≤ K E[u²]²`.

The dichotomy for pairwise influences (`pairwise_dichotomy_uniform`, Lemma 8.2 of
Filmus–Kindler–Mossel–Wimmer) uses this bound in place of Lee–Yau hypercontractivity. It is
proved here directly, without a log-Sobolev inequality.

## Proof

Let `H` be the harmonic (multilinear) extension of `u`; it has degree `≤ d`
(`harmonicExtension_hasDegreeAtMost`).  Put `p = r/n` and, for every level `k`,
`L(k) = E_{S ∈ Slice n k}[H(1_S)⁴]`, so `L(r) = E[u⁴]`.

1. *(level polynomial)* `H⁴` is, on `{0,1}^n`, a combination of monomials of degree `≤ 4d`, and the
   level average of `∏_{i ∈ T} x_i` is `k_(|T|)/n_(|T|)`.  So `L` is a polynomial of degree `≤ 4d`
   in `k`, and its `N = 4d+1`-st finite differences vanish (`sliceAvgBool_fd_eq_zero`).
2. *(averaging)* Since `L ≥ 0`, `L(r) ≤ ∑_{j=1}^N C(N,j) L(r + j s)` for every step `s`; averaging
   over `s ≤ S ≈ √(p₀ n)/(2N)` and using that the binomial weights `b(k)` of `Bin(n, p)` are
   `≥ b(r)/2 ≥ 1/(16√n)` on `(r, r + N S]` (`binomWeight_center_ge`, `binomWeight_shift_ge`):
   `L(r) ≤ C(p₀, d) ∑_k b(k) L(k) = C(p₀, d) E_{μ_p}[H⁴]` (`mul_le_of_fd_avg`).
3. *(cube Bonami)* `E_{μ_p}[H⁴] ≤ K_p^d E_{μ_p}[H²]²` (`Boolean.KindlerSafra.fourth_moment_bool`), with
   `K_p` uniform for `p ∈ [p₀, 1-p₀]` (`K_le_Kab`).
4. *(harmonic L²)* `E_{μ_p}[H²] = ∑_s c_s ‖u^{=s}‖²` with `c_s ≤ (1 + s²/r)(1 + s²/(n-r)) ≤ 4` for
   `s ≤ d`, `d² ≤ p₀ n` (`gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst`).
   Hence `E_{μ_p}[H²] ≤ 4 E[u²]`.
5. *(small `n`)* For `n < N₀(p₀, d)`, `E[u⁴] ≤ |Slice n r| E[u²]² ≤ 2^{N₀} E[u²]²`.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace FourthMoment
open Probability Slice Boolean

open _root_.Finset Slice.Fourier

noncomputable section

/-- Crude bound: `E[u⁴] ≤ |α| E[u²]²`. -/
lemma avg_pow_four_le_card_mul {α : Type*} [Fintype α] (u : α → ℝ) :
    avg (fun x => u x ^ 4) ≤ (Fintype.card α : ℝ) * (avg (fun x => u x ^ 2)) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · unfold avg; simp
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set A := avg (fun x => u x ^ 2) with hA
  have hpt : ∀ x, u x ^ 2 ≤ (Fintype.card α : ℝ) * A := by
    intro x
    have h1 : u x ^ 2 ≤ ∑ y, u y ^ 2 :=
      Finset.single_le_sum (f := fun y => u y ^ 2) (fun y _ => sq_nonneg (u y)) (mem_univ x)
    have h2 : (Fintype.card α : ℝ) * A = ∑ y, u y ^ 2 := by
      rw [hA]; unfold avg; field_simp
    rw [h2]; exact h1
  calc avg (fun x => u x ^ 4) ≤ avg (fun x => ((Fintype.card α : ℝ) * A) * u x ^ 2) :=
        avg_le_avg fun x => by
          have : u x ^ 4 = u x ^ 2 * u x ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg _)
    _ = _ := by rw [avg_mul_left]; ring

lemma l2NormSq_nonneg_fm {n r : ℕ} (g : Slice n r → ℝ) : 0 ≤ l2NormSq g := by
  unfold l2NormSq l2Inner avg
  exact div_nonneg (sum_nonneg fun S _ => mul_self_nonneg _) (Nat.cast_nonneg _)

lemma cubeL2Sq_nonneg_fm {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : (Fin n → Bool) → ℝ) :
    0 ≤ cubeL2Sq n p h := by
  unfold cubeL2Sq
  refine sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => ?_)
  split_ifs <;> linarith

/-- **Harmonic `L²` comparison**: the `μ_p`-norm of the harmonic extension of a degree-`≤ d`
function is at most `4` times its slice norm, for `p = r/n` and `d² ≤ r, n - r`. -/
lemma cubeL2Sq_harmonicExtension_le {n r d : ℕ} (hr : 0 < r) (hrn : r < n)
    (hdr : d ^ 2 ≤ r) (hdnr : d ^ 2 ≤ n - r) (f : Slice n r → ℝ) (hf : HasDegreeAtMost d f) :
    cubeL2Sq n ((r : ℝ) / n) (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) ≤
      4 * avg (fun S : Slice n r => f S ^ 2) := by
  classical
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr hrn⟩⟩
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < (r : ℝ) / n := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have hp1 : (r : ℝ) / n < 1 := by
    rw [div_lt_one hnR]; exact_mod_cast hrn
  rw [cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP f _ hp0 hp1,
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst hr hrn _
      hp0 hp1 f]
  have hl2 : avg (fun S : Slice n r => f S ^ 2) = l2NormSq f := by
    unfold l2NormSq l2Inner; congr 1; funext S; ring
  rw [hl2, l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hnn := l2NormSq_nonneg_fm (degreeProj s f)
  by_cases hsd : s ≤ d
  · refine mul_le_mul_of_nonneg_right ?_ hnn
    have hs2 : s ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hsd 2
    have hss : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
    have h := degreeDiagConst_le_mul_one_add_sq_div_mul_one_add_sq_div (s := s) hn hrn.le hr (by omega)
      (by omega) (by omega) (by omega) (by omega) ((r : ℝ) / n) rfl
    refine h.trans ?_
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hnrR : (0 : ℝ) < (n : ℝ) - r := by
      have : (r : ℝ) < n := by exact_mod_cast hrn
      linarith
    have e1 : (s : ℝ) ^ 2 / r ≤ 1 := by
      rw [div_le_one hrR]; exact_mod_cast (show s ^ 2 ≤ r by omega)
    have e2 : (s : ℝ) ^ 2 / ((n : ℝ) - r) ≤ 1 := by
      rw [div_le_one hnrR]
      have : ((s ^ 2 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (show s ^ 2 ≤ n - r by omega)
      push_cast [hrn.le] at this
      linarith
    have e1' : 0 ≤ (s : ℝ) ^ 2 / r := by positivity
    have e2' : 0 ≤ (s : ℝ) ^ 2 / ((n : ℝ) - r) := div_nonneg (by positivity) hnrR.le
    nlinarith
  · push Not at hsd
    rw [hf s hsd]
    have : l2NormSq (0 : Slice n r → ℝ) = 0 := by simp [l2NormSq, l2Inner, avg]
    rw [this]; simp

/-- **Cube Bonami for the harmonic extension.** For `f` of degree `≤ d ≤ min(r, n-r)` with
harmonic extension `H` and `0 < p < 1`, `E_{μ_p}[H⁴] ≤ K p d · (E_{μ_p}[H²])²`. -/
lemma cubeMeanP_harmonicExtension_pow_four_le {n r d : ℕ} (hd : d ≤ min r (n - r))
    (f : Slice n r → ℝ) (hf : HasDegreeAtMost d f) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cubeMeanP n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0) ^ 4) ≤
      Boolean.KindlerSafra.K p d *
        (cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0))) ^ 2 := by
  classical
  apply Boolean.KindlerSafra.fourth_moment_bool p hp0 hp1 d
  intro S hS
  have hq := harmonicExtension_hasDegreeAtMost f d hd hf
  have e : (fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then 1 else 0)) =
      fun x => (toMultilinearPoly (harmonicExtension f)).eval (fun i => if x i then 1 else 0) := by
    funext x; rw [toMultilinearPoly_eval_bool]
  rw [e, MultilinearPoly.cubeFourierCoeff_eval_eq_sqrt_pow_mul_coeff_of_hasDegreeAtMost n p hp0 hp1
    _ S (fun T hT => hq T (by omega)), hq S hS, mul_zero]

/-- The fourth power of the harmonic extension of a degree-`≤ d` function is in
`LowDegBool n (4 * d)`. -/
lemma lowDegBool_harmonicExtension {n r d : ℕ} (hd : d ≤ min r (n - r))
    (f : Slice n r → ℝ) (hf : HasDegreeAtMost d f) :
    LowDegBool n (4 * d)
      (fun x => harmonicExtension f (fun i => if x i then 1 else 0) ^ 4) := by
  have hq := harmonicExtension_hasDegreeAtMost f d hd hf
  have h := (lowDegBool_eval _ hq).pow_four
  convert h using 2 with x
  rw [toMultilinearPoly_eval_bool]

lemma sliceAvgBool_harmonicExtension_pow_four {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    sliceAvgBool n r (fun x => harmonicExtension f (fun i => if x i then 1 else 0) ^ 4) =
      avg (fun S : Slice n r => f S ^ 4) := by
  rw [sliceAvgBool_eq_avg hrn]
  congr 1
  funext S
  have : (fun i => if decide (i ∈ S.1) = true then (1 : ℝ) else 0) = sliceIndicator S := by
    funext i; simp [sliceIndicator]
  simp only [this, harmonicExtension_sliceIndicator_eq]

/-- The constant `K(p₀, d)` of `fourth_moment_large`. -/
def largeConst (p₀ : ℝ) (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (4 * d + 1) * (64 * ((4 * d + 1 : ℕ) : ℝ) / Real.sqrt p₀) *
    (16 * Boolean.KindlerSafra.Kab p₀ (1 - p₀) d)

set_option maxHeartbeats 1000000 in
/-- **The fourth-moment bound for large `n`.** If `p₀ ≤ r/n ≤ 1 - p₀` and
`p₀ n ≥ 16 (4d+1)² + d² + 1`, every `f` of degree `≤ d` on the slice satisfies
`E[f⁴] ≤ largeConst p₀ d · E[f²]²`. -/
theorem fourth_moment_large {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2) {d n r : ℕ}
    (hrn : r ≤ n) (hn : 0 < n) (hlo : p₀ ≤ (r : ℝ) / n) (hhi : (r : ℝ) / n ≤ 1 - p₀)
    (hbig : 16 * ((4 * d + 1 : ℕ) : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1 ≤ p₀ * n)
    (f : Slice n r → ℝ) (hf : HasDegreeAtMost d f) :
    avg (fun S : Slice n r => f S ^ 4) ≤
      largeConst p₀ d * (avg (fun S : Slice n r => f S ^ 2)) ^ 2 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrlo : p₀ * n ≤ r := by rwa [le_div_iff₀ hnR] at hlo
  have hrhi : (r : ℝ) ≤ (1 - p₀) * n := by rwa [div_le_iff₀ hnR] at hhi
  have hnr : p₀ * n ≤ ((n - r : ℕ) : ℝ) := by push_cast [hrn]; linarith
  have hd2 : (d : ℝ) ^ 2 ≤ p₀ * n := by nlinarith
  have hone : (1 : ℝ) ≤ p₀ * n := by nlinarith
  have hr : 0 < r := by
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  have hrn' : r < n := by
    have : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by linarith
    have : 0 < n - r := by exact_mod_cast this
    omega
  have hdr : d ^ 2 ≤ r := by
    have : ((d ^ 2 : ℕ) : ℝ) ≤ r := by rw [Nat.cast_pow]; linarith
    exact_mod_cast this
  have hdnr : d ^ 2 ≤ n - r := by
    have : ((d ^ 2 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [Nat.cast_pow]; linarith
    exact_mod_cast this
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hdmin : d ≤ min r (n - r) := le_min (by omega) (by omega)
  set p : ℝ := (r : ℝ) / n with hp
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hlo
  have hp1 : p < 1 := by linarith
  set H : (Fin n → Bool) → ℝ := fun x => harmonicExtension f (fun i => if x i then 1 else 0)
    with hH
  set G : (Fin n → Bool) → ℝ := fun x => H x ^ 4 with hGdef
  set L : ℕ → ℝ := fun k => sliceAvgBool n k G with hLdef
  set b : ℕ → ℝ := fun k => binomWeight n p k with hbdef
  set N : ℕ := 4 * d + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set σ : ℝ := Real.sqrt (p₀ * n) with hσ
  have hσsq : σ ^ 2 = p₀ * n := Real.sq_sqrt (by positivity)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσN : 4 * (N : ℝ) ≤ σ := by
    rw [hσ, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  set S : ℕ := ⌊σ / (2 * N)⌋₊ with hS
  have hSle : (S : ℝ) ≤ σ / (2 * N) := Nat.floor_le (by positivity)
  have hSge : σ / (4 * N) ≤ (S : ℝ) := by
    have h1 := Nat.lt_floor_add_one (σ / (2 * N))
    have h2 : σ / (4 * N) ≤ σ / (2 * N) - 1 := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hNS : ((N * S : ℕ) : ℝ) ≤ σ / 2 := by
    push_cast
    calc (N : ℝ) * S ≤ N * (σ / (2 * N)) := mul_le_mul_of_nonneg_left hSle hNpos.le
      _ = σ / 2 := by field_simp
  have hroom : r + N * S ≤ n := by
    have h1 : σ / 2 ≤ p₀ * n := by nlinarith
    have : ((N * S : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by linarith
    have : N * S ≤ n - r := by exact_mod_cast this
    omega
  -- step 1: finite differences
  have hG : LowDegBool n (4 * d) G := lowDegBool_harmonicExtension hdmin f hf
  have hfd : ∀ s ∈ Icc 1 S, ∑ j ∈ range (N + 1),
      ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) * L (r + j * s) = 0 := by
    intro s hs
    have hs' : s ≤ S := (mem_Icc.1 hs).2
    have : r + N * s ≤ n := le_trans (by have := Nat.mul_le_mul_left N hs'; omega) hroom
    exact sliceAvgBool_fd_eq_zero (lt_add_one (4 * d)) hG this
  have hL : ∀ k, k ≤ n → 0 ≤ L k := by
    intro k hk
    simp only [hLdef]
    rw [sliceAvgBool_eq_avg hk]
    unfold avg
    exact div_nonneg (sum_nonneg fun S _ => by positivity) (Nat.cast_nonneg _)
  have hb : ∀ k, k ≤ n → 0 ≤ b k := fun k _ => binomWeight_nonneg n p hp0.le hp1.le k
  -- step 2: binomial weights
  set β : ℝ := binomWeight n p r / 2 with hβ
  have hcen := binomWeight_center_ge hr hrn'
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hβlow : 1 / (16 * Real.sqrt n) ≤ β := by
    rw [hβ]
    have : 1 / (16 * Real.sqrt n) = (1 / (8 * Real.sqrt n)) / 2 := by field_simp; ring
    rw [this]; linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβlow
  have hβb : ∀ k, r < k → k ≤ r + N * S → β ≤ b k := by
    intro k hk1 hk2
    obtain ⟨t, rfl⟩ : ∃ t, k = r + t := ⟨k - r, by omega⟩
    have ht : ((t : ℕ) : ℝ) ≤ σ / 2 := by
      have : ((t : ℕ) : ℝ) ≤ ((N * S : ℕ) : ℝ) := by exact_mod_cast (show t ≤ N * S by omega)
      linarith
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h4 : 4 * (t : ℝ) ^ 2 ≤ p₀ * n := by nlinarith
    exact binomWeight_shift_ge hr hrn' (by omega) (by positivity) hrlo hnr h4
  have havg := mul_le_of_fd_avg hβ0 hfd hL hb hβb hroom
  -- step 3: the mixture is the cube mean
  have hmix : ∑ k ∈ range (n + 1), b k * L k = cubeMeanP n p G :=
    (cubeMeanP_eq_sum_binomWeight_sliceAvg n p hp0 G).symm
  rw [hmix] at havg
  have hbon := cubeMeanP_harmonicExtension_pow_four_le hdmin f hf hp0 hp1
  have hKab := Boolean.KindlerSafra.K_le_Kab hp₀ (by linarith) hlo hhi d
  have hK0 : 0 ≤ Boolean.KindlerSafra.K p d := by
    unfold Boolean.KindlerSafra.K
    have := Boolean.KindlerSafra.rho_pos hp0 hp1
    positivity
  have hL2 := cubeL2Sq_harmonicExtension_le hr hrn' hdr hdnr f hf
  have hL20 : 0 ≤ cubeL2Sq n p H := cubeL2Sq_nonneg_fm hp0.le hp1.le H
  set A : ℝ := avg (fun S : Slice n r => f S ^ 2) with hA
  have hcube : cubeMeanP n p G ≤ 16 * Boolean.KindlerSafra.Kab p₀ (1 - p₀) d * A ^ 2 := by
    refine hbon.trans ?_
    have h1 : (cubeL2Sq n p H) ^ 2 ≤ (4 * A) ^ 2 := pow_le_pow_left₀ hL20 hL2 2
    calc Boolean.KindlerSafra.K p d * (cubeL2Sq n p H) ^ 2
        ≤ Boolean.KindlerSafra.Kab p₀ (1 - p₀) d * (4 * A) ^ 2 :=
          mul_le_mul hKab h1 (sq_nonneg _) (hK0.trans hKab)
      _ = _ := by ring
  have hLr : L r = avg (fun S : Slice n r => f S ^ 4) :=
    sliceAvgBool_harmonicExtension_pow_four hrn f
  rw [hLr] at havg
  -- step 4: `S β ≥ √p₀ / (64 N)`
  set c : ℝ := Real.sqrt p₀ / (64 * N) with hc
  have hc0 : 0 < c := by positivity
  have hSβ : c ≤ (S : ℝ) * β := by
    have hσ' : σ = Real.sqrt p₀ * Real.sqrt n := Real.sqrt_mul hp₀.le _
    calc c = σ / (4 * N) * (1 / (16 * Real.sqrt n)) := by
          rw [hc, hσ']; field_simp; ring
      _ ≤ (S : ℝ) * β := mul_le_mul hSge hβlow (by positivity) (Nat.cast_nonneg _)
  have hX0 : 0 ≤ avg (fun S : Slice n r => f S ^ 4) := by
    unfold avg
    exact div_nonneg (sum_nonneg fun S _ => by positivity) (Nat.cast_nonneg _)
  have hmain : c * avg (fun S : Slice n r => f S ^ 4) ≤
      2 ^ N * (16 * Boolean.KindlerSafra.Kab p₀ (1 - p₀) d * A ^ 2) := by
    calc c * avg (fun S : Slice n r => f S ^ 4)
        ≤ (S : ℝ) * β * avg (fun S : Slice n r => f S ^ 4) :=
          mul_le_mul_of_nonneg_right hSβ hX0
      _ ≤ 2 ^ N * cubeMeanP n p G := havg
      _ ≤ _ := mul_le_mul_of_nonneg_left hcube (by positivity)
  have hfinal : avg (fun S : Slice n r => f S ^ 4) ≤
      2 ^ N * (16 * Boolean.KindlerSafra.Kab p₀ (1 - p₀) d * A ^ 2) / c := by
    rw [le_div_iff₀ hc0]; linarith
  refine hfinal.trans (le_of_eq ?_)
  rw [largeConst, hc]
  field_simp
  rw [hN]
  ring

/-- **Low-degree fourth-moment bound on the slice, uniform in the density.** For `0 < p₀ ≤ 1/2`
and `d` there is `K > 0` such that every `u` of degree `≤ d` on a slice with
`p₀ ≤ r/n ≤ 1 - p₀` satisfies `E[u⁴] ≤ K E[u²]²`. -/
theorem slice_fourth_moment_uniform (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 - p₀ →
      ∀ u : Slice n r → ℝ, HasDegreeAtMost d u →
        avg (fun S : Slice n r => u S ^ 4) ≤ K * (avg (fun S : Slice n r => u S ^ 2)) ^ 2 := by
  set N₀ : ℕ := ⌈(16 * ((4 * d + 1 : ℕ) : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1) / p₀⌉₊ with hN₀
  refine ⟨max ((2 : ℝ) ^ N₀) (largeConst p₀ d), lt_max_of_lt_left (by positivity), ?_⟩
  intro n r hrn hn hlo hhi u hu
  have hA0 : 0 ≤ (avg (fun S : Slice n r => u S ^ 2)) ^ 2 := sq_nonneg _
  by_cases hsmall : n < N₀
  · refine (avg_pow_four_le_card_mul u).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hA0
    rw [card_slice]
    calc ((n.choose r : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow n r
      _ ≤ (2 : ℝ) ^ N₀ := by
          push_cast
          exact pow_le_pow_right₀ (by norm_num) hsmall.le
      _ ≤ _ := le_max_left _ _
  · push Not at hsmall
    have hbig : 16 * ((4 * d + 1 : ℕ) : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1 ≤ p₀ * n := by
      have h1 := Nat.le_ceil ((16 * ((4 * d + 1 : ℕ) : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1) / p₀)
      have h2 : (N₀ : ℝ) ≤ n := by exact_mod_cast hsmall
      rw [div_le_iff₀ hp₀] at h1
      nlinarith
    refine (fourth_moment_large hp₀ hp₀h hrn hn hlo hhi hbig u hu).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA0

end

end FourthMoment

end Applications

end

end Invariance.FKMW
