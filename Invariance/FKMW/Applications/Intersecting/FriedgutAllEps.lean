import Invariance.FKMW.Applications.Intersecting.EKRUnique
import Invariance.FKMW.Applications.FourthMoment.Main
import Invariance.FKMW.Applications.Dichotomy

/-!
# Friedgut's stability theorem for `t`-intersecting families, for every deficit `ε`

Theorem 9.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, attributed there
to Friedgut. `tEKR_Friedgut`: for `t ≥ 1`, `λ, ζ > 0` there is `C` such that for all `n, k` with
`t ≤ k`, `λn < k < (1/(t+1) - ζ)n`, every `t`-intersecting `k`-uniform `F` with
`|F| = C(n-t,k-t) - ε C(n,k)` satisfies `|F △ star(S)| / C(n,k) ≤ C ε` for some `t`-star. The
linear dependence on `ε` is stronger than the cited result (`ERRATA.md` E133); it is obtained here
from the additive form `tEKR_Friedgut_additive` by a bootstrap.

## Proof

Let `G = star(S)` be the star of `tEKR_Friedgut_additive`, `μ = |F △ G|/C(n,k)`,
`h = 1_F - 1_G` (values in `{0, ±1}`, `‖h‖² = μ`).  `1_G` has degree `≤ t`, so
`(1_F)^{>t} = h^{>t}` and `‖(1_F)^{>t}‖² = μ - ‖h^{≤t}‖²`.  The level inequality from the uniform
fourth-moment bound (`slice_fourth_moment_uniform` via `pair_low_sq_le`) gives
`‖h^{≤t}‖⁴ ≤ K μ³`, hence `‖h^{≤t}‖² ≤ μ/2` once `μ ≤ 1/(4K)` (`bootstrap_le_two_tail`).
`stability_fourier_all` bounds `‖(1_F)^{>t}‖² ≤ C_s max(k/r, 1) ε` and `k/r ≤ 1/ζ` in the window,
so `μ ≤ 2 C_s max(1/ζ,1) ε`.  The three cases:

* `ε ≥ ε₀`: trivially `μ ≤ 2 ≤ (2/ε₀) ε`;
* `ε < ε₀`, `k ≥ k₀`: `μ ≤ C_a(ε₀ + k^{-1/3}) ≤ 1/(4K)` and the bootstrap applies;
* `k < k₀`: then `n < k₀/λ` is bounded.  `ε C(n,k) = C(n-t,k-t) - |F|` is a non-negative integer
  (exact `t`-EKR, `ekr_bound_unique`); if it is `0`, `F` is a star (uniqueness), otherwise
  `ε ≥ 1/C(n,k) ≥ 2^{-n}` and `μ ≤ 2 ≤ 2·2^{n₀} ε`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

section FriedgutAllEps

variable {n k : ℕ}

/-- The indicator of a `t`-star has degree `≤ t`. -/
lemma hasDegreeAtMost_tStar (hk0 : 0 < k) (hkn : k < n) {t : ℕ} {S : Finset (Fin n)}
    (hS : S.card ≤ t) : HasDegreeAtMost t (famIndicator k (tStar k S)) := by
  classical
  have he : famIndicator k (tStar k S) = indicatorMonomial (m := n) (k := k) S := by
    funext A
    simp only [famIndicator, indicatorMonomial, mem_tStar_iff, A.2, true_and]
  rw [he]
  intro s hs
  exact degreeProj_eq_zero_of_mem_polyFilt_of_gt hk0 hkn _
    (Slice.Fourier.polyFilt_le_of_le n k hS (indicatorMonomial_mem_polyFilt (n := n) (m := k) S)) hs

/-- `lowPart` of a degree-`≤ t` function is the function (`t ≤ k ≤ n - k`). -/
lemma lowPart_eq_self_of_hasDegreeAtMost (hk0 : 0 < k) (hn : 2 * k ≤ n) {t : ℕ} (htk : t ≤ k)
    (g : Slice n k → ℝ) (hg : HasDegreeAtMost t g) : lowPart t g = g := by
  classical
  have hkn : k < n := by omega
  haveI : Nonempty (Slice n k) := ⟨⟨_root_.Slice.baseSet n k, _root_.Slice.Fourier.baseSet_card n k hk0 hkn⟩⟩
  have hmax : maxDeg n k = k := by
    unfold maxDeg; exact Nat.min_eq_left (by omega)
  funext S
  have hsum := congrFun (degreeProj_sum_eq (n := n) (r := k) hk0 hkn g) S
  rw [hmax] at hsum
  rw [← hsum]
  unfold lowPart
  rw [← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ k + 1 by omega)]
  have : ∑ d ∈ Finset.Ico (t + 1) (k + 1), degreeProj d g S = 0 :=
    Finset.sum_eq_zero fun d hd => by
      rw [hg d (by have := (Finset.mem_Ico.mp hd).1; omega)]; rfl
  rw [this, add_zero]

/-- `lowPart` is additive. -/
lemma lowPart_add (t : ℕ) (f g : Slice n k → ℝ) :
    lowPart t (fun S => f S + g S) = fun S => lowPart t f S + lowPart t g S := by
  funext S
  unfold lowPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have := degreeProj_map_add (n := n) (r := k) (d := d) f g
  exact congrFun this S

/-- **Level inequality for `{0, ±1}`-valued functions**: `‖h^{≤t}‖⁴ ≤ K ‖h‖⁶`. -/
lemma low_sq_le_of_trinary (hk0 : 0 < k) (hkn : k < n) {t : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hFM : ∀ u : Slice n k → ℝ, HasDegreeAtMost t u →
      avg (fun S => u S ^ 4) ≤ K * (avg (fun S => u S ^ 2)) ^ 2)
    (h : Slice n k → ℝ) (hh : ∀ S, h S = 0 ∨ h S = 1 ∨ h S = -1) :
    (avg (fun S => lowPart t h S ^ 2)) ^ 2 ≤ K * (avg (fun S => h S ^ 2)) ^ 3 := by
  have hD : ∀ S, (fun S => 2 * h S) S = 0 ∨ (fun S => 2 * h S) S = 2 ∨
      (fun S => 2 * h S) S = -2 := by
    intro S
    rcases hh S with e | e | e <;> simp [e]
  have key := pair_low_sq_le hk0 hkn hK hFM (fun S => 2 * h S) hD
  have hlow : lowPart t (fun S => 2 * h S) = fun S => 2 * lowPart t h S := by
    funext S
    unfold lowPart
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [SpectralUtils.degreeProj_smul]
  rw [hlow] at key
  have e1 : avg (fun S => (2 * lowPart t h S) ^ 2) = 4 * avg (fun S => lowPart t h S ^ 2) := by
    rw [← avg_mul_left]; congr 1; funext S; ring
  have e2 : avg (fun S => (2 * h S) ^ 2) = 4 * avg (fun S => h S ^ 2) := by
    rw [← avg_mul_left]; congr 1; funext S; ring
  rw [e1, e2] at key
  nlinarith [key]

/-- Pythagoras: `‖h^{>t}‖² = ‖h‖² - ‖h^{≤t}‖²`. -/
lemma sliceNormSq_highPart_eq (hk0 : 0 < k) (hkn : k < n) (t : ℕ) (h : Slice n k → ℝ) :
    sliceNormSq (highPart t h) =
      avg (fun S => h S ^ 2) - avg (fun S => lowPart t h S ^ 2) := by
  have hi := lowPart_inner_self hk0 hkn t h
  unfold sliceNormSq highPart
  have e : (fun S => (h S - lowPart t h S) ^ 2) = fun S =>
      (h S ^ 2 - 2 * (lowPart t h S * h S)) + lowPart t h S ^ 2 := by
    funext S; ring
  rw [e, avg_add, avg_sub, avg_mul_left, hi]
  ring

/-- **The bootstrap**: if `μ = |F △ star(S)|/C(n,k) ≤ 1/(4K)` then `μ ≤ 2‖(1_F)^{>t}‖²`. -/
lemma bootstrap_le_two_tail (hk0 : 0 < k) (hn : 2 * k ≤ n) {t : ℕ} (htk : t ≤ k) {K : ℝ}
    (hK : 0 < K)
    (hFM : ∀ u : Slice n k → ℝ, HasDegreeAtMost t u →
      avg (fun S => u S ^ 4) ≤ K * (avg (fun S => u S ^ 2)) ^ 2)
    (F : Finset (Finset (Fin n))) (hF : IsUniform k F) (S : Finset (Fin n)) (hS : S.card = t)
    (hμ : ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) ≤ 1 / (4 * K)) :
    ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) ≤
      2 * sliceNormSq (highPart t (famIndicator k F)) := by
  classical
  have hkn : k < n := by omega
  set g := famIndicator k (tStar k S) with hgdef
  set h : Slice n k → ℝ := fun A => famIndicator k F A - g A with hhdef
  have hgdeg : HasDegreeAtMost t g := hasDegreeAtMost_tStar hk0 hkn hS.le
  have hglow : lowPart t g = g := lowPart_eq_self_of_hasDegreeAtMost hk0 hn htk g hgdeg
  -- the tail of `1_F` is the tail of `h`
  have hhigh : highPart t (famIndicator k F) = highPart t h := by
    have hfg : famIndicator k F = fun A => h A + g A := by
      funext A; simp only [hhdef]; ring
    funext A
    unfold highPart
    rw [hfg, lowPart_add, hglow]
    ring
  -- `h` is `{0, ±1}`-valued with `h² = 1_{F △ G}`
  have hsq : ∀ A, h A ^ 2 = famIndicator k (symmDiff F (tStar k S)) A := by
    intro A
    simp only [hhdef, hgdef, famIndicator, Finset.mem_symmDiff]
    by_cases h1 : A.1 ∈ F <;> by_cases h2 : A.1 ∈ tStar k S <;> simp [h1, h2]
  have hval : ∀ A, h A = 0 ∨ h A = 1 ∨ h A = -1 := by
    intro A
    simp only [hhdef, hgdef, famIndicator]
    by_cases h1 : A.1 ∈ F <;> by_cases h2 : A.1 ∈ tStar k S <;> simp [h1, h2]
  have hunif : IsUniform k (symmDiff F (tStar k S)) := by
    intro A hA
    rcases Finset.mem_symmDiff.mp hA with h | h
    · exact hF A h.1
    · exact ((mem_tStar_iff).mp h.1).1
  have hμeq : avg (fun A => h A ^ 2) =
      ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) := by
    rw [← avg_famIndicator _ hunif]
    congr 1; funext A; exact hsq A
  set μ := ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) with hμdef
  set X := avg (fun A => lowPart t h A ^ 2) with hXdef
  have hX0 : 0 ≤ X := by
    unfold X avg; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hμ0 : 0 ≤ μ := by positivity
  have hlev := low_sq_le_of_trinary hk0 hkn hK.le hFM h hval
  rw [hμeq] at hlev
  have hpy := sliceNormSq_highPart_eq hk0 hkn t h
  rw [hμeq] at hpy
  rw [hhigh, hpy]
  -- `X ≤ μ/2`
  have hX : X ≤ μ / 2 := by
    have h1 : K * μ ^ 3 ≤ μ ^ 2 / 4 := by
      have : K * μ ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hμ hK.le
        rwa [show K * (1 / (4 * K)) = 1 / 4 by field_simp] at this
      nlinarith [sq_nonneg μ]
    by_contra hc
    push Not at hc
    nlinarith
  linarith

/-- `k^{-1/3} ≤ x` when `1 ≤ k x³`, `x > 0`. -/
lemma rpow_neg_third_le' {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (h : 1 ≤ k * x ^ 3) :
    k ^ (-(1 / 3 : ℝ)) ≤ x := by
  have hu : 0 < k ^ (1 / 3 : ℝ) := by positivity
  have hu3 : (k ^ (1 / 3 : ℝ)) ^ 3 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num
  rw [Real.rpow_neg hk.le, inv_eq_one_div, div_le_iff₀ hu]
  by_contra hlt
  rw [not_le] at hlt
  have := pow_lt_one₀ (by positivity) hlt (n := 3) (by norm_num)
  rw [mul_pow, hu3] at this
  linarith

/-- In the window `k < (1/(t+1) - ζ) n`: `k / (n - (t+1)(k-t+1)) ≤ 1/ζ`. -/
lemma window_ratio_le {t : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (hkn : (k : ℝ) < (1 / (t + 1) - ζ) * n)
    (hkle : k ≤ n) (ht : 1 ≤ t) (htk : t ≤ k) (hk0 : 0 < k) :
    (k : ℝ) / ((n - (t + 1) * (k - t + 1) : ℕ) : ℝ) ≤ 1 / ζ := by
  have hnR : (0 : ℝ) ≤ n := n.cast_nonneg
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkle
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hζn : ζ * k < (n : ℝ) - ((t : ℝ) + 1) * k := by
    have h1 : ((t : ℝ) + 1) * k < ((t : ℝ) + 1) * ((1 / (t + 1) - ζ) * n) :=
      mul_lt_mul_of_pos_left hkn (by positivity)
    have h2 : ((t : ℝ) + 1) * ((1 / (t + 1) - ζ) * n) = n - ((t : ℝ) + 1) * ζ * n := by
      field_simp
    have h3 : ζ * k ≤ ((t : ℝ) + 1) * ζ * n := by
      have : (0 : ℝ) ≤ t := t.cast_nonneg
      have h4 := mul_le_mul_of_nonneg_left hknR hζ.le
      nlinarith [mul_nonneg this (mul_nonneg hζ.le hnR)]
    linarith
  have hle : (t + 1) * (k - t + 1) ≤ (t + 1) * k := Nat.mul_le_mul_left _ (by omega)
  have hle' : (((t + 1) * (k - t + 1) : ℕ) : ℝ) ≤ ((t : ℝ) + 1) * k := by
    have := (Nat.cast_le (α := ℝ)).mpr hle; push_cast at this ⊢; linarith
  have hlt : (t + 1) * (k - t + 1) ≤ n := by
    have : ((t + 1) * (k - t + 1) : ℕ) < n := by
      have : (((t + 1) * (k - t + 1) : ℕ) : ℝ) < n := by
        have : (0 : ℝ) ≤ ζ * k := by positivity
        linarith
      exact_mod_cast this
    omega
  have hrR : (((n - (t + 1) * (k - t + 1) : ℕ)) : ℝ) = n - (((t + 1) * (k - t + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt]
  have hrpos : (0 : ℝ) < ((n - (t + 1) * (k - t + 1) : ℕ) : ℝ) := by
    rw [hrR]; have : (0 : ℝ) ≤ ζ * k := by positivity
    linarith
  rw [div_le_div_iff₀ hrpos hζ, hrR]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 9.2** (Friedgut), for every deficit `ε`: for `t ≥ 1` and `λ, ζ > 0` there is `C > 0`
such that whenever `t ≤ k` and `λn < k < (1/(t+1) - ζ)n`, every `t`-intersecting `k`-uniform
family with `|F| = C(n-t,k-t) - ε C(n,k)` satisfies `|F △ star(S)| / C(n,k) ≤ C ε` for some
`t`-set `S`. -/
theorem tEKR_Friedgut :
    ∀ t : ℕ, 1 ≤ t → ∀ lam ζ : ℝ, 0 < lam → 0 < ζ →
      ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, t ≤ k → lam * n < k → (k : ℝ) < (1 / (t + 1) - ζ) * n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        ∃ S : Finset (Fin n), S.card = t ∧
          ((symmDiff F (tStar k S)).card : ℝ) / (Nat.choose n k : ℝ) ≤ C * ε := by
  intro t ht lam ζ hlam hζ
  classical
  obtain ⟨Ca, hCa, hadd⟩ := tEKR_Friedgut_additive t ht lam ζ hlam hζ
  obtain ⟨Cs, hCs, hstab⟩ := stability_fourier_all t ht
  set p0 : ℝ := min lam (1 / 2) with hp0
  have hp0pos : 0 < p0 := lt_min hlam (by norm_num)
  obtain ⟨K, hK, hFM⟩ :=
    FourthMoment.slice_fourth_moment_uniform p0 hp0pos (min_le_right _ _) t
  set Z : ℝ := max (1 / ζ) 1 with hZ
  have hZ1 : 1 ≤ Z := le_max_right _ _
  set η : ℝ := 1 / (4 * K) with hη
  have hηpos : 0 < η := by positivity
  set ε0 : ℝ := η / (2 * Ca) with hε0
  have hε0pos : 0 < ε0 := by positivity
  set k0 : ℝ := max ((2 * Ca / η) ^ 3) ((t : ℝ) + 1) with hk0
  set n0 : ℕ := ⌈k0 / lam⌉₊ with hn0
  refine ⟨2 / ε0 + 2 * Cs * Z + 2 * 2 ^ n0, by positivity, ?_⟩
  intro n k htk hlk hkn F hF hI ε hε
  -- basic arithmetic of the window
  have hnR : (0 : ℝ) ≤ n := n.cast_nonneg
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hwin : ((t : ℝ) + 1) * k < n := by
    have h1 : ((t : ℝ) + 1) * k < ((t : ℝ) + 1) * ((1 / (t + 1) - ζ) * n) :=
      mul_lt_mul_of_pos_left hkn (by positivity)
    have h2 : ((t : ℝ) + 1) * ((1 / (t + 1) - ζ) * n) = n - ((t : ℝ) + 1) * ζ * n := by
      field_simp
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) hζ.le) hnR]
  have hwinN : (t + 1) * k < n := by exact_mod_cast hwin
  have hn2 : k + k + t ≤ n := by
    have : t + k ≤ t * k + 1 := by
      obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      nlinarith [Nat.zero_le (a * b)]
    nlinarith
  have hr : (t + 1) * (k - t + 1) < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hwinN
  have hk0N : 0 < k := by omega
  have hkle : k ≤ n := by omega
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkle
  have hnpos : (0 : ℝ) < n := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkle
    linarith
  obtain ⟨hbound, huniq⟩ := ekr_bound_unique ht htk hn2 hr F hF hI
  have hεN : ε * n.choose k = ((n - t).choose (k - t) : ℝ) - F.card := by linarith
  have hε0' : 0 ≤ ε := by
    have : (F.card : ℝ) ≤ (n - t).choose (k - t) := by exact_mod_cast hbound
    have h2 : 0 ≤ ε * n.choose k := by linarith
    exact nonneg_of_mul_nonneg_left h2 hN
  -- any `t`-set
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := t) (by simp; omega)
  have htwo : ∀ S : Finset (Fin n),
      ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) ≤ 2 := by
    intro S; rw [div_le_iff₀ hN]; exact card_symmDiff_tStar_le_two hF S
  have hA0 : 0 ≤ 2 * Cs * Z := by positivity
  have hB0 : 0 ≤ (2 : ℝ) * 2 ^ n0 := by positivity
  have hE0 : 0 ≤ 2 / ε0 := by positivity
  rcases le_or_gt ε0 ε with hbig | hsmall
  · -- large deficit
    refine ⟨S0, hS0, (htwo S0).trans ?_⟩
    have : 2 ≤ 2 / ε0 * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε0pos]; linarith
    nlinarith [mul_nonneg hA0 hε0', mul_nonneg hB0 hε0']
  rcases le_or_gt k0 (k : ℝ) with hkbig | hksmall
  · -- large `k`: the bootstrap
    obtain ⟨S, hS, hμadd⟩ := hadd htk hlk hkn F hF hI ε hε
    refine ⟨S, hS, ?_⟩
    have hk3 : k ^ (-(1 / 3 : ℝ)) ≤ η / (2 * Ca) := by
      refine rpow_neg_third_le' hkpos (by positivity) ?_
      have h1 : (2 * Ca / η) ^ 3 ≤ k := le_trans (le_max_left _ _) hkbig
      have h2 : (2 * Ca / η) ^ 3 * (η / (2 * Ca)) ^ 3 = 1 := by
        rw [← mul_pow]; field_simp
      have h3 : 0 ≤ (η / (2 * Ca)) ^ 3 := by positivity
      nlinarith
    have hμη : ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) ≤ 1 / (4 * K) := by
      refine hμadd.trans ?_
      rw [max_eq_left hε0']
      have : Ca * (ε + (k : ℝ) ^ (-(1 / 3 : ℝ))) ≤ Ca * (ε0 + η / (2 * Ca)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCa.le
      refine this.trans (le_of_eq ?_)
      rw [hε0, hη]; field_simp; ring
    have hn2k : 2 * k ≤ n := by omega
    have hpk : p0 ≤ (k : ℝ) / n := by
      rw [le_div_iff₀ (by linarith)]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR) hlk.le
    have hpk' : (k : ℝ) / n ≤ 1 - p0 := by
      have : (k : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        have : (2 * k : ℝ) ≤ n := by exact_mod_cast hn2k
        linarith
      have : p0 ≤ 1 / 2 := min_le_right _ _
      linarith
    have hboot := bootstrap_le_two_tail hk0N hn2k htk hK
      (fun u hu => hFM (n := n) (r := k) hkle (by omega) hpk hpk' u hu) F hF S hS hμη
    -- the stability bound
    have hkt1 : t + 1 ≤ k := by
      have : (t : ℝ) + 1 ≤ k := le_trans (le_max_right _ _) hkbig
      exact_mod_cast this
    set r := n - (t + 1) * (k - t + 1) with hrdef
    have hst := hstab (k := k) (n := n) (r := r) hkt1 (by omega) (by omega) F hF hI
    rw [avg_famIndicator F hF] at hst
    have hdef : ((n - t).choose (k - t) : ℝ) / n.choose k - (F.card : ℝ) / n.choose k = ε := by
      rw [← sub_div, ← hεN]; field_simp
    rw [hdef] at hst
    have hkr : max ((k : ℝ) / r) 1 ≤ Z :=
      max_le ((window_ratio_le hζ hkn hkle ht htk hk0N).trans (le_max_left _ _)) (le_max_right _ _)
    have htail : sliceNormSq (highPart t (famIndicator k F)) ≤ Cs * Z * ε := by
      refine hst.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkr hCs.le) hε0'
    have : ((symmDiff F (tStar k S)).card : ℝ) / (n.choose k : ℝ) ≤ 2 * Cs * Z * ε := by
      nlinarith
    nlinarith [mul_nonneg hE0 hε0', mul_nonneg hB0 hε0']
  · -- small `k`: bounded `n`, integrality of the deficit and uniqueness
    have hnn0 : n ≤ n0 := by
      have h1 : (n : ℝ) < k0 / lam := by
        rw [lt_div_iff₀ hlam]; linarith
      have h2 : (n : ℝ) ≤ n0 := le_trans h1.le (Nat.le_ceil _)
      exact_mod_cast h2
    rcases Nat.eq_or_lt_of_le hbound with heq | hlt
    · obtain ⟨S, hS, hFS⟩ := huniq heq
      refine ⟨S, hS, ?_⟩
      rw [← hFS, symmDiff_self]
      simp only [Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · refine ⟨S0, hS0, (htwo S0).trans ?_⟩
      have h1 : (1 : ℝ) ≤ ε * n.choose k := by
        rw [hεN]
        have : F.card + 1 ≤ (n - t).choose (k - t) := hlt
        have : ((F.card : ℕ) : ℝ) + 1 ≤ ((n - t).choose (k - t) : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (n.choose k : ℝ) ≤ 2 ^ n0 := by
        have := Nat.choose_le_two_pow n k
        have h3 : 2 ^ n ≤ 2 ^ n0 := Nat.pow_le_pow_right (by norm_num) hnn0
        exact_mod_cast this.trans h3
      have h3 : 2 ≤ 2 * 2 ^ n0 * ε := by nlinarith
      nlinarith [mul_nonneg hE0 hε0', mul_nonneg hA0 hε0']

end FriedgutAllEps

end

end Applications

end

end Invariance.FKMW
