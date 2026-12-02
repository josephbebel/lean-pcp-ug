import Games.FeigeKilian.McKayWormald.P1.PaperBracket
import Games.FeigeKilian.McKayWormald.P1.ActualForwardUpper
import Games.FeigeKilian.McKayWormald.P1.ForwardUpperBound
import Games.FeigeKilian.McKayWormald.Reverse.PaperScaleLowerEndpoint
import Games.FeigeKilian.McKayWormald.Reverse.Y234UpperEndpoint

/-!
# McKay--Wormald: paper-scale bounds on the adjacent-class ratio

The outer sum over the double-link count `delta` in Lemma 5.1 of McKay--Wormald needs the signed
correction in the ratio `|C_i| / |C_i'|` of Lemma 4.4, where `i` is a class with no loops, no
triple links and `delta` double links, and `i'` is the class with one double link fewer.  This
file proves two-sided bounds on this ratio at the paper's scale.

* The lower bound divides the reverse numerator `M₂² - E(n, d, delta)`
  (`mckayWormaldDSwitching_reversePaperScaleNumerator`, with `M₂ = nd(d-1)`) by an explicit upper
  bound `mckayWormaldDSwitching_actualForwardUpperEndpoint` on the average number of forward
  `d`-switchings:
  `mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_paperScale_of_forwardAverageUpperBound`.
* The upper bound is
  `|C_i| / |C_i'| ≤ M₂² / (4 delta M²) · (1 + α - β + 10¹⁴ (d² + delta) / M₂)`, with
  `M = nd`, `M₃ = nd(d-1)(d-2)`, `α = 4 M₃ / M² + 8 delta / M` and
  `β = M₃² / (M M₂²) + 2 M₂² / M³ + 16 delta M₃ / M₂²`:
  `mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_paperScale_normalized`.

Both hold eventually in `n` for degrees `4 ≤ d(n)`, `n d(n)` even and `d(n) = o(√n)`, and for every
`0 < delta ≤ N₂`.  The middle of the file is the elementary real arithmetic comparing the error
terms with the common scale `(d² + delta) / M₂`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The numerator `M₂² - E(n, d, delta)` of the reverse paper-scale endpoint, where `M₂ = nd(d-1)`
and `E` is the bad-choice estimate `mckayWormaldDSwitching_reversePaperScaleBadError`.  It is a
lower bound for the average number of reverse `d`-switchings into a class with `delta` double
links (`mckayWormaldDSwitching_reversePaperScaleAverage_lower`). -/
def mckayWormaldDSwitching_reversePaperScaleNumerator
    (n d delta : ℕ) : ℝ :=
  (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
    mckayWormaldDSwitching_reversePaperScaleBadError n d delta

/-- An explicit upper bound on the average number of forward `d`-switchings out of a class with no
loops, no triple links and `delta ≤ N2` double links.  It consists of the leading term
`4 delta (nd - 4 delta)²`, the signed covariance correction from the inclusion--exclusion over the
four forward cases, and the two pairwise correction terms of size `delta d⁴`. -/
def mckayWormaldDSwitching_actualForwardUpperEndpoint
    (n d N2 delta : ℕ) : ℝ :=
  4 * (delta : ℝ) * (((n * d - 4 * delta : ℕ) : ℝ) ^ 2) -
    16 * (delta : ℝ) * (((n * d - 4 * delta : ℕ) : ℝ) ^ 2) *
      (((2 * (delta : ℝ) * ((d : ℝ) - 2) *
          ((d : ℝ) * (((n * d - 4 * delta : ℕ) : ℝ)) -
            4 * (delta : ℝ) * ((d : ℝ) - 2))) /
            (2 * (delta : ℝ) * (((n * d - 4 * delta : ℕ) : ℝ) ^ 2) ) -
        (3072 * (delta : ℝ) / (n : ℝ) ^ 2 +
          104 * (d : ℝ) / (n : ℝ) ^ 2)) *
      (1 - 160 * (((d ^ 2 : ℕ) : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ))) +
    64 * (delta : ℝ) * (d : ℝ) ^ 4 *
      (1 + ((960 * (N2 + d + 2) : ℕ) : ℝ) / (n : ℝ)) +
    16 * (delta : ℝ) * (d : ℝ) ^ 4

/-- The forward upper endpoint at the paper scale: with `M = nd`, `X = (d-1)(d-2)` and
`T = X / M`, it is at most `4 delta M² (1 - (4T + 8 delta / M))` plus explicit lower-order terms.
The covariance term keeps its sign; replacing it by its leading correction would lose the
cancellation used in the adjacent-class ratio. -/
theorem mckayWormaldDSwitching_actualForwardUpperEndpoint_le_paperScale
    {n d N2 delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2) (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hpar : 2 ∣ n * d) :
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta ≤
      let N : ℝ := n
      let D : ℝ := d
      let K : ℝ := delta
      let Q : ℝ := (N2 + d + 2 : ℕ)
      let M : ℝ := N * D
      let X : ℝ := (D - 1) * (D - 2)
      let T : ℝ := X / M
      4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
        64 * K^3 + 128 * K^2 * X +
        16 * K * M^2 *
          ((3072 * K / N^2 + 104 * D / N^2) + T * (320 * D / N)) +
        64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4 := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let Q : ℝ := (N2 + d + 2 : ℕ)
  let M : ℝ := N * D
  let s : ℝ := M - 4 * K
  let X : ℝ := (D - 1) * (D - 2)
  let T : ℝ := X / M
  let A : ℝ := (D - 2) * (D * s - 4 * K * (D - 2)) / s^2
  let e : ℝ := 3072 * K / N^2 + 104 * D / N^2
  let B : ℝ := 320 * D / N
  let core : ℝ := 4 * K * s^2 - 16 * K * s^2 * (A - e) * (1 - B)
  have hresNat : 4 * delta ≤ n * d := by
    have h4 : 4 * delta ≤ n := by omega
    have hnd : n ≤ n * d := by
      have h := Nat.mul_le_mul_left n (show 1 ≤ d by omega)
      simpa using h
    omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hhalf :
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        ((n * d : ℕ) : ℝ) / 2 := by
    rw [hsum, Nat.cast_div_charZero hpar]
    norm_num
  have hsub :
      (((n * d - 4 * delta : ℕ) : ℝ)) =
        (n : ℝ) * (d : ℝ) - 4 * (delta : ℝ) := by
    rw [Nat.cast_sub hresNat]
    norm_num [Nat.cast_mul]
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hD : 0 < D := by linarith
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hdelta
  have hKQ : K ≤ Q := by
    dsimp [K, Q]
    exact_mod_cast (show delta ≤ N2 + d + 2 by omega)
  have hDQ : D ≤ Q := by
    dsimp [D, Q]
    exact_mod_cast (show d ≤ N2 + d + 2 by omega)
  have hscaleR : 10240 * Q ≤ N := by
    dsimp [N, Q]
    exact_mod_cast hscale
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hK_N : 10240 * K ≤ N := by nlinarith
  have hD_N : 10240 * D ≤ N := by nlinarith
  have h16 : 16 * K ≤ M := by
    have hmul := mul_le_mul_of_nonneg_right hK_N (le_of_lt hD)
    have h4K : 4 * K ≤ D * K := by
      have := mul_le_mul_of_nonneg_left hD4 (le_of_lt hK)
      nlinarith
    have hlower : 16 * K ≤ 10240 * K * D := by
      nlinarith [h4K]
    dsimp [M]
    nlinarith [hmul, hlower]
  have hs0 : 0 ≤ s := by
    dsimp [s]
    nlinarith
  have hsM : s ≤ M := by
    dsimp [s]
    nlinarith
  have hs : 0 < s := by
    dsimp [s]
    nlinarith
  have hKD : K * (D - 1) ≤ M := by
    have hK_N' : K ≤ N := by nlinarith
    have h1 : K * (D - 1) ≤ N * (D - 1) :=
      mul_le_mul_of_nonneg_right hK_N' (by linarith)
    have h2 : N * (D - 1) ≤ N * D :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN)
    dsimp [M]
    linarith
  have hAK : 16 * K^2 * (D - 1) ≤ M^2 := by
    have hDm1 : 0 ≤ D - 1 := by linarith
    have hprod :=
      mul_le_mul h16 hKD (mul_nonneg (le_of_lt hK) hDm1) (le_of_lt hM)
    calc
      16 * K^2 * (D - 1) = (16 * K) * (K * (D - 1)) := by ring
      _ ≤ M * M := hprod
      _ = M^2 := by ring
  have hTM : T * M = X := by
    dsimp [T]
    field_simp [ne_of_gt hM]
  have hT0 : 0 ≤ T := by
    have hX : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by linarith) (by linarith)
    dsimp [T]
    exact div_nonneg hX (le_of_lt hM)
  have hAT : T ≤ A := by
    have hident :
        A - T =
          (D - 2) * (M^2 - 16 * K^2 * (D - 1)) / (M * s^2) := by
      dsimp [A, T]
      field_simp [ne_of_gt hM, ne_of_gt hs]
      ring
    have hdiff : 0 ≤ M^2 - 16 * K^2 * (D - 1) := by linarith
    have hnum : 0 ≤ (D - 2) * (M^2 - 16 * K^2 * (D - 1)) :=
      mul_nonneg (by linarith) hdiff
    have hden : 0 < M * s^2 := by positivity
    have hnonneg : 0 ≤ A - T := by
      rw [hident]
      exact div_nonneg hnum (le_of_lt hden)
    linarith
  have he0 : 0 ≤ e := by
    dsimp [e]
    exact add_nonneg
      (div_nonneg (by positivity) (sq_nonneg N))
      (div_nonneg (by positivity) (sq_nonneg N))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (by linarith) (le_of_lt hN)
  have hB1 : B ≤ 1 := by
    dsimp [B]
    apply (div_le_iff₀ hN).2
    nlinarith
  have hswitch : T - e - T * B ≤ (A - e) * (1 - B) := by
    have hleft : 0 ≤ (A - T) * (1 - B) := by
      exact mul_nonneg (sub_nonneg.mpr hAT) (by linarith)
    have hright : 0 ≤ e * B := mul_nonneg he0 hB0
    nlinarith
  have hmul_switch :
      16 * K * s^2 * (T - e - T * B) ≤
        16 * K * s^2 * ((A - e) * (1 - B)) := by
    exact mul_le_mul_of_nonneg_left hswitch (by positivity)
  have hcore : core ≤
      4 * K * s^2 - 16 * K * s^2 * T +
        16 * K * s^2 * (e + T * B) := by
    dsimp [core]
    linarith
  have hsq : s^2 ≤ M^2 := by
    have hsqdiff : 0 ≤ M^2 - s^2 := by
      calc
        0 ≤ (M - s) * (M + s) :=
          mul_nonneg (sub_nonneg.mpr hsM)
            (add_nonneg (le_of_lt hM) hs0)
        _ = M^2 - s^2 := by ring
    exact sub_nonneg.mp hsqdiff
  have hcoeff : 0 ≤ 16 * K * (e + T * B) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK))
      (add_nonneg he0 (mul_nonneg hT0 hB0))
  have hmul_sq :
      16 * K * s^2 * (e + T * B) ≤
        16 * K * M^2 * (e + T * B) := by
    calc
      16 * K * s^2 * (e + T * B) =
          s^2 * (16 * K * (e + T * B)) := by ring
      _ ≤ M^2 * (16 * K * (e + T * B)) :=
        mul_le_mul_of_nonneg_right hsq hcoeff
      _ = 16 * K * M^2 * (e + T * B) := by ring
  have hbase :
      4 * K * s^2 - 16 * K * s^2 * T ≤
        4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X := by
    have hM0 : M ≠ 0 := by
      dsimp [M]
      exact mul_ne_zero hN0 hD0
    have hid :
        (4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
            64 * K^3 + 128 * K^2 * X) -
          (4 * K * s^2 - 16 * K * s^2 * T) =
          256 * K^3 * T := by
      rw [show s = M - 4 * K by rfl]
      clear_value M
      clear_value T
      clear_value X
      rw [← hTM]
      field_simp [hM0]
      ring
    have hK3 : 0 ≤ K^3 := mul_nonneg (sq_nonneg K) (le_of_lt hK)
    have hnonneg : 0 ≤ 256 * K^3 * T :=
      mul_nonneg (mul_nonneg (by norm_num) hK3) hT0
    linarith
  have hmiddle :
      core ≤ (4 * K * s^2 - 16 * K * s^2 * T) +
        16 * K * M^2 * (e + T * B) := by
    calc
      core ≤ 4 * K * s^2 - 16 * K * s^2 * T +
          16 * K * s^2 * (e + T * B) := hcore
      _ ≤ (4 * K * s^2 - 16 * K * s^2 * T) +
          16 * K * M^2 * (e + T * B) := by linarith
  have hcoreFinal :
      core ≤ 4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X +
          16 * K * M^2 * (e + T * B) := by
    calc
      core ≤ (4 * K * s^2 - 16 * K * s^2 * T) +
          16 * K * M^2 * (e + T * B) := hmiddle
      _ ≤ (4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
            64 * K^3 + 128 * K^2 * X) +
          16 * K * M^2 * (e + T * B) := by
            have h := add_le_add_right hbase
              (16 * K * M^2 * (e + T * B))
            linarith
  have hEq :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta =
        core + 64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4 := by
    have hdeltaR : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdelta
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdR : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 0 < d by omega)
    have hresR : (0 : ℝ) < (n : ℝ) * (d : ℝ) - 4 * (delta : ℝ) := by
      rw [← hsub]
      exact_mod_cast (Nat.sub_pos_of_lt (by
        have h4 : 4 * delta ≤ n := by omega
        have hnd : n < n * d := by
          have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hn
          simpa using h
        omega))
    dsimp [N, D, K, Q, M, s, A, e, B, core]
    simp only [mckayWormaldDSwitching_actualForwardUpperEndpoint, hsub, hhalf,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [ne_of_gt hdeltaR, ne_of_gt hnR, ne_of_gt hdR, ne_of_gt hresR]
    ring_nf
  rw [hEq]
  change core + 64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4 ≤
    4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
      64 * K^3 + 128 * K^2 * X +
      16 * K * M^2 * (e + T * B) +
      64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4
  have h := add_le_add_right hcoreFinal
    (64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4)
  linarith

/-- The forward upper endpoint divided by its leading factor `4 delta M²` exceeds
`1 - (4T + 8 delta / M)` by at most an explicit sum of lower-order terms. -/
theorem mckayWormaldDSwitching_actualForwardUpperEndpoint_normalized_remainder_le
    {n d N2 delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2) (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hpar : 2 ∣ n * d) :
    let N : ℝ := n
    let D : ℝ := d
    let K : ℝ := delta
    let Q : ℝ := (N2 + d + 2 : ℕ)
    let M : ℝ := N * D
    let X : ℝ := (D - 1) * (D - 2)
    let T : ℝ := X / M
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M^2) - (1 - (4 * T + 8 * K / M)) ≤
      16 * K^2 / M^2 +
        32 * K * X / M^2 +
        4 * (3072 * K / N^2 + 104 * D / N^2 + T * (320 * D / N)) +
        16 * D^4 / M^2 * (1 + 960 * Q / N) +
        4 * D^4 / M^2 := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let Q : ℝ := (N2 + d + 2 : ℕ)
  let M : ℝ := N * D
  let X : ℝ := (D - 1) * (D - 2)
  let T : ℝ := X / M
  have hendpoint :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta ≤
        4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X +
          16 * K * M^2 *
            ((3072 * K / N^2 + 104 * D / N^2) + T * (320 * D / N)) +
          64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4 := by
    simpa [N, D, K, Q, M, X, T] using
      (mckayWormaldDSwitching_actualForwardUpperEndpoint_le_paperScale
        hn hd hdelta hdeltaN2 hscale hpar)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hdelta
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hlead : 0 < 4 * K * M^2 := by positivity
  have hnorm :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M^2) ≤
        (4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X +
          16 * K * M^2 *
            ((3072 * K / N^2 + 104 * D / N^2) + T * (320 * D / N)) +
          64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4) /
          (4 * K * M^2) := by
    exact (div_le_div_iff_of_pos_right hlead).2 hendpoint
  have hquotient :
      (4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X +
          16 * K * M^2 *
            ((3072 * K / N^2 + 104 * D / N^2) + T * (320 * D / N)) +
          64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4) /
          (4 * K * M^2) -
        (1 - (4 * T + 8 * K / M)) =
      16 * K^2 / M^2 +
        32 * K * X / M^2 +
        4 * (3072 * K / N^2 + 104 * D / N^2 + T * (320 * D / N)) +
        16 * D^4 / M^2 * (1 + 960 * Q / N) +
        4 * D^4 / M^2 := by
    clear_value M
    clear_value T
    clear_value N
    clear_value K
    field_simp [ne_of_gt hM, ne_of_gt hN, ne_of_gt hK]
    ring
  change
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M^2) - (1 - (4 * T + 8 * K / M)) ≤
      16 * K^2 / M^2 +
        32 * K * X / M^2 +
        4 * (3072 * K / N^2 + 104 * D / N^2 + T * (320 * D / N)) +
        16 * D^4 / M^2 * (1 + 960 * Q / N) +
        4 * D^4 / M^2
  calc
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M^2) - (1 - (4 * T + 8 * K / M)) ≤
        (4 * K * M^2 * (1 - (4 * T + 8 * K / M)) +
          64 * K^3 + 128 * K^2 * X +
          16 * K * M^2 *
            ((3072 * K / N^2 + 104 * D / N^2) + T * (320 * D / N)) +
          64 * K * D^4 * (1 + 960 * Q / N) + 16 * K * D^4) /
          (4 * K * M^2) - (1 - (4 * T + 8 * K / M)) :=
      sub_le_sub_right hnorm _
    _ = _ := hquotient

/-- The bound of `mckayWormaldDSwitching_actualForwardUpperEndpoint_normalized_remainder_le`, with
the correction written as `α = 4 M₃ / M² + 8 delta / M` in terms of the moment
`M₃ = nd(d-1)(d-2)` of Lemma 4.4: the normalized forward remainder `ε_f` satisfies the same
bound. -/
theorem mckayWormaldDSwitching_actualForwardUpperEndpoint_forwardEpsilon_le
    {n d N2 delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2) (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hpar : 2 ∣ n * d) :
    let N : ℝ := n
    let D : ℝ := d
    let K : ℝ := delta
    let Q : ℝ := (N2 + d + 2 : ℕ)
    let M : ℝ := N * D
    let X : ℝ := (D - 1) * (D - 2)
    let T : ℝ := X / M
    let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
    let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
    let epsilon_f : ℝ :=
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M ^ 2) - (1 - alpha)
    epsilon_f ≤
      16 * K ^ 2 / M ^ 2 +
        32 * K * X / M ^ 2 +
        4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 + T * (320 * D / N)) +
        16 * D ^ 4 / M ^ 2 * (1 + 960 * Q / N) +
        4 * D ^ 4 / M ^ 2 := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let Q : ℝ := (N2 + d + 2 : ℕ)
  let M : ℝ := N * D
  let X : ℝ := (D - 1) * (D - 2)
  let T : ℝ := X / M
  let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let epsilon_f : ℝ :=
    mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
        (4 * K * M ^ 2) - (1 - alpha)
  have hnorm0 :=
    mckayWormaldDSwitching_actualForwardUpperEndpoint_normalized_remainder_le
      hn hd hdelta hdeltaN2 hscale hpar
  have hnorm :
      mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
          (4 * K * M ^ 2) - (1 - (4 * T + 8 * K / M)) ≤
        16 * K ^ 2 / M ^ 2 +
          32 * K * X / M ^ 2 +
          4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 + T * (320 * D / N)) +
          16 * D ^ 4 / M ^ 2 * (1 + 960 * Q / N) +
          4 * D ^ 4 / M ^ 2 := by
    simpa [N, D, K, Q, M, X, T] using hnorm0
  have hM : 0 < M := by
    dsimp [M, N, D]
    positivity
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hcast : M3 = M * (D - 1) * (D - 2) := by
    dsimp [M3, M, N, D]
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have halpha : alpha = 4 * T + 8 * K / M := by
    dsimp [alpha, T, X]
    rw [hcast]
    field_simp [hM0]
  dsimp [epsilon_f]
  change mckayWormaldDSwitching_actualForwardUpperEndpoint n d N2 delta /
      (4 * K * M ^ 2) - (1 - alpha) ≤ _
  rw [halpha]
  exact hnorm

/-- The normalized reverse remainder
`ε_r = (M₂² - E(n, d, k)) / M₂² - (1 - β)`, with
`β = M₃² / (M M₂²) + 2 M₂² / M³ + 16 k M₃ / M₂²`, written explicitly as one positive term and two
negative terms in `n, d, k`.  The hypothesis `k ≤ n` is used to cast the natural subtraction in
`E`. -/
theorem mckayWormaldDSwitching_reversePaperScale_epsilon_eq
    {n d k : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hk : 0 < k)
    (hkN : k ≤ n) :
    let M : ℝ := ((n * d : ℕ) : ℝ)
    let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
    let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
    let K : ℝ := k
    let D : ℝ := d
    let beta : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
        16 * K * M3 / M2 ^ 2
    let epsilon_r : ℝ :=
      mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
        M2 ^ 2 - (1 - beta)
    epsilon_r =
      4 * (K - 1) * D ^ 2 / M ^ 2 -
        (17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1)) /
          (M * (D - 1)) -
        2 * (2 * D - 1) / M := by
  let M : ℝ := ((n * d : ℕ) : ℝ)
  let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
  let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
  let K : ℝ := k
  let D : ℝ := d
  let beta : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
  let epsilon_r : ℝ :=
    mckayWormaldDSwitching_reversePaperScaleNumerator n d k / M2 ^ 2 -
      (1 - beta)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hdm1 : 0 < d - 1 := by omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hn (by omega : 0 < d)) hdm1
  have hM3 : 0 < M3 := by
    dsimp [M3]
    have hdm2 : 0 < d - 2 := by omega
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos hn (by omega : 0 < d))
        (by omega : 0 < d - 1)) hdm2
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hk
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hD1 : 0 < D - 1 := by
    have hDone : (1 : ℝ) < D := by
      dsimp [D]
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hM20 : M2 ≠ 0 := ne_of_gt hM2
  have hD10 : D - 1 ≠ 0 := ne_of_gt hD1
  have hRnat :
      d * (d - 1) * (2 * (k - 1)) ≤ n * d * (d - 1) * d := by
    have hsmall : 2 * (k - 1) ≤ 2 * n := by omega
    have h2 : 2 * n ≤ n * d := by
      calc
        2 * n = n * 2 := by omega
        _ ≤ n * d := Nat.mul_le_mul_left n (by omega)
    have hsmall' : 2 * (k - 1) ≤ n * d := hsmall.trans h2
    have h := Nat.mul_le_mul_left (d * (d - 1)) hsmall'
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have herror :
      mckayWormaldDSwitching_reversePaperScaleBadError n d k =
        M2 * (3 * D ^ 3 + 10 * D ^ 2 + 7 * D + 4 +
          16 * (K - 1) * (D - 1)) -
          4 * (K - 1) * (D * (D - 1)) ^ 2 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdR : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 0 < d by omega)
    have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by
      have hd1 : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      linarith
    dsimp [mckayWormaldDSwitching_reversePaperScaleBadError, M2, K, D]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hRnat, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_sub (by omega : 1 ≤ k)]
    field_simp [ne_of_gt hnR, ne_of_gt hdR, ne_of_gt hd1R]
    ring
  have hcast : M2 = M * (D - 1) := by
    dsimp [M2, M, D]
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hcast3 : M3 = M * (D - 1) * (D - 2) := by
    dsimp [M3, M, D]
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hM2sq :
      (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) = M2 ^ 2 := by
    dsimp [M2]
    norm_num [Nat.cast_pow]
  dsimp [epsilon_r]
  change
    ((((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
        mckayWormaldDSwitching_reversePaperScaleBadError n d k) /
        M2 ^ 2 - (1 - beta) = _
  dsimp [beta]
  rw [hM2sq, herror, hcast3, hcast]
  dsimp [M, K, D]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  field_simp [ne_of_gt hnR, ne_of_gt hd1R]
  ring

/-- The normalized reverse remainder is bounded below at the paper error scale:
`ε_r ≥ -36 (d² + k) / M₂`. -/
theorem mckayWormaldDSwitching_reversePaperScale_epsilon_ge
    {n d k : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hk : 0 < k)
    (hkN : k ≤ n) :
    let M : ℝ := ((n * d : ℕ) : ℝ)
    let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
    let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
    let K : ℝ := k
    let D : ℝ := d
    let beta : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
        16 * K * M3 / M2 ^ 2
    let epsilon_r : ℝ :=
      mckayWormaldDSwitching_reversePaperScaleNumerator n d k /
          M2 ^ 2 - (1 - beta)
    epsilon_r ≥ (-36 : ℝ) * (D ^ 2 + K) / M2 := by
  dsimp only
  let M : ℝ := ((n * d : ℕ) : ℝ)
  let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
  let M3 : ℝ := ((n * d * (d - 1) * (d - 2) : ℕ) : ℝ)
  let K : ℝ := k
  let D : ℝ := d
  let beta : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
  let epsilon_r : ℝ :=
    mckayWormaldDSwitching_reversePaperScaleNumerator n d k / M2 ^ 2 -
      (1 - beta)
  change epsilon_r ≥ (-36 : ℝ) * (D ^ 2 + K) / M2
  have heq :
      epsilon_r =
        4 * (K - 1) * D ^ 2 / M ^ 2 -
          (17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1)) /
            (M * (D - 1)) -
          2 * (2 * D - 1) / M := by
    simpa [M, M2, M3, K, D, beta, epsilon_r] using
      (mckayWormaldDSwitching_reversePaperScale_epsilon_eq
        (n := n) (d := d) (k := k) hn hd hk hkN)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hdm1 : 0 < d - 1 := by omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hn (by omega : 0 < d)) hdm1
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hD1 : 0 < D - 1 := by
    have hDone : (1 : ℝ) < D := by
      dsimp [D]
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hk
  have hK1 : 0 ≤ K - 1 := by
    have hk1 : 1 ≤ k := by omega
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk1
    change (1 : ℝ) ≤ K at hk1R
    linarith
  have hcast : M2 = M * (D - 1) := by
    dsimp [M2, M, D]
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hA :
      17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1) ≤
        24 * (D ^ 2 + K) := by
    nlinarith [sq_nonneg D]
  have hAdiv :
      (17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1)) /
          (M * (D - 1)) ≤ 24 * (D ^ 2 + K) / M2 := by
    rw [hcast]
    exact (div_le_div_iff_of_pos_right (mul_pos hM hD1)).2 hA
  have hBrewrite :
      2 * (2 * D - 1) / M =
        (2 * (2 * D - 1) * (D - 1)) / (M * (D - 1)) := by
    field_simp [ne_of_gt hM, ne_of_gt hD1]
  have hBdiv :
      2 * (2 * D - 1) / M ≤ 4 * (D ^ 2 + K) / M2 := by
    rw [hBrewrite, hcast]
    apply (div_le_div_iff_of_pos_right (mul_pos hM hD1)).2
    nlinarith [sq_nonneg D]
  have hSdiv : 0 ≤ (D ^ 2 + K) / M2 := by
    positivity
  have hPdiv : 0 ≤ 4 * (K - 1) * D ^ 2 / M ^ 2 := by
    apply div_nonneg
    · positivity
    · positivity
  rw [heq]
  calc
    (-36 : ℝ) * (D ^ 2 + K) / M2 =
        -36 * ((D ^ 2 + K) / M2) := by ring
    _ ≤ -28 * ((D ^ 2 + K) / M2) := by
      nlinarith [hSdiv]
    _ = 0 - 24 * (D ^ 2 + K) / M2 - 4 * (D ^ 2 + K) / M2 := by ring
    _ ≤ 0 -
        (17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1)) /
          (M * (D - 1)) -
        2 * (2 * D - 1) / M := by
      linarith [hAdiv, hBdiv]
    _ ≤ 4 * (K - 1) * D ^ 2 / M ^ 2 -
        (17 * D ^ 2 - 17 * D + 40 + 16 * (K - 1)) /
          (M * (D - 1)) -
        2 * (2 * D - 1) / M := by
      linarith [hPdiv]

/-- If the averaged lower bound on the number of forward `d`-switchings out of class `i` is
positive, then the total number of forward switchings out of the class is positive. -/
theorem mckayWormaldDSwitching_forwardClassAggregate_pos_of_cleanAveragedForwardEndpoint_pos
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  have hforward_le :=
    mckayWormaldDSwitching_cleanForwardValidLabelAggregate_ge_averaged
      i hloop htriple
  have hforward_lower :
      mckayWormaldDSwitching_cleanAveragedForwardEndpoint i ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
    simpa only [mckayWormaldDSwitching_cleanAveragedForwardEndpoint] using
      hforward_le
  exact lt_of_lt_of_le hA hforward_lower

/-- For degrees `4 ≤ d(n)`, `n d(n)` even and `d(n) = o(√n)`, eventually in `n` every class with no
loops, no triple links and `0 < delta ≤ N₂` double links has a positive number of forward
`d`-switchings. -/
theorem mckayWormaldSelectors_eventually_forwardClassAggregate_pos_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        0 < ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card {x : mckayWormaldDSwitchingLabel n (d n) //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x} := by
  have hforwardEvent :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hforwardEvent] with n hforwardEvent
  intro i hi hpos hiell hit
  exact
    mckayWormaldDSwitching_forwardClassAggregate_pos_of_cleanAveragedForwardEndpoint_pos
      i hiell hit (hforwardEvent i hi hpos hiell hit)

/-- The reverse numerator `M₂² - E(n, d, delta)` is at most the average number of reverse
`d`-switchings over the predecessor class `i'` (one double link fewer than `i`). -/
theorem mckayWormaldDSwitching_reversePaperScaleAverage_lower
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hn : 0 < n)
    (hd : 3 ≤ d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    mckayWormaldDSwitching_reversePaperScaleNumerator n d i.2.1.1 ≤
      (((∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i),
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ)) := by
  have hreverse :=
    mckayWormaldDSwitching_reverseAverage_count_bracket_paperScale
      i hn hd hloop htriple
  have hreverse0 :
      (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1 ≤
        ((∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) := by
    exact hreverse.1
  apply (le_div_iff₀ (by exact_mod_cast hpred)).2
  calc
    (((((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
        mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1) *
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)) =
        (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
        (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1 := by
            ring
    _ ≤ _ := hreverse0

/-- Lower bound on the adjacent-class ratio: if `U` bounds the average number of forward
`d`-switchings out of class `i` from above, then `(M₂² - E) / U ≤ |C_i| / |C_i'|`.  This follows
from the exact forward/reverse incidence identity and the reverse average bound. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_paperScale_of_forwardAverageUpperBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hscale : 10240 * (i.2.1.1 + d + 2) ≤ n)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x})
    (U : ℝ)
    (hupper :
      (((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤ U) :
    (mckayWormaldDSwitching_reversePaperScaleNumerator n d i.2.1.1 / U) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hreverse :=
    mckayWormaldDSwitching_reversePaperScaleAverage_lower
      i hn (by omega) hloop htriple hpred
  have hbad :=
    mckayWormaldDSwitching_reversePaperScaleBadError_le_m2_sq_of_budget
      hd hi hscale
  have hL :
      0 ≤ mckayWormaldDSwitching_reversePaperScaleNumerator n d i.2.1.1 := by
    change 0 ≤ (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
      mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1
    apply sub_nonneg.mpr
    simpa only [Nat.cast_pow] using hbad
  exact
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_of_forwardAverageUpperBound
      i hi hcard hpred hforward
      (mckayWormaldDSwitching_reversePaperScaleNumerator n d i.2.1.1)
      U hL hreverse hupper

/-- For degrees `4 ≤ d(n)`, `n d(n)` even and `d(n) = o(√n)`, eventually in `n`, every class `i`
with no loops, no triple links and `0 < delta ≤ N₂` double links satisfies
`(M₂² - E) / U ≤ |C_i| / |C_i'|`, where `U` is the explicit forward upper endpoint
`mckayWormaldDSwitching_actualForwardUpperEndpoint`.  The endpoint keeps the Lemma 4.4
correction, so it can be used before taking factorial moments. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_ge_paperScale_of_forwardAverageUpperBound
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        (mckayWormaldDSwitching_reversePaperScaleNumerator
          n (d n) i.2.1.1 /
          mckayWormaldDSwitching_actualForwardUpperEndpoint
            n (d n) (mckayWormaldN2 n (d n)) i.2.1.1) ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hcards :=
    mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
      d hd hpar hdegree
  have hforwardEvent :=
    mckayWormaldSelectors_eventually_forwardClassAggregate_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_forwardValidLabelClassAggregate_div_class_le_of_scale
      d hd hpar hdegree
  filter_upwards [hscale, hcards, hforwardEvent, hupper, hd] with
    n hscale hcards hforwardEvent hupper hdn
  have hn : 0 < n := by omega
  intro i hi hpos hiell hit
  rcases hcards i hi hpos hiell hit with ⟨hcard, hpred⟩
  have hforward := hforwardEvent i hi hpos hiell hit
  have hscale_i :
      10240 * (i.2.1.1 + d n + 2) ≤ n := by
    omega
  have hU := hupper i hi hpos hiell hit
  exact
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_paperScale_of_forwardAverageUpperBound
      i hn hdn hpos hiell hit hscale_i hcard hpred hforward
      (mckayWormaldDSwitching_actualForwardUpperEndpoint
        n (d n) (mckayWormaldN2 n (d n)) i.2.1.1) hU

/-- The explicit lower bound `mckayWormaldRegularForwardPaperScaleEndpoint` on the average number of
forward `d`-switchings is positive when `4 ≤ d`, `0 < delta ≤ N2` and `10240 (N2 + d + 2) ≤ n`. -/
lemma mckayWormaldRegularForwardPaperScaleEndpoint_pos_of_full_budget
    {n d N2 delta : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2)
    (hscale : 10240 * (N2 + d + 2) ≤ n) :
    0 < mckayWormaldRegularForwardPaperScaleEndpoint n d delta := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let Q : ℝ := (N2 + d + 2 : ℕ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hDpos : 0 < D := by linarith
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hdelta
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  have hKQ : K ≤ Q := by
    dsimp [K, Q]
    exact_mod_cast (show delta ≤ N2 + d + 2 by omega)
  have hDQ : D ≤ Q := by
    dsimp [D, Q]
    exact_mod_cast (show d ≤ N2 + d + 2 by omega)
  have hscaleR : 10240 * Q ≤ N := by
    dsimp [N, Q]
    exact_mod_cast hscale
  have hD0 : 0 ≤ D := by linarith
  have hQD : 0 ≤ Q * D := mul_nonneg (le_of_lt hQ) hD0
  have hDsq : D ^ 2 ≤ Q * D := by
    nlinarith
  have hX : (D - 1) * (D - 2) ≤ Q * D := by
    nlinarith [hDsq]
  have hQleQD : Q ≤ Q * D := by
    nlinarith
  have hDleQD : D ≤ Q * D := by
    nlinarith
  have hscaleD := mul_le_mul_of_nonneg_right hscaleR (le_of_lt hDpos)
  have hmargin :
      4 * ((D - 1) * (D - 2)) + 8 * K + 20 * D < N * D := by
    nlinarith [hX, hQleQD, hDleQD, hscaleD]
  change 0 <
    4 * K * (N * D) ^ 2 -
      16 * K * (N * D) * (D - 1) * (D - 2) -
      32 * K ^ 2 * (N * D) -
      80 * K * (N * D) * D
  have hfactor :
      4 * K * (N * D) ^ 2 -
          16 * K * (N * D) * (D - 1) * (D - 2) -
        32 * K ^ 2 * (N * D) -
      80 * K * (N * D) * D =
      4 * K * N * D *
        (N * D - 4 * ((D - 1) * (D - 2)) - 8 * K - 20 * D) := by
    ring
  rw [hfactor]
  have hbracket :
      0 < N * D - 4 * ((D - 1) * (D - 2)) - 8 * K - 20 * D := by
    linarith
  positivity

/-- Upper bound on the adjacent-class ratio: eventually in `n`, for every class `i` with no loops,
no triple links and `0 < delta ≤ N₂`, `|C_i| / |C_i'|` is at most `(M₂² - L M₂²)` divided by the
positive forward lower endpoint `mckayWormaldRegularForwardPaperScaleEndpoint`, where `L` is the
explicit signed correction from the `Y₂ ∪ Y₃ ∪ Y₄` reverse analysis. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_paperScale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let E2 : ℝ := 16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        let E3 : ℝ :=
          2000000000026 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        let L : ℝ :=
          M3 ^ 2 / (M * M2 ^ 2) - E2 +
            (2 * M2 ^ 2 / M ^ 3 - E3) +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            2 * 10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C) ≤
          (M2 ^ 2 - L * M2 ^ 2) /
            mckayWormaldRegularForwardPaperScaleEndpoint
              n (d n) i.2.1.1 := by
  have hupper :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint
      d hd hpar hdegree
  have hcards :=
    mckayWormaldSelectors_eventually_reverseY234_class_cards_pos
      d hd hpar hdegree
  have hforward :=
    mckayWormaldSelectors_eventually_reverseY234_forward_pos
      d hd hpar hdegree
  have hlower :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_regularPaperScale_of_simpleRegularGraph
      d hd hpar hdegree
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hupper, hcards, hforward, hlower, hscale, hd] with
    n hupper hcards hforward hlower hscale hdn
  have hn : 0 < n := by omega
  intro i hi hpos hiell hit
  rcases hcards i hi hpos hiell hit with ⟨hcard, hpred⟩
  have hA := hforward i hi hpos hiell hit
  have hfinite := hupper i hi hpos hiell hit
  have hforwardLower := hlower i hi hpos hiell hit
  dsimp only at hfinite
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℝ := Fintype.card P
  let Ci : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let A : ℝ := (mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℝ)
  let M : ℝ := (n * d n : ℕ)
  let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
  let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
  let E2 : ℝ := 16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  change (Ci / C) ≤
    (M2 ^ 2 - L * M2 ^ 2) /
      mckayWormaldRegularForwardPaperScaleEndpoint n (d n) i.2.1.1
  have hfinite' :
      (Ci / C) ≤ (M2 ^ 2 - L * M2 ^ 2) / (A / Ci) := by
    change (Ci / C) ≤ (M2 ^ 2 - L * M2 ^ 2) / (A / Ci) at hfinite
    exact hfinite
  have hApos : 0 < A := by
    dsimp [A]
    exact_mod_cast hA
  have hCipos : 0 < Ci := by
    dsimp [Ci]
    exact_mod_cast hcard
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast hpred
  have hratioPos : 0 < Ci / C := div_pos hCipos hCpos
  have hdenApos : 0 < A / Ci := div_pos hApos hCipos
  have hendpointPos :
      0 < (M2 ^ 2 - L * M2 ^ 2) / (A / Ci) :=
    lt_of_lt_of_le hratioPos hfinite'
  have hnumPos : 0 < M2 ^ 2 - L * M2 ^ 2 := by
    rcases (div_pos_iff.mp hendpointPos) with h | h
    · exact h.1
    · exfalso
      linarith
  have hpaperPos :
      0 < mckayWormaldRegularForwardPaperScaleEndpoint n (d n)
        i.2.1.1 :=
    mckayWormaldRegularForwardPaperScaleEndpoint_pos_of_full_budget
      (n := n) (d := d n) (N2 := mckayWormaldN2 n (d n))
      (delta := i.2.1.1) hn hdn hpos hi hscale
  have hpaperLower :
      mckayWormaldRegularForwardPaperScaleEndpoint n (d n)
          i.2.1.1 ≤ A / Ci := by
    change mckayWormaldRegularForwardPaperScaleEndpoint n (d n)
        i.2.1.1 ≤ A / Ci at hforwardLower
    exact hforwardLower
  have hquot :
      (M2 ^ 2 - L * M2 ^ 2) / (A / Ci) ≤
        (M2 ^ 2 - L * M2 ^ 2) /
          mckayWormaldRegularForwardPaperScaleEndpoint n (d n)
            i.2.1.1 :=
    div_le_div_of_nonneg_left (le_of_lt hnumPos) hpaperPos hpaperLower
  exact hfinite'.trans hquot

/-- The square of the forward correction `α = 4 (D-1)(D-2) / (ND) + 8K / (ND)` is at most
`4 (D² + K) / (N D (D-1))` when `4 ≤ D`, `0 < K`, `1024 D² ≤ N` and `10240 K ≤ N`. -/
lemma mckayWormaldRegularPaperScale_alpha_sq_le_error
    {N D K : ℝ}
    (hN : 0 < N)
    (hD4 : 4 ≤ D)
    (hK : 0 < K)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N) :
    (4 * ((D - 1) * (D - 2)) / (N * D) +
        8 * K / (N * D)) ^ 2 ≤
      4 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hden : 0 < N * D * (D - 1) := by positivity
  let X : ℝ := (D - 1) * (D - 2)
  have hXnonneg : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg (by linarith) (by linarith)
  have hXle : X ≤ D ^ 2 := by
    dsimp [X]
    nlinarith [sq_nonneg D]
  have hA1 : 4 * X / (N * D) ≤ 4 * D / N := by
    apply (div_le_div_iff₀ (by positivity) hN).2
    have hmul := mul_le_mul_of_nonneg_left hXle (le_of_lt hN)
    nlinarith
  have hA1sq :
      (4 * X / (N * D)) ^ 2 ≤ 1 / N := by
    have hleft0 : 0 ≤ 4 * X / (N * D) := by positivity
    have hright0 : 0 ≤ 4 * D / N := by positivity
    have hsquare :
        (4 * X / (N * D)) ^ 2 ≤ (4 * D / N) ^ 2 :=
      (sq_le_sq₀ hleft0 hright0).2 hA1
    have hrightsq : (4 * D / N) ^ 2 ≤ 1 / N := by
      field_simp [ne_of_gt hN]
      nlinarith [hquad]
    exact hsquare.trans hrightsq
  have h64K : 64 * K ≤ N := by nlinarith [hKN]
  have hKD : 64 * K * (D - 1) ≤ N * D := by
    have hleft := mul_le_mul_of_nonneg_right h64K (le_of_lt hD1)
    have hright := mul_le_mul_of_nonneg_left
      (show D - 1 ≤ D by linarith) (le_of_lt hN)
    nlinarith
  have hA2sq :
      (8 * K / (N * D)) ^ 2 ≤ K / (N * D * (D - 1)) := by
    have hleft :
        (8 * K / (N * D)) ^ 2 =
          (64 * K ^ 2) / (N ^ 2 * D ^ 2) := by
      field_simp [ne_of_gt hN, ne_of_gt hD]
      ring
    rw [hleft]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hKND : 0 ≤ K * N * D := by positivity
    have hmul := mul_le_mul_of_nonneg_left hKD hKND
    have hmul' :
        64 * K ^ 2 * (N * D * (D - 1)) ≤
          K * (N ^ 2 * D ^ 2) := by
      calc
        64 * K ^ 2 * (N * D * (D - 1)) =
            (K * N * D) * (64 * K * (D - 1)) := by ring
        _ ≤ (K * N * D) * (N * D) := hmul
        _ = K * (N ^ 2 * D ^ 2) := by ring
    exact hmul'
  have hTgeN :
      1 / N ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hN hden).2
    have hcore : D * (D - 1) ≤ D ^ 2 + K := by
      nlinarith [sq_nonneg D, hK]
    have hmul := mul_le_mul_of_nonneg_left hcore (le_of_lt hN)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hTgeK :
      K / (N * D * (D - 1)) ≤
        (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hden hden).2
    have hcore : K ≤ D ^ 2 + K := by nlinarith [sq_nonneg D]
    exact mul_le_mul_of_nonneg_right hcore (le_of_lt hden)
  have hA1T :
      (4 * X / (N * D)) ^ 2 ≤
        (D ^ 2 + K) / (N * D * (D - 1)) :=
    hA1sq.trans hTgeN
  have hA2T :
      (8 * K / (N * D)) ^ 2 ≤
        (D ^ 2 + K) / (N * D * (D - 1)) :=
    hA2sq.trans hTgeK
  have hcross :
      (4 * X / (N * D) + 8 * K / (N * D)) ^ 2 ≤
        2 * (4 * X / (N * D)) ^ 2 +
          2 * (8 * K / (N * D)) ^ 2 := by
    nlinarith [sq_nonneg ((4 * X / (N * D)) -
      (8 * K / (N * D)))]
  nlinarith [hcross, hA1T, hA2T]

/-- The denominator loss `ρ = 20 D / (ND)` of the forward lower endpoint, multiplied by `1 + α`, is
at most `20 (D² + K) / (N D (D-1))`; this is the finite form of the paper's `O(d²/n)` denominator
margin. -/
lemma mckayWormaldRegularPaperScale_rho_term_le_error
    {N D K : ℝ}
    (hN : 0 < N)
    (hD4 : 4 ≤ D)
    (hK : 0 < K)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N) :
    (20 * D / (N * D)) *
        (1 + 4 * ((D - 1) * (D - 2)) / (N * D) +
          8 * K / (N * D)) ≤
      20 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hden : 0 < N * D * (D - 1) := by positivity
  let X : ℝ := (D - 1) * (D - 2)
  have hXle : X ≤ D ^ 2 := by
    dsimp [X]
    nlinarith [sq_nonneg D]
  have halphaCombine :
      4 * X / (N * D) + 8 * K / (N * D) =
        (4 * X + 8 * K) / (N * D) := by ring
  have hquadD : 1024 * D ^ 2 * D ≤ N * D := by
    have h := mul_le_mul_of_nonneg_right hquad (le_of_lt hD)
    simpa [mul_assoc] using h
  have hfirstHalf :
      4 * X * (D - 1) ≤ (1 / 2 : ℝ) * (N * D) := by
    have hXmul :
        4 * X * (D - 1) ≤ 4 * D ^ 2 * D := by
      have h := mul_le_mul_of_nonneg_right hXle
        (show 0 ≤ 4 * (D - 1) by positivity)
      nlinarith
    have hcoef :
        4 * D ^ 2 * D ≤ (1 / 2 : ℝ) * (1024 * D ^ 2 * D) := by
      have h := mul_le_mul_of_nonneg_right
        (show (4 : ℝ) ≤ 512 by norm_num)
        (show 0 ≤ D ^ 2 * D by positivity)
      nlinarith
    have hhalfquad :
        (1 / 2 : ℝ) * (1024 * D ^ 2 * D) ≤
          (1 / 2 : ℝ) * (N * D) := by
      exact mul_le_mul_of_nonneg_left hquadD (by norm_num)
    exact hXmul.trans (hcoef.trans hhalfquad)
  have hKhalf :
      8 * K * (D - 1) ≤ (1 / 2 : ℝ) * (N * D) := by
    have h8K : 8 * K ≤ (1 / 2 : ℝ) * N := by
      nlinarith [hKN]
    have hleft := mul_le_mul_of_nonneg_right h8K (le_of_lt hD1)
    have hright := mul_le_mul_of_nonneg_left
      (show D - 1 ≤ D by linarith) (by positivity : 0 ≤ (1 / 2 : ℝ) * N)
    calc
      8 * K * (D - 1) ≤ ((1 / 2 : ℝ) * N) * (D - 1) := by
        nlinarith
      _ ≤ ((1 / 2 : ℝ) * N) * D := hright
      _ = (1 / 2 : ℝ) * (N * D) := by ring
  have halphaInv :
      (4 * X / (N * D) + 8 * K / (N * D)) ≤ 1 / (D - 1) := by
    rw [halphaCombine]
    apply (div_le_div_iff₀ (by positivity) hD1).2
    have hsum := add_le_add hfirstHalf hKhalf
    calc
      (4 * X + 8 * K) * (D - 1) =
          4 * X * (D - 1) + 8 * K * (D - 1) := by ring
      _ ≤ (1 / 2 : ℝ) * (N * D) +
          (1 / 2 : ℝ) * (N * D) := hsum
      _ ≤ 1 * (N * D) := by nlinarith
  have hfactor :
      (1 + (4 * X / (N * D) + 8 * K / (N * D))) / N ≤
        D / (N * (D - 1)) := by
    have hfactor0 :
        1 + (4 * X / (N * D) + 8 * K / (N * D)) ≤ D / (D - 1) := by
      apply (le_div_iff₀ hD1).2
      have hmul := (le_div_iff₀ hD1).1 halphaInv
      nlinarith
    have h := div_le_div_of_nonneg_right hfactor0 (le_of_lt hN)
    calc
      (1 + (4 * X / (N * D) + 8 * K / (N * D))) / N ≤
          (D / (D - 1)) / N := h
      _ = D / (N * (D - 1)) := by
        field_simp [ne_of_gt hN, ne_of_gt hD1]
  have hDsqT :
      D ^ 2 / (N * D * (D - 1)) ≤
        (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hden hden).2
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [hK] : D ^ 2 ≤ D ^ 2 + K) (le_of_lt hden)
  have hTgeD :
      D / (N * (D - 1)) ≤
        (D ^ 2 + K) / (N * D * (D - 1)) := by
    calc
      D / (N * (D - 1)) =
          D ^ 2 / (N * D * (D - 1)) := by
            field_simp [ne_of_gt hN, ne_of_gt hD, ne_of_gt hD1]
      _ ≤ _ := hDsqT
  calc
    (20 * D / (N * D)) *
        (1 + 4 * ((D - 1) * (D - 2)) / (N * D) +
          8 * K / (N * D)) =
        20 * ((1 + 4 * X / (N * D) + 8 * K / (N * D)) / N) := by
          dsimp [X]
          field_simp [ne_of_gt hN, ne_of_gt hD]
    _ ≤ 20 * (D / (N * (D - 1))) := by
      have hfactor' :
          (1 + 4 * X / (N * D) + 8 * K / (N * D)) / N ≤
            D / (N * (D - 1)) := by
        simpa [add_assoc] using hfactor
      exact mul_le_mul_of_nonneg_left hfactor' (by norm_num)
    _ ≤ 20 * ((D ^ 2 + K) / (N * D * (D - 1))) :=
      mul_le_mul_of_nonneg_left hTgeD (by norm_num)

/-- Under the scale conditions `1024 D² ≤ N` and `10240 K ≤ N`, both the forward correction `α` and
the denominator loss `20 D / (ND)` are at most `1/512`. -/
lemma mckayWormaldRegularPaperScale_corrections_small
    {N D K : ℝ}
    (hN : 0 < N)
    (hD4 : 4 ≤ D)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N) :
    4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) ≤
        (1 / 512 : ℝ) ∧
      20 * D / (N * D) ≤ (1 / 512 : ℝ) := by
  have hD : 0 < D := by linarith
  have hXle : (D - 1) * (D - 2) ≤ D ^ 2 := by
    nlinarith [sq_nonneg D]
  have hA1small :
      4 * ((D - 1) * (D - 2)) / (N * D) ≤
        (1 / 1024 : ℝ) := by
    have hA1 : 4 * ((D - 1) * (D - 2)) / (N * D) ≤
        4 * D / N := by
      apply (div_le_div_iff₀ (by positivity) hN).2
      have hmul := mul_le_mul_of_nonneg_left hXle (le_of_lt hN)
      nlinarith
    have hDterm : 4 * D / N ≤ (1 / 1024 : ℝ) := by
      apply (div_le_iff₀ hN).2
      nlinarith [hquad, hD4]
    exact hA1.trans hDterm
  have hA2small :
      8 * K / (N * D) ≤ (1 / 5120 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [hKN, hD4]
  have halpha :
      4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) ≤
        (1 / 512 : ℝ) := by
    nlinarith [hA1small, hA2small]
  have hNbig : (16384 : ℝ) ≤ N := by
    nlinarith [hquad, hD4]
  have hrho :
      20 * D / (N * D) ≤ (1 / 512 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [hNbig, hD]
  exact ⟨halpha, hrho⟩

/-- The terms of the normalized forward remainder other than the degree-four terms are at most
`20000 (D² + K) / (N D (D-1))`. -/
lemma mckayWormaldRegularPaperScale_forward_epsilon_core_le_error
    {N D K : ℝ} (hN : 0 < N) (hD4 : 4 ≤ D) (hK : 0 < K)
    (hquad : 1024 * D ^ 2 ≤ N) (hKN : 10240 * K ≤ N) :
    16 * K ^ 2 / (N * D) ^ 2 +
        32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 +
        12288 * K / N ^ 2 + 416 * D / N ^ 2 +
        1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N) ≤
      20000 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
  have hD : 0 < D := by linarith
  have hD0 : 0 ≤ D := le_of_lt hD
  have hD1 : 0 < D - 1 := by linarith
  have hD10 : 0 ≤ D - 1 := le_of_lt hD1
  have hN0 : 0 ≤ N := le_of_lt hN
  have hK0 : 0 ≤ K := le_of_lt hK
  have hXle : (D - 1) * (D - 2) ≤ D ^ 2 := by
    nlinarith [sq_nonneg D]
  have hden : 0 < N * D * (D - 1) := by positivity
  have hden0 : 0 ≤ N * D * (D - 1) := le_of_lt hden
  have hND : 0 < N * D := mul_pos hN hD
  have hN2 : 0 < N ^ 2 := sq_pos_of_pos hN
  have hND2 : 0 < (N * D) ^ 2 := sq_pos_of_pos hND
  have hKleN : K ≤ N := by nlinarith [hKN]
  have hDsqN : D ^ 2 ≤ N := by nlinarith [hquad]
  have hDleN : D ≤ N := by nlinarith [hDsqN, hD4]
  have hXleN : (D - 1) * (D - 2) ≤ N := hXle.trans hDsqN
  have hTgeN :
      1 / N ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hN hden).2
    have hcore : D * (D - 1) ≤ D ^ 2 + K := by
      nlinarith [sq_nonneg D]
    have hmul := mul_le_mul_of_nonneg_left hcore hN0
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hK_over_N2 : K / N ^ 2 ≤ 1 / N := by
    field_simp [ne_of_gt hN]
    nlinarith [hKleN]
  have hD_over_N2 : D / N ^ 2 ≤ 1 / N := by
    field_simp [ne_of_gt hN]
    nlinarith [hDleN]
  have hX_over_N2 : ((D - 1) * (D - 2)) / N ^ 2 ≤ 1 / N := by
    field_simp [ne_of_gt hN]
    nlinarith [hXleN]
  have hKD : K * (D - 1) ≤ N * D := by
    have hleft := mul_le_mul_of_nonneg_right hKleN hD10
    have hright := mul_le_mul_of_nonneg_left
      (show D - 1 ≤ D by linarith) hN0
    exact hleft.trans hright
  have hKsq :
      K ^ 2 / (N * D) ^ 2 ≤ K / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hND2 hden).2
    have hmul := mul_le_mul_of_nonneg_left hKD
      (mul_nonneg hK0 (mul_nonneg hN0 hD0))
    calc
      K ^ 2 * (N * D * (D - 1)) =
          (K * N * D) * (K * (D - 1)) := by ring
      _ ≤ (K * N * D) * (N * D) := by
        simpa [mul_assoc] using hmul
      _ = K * (N * D) ^ 2 := by ring
  have hKdenT :
      K / (N * D * (D - 1)) ≤
        (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hden hden).2
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg D]) hden0
  have hKsqT : K ^ 2 / (N * D) ^ 2 ≤
      (D ^ 2 + K) / (N * D * (D - 1)) := hKsq.trans hKdenT
  have hKX :
      K * ((D - 1) * (D - 2)) / (N * D) ^ 2 ≤ K / N ^ 2 := by
    apply (div_le_div_iff₀ hND2 hN2).2
    have hmul := mul_le_mul_of_nonneg_left hXle
      (mul_nonneg hK0 (sq_nonneg N))
    calc
      K * ((D - 1) * (D - 2)) * N ^ 2 =
          (K * N ^ 2) * ((D - 1) * (D - 2)) := by ring
      _ ≤ (K * N ^ 2) * D ^ 2 := hmul
      _ = K * (N * D) ^ 2 := by ring
  have hKXT :
      K * ((D - 1) * (D - 2)) / (N * D) ^ 2 ≤
        (D ^ 2 + K) / (N * D * (D - 1)) :=
    hKX.trans (hK_over_N2.trans hTgeN)
  have h1 :
      16 * K ^ 2 / (N * D) ^ 2 ≤
        16 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      16 * K ^ 2 / (N * D) ^ 2 =
          16 * (K ^ 2 / (N * D) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKsqT (by norm_num)
  have h2 :
      32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 ≤
        32 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 =
          32 * (K * ((D - 1) * (D - 2)) / (N * D) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKXT (by norm_num)
  have h3 :
      12288 * K / N ^ 2 ≤
        12288 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      12288 * K / N ^ 2 = 12288 * (K / N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hK_over_N2.trans hTgeN) (by norm_num)
  have h4 :
      416 * D / N ^ 2 ≤
        416 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      416 * D / N ^ 2 = 416 * (D / N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hD_over_N2.trans hTgeN) (by norm_num)
  have h5base :
      ((D - 1) * (D - 2)) / N ^ 2 ≤
        (D ^ 2 + K) / (N * D * (D - 1)) :=
    hX_over_N2.trans hTgeN
  have h5 :
      1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N) ≤
        1280 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N) =
          1280 * (((D - 1) * (D - 2)) / N ^ 2) := by
            field_simp [ne_of_gt hN, ne_of_gt hD]
      _ ≤ _ := mul_le_mul_of_nonneg_left h5base (by norm_num)
  have hT : 0 ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by positivity
  calc
    16 * K ^ 2 / (N * D) ^ 2 +
          32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 +
          12288 * K / N ^ 2 + 416 * D / N ^ 2 +
          1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N) =
        (16 * K ^ 2 / (N * D) ^ 2) +
          (32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2) +
          12288 * K / N ^ 2 + 416 * D / N ^ 2 +
          1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N) := by ring
    _ ≤ 16 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          32 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          12288 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          416 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          1280 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
      gcongr
    _ ≤ 20000 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
      nlinarith

/-- The two degree-four terms of the normalized forward remainder are at most
`100 (D² + K) / (N D (D-1))`. -/
lemma mckayWormaldRegularPaperScale_forward_epsilon_tail_le_error
    {N D K Q : ℝ} (hN : 0 < N) (hD4 : 4 ≤ D) (hK : 0 < K)
    (hQ : 0 ≤ Q) (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N) (hQscale : 10240 * Q ≤ N) :
    16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) +
        4 * D ^ 4 / (N * D) ^ 2 ≤
      100 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hden : 0 < N * D * (D - 1) := by positivity
  have hDsqN : D ^ 2 ≤ N := by nlinarith [hquad]
  have hD2_over_N2 : D ^ 2 / N ^ 2 ≤ 1 / N := by
    field_simp [ne_of_gt hN]
    nlinarith [hDsqN]
  have hTgeN :
      1 / N ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by
    apply (div_le_div_iff₀ hN hden).2
    have hcore : D * (D - 1) ≤ D ^ 2 + K := by
      nlinarith [sq_nonneg D]
    have hmul := mul_le_mul_of_nonneg_left hcore (le_of_lt hN)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hQpart : 0 ≤ 1 + 960 * Q / N ∧ 1 + 960 * Q / N ≤ 2 := by
    have hq : 960 * Q / N ≤ 1 := by
      apply (div_le_iff₀ hN).2
      nlinarith [hQscale]
    have hq0 : 0 ≤ 960 * Q / N := by positivity
    exact ⟨by linarith, by linarith⟩
  have h6base :
      D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) ≤
        2 * (D ^ 2 / N ^ 2) := by
    have heq : D ^ 4 / (N * D) ^ 2 = D ^ 2 / N ^ 2 := by
      field_simp [ne_of_gt hN, ne_of_gt hD]
    calc
      D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) =
          (D ^ 2 / N ^ 2) * (1 + 960 * Q / N) := by rw [heq]
      _ ≤ (D ^ 2 / N ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hQpart.2 (by positivity)
      _ = 2 * (D ^ 2 / N ^ 2) := by ring
  have h6 :
      16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) ≤
        32 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) =
          16 * (D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N)) := by ring
      _ ≤ 16 * (2 * (D ^ 2 / N ^ 2)) :=
        mul_le_mul_of_nonneg_left h6base (by norm_num)
      _ = 32 * (D ^ 2 / N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hD2_over_N2.trans hTgeN) (by norm_num)
  have h7 :
      4 * D ^ 4 / (N * D) ^ 2 ≤
        4 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
    calc
      4 * D ^ 4 / (N * D) ^ 2 =
          4 * (D ^ 4 / (N * D) ^ 2) := by ring
      _ = 4 * (D ^ 2 / N ^ 2) := by
        have heq : D ^ 4 / (N * D) ^ 2 = D ^ 2 / N ^ 2 := by
          field_simp [ne_of_gt hN, ne_of_gt hD]
        rw [heq]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hD2_over_N2.trans hTgeN) (by norm_num)
  calc
    16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) +
          4 * D ^ 4 / (N * D) ^ 2 =
        (16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N)) +
          4 * D ^ 4 / (N * D) ^ 2 := by ring
    _ ≤ 32 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          4 * ((D ^ 2 + K) / (N * D * (D - 1))) :=
      add_le_add h6 h7
    _ ≤ 100 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
      have hT : 0 ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by
        positivity
      nlinarith

/-- The full normalized forward remainder (the bound of
`mckayWormaldDSwitching_actualForwardUpperEndpoint_normalized_remainder_le`) is at most
`10¹⁴ (D² + K) / (N D (D-1))`; this is the forward input to the lower bound on the signed Lemma 4.4
quotient. -/
lemma mckayWormaldRegularPaperScale_forward_epsilon_le_error
    {N D K Q : ℝ}
    (hN : 0 < N)
    (hD4 : 4 ≤ D)
    (hK : 0 < K)
    (hQ : 0 ≤ Q)
    (hquad : 1024 * D ^ 2 ≤ N)
    (hKN : 10240 * K ≤ N)
    (hQscale : 10240 * Q ≤ N) :
    16 * K ^ 2 / (N * D) ^ 2 +
        32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 +
        4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 +
          (((D - 1) * (D - 2)) / (N * D)) * (320 * D / N)) +
        16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) +
        4 * D ^ 4 / (N * D) ^ 2 ≤
      100000000000000 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
  have hcore :=
    mckayWormaldRegularPaperScale_forward_epsilon_core_le_error
      hN hD4 hK hquad hKN
  have htail :=
    mckayWormaldRegularPaperScale_forward_epsilon_tail_le_error
      hN hD4 hK hQ hquad hKN hQscale
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hT : 0 ≤ (D ^ 2 + K) / (N * D * (D - 1)) := by positivity
  calc
    16 * K ^ 2 / (N * D) ^ 2 +
          32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 +
          4 * (3072 * K / N ^ 2 + 104 * D / N ^ 2 +
            (((D - 1) * (D - 2)) / (N * D)) * (320 * D / N)) +
          16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) +
          4 * D ^ 4 / (N * D) ^ 2 =
        (16 * K ^ 2 / (N * D) ^ 2 +
          32 * K * ((D - 1) * (D - 2)) / (N * D) ^ 2 +
          12288 * K / N ^ 2 + 416 * D / N ^ 2 +
          1280 * (((D - 1) * (D - 2)) / (N * D)) * (D / N)) +
          (16 * D ^ 4 / (N * D) ^ 2 * (1 + 960 * Q / N) +
            4 * D ^ 4 / (N * D) ^ 2) := by ring
    _ ≤ 20000 * ((D ^ 2 + K) / (N * D * (D - 1))) +
          100 * ((D ^ 2 + K) / (N * D * (D - 1))) :=
      add_le_add hcore htail
    _ ≤ 100000000000000 * ((D ^ 2 + K) / (N * D * (D - 1))) := by
      nlinarith

/-- The reverse correction `β` is at most twice the forward correction `α`, which lets the
cross-term `α β` be absorbed by `α²`. -/
lemma mckayWormaldRegularPaperScale_beta_le_two_alpha
    {N D K : ℝ} (hN : 0 < N) (hD4 : 4 ≤ D) (hK : 0 < K) :
    (N * D * (D - 1) * (D - 2)) ^ 2 /
          ((N * D) * (N * D * (D - 1)) ^ 2) +
        2 * (N * D * (D - 1)) ^ 2 / (N * D) ^ 3 +
        16 * K * (N * D * (D - 1) * (D - 2)) /
          (N * D * (D - 1)) ^ 2 ≤
      2 * (4 * (N * D * (D - 1) * (D - 2)) / (N * D) ^ 2 +
        8 * K / (N * D)) := by
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hD2 : 0 < D - 2 := by linarith
  have hND : 0 < N * D := mul_pos hN hD
  have hND1 : 0 < N * D * (D - 1) := by positivity
  field_simp [ne_of_gt hN, ne_of_gt hD, ne_of_gt hD1]
  nlinarith [sq_nonneg D, sq_nonneg (D - 1), sq_nonneg (D - 2)]

/-- Under the scale conditions `1024 D² ≤ N` and `10240 K ≤ N`, the error fraction
`(D² + K) / (N D (D-1))` is at most `1/1024`. -/
lemma mckayWormaldRegularPaperScale_error_fraction_le
    {N D K : ℝ} (hN : 0 < N) (hD4 : 4 ≤ D)
    (hquad : 1024 * D ^ 2 ≤ N) (hKN : 10240 * K ≤ N) :
    (D ^ 2 + K) / (N * D * (D - 1)) ≤ (1 / 1024 : ℝ) := by
  have hD : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hden : 0 < N * D * (D - 1) := by positivity
  apply (div_le_iff₀ hden).2
  have hDD1 : 1 ≤ D * (D - 1) := by
    nlinarith [sq_nonneg (D - 2)]
  have hquadMul := mul_le_mul_of_nonneg_right hquad
    (mul_nonneg (le_of_lt hD) (le_of_lt hD1))
  have hKNmul := mul_le_mul_of_nonneg_right hKN
    (mul_nonneg (le_of_lt hD) (le_of_lt hD1))
  nlinarith [hDD1, hquadMul, hKNmul]

/-- Elementary lower bound for a perturbed quotient: under the stated smallness conditions,
`(1 - b + r) / (1 - a + e) ≥ 1 + a - b - 2·10¹⁴ T`.  The forward remainder `e` enters only as a
loss in the denominator, the reverse remainder `r` only as a loss in the numerator, and the
cross-term `a b` is charged to `T`. -/
theorem mckayWormaldSignedQuotient_lower_bound
    {a b e r T : ℝ}
    (hb : 0 ≤ b)
    (hT : 0 ≤ T)
    (haSmall : a ≤ (1 / 512 : ℝ))
    (hnum : b + 36 * T ≤ (1 / 2 : ℝ))
    (hab : a * b ≤ 8 * T)
    (hden : 0 < 1 - a + e)
    (heps : e ≤ 100000000000000 * T)
    (hr : -36 * T ≤ r) :
    1 + a - b - 200000000000000 * T ≤
      (1 - b + r) / (1 - a + e) := by
  have hDupper : 0 < 1 - a + 100000000000000 * T := by
    nlinarith
  have hNlower : 0 ≤ 1 - b - 36 * T := by
    nlinarith
  have hdenUpper :
      1 - a + e ≤ 1 - a + 100000000000000 * T := by
    nlinarith
  have hnumLower :
      1 - b - 36 * T ≤ 1 - b + r := by
    nlinarith
  have hcoef :
      8 ≤ 200000000000000 * (1 - a) - 36 -
        100000000000000 * (1 + a - b) := by
    nlinarith [haSmall, hb]
  have hcoefT :
      0 ≤ (200000000000000 * (1 - a) - 36 -
        100000000000000 * (1 + a - b) - 8) * T := by
    exact mul_nonneg (by linarith) hT
  have hcross :
      0 ≤ (1 - b - 36 * T) -
        (1 + a - b - 200000000000000 * T) *
          (1 - a + 100000000000000 * T) := by
    have hlow : -8 * T ≤ a * (a - b) := by
      nlinarith [sq_nonneg a, hab]
    have hpoly : 0 ≤
        200000000000000 * 100000000000000 * T ^ 2 := by positivity
    nlinarith [hcoefT, hlow, hpoly]
  have htarget :
      1 + a - b - 200000000000000 * T ≤
        (1 - b - 36 * T) /
          (1 - a + 100000000000000 * T) := by
    apply (le_div_iff₀ hDupper).2
    nlinarith [hcross]
  have hstep1 :
      (1 - b - 36 * T) /
          (1 - a + 100000000000000 * T) ≤
        (1 - b - 36 * T) / (1 - a + e) :=
    div_le_div_of_nonneg_left hNlower hden hdenUpper
  have hstep2 :
      (1 - b - 36 * T) / (1 - a + e) ≤
        (1 - b + r) / (1 - a + e) :=
    div_le_div_of_nonneg_right hnumLower (le_of_lt hden)
  exact htarget.trans (hstep1.trans hstep2)

/-- Elementary upper bound for a perturbed quotient:
`(1 - b + 42000000000058 T) / (1 - a - r) ≤ 1 + a - b + 10¹⁴ T` when `1 - a - r ≥ 1/2`,
`a² ≤ 4T` and `r (1 + a) ≤ 20T`. -/
theorem mckayWormaldSignedQuotient_upper_bound
    {a b r T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hden : (1 / 2 : ℝ) ≤ 1 - a - r)
    (haSq : a ^ 2 ≤ 4 * T)
    (hrho : r * (1 + a) ≤ 20 * T) :
    (1 - b + 42000000000058 * T) / (1 - a - r) ≤
      1 + a - b + 100000000000000 * T := by
  have hdenpos : 0 < 1 - a - r := by linarith
  have hcross : a * (a - b) ≤ a ^ 2 := by
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith
  have hcross' : r * (1 + a - b) ≤ r * (1 + a) := by
    apply mul_le_mul_of_nonneg_left
    · linarith
    · exact hr
  have hres :
      a * (a - b) + 42000000000058 * T +
          r * (1 + a - b) ≤
        (42000000000058 + 24) * T := by
    nlinarith [hcross, hcross', haSq, hrho]
  have hcoef :
      (42000000000058 + 24 : ℝ) ≤ (100000000000000 : ℝ) / 2 := by
    norm_num
  have hmargin :
      (42000000000058 + 24) * T ≤
        100000000000000 * T * (1 - a - r) := by
    have hhalf :
        100000000000000 * T / 2 ≤
          100000000000000 * T * (1 - a - r) := by
      have hmul := mul_le_mul_of_nonneg_left hden
        (by positivity : 0 ≤ (100000000000000 : ℝ) * T)
      nlinarith
    have hleft :
        (42000000000058 + 24) * T ≤
          100000000000000 * T / 2 := by
      nlinarith [hcoef, hT]
    exact hleft.trans hhalf
  apply (div_le_iff₀ hdenpos).2
  have hid :
      (1 + a - b + 100000000000000 * T) * (1 - a - r) -
          (1 - b + 42000000000058 * T) =
        100000000000000 * T * (1 - a - r) -
          (a * (a - b) + 42000000000058 * T +
            r * (1 + a - b)) := by ring
  nlinarith [hid, hmargin, hres]

/-- For fixed `n, d, delta` with `4 ≤ d`, `0 < delta ≤ N2`, `10240 (N2 + d + 2) ≤ n` and
`1024 d² ≤ n`: with `L = β - 42000000000058 S / M₂` and `S = d² + delta`,
`(M₂² - L M₂²) / F ≤ M₂² / (4 delta M²) · (1 + α - β + 10¹⁴ S / M₂)`, where `F` is the forward lower
endpoint `mckayWormaldRegularForwardPaperScaleEndpoint`. -/
theorem mckayWormaldDSwitching_reverseY234_paperScale_upper_ratio_normalized
    {n d N2 delta : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2)
    (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    let N : ℝ := n
    let D : ℝ := d
    let K : ℝ := delta
    let M : ℝ := N * D
    let M2 : ℝ := N * D * (D - 1)
    let M3 : ℝ := N * D * (D - 1) * (D - 2)
    let S : ℝ := D ^ 2 + K
    let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
    let beta : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
        16 * K * M3 / M2 ^ 2
    let L : ℝ := beta - 42000000000058 * (S / M2)
    (M2 ^ 2 - L * M2 ^ 2) /
        mckayWormaldRegularForwardPaperScaleEndpoint n d delta ≤
      M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta + 100000000000000 * (S / M2)) := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
  let L : ℝ := beta - 42000000000058 * (S / M2)
  dsimp only
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hD4 : 4 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hdelta
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hD1 : 0 < D - 1 := by linarith
    exact mul_pos (mul_pos hN hD) hD1
  have hM3 : 0 < M3 := by
    dsimp [M3]
    have hD1 : 0 < D - 1 := by linarith
    have hD2 : 0 < D - 2 := by linarith
    exact mul_pos (mul_pos (mul_pos hN hD) hD1) hD2
  have hquadR : 1024 * D ^ 2 ≤ N := by
    dsimp [N, D]
    exact hquad
  have hKN : 10240 * K ≤ N := by
    dsimp [N, K]
    exact_mod_cast (show 10240 * delta ≤ n by
      calc
        10240 * delta ≤ 10240 * (N2 + d + 2) := by
          exact Nat.mul_le_mul_left 10240 (by omega)
        _ ≤ n := hscale)
  have hAlphaEq :
      alpha =
        4 * ((D - 1) * (D - 2)) / (N * D) + 8 * K / (N * D) := by
    dsimp [alpha, M3, M]
    field_simp [ne_of_gt hM]
  have hAlphaSq0 :=
    mckayWormaldRegularPaperScale_alpha_sq_le_error
      hN hD4 hK hquadR hKN
  have hAlphaSq : alpha ^ 2 ≤ 4 * (S / M2) := by
    rw [hAlphaEq]
    simpa [S, M2] using hAlphaSq0
  have hRho :
      (20 * D / M) * (1 + alpha) ≤ 20 * (S / M2) := by
    rw [hAlphaEq]
    have hRho0 :=
      mckayWormaldRegularPaperScale_rho_term_le_error
        hN hD4 hK hquadR hKN
    simpa [S, M2, M, add_assoc] using hRho0
  have hSmall :=
    mckayWormaldRegularPaperScale_corrections_small
      hN hD4 hquadR hKN
  have haSmall : alpha ≤ (1 / 512 : ℝ) := by
    rw [hAlphaEq]
    exact hSmall.1
  have hrhoSmall : 20 * D / M ≤ (1 / 512 : ℝ) := by
    simpa [M] using hSmall.2
  have hrhoNonneg : 0 ≤ 20 * D / M := by positivity
  have hden : (1 / 2 : ℝ) ≤ 1 - alpha - 20 * D / M := by
    linarith
  have ha : 0 ≤ alpha := by
    rw [hAlphaEq]
    have hD2 : 0 ≤ D - 2 := by linarith
    have hX : 0 ≤ (D - 1) * (D - 2) := by
      exact mul_nonneg (by linarith) hD2
    have hND : 0 < N * D := by positivity
    exact add_nonneg
      (div_nonneg (by positivity) (le_of_lt hND))
      (div_nonneg (by positivity) (le_of_lt hND))
  have hb : 0 ≤ beta := by
    dsimp [beta]
    positivity
  have hT : 0 ≤ S / M2 := by positivity
  have hratio :=
    mckayWormaldSignedQuotient_upper_bound
      (a := alpha) (b := beta) (r := 20 * D / M) (T := S / M2)
      ha hb hrhoNonneg hT hden hAlphaSq hRho
  have hforward :
      mckayWormaldRegularForwardPaperScaleEndpoint n d delta =
        4 * K * M ^ 2 * (1 - alpha - 20 * D / M) := by
    dsimp [mckayWormaldRegularForwardPaperScaleEndpoint, alpha, M3, M2,
      M, K, N, D]
    field_simp [ne_of_gt hM]
    ring
  have hnum :
      M2 ^ 2 - L * M2 ^ 2 =
        M2 ^ 2 * (1 - beta + 42000000000058 * (S / M2)) := by
    dsimp [L]
    field_simp [ne_of_gt hM2]
    ring
  have hdenpos : 0 < 1 - alpha - 20 * D / M := by linarith
  calc
    (M2 ^ 2 - L * M2 ^ 2) /
        mckayWormaldRegularForwardPaperScaleEndpoint n d delta =
        (M2 ^ 2 / (4 * K * M ^ 2)) *
          ((1 - beta + 42000000000058 * (S / M2)) /
            (1 - alpha - 20 * D / M)) := by
      rw [hnum, hforward]
      field_simp [ne_of_gt hM, ne_of_gt hK, hdenpos]
    _ ≤ M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta + 100000000000000 * (S / M2)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The same bound as `mckayWormaldDSwitching_reverseY234_paperScale_upper_ratio_normalized`, with
`L` written as the sum of the individual error terms of the reverse analysis; their coefficients
add up to `42000000000058`. -/
theorem mckayWormaldDSwitching_reverseY234_paperScale_upper_ratio_normalized_source
    {n d N2 delta : ℕ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hdelta : 0 < delta)
    (hdeltaN2 : delta ≤ N2)
    (hscale : 10240 * (N2 + d + 2) ≤ n)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    let N : ℝ := n
    let D : ℝ := d
    let K : ℝ := delta
    let M : ℝ := N * D
    let M2 : ℝ := N * D * (D - 1)
    let M3 : ℝ := N * D * (D - 1) * (D - 2)
    let S : ℝ := D ^ 2 + K
    let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
    let beta : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
        16 * K * M3 / M2 ^ 2
    let E2 : ℝ := 16 * S / M2
    let E3 : ℝ := 2000000000026 * S / M2
    let L : ℝ :=
      M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) +
        16 * K * M3 / M2 ^ 2 -
        10 ^ 13 * S / M2 - 2 * 10 ^ 13 * S / M2 -
        16 * S / M2 - 10 ^ 13 * S / M2
    (M2 ^ 2 - L * M2 ^ 2) /
        mckayWormaldRegularForwardPaperScaleEndpoint n d delta ≤
      M2 ^ 2 / (4 * K * M ^ 2) *
        (1 + alpha - beta + 100000000000000 * (S / M2)) := by
  let N : ℝ := n
  let D : ℝ := d
  let K : ℝ := delta
  let M : ℝ := N * D
  let M2 : ℝ := N * D * (D - 1)
  let M3 : ℝ := N * D * (D - 1) * (D - 2)
  let S : ℝ := D ^ 2 + K
  let alpha : ℝ := 4 * M3 / M ^ 2 + 8 * K / M
  let beta : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
      16 * K * M3 / M2 ^ 2
  let E2 : ℝ := 16 * S / M2
  let E3 : ℝ := 2000000000026 * S / M2
  let L : ℝ :=
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * K * M3 / M2 ^ 2 -
      10 ^ 13 * S / M2 - 2 * 10 ^ 13 * S / M2 -
      16 * S / M2 - 10 ^ 13 * S / M2
  dsimp only
  change (M2 ^ 2 - L * M2 ^ 2) /
      mckayWormaldRegularForwardPaperScaleEndpoint n d delta ≤
    M2 ^ 2 / (4 * K * M ^ 2) *
      (1 + alpha - beta + 100000000000000 * (S / M2))
  have hL : L = beta - 42000000000058 * (S / M2) := by
    dsimp [L, E2, E3, beta]
    ring
  rw [hL]
  exact mckayWormaldDSwitching_reverseY234_paperScale_upper_ratio_normalized
    hn hd hdelta hdeltaN2 hscale hquad

/-- If `d(n) = o(√n)`, then eventually `1024 d(n)² ≤ n`. -/
theorem mckayWormaldSelectors_eventually_degree_square_scale
    (d : ℕ → ℕ)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1024 * (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
  have hbound :
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖(d n : ℝ)‖ ≤ (1 / 32 : ℝ) *
          ‖Real.sqrt (n : ℝ)‖ :=
    hdegree.bound (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with n hn _
  have hdnonneg : 0 ≤ (d n : ℝ) := by positivity
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hdnonneg,
    Real.norm_eq_abs, abs_of_nonneg hsqrt] at hn
  have hsqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := by
    rw [Real.sq_sqrt]
    exact_mod_cast (show 0 ≤ n by omega)
  nlinarith [sq_nonneg (d n : ℝ), hsqrt_sq]

/-- The normalized upper bound on the adjacent-class ratio: for degrees `4 ≤ d(n)`, `n d(n)` even
and `d(n) = o(√n)`, eventually in `n`, every class `i` with no loops, no triple links and
`0 < delta ≤ N₂` satisfies
`|C_i| / |C_i'| ≤ M₂² / (4 delta M²) · (1 + α - β + 10¹⁴ (d² + delta) / M₂)`. -/
theorem mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_paperScale_normalized
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let S : ℝ := (d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)
        let alpha : ℝ := 4 * M3 / M ^ 2 +
          8 * (i.2.1.1 : ℝ) / M
        let beta : ℝ :=
          M3 ^ 2 / (M * M2 ^ 2) + 2 * M2 ^ 2 / M ^ 3 +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2
        ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) / C) ≤
          M2 ^ 2 / (4 * (i.2.1.1 : ℝ) * M ^ 2) *
            (1 + alpha - beta + 100000000000000 * (S / M2)) := by
  have hupper :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_paperScale
      d hd hpar hdegree
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hquad := mckayWormaldSelectors_eventually_degree_square_scale d hdegree
  filter_upwards [hupper, hscale, hquad, hd] with n hupper hscale hquad hdn
  have hn : 0 < n := by omega
  intro i hi hpos hiell hit
  dsimp only
  have hupper_i := hupper i hi hpos hiell hit
  dsimp only at hupper_i
  have hfinite :=
    mckayWormaldDSwitching_reverseY234_paperScale_upper_ratio_normalized_source
      (n := n) (d := d n) (N2 := mckayWormaldN2 n (d n))
      (delta := i.2.1.1) hn hdn hpos hi hscale (hquad)
  dsimp only at hfinite
  refine hupper_i.trans ?_
  simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d n),
    Nat.cast_sub (by omega : 2 ≤ d n), Nat.cast_one, Nat.cast_ofNat] using hfinite

end
end
end Games.FeigeKilian
