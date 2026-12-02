import UniqueGames.ConstantRegime.InfluenceList.TailAware.Local
import UniqueGames.ConstantRegime.InfluenceList.TailAware.ParameterChoice

/-!
# Separated truncation for the q-ary Doob route

The high-completeness MOO/Rao route must not feed high-degree tails through the
degree-dependent `2 -> 4` constant.  This file isolates the corrected scalar
and truncation facts for the separated q-ary Doob route:

* the smoothed high-degree tail has an `L1` bound coming directly from its
  `L2` Fourier tail;
* scalar parameters are chosen in the order `degree first, then tau`, so the
  tail coefficient is independent of the degree-`d` hypercontractive constant.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

lemma qaryHypercontractive24K_pos {theta : ℝ} (htheta : 0 < theta) (d : ℕ) :
    0 < qaryHypercontractive24K theta d := by
  unfold qaryHypercontractive24K
  exact pow_pos (inv_pos.mpr htheta) _

/--
The corrected scalar closure for the truncated low-degree replacement route.

For fixed smoothing `lam < 1`, choose the degree cutoff so that the direct
Lipschitz tail `tailCoeff * lam^(d+1)` is small.  Only after `d` is fixed do we
choose the common-influence threshold `tau` small enough to beat the
degree-dependent hypercontractive constant.
-/
theorem exists_degree_tau_for_separated_truncation_error
    {lam theta tailCoeff lowCoeff eps : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (htheta : 0 < theta)
    (hlowCoeff : 0 < lowCoeff)
    (heps : 0 < eps) :
    ∃ d : ℕ, ∃ tau : ℝ,
      0 < tau ∧
        tailCoeff * lam ^ (d + 1) +
          lowCoeff * qaryHypercontractive24K theta d * Real.sqrt tau ≤ eps := by
  let M : ℝ := max 1 tailCoeff
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 tailCoeff)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have htarget_pos : 0 < eps / M := div_pos heps hM_pos
  rcases exists_degree_for_two_pow_succ_le
      (ρ := lam) (ε := eps / M) hlam0 hlam1 htarget_pos with
    ⟨d, hd⟩
  have hpow_nonneg : 0 ≤ lam ^ (d + 1) := pow_nonneg hlam0 _
  have htail_le :
      tailCoeff * lam ^ (d + 1) ≤ eps / 2 := by
    have htailCoeff_le_M : tailCoeff ≤ M := le_max_right 1 tailCoeff
    have hMtail :
        M * lam ^ (d + 1) ≤ eps / 2 := by
      have hscale_nonneg : 0 ≤ M / 2 := by positivity
      have hmul :=
        mul_le_mul_of_nonneg_left hd hscale_nonneg
      calc
        M * lam ^ (d + 1)
            = (M / 2) * (2 * lam ^ (d + 1)) := by ring
        _ ≤ (M / 2) * (eps / M) := hmul
        _ = eps / 2 := by
            field_simp [hM_ne]
    exact le_trans
      (mul_le_mul_of_nonneg_right htailCoeff_le_M hpow_nonneg)
      hMtail
  let K : ℝ := qaryHypercontractive24K theta d
  have hK_pos : 0 < K := by
    dsimp [K]
    exact qaryHypercontractive24K_pos htheta d
  have hden_pos : 0 < 2 * (lowCoeff * K) := by positivity
  let tau : ℝ := (eps / (2 * (lowCoeff * K))) ^ (2 : ℕ)
  have htau_pos : 0 < tau := by
    dsimp [tau]
    positivity
  have hquot_nonneg : 0 ≤ eps / (2 * (lowCoeff * K)) :=
    le_of_lt (div_pos heps hden_pos)
  have hsqrt_tau :
      Real.sqrt tau = eps / (2 * (lowCoeff * K)) := by
    dsimp [tau]
    rw [Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg hquot_nonneg
  have hlow_eq :
      lowCoeff * K * Real.sqrt tau = eps / 2 := by
    rw [hsqrt_tau]
    field_simp [ne_of_gt hlowCoeff, ne_of_gt hK_pos]
  refine ⟨d, tau, htau_pos, ?_⟩
  calc
    tailCoeff * lam ^ (d + 1) +
        lowCoeff * qaryHypercontractive24K theta d * Real.sqrt tau
        =
      tailCoeff * lam ^ (d + 1) + lowCoeff * K * Real.sqrt tau := by rfl
    _ ≤ eps / 2 + eps / 2 := by
          exact add_le_add htail_le (le_of_eq hlow_eq)
    _ = eps := by ring

/--
The smoothed high-degree truncation tail is controlled in `L1` by its Fourier
`L2` tail.
-/
theorem avg_abs_smoothedHighDegreePart_le_sqrt_exp_variance
    {q R : ℕ} [NeZero q] (gamma : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1) :
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeSmoothedHighDegreePart (q := q) (R := R) gamma d h x|)
      ≤
    Real.sqrt (Real.exp (-2 * gamma * (d + 1)) * longCodeVariance h) := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeSmoothedHighDegreePart (q := q) (R := R) gamma d h x|)
        ≤
      Real.sqrt (Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreePart (q := q) (R := R) gamma d h x) ^ (2 : ℕ))) :=
          Slice.avg_abs_le_sqrt_avg_sq
            (fun x : LongCodePoint q R =>
              longCodeSmoothedHighDegreePart (q := q) (R := R) gamma d h x)
    _ ≤ Real.sqrt
          (Real.exp (-2 * gamma * (d + 1)) * longCodeVariance h) :=
        Real.sqrt_le_sqrt <|
          avg_sq_smoothedHighDegreePart_le_exp
            (q := q) (R := R) gamma d h hgamma0 hgamma1

/--
For `[0,1]`-valued inputs, the smoothed high-degree tail has the expected
dimension-free exponential `L1` bound.
-/
theorem avg_abs_smoothedHighDegreePart_le_exp
    {q R : ℕ} [NeZero q] (gamma : ℝ) (d : ℕ) {h : LongCodeRealFunc q R}
    (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    (hh0 : ∀ x : LongCodePoint q R, 0 ≤ h x)
    (hh1 : ∀ x : LongCodePoint q R, h x ≤ 1) :
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeSmoothedHighDegreePart (q := q) (R := R) gamma d h x|)
      ≤
    Real.exp (-gamma * (d + 1)) := by
  have htail :=
    avg_abs_smoothedHighDegreePart_le_sqrt_exp_variance
      (q := q) (R := R) gamma d h hgamma0 hgamma1
  have hvar : longCodeVariance h ≤ 1 :=
    longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  have hmul :
      Real.exp (-2 * gamma * (d + 1)) * longCodeVariance h
        ≤ Real.exp (-2 * gamma * (d + 1)) := by
    calc
      Real.exp (-2 * gamma * (d + 1)) * longCodeVariance h
          ≤ Real.exp (-2 * gamma * (d + 1)) * 1 := by
            exact mul_le_mul_of_nonneg_left hvar (Real.exp_pos _).le
      _ = Real.exp (-2 * gamma * (d + 1)) := by ring
  have hsqrt :
      Real.sqrt (Real.exp (-2 * gamma * (d + 1)))
        = Real.exp (-gamma * (d + 1)) := by
    have hexp_sq :
        Real.exp (-2 * gamma * (d + 1))
          = (Real.exp (-gamma * (d + 1))) ^ (2 : ℕ) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_sq, Real.sqrt_sq_eq_abs]
    exact abs_of_pos (Real.exp_pos _)
  exact le_trans htail <| by
    calc
      Real.sqrt (Real.exp (-2 * gamma * (d + 1)) * longCodeVariance h)
          ≤ Real.sqrt (Real.exp (-2 * gamma * (d + 1))) :=
            Real.sqrt_le_sqrt hmul
      _ = Real.exp (-gamma * (d + 1)) := hsqrt

section
open Probability Probability.FiniteProbabilityMass

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

theorem _root_.Probability.FiniteProbabilityMass.abs_avg_le_avg_abs (prob : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    |prob.avg f| ≤ prob.avg (fun ω : Ω => |f ω|) := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    |∑ ω : Ω, prob.weight ω * f ω|
        ≤ ∑ ω : Ω, |prob.weight ω * f ω| :=
          Finset.abs_sum_le_sum_abs (fun ω : Ω => prob.weight ω * f ω) Finset.univ
    _ = ∑ ω : Ω, prob.weight ω * |f ω| := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          rw [abs_mul, abs_of_nonneg (prob.nonneg ω)]

theorem _root_.Probability.FiniteProbabilityMass.abs_avg_sub_le_avg_abs_sub
    (prob : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    |prob.avg f - prob.avg g| ≤ prob.avg (fun ω : Ω => |f ω - g ω|) := by
  have hsub :
      prob.avg f - prob.avg g = prob.avg (fun ω : Ω => f ω - g ω) := by
    unfold Probability.FiniteProbabilityMass.avg
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    ring
  rw [hsub]
  exact prob.abs_avg_le_avg_abs (fun ω : Ω => f ω - g ω)

/--
Finite weighted form of the truncation-comparison step.  The Lipschitz
constant multiplies only the direct `L1` truncation errors, not the
degree-dependent hypercontractive constant.
-/
theorem _root_.Probability.FiniteProbabilityMass.abs_pairComparison_avg_sub_le_of_lipschitz
    (prob : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (L : ℝ)
    (F F' : X → ℝ) (G G' : Y → ℝ)
    (hJ :
      ∀ x y x' y' : ℝ,
        |J x y - J x' y'| ≤ L * (|x - x'| + |y - y'|)) :
    |prob.avg (fun xy : X × Y => J (F xy.1) (G xy.2)) -
        prob.avg (fun xy : X × Y => J (F' xy.1) (G' xy.2))|
      ≤
    L * (prob.leftAvg (fun x : X => |F x - F' x|) +
      prob.rightAvg (fun y : Y => |G y - G' y|)) := by
  calc
    |prob.avg (fun xy : X × Y => J (F xy.1) (G xy.2)) -
        prob.avg (fun xy : X × Y => J (F' xy.1) (G' xy.2))|
        ≤
      prob.avg (fun xy : X × Y =>
        |J (F xy.1) (G xy.2) - J (F' xy.1) (G' xy.2)|) :=
        prob.abs_avg_sub_le_avg_abs_sub
          (fun xy : X × Y => J (F xy.1) (G xy.2))
          (fun xy : X × Y => J (F' xy.1) (G' xy.2))
    _ ≤
      prob.avg (fun xy : X × Y =>
        L * (|F xy.1 - F' xy.1| + |G xy.2 - G' xy.2|)) :=
        prob.avg_le_of_pointwise fun xy => hJ (F xy.1) (G xy.2) (F' xy.1) (G' xy.2)
    _ =
      L * (prob.leftAvg (fun x : X => |F x - F' x|) +
        prob.rightAvg (fun y : Y => |G y - G' y|)) := by
        unfold Probability.FiniteProbabilityMass.avg leftAvg rightAvg
        calc
          (∑ xy : X × Y,
              prob.weight xy *
                (L * (|F xy.1 - F' xy.1| + |G xy.2 - G' xy.2|)))
              =
            ∑ xy : X × Y,
              (L * (prob.weight xy * |F xy.1 - F' xy.1|) +
                L * (prob.weight xy * |G xy.2 - G' xy.2|)) := by
                refine Finset.sum_congr rfl ?_
                intro xy _hxy
                ring
          _ =
            L * (∑ xy : X × Y, prob.weight xy * |F xy.1 - F' xy.1|) +
              L * (∑ xy : X × Y, prob.weight xy * |G xy.2 - G' xy.2|) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ =
            L * ((∑ xy : X × Y, prob.weight xy * |F xy.1 - F' xy.1|) +
              ∑ xy : X × Y, prob.weight xy * |G xy.2 - G' xy.2|) := by
                ring

end

/--
Long-code correlated-pair version of the same Lipschitz truncation comparison.
The correlated pair marginals are uniform, so the right side is exactly the two
uniform `L1` truncation tails.
-/
theorem longCodeNoisePairMass_abs_pairComparison_avg_sub_le_of_lipschitz
    {q R : ℕ} [NeZero q] {rho L : ℝ}
    (hrho : 0 ≤ rho ∧ rho ≤ 1)
    (J : ℝ → ℝ → ℝ)
    (F F' G G' : LongCodeRealFunc q R)
    (hJ :
      ∀ x y x' y' : ℝ,
        |J x y - J x' y'| ≤ L * (|x - x'| + |y - y'|)) :
    |(longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R => J (F xy.1) (G xy.2)) -
      (longCodeNoisePairMass (q := q) (R := R) rho hrho).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R => J (F' xy.1) (G' xy.2))|
      ≤
    L * (Probability.avg (fun x : LongCodePoint q R => |F x - F' x|) +
      Probability.avg (fun y : LongCodePoint q R => |G y - G' y|)) := by
  let prob := longCodeNoisePairMass (q := q) (R := R) rho hrho
  have hmain :=
    prob.abs_pairComparison_avg_sub_le_of_lipschitz
      J L F F' G G' hJ
  have hleft :
      prob.leftAvg (fun x : LongCodePoint q R => |F x - F' x|)
        =
      Probability.avg (fun x : LongCodePoint q R => |F x - F' x|) := by
    simpa [prob, longCodeMean] using
      longCodeNoisePairMass_leftAvg_eq_mean
        (q := q) (R := R) (ρ := rho) hrho
        (fun x : LongCodePoint q R => |F x - F' x|)
  have hright :
      prob.rightAvg (fun y : LongCodePoint q R => |G y - G' y|)
        =
      Probability.avg (fun y : LongCodePoint q R => |G y - G' y|) := by
    simpa [prob, longCodeMean] using
      longCodeNoisePairMass_rightAvg_eq_mean
        (q := q) (R := R) (ρ := rho) hrho
        (fun y : LongCodePoint q R => |G y - G' y|)
  simpa [prob, hleft, hright] using hmain

end

end UniqueGames.ConstantRegime
