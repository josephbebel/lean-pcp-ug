import Games.FeigeKilian.McKayWormald.Lemma35.FactorialMoment
import Mathlib.Analysis.Complex.Exponential

/-!
# McKay--Wormald: the principal `Q`/`S` comparison in `P₁`

The proof of Lemma 4.4 of McKay--Wormald introduces `S_v` after the distribution `Q_v` of the
number of double links at a vertex given by Lemma 3.5.  In this formalization `Q` denotes the
principal term of Lemma 3.5 (`mckayWormaldLemma35Q`), and its exponential error is carried by a
separate relative-error factor.  This file defines the corresponding principal term `S`
(`mckayWormaldLemma35S`), proves that `r (d - 2r) Q(r)` shifts exactly to a multiple of
`S(r - 1)`, and bounds `Q - S` and the ratio `∑ S / ∑ Q` on an explicit geometric scale, before
the exponential error factors are estimated.  Throughout, `M₂ = n d (d - 1)` and `δ` is the number
of double links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- The principal term of the paper's `S_v(r)`:
`S(r) = 2^r (δ - 1)^{(r)} (d - 3)^{(2r)} / (r! (n d (d - 1))^r)`, with `x^{(m)}` the falling
factorial and `δ` the number of double links. -/
noncomputable def mckayWormaldLemma35S (n d δ r : ℕ) : ℝ :=
  (2 : ℝ) ^ r * (((δ - 1).descFactorial r : ℕ) : ℝ) *
      (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) /
    ((r.factorial : ℝ) * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r)

/-- For `d ≥ 1`, the common denominator `r! (n d (d - 1))^r` of `Q` and `S` is nonnegative. -/
lemma mckayWormaldLemma35_common_denominator_nonneg
    {n d r : ℕ} (hd : 1 ≤ d) :
    0 ≤ (r.factorial : ℝ) *
      ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    norm_num
  have hbase : 0 ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    rw [← hcast]
    positivity
  exact mul_nonneg (by positivity) (pow_nonneg hbase _)

/-- `S(0) = Q(0)`. -/
theorem mckayWormaldLemma35S_zero_eq_Q_zero (n d δ : ℕ) :
    mckayWormaldLemma35S n d δ 0 = mckayWormaldLemma35Q n d δ 0 := by
  simp [mckayWormaldLemma35S, mckayWormaldLemma35Q]

/-- `S(r) = 0` when `d < 2r`, as for `Q`. -/
lemma mckayWormaldLemma35S_eq_zero_of_not_capacity
    {n d δ r : ℕ} (h : ¬ 2 * r ≤ d) :
    mckayWormaldLemma35S n d δ r = 0 := by
  have hlt : d < 2 * r := Nat.lt_of_not_ge h
  have hcap : d - 3 < 2 * r := by omega
  simp [mckayWormaldLemma35S,
    Nat.descFactorial_eq_zero_iff_lt.mpr hcap]

/-- For `d ≥ 1`, `S(r) ≤ Q(r)`. -/
theorem mckayWormaldLemma35S_le_Q
    {n d δ r : ℕ} (hd : 1 ≤ d) :
    mckayWormaldLemma35S n d δ r ≤ mckayWormaldLemma35Q n d δ r := by
  dsimp [mckayWormaldLemma35S, mckayWormaldLemma35Q]
  have hδ : (δ - 1).descFactorial r ≤ δ.descFactorial r :=
    Nat.descFactorial_le r (Nat.sub_le _ _)
  have hdF : (d - 3).descFactorial (2 * r) ≤ d.descFactorial (2 * r) :=
    Nat.descFactorial_le (2 * r) (Nat.sub_le _ _)
  have hδR :
      (((δ - 1).descFactorial r : ℕ) : ℝ) ≤
        ((δ.descFactorial r : ℕ) : ℝ) := by
    exact_mod_cast hδ
  have hdR :
      (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤
        ((d.descFactorial (2 * r) : ℕ) : ℝ) := by
    exact_mod_cast hdF
  have hinner :
      (((δ - 1).descFactorial r : ℕ) : ℝ) *
          (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤
        ((δ.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) := by
    exact mul_le_mul hδR hdR (by positivity) (by positivity)
  have hnum :
      (2 : ℝ) ^ r *
          (((δ - 1).descFactorial r : ℕ) : ℝ) *
            (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ r *
          ((δ.descFactorial r : ℕ) : ℝ) *
            ((d.descFactorial (2 * r) : ℕ) : ℝ) := by
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 ^ r))
  exact div_le_div_of_nonneg_right hnum
    (mckayWormaldLemma35_common_denominator_nonneg (n := n) (d := d) (r := r) hd)

/-- `δ^{(r)} = (δ - 1)^{(r)} + r (δ - 1)^{(r - 1)}` for `δ ≥ 1`. -/
lemma mckayWormald_descFactorial_sub_one (δ r : ℕ) (hδ : 1 ≤ δ) :
    δ.descFactorial r =
      (δ - 1).descFactorial r +
        r * (δ - 1).descFactorial (r - 1) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      by_cases hcap : r + 1 ≤ δ
      · by_cases hr : r = 0
        · subst hr
          simp [Nat.descFactorial_succ, hδ]
        · have hrpos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
          have hrsub : r + 1 - 1 = r := by omega
          rw [hrsub]
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
          have hC :
              (δ - 1).descFactorial r =
                (δ - r) * (δ - 1).descFactorial (r - 1) := by
            calc
              (δ - 1).descFactorial r =
                  (δ - 1).descFactorial ((r - 1) + 1) := by
                    congr 2
                    omega
              _ = ((δ - 1) - (r - 1)) *
                    (δ - 1).descFactorial (r - 1) := by
                    rw [Nat.descFactorial_succ]
              _ = (δ - r) * (δ - 1).descFactorial (r - 1) := by
                    congr 1
                    omega
          rw [ih, hC]
          have hsub : δ - 1 - r + 1 = δ - r := by omega
          rw [← hsub]
          ring
      · have hzeroA : δ.descFactorial (r + 1) = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt]
          omega
        have hzeroB : (δ - 1).descFactorial (r + 1) = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt]
          omega
        have hzeroC : (δ - 1).descFactorial r = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt]
          omega
        rw [show r + 1 - 1 = r by omega, hzeroA, hzeroB, hzeroC]
        simp

/-- For `d ≥ 3`, `d^{(m)} - (d - 3)^{(m)} ≤ 3 m d^{(m - 1)}`. -/
lemma mckayWormald_descFactorial_sub_three_le
    {d m : ℕ} (hd : 3 ≤ d) :
    (d.descFactorial m : ℝ) - ((d - 3).descFactorial m : ℝ) ≤
      3 * (m : ℝ) * ((d.descFactorial (m - 1) : ℕ) : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    norm_num
  · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hds1 : d - 1 - 1 = d - 2 := by omega
    have hds2 : d - 2 - 1 = d - 3 := by omega
    have h1 := mckayWormald_descFactorial_sub_one d m (by omega : 1 ≤ d)
    have h2raw :=
      mckayWormald_descFactorial_sub_one (d - 1) m (by omega : 1 ≤ d - 1)
    have h3raw :=
      mckayWormald_descFactorial_sub_one (d - 2) m (by omega : 1 ≤ d - 2)
    have h2 :
        (d - 1).descFactorial m =
          (d - 2).descFactorial m +
            m * (d - 2).descFactorial (m - 1) := by
      simpa [hds1] using h2raw
    have h3 :
        (d - 2).descFactorial m =
          (d - 3).descFactorial m +
            m * (d - 3).descFactorial (m - 1) := by
      simpa [hds2] using h3raw
    have hthree :
        d.descFactorial m =
          (d - 3).descFactorial m +
            m * ((d - 1).descFactorial (m - 1) +
              (d - 2).descFactorial (m - 1) +
              (d - 3).descFactorial (m - 1)) := by
      rw [h1, h2, h3]
      ring
    have hpow1 :
        ((d - 1).descFactorial (m - 1) : ℕ) ≤
          d.descFactorial (m - 1) :=
      Nat.descFactorial_le (m - 1) (Nat.sub_le d 1)
    have hpow2 :
        ((d - 2).descFactorial (m - 1) : ℕ) ≤
          d.descFactorial (m - 1) :=
      Nat.descFactorial_le (m - 1) (Nat.sub_le d 2)
    have hpow3 :
        ((d - 3).descFactorial (m - 1) : ℕ) ≤
          d.descFactorial (m - 1) :=
      Nat.descFactorial_le (m - 1) (Nat.sub_le d 3)
    rw [hthree]
    push_cast
    have hpow1R :
        ((d - 1).descFactorial (m - 1) : ℝ) ≤
          ((d.descFactorial (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow1
    have hpow2R :
        ((d - 2).descFactorial (m - 1) : ℝ) ≤
          ((d.descFactorial (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow2
    have hpow3R :
        ((d - 3).descFactorial (m - 1) : ℝ) ≤
          ((d.descFactorial (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow3
    nlinarith

/-- `a^{(r + 1)} = a (a - 1)^{(r)}`. -/
lemma mckayWormald_descFactorial_succ_shift (a r : ℕ) :
    a.descFactorial (r + 1) = a * (a - 1).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show r.succ + 1 = (r + 1) + 1 by omega]
      rw [Nat.descFactorial_succ a (r + 1)]
      rw [Nat.descFactorial_succ (a - 1) r]
      rw [ih]
      have hsub : a - (r + 1) = (a - 1) - r := by omega
      rw [hsub]
      ring

/-- `a^{(m + 3)} = a^{(3)} (a - 3)^{(m)}`. -/
lemma mckayWormald_descFactorial_add_three_shift (a m : ℕ) :
    a.descFactorial (m + 3) =
      a.descFactorial 3 * (a - 3).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show m.succ + 3 = (m + 3) + 1 by omega]
      rw [Nat.descFactorial_succ a (m + 3)]
      rw [Nat.descFactorial_succ (a - 3) m]
      rw [ih]
      have hsub : a - (m + 3) = (a - 3) - m := by omega
      rw [hsub]
      ring

/-- The weighted `Q` term shifts to the principal `S` term:
`(i + 1) (d - 2(i + 1)) Q(i + 1) = (2δ / (n d (d - 1))) d^{(3)} S(i)` when `2(i + 1) ≤ d`. -/
lemma mckayWormaldLemma35_weightedQ_succ_eq_shiftedS
    {n d δ i : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (hcap : 2 * (i + 1) ≤ d) :
    ((i + 1 : ℕ) : ℝ) * ((d - 2 * (i + 1) : ℕ) : ℝ) *
        mckayWormaldLemma35Q n d δ (i + 1) =
      (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        ((d.descFactorial 3 : ℕ) : ℝ) *
        mckayWormaldLemma35S n d δ i := by
  have hδfac := mckayWormald_descFactorial_succ_shift δ i
  have hdfac := mckayWormald_descFactorial_add_three_shift d (2 * i)
  have hcapcast :
      ((d - 2 * (i + 1) : ℕ) : ℝ) =
        (d : ℝ) - 2 * ((i : ℝ) + 1) := by
    rw [Nat.cast_sub hcap]
    norm_num
  have hstep :
      (d - 2 * (i + 1)) * d.descFactorial (2 * (i + 1)) =
        d.descFactorial 3 * (d - 3).descFactorial (2 * i) := by
    calc
      (d - 2 * (i + 1)) * d.descFactorial (2 * (i + 1)) =
          d.descFactorial (2 * (i + 1)) * (d - 2 * (i + 1)) := by
            ac_rfl
      _ = d.descFactorial (2 * (i + 1) + 1) := by
        rw [Nat.mul_comm]
        exact (Nat.descFactorial_succ d (2 * (i + 1))).symm
      _ = d.descFactorial (2 * i + 3) := by
        congr 1
      _ = d.descFactorial 3 * (d - 3).descFactorial (2 * i) := by
        exact hdfac
  have hstepR :
      ((d : ℝ) - 2 * ((i : ℝ) + 1)) *
          ((d.descFactorial (2 * (i + 1)) : ℕ) : ℝ) =
        ((d.descFactorial 3 : ℕ) : ℝ) *
          (((d - 3).descFactorial (2 * i) : ℕ) : ℝ) := by
    calc
      ((d : ℝ) - 2 * ((i : ℝ) + 1)) *
            ((d.descFactorial (2 * (i + 1)) : ℕ) : ℝ) =
          ((d - 2 * (i + 1) : ℕ) : ℝ) *
            ((d.descFactorial (2 * (i + 1)) : ℕ) : ℝ) := by
              rw [hcapcast]
      _ = (((d - 2 * (i + 1)) * d.descFactorial (2 * (i + 1)) : ℕ) : ℝ) := by
            norm_num
      _ = (((d.descFactorial 3 * (d - 3).descFactorial (2 * i) : ℕ) : ℕ) : ℝ) := by
            rw [hstep]
      _ = ((d.descFactorial 3 : ℕ) : ℝ) *
            (((d - 3).descFactorial (2 * i) : ℕ) : ℝ) := by
            norm_num
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdR : 1 < (d : ℝ) := by
    exact_mod_cast (show 1 < d by omega)
  have hbase : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    positivity
  have hI : (i : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((i.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero i)
  have hdivision {B G δR A C F w D : ℝ}
      (hB : B ≠ 0) (hG : G ≠ 0) (hF : w * F = D * C) :
      ((i : ℝ) + 1) * w *
          ((2 : ℝ) ^ (i + 1) * δR * A * F /
            (((i : ℝ) + 1) * G * B ^ (i + 1))) =
        (2 * δR / B) * D *
          ((2 : ℝ) ^ i * A * C / (G * B ^ i)) := by
    rw [pow_succ]
    field_simp [hB, hG, hI, pow_ne_zero i hB]
    calc
      _ = δR * A * B ^ (i + 1) * (w * F) := by ring
      _ = δR * A * B ^ (i + 1) * (D * C) := by rw [hF]
      _ = _ := by ring
  simp only [mckayWormaldLemma35Q, mckayWormaldLemma35S]
  rw [hδfac, Nat.factorial_succ, hcapcast]
  push_cast
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (hdivision
      (B := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
      (G := ((i.factorial : ℕ) : ℝ))
      (δR := (δ : ℝ))
      (A := (((δ - 1).descFactorial i : ℕ) : ℝ))
      (C := (((d - 3).descFactorial (2 * i) : ℕ) : ℝ))
      (F := ((d.descFactorial (2 * (i + 1)) : ℕ) : ℝ))
      (w := (d : ℝ) - 2 * ((i : ℝ) + 1))
      (D := ((d.descFactorial 3 : ℕ) : ℝ))
      hbase.ne' hfac hstepR)

/-- Summed form of the shift, with an arbitrary error factor `1 + η r` carried along:
`∑_{r ≤ δ} r (d - 2r) Q(r) (1 + η r) = (2δ / (n d (d - 1))) d^{(3)} ∑_{i < δ} S(i) (1 + η (i + 1))`.
-/
theorem mckayWormaldLemma35_weightedQ_sum_eq_shiftedS_sum
    {n d δ : ℕ} (hn : 0 < n) (hd : 3 ≤ d) (η : ℕ → ℝ) :
    (∑ r ∈ Finset.range (δ + 1),
      ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
        mckayWormaldLemma35Q n d δ r * (1 + η r)) =
      (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        ((d.descFactorial 3 : ℕ) : ℝ) *
          (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) := by
  let K : ℝ :=
    (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
      ((d.descFactorial 3 : ℕ) : ℝ)
  let f : ℕ → ℝ := fun r =>
    ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
      mckayWormaldLemma35Q n d δ r * (1 + η r)
  have hsplit :
      (∑ r ∈ Finset.range (δ + 1), f r) =
        ∑ i ∈ Finset.range δ, f (i + 1) := by
    rw [show δ + 1 = 1 + δ by omega, Finset.sum_range_add]
    simp [f]
    apply Finset.sum_congr rfl
    intro i hi
    ring_nf
  have hpoint :
      ∀ i : ℕ, f (i + 1) =
        K * (mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) := by
    intro i
    by_cases hcap : 2 * (i + 1) ≤ d
    · simpa only [f, K, mul_assoc] using
        congrArg (fun x : ℝ => x * (1 + η (i + 1)))
          (mckayWormaldLemma35_weightedQ_succ_eq_shiftedS hn hd hcap)
    · have hQzero :
          mckayWormaldLemma35Q n d δ (i + 1) = 0 :=
        mckayWormaldLemma35Q_eq_zero_of_not_capacity hcap
      have hlt : d - 3 < 2 * i := by omega
      have hSzero : mckayWormaldLemma35S n d δ i = 0 := by
        simp [mckayWormaldLemma35S,
          Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      simp [f, K, hQzero, hSzero]
  calc
    (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
          mckayWormaldLemma35Q n d δ r * (1 + η r)) =
        ∑ r ∈ Finset.range (δ + 1), f r := by rfl
    _ = ∑ i ∈ Finset.range δ, f (i + 1) := hsplit
    _ = ∑ i ∈ Finset.range δ,
        K * (mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = K * ∑ i ∈ Finset.range δ,
        mckayWormaldLemma35S n d δ i * (1 + η (i + 1)) := by
      rw [Finset.mul_sum]
    _ = _ := by rfl

/-- The same identity for ratios `F r / F 0` that equal `Q(r) (1 + η r)` for every `r ≤ δ`. -/
theorem mckayWormaldLemma35_weightedFiber_sum_eq_shiftedS_sum
    {n d δ : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (F η : ℕ → ℝ)
    (hQ : ∀ r ≤ δ,
      F r / F 0 =
        mckayWormaldLemma35Q n d δ r * (1 + η r)) :
    (∑ r ∈ Finset.range (δ + 1),
      ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
        (F r / F 0)) =
      (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        ((d.descFactorial 3 : ℕ) : ℝ) *
          (∑ i ∈ Finset.range δ,
            mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) := by
  calc
    (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) * (F r / F 0)) =
        ∑ r ∈ Finset.range (δ + 1),
          ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) *
            (mckayWormaldLemma35Q n d δ r * (1 + η r)) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrl : r < δ + 1 := Finset.mem_range.mp hr
      rw [hQ r (by omega)]
    _ = _ := by
      simpa [mul_assoc] using
        (mckayWormaldLemma35_weightedQ_sum_eq_shiftedS_sum
          (n := n) (d := d) (δ := δ) hn hd η)

/-- In a loop-free, triple-free class, no pairing has `r` double links at `v` when `d < 2r`. -/
lemma mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_card_eq_zero_of_not_capacity
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (v : Fin n) (r : ℕ) (hcap : ¬ 2 * r ≤ d) :
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card = 0 := by
  have hne :
      ¬ (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).Nonempty := by
    rintro ⟨p, hp⟩
    exact hcap
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_mem_implies_capacity
        i hiell hit v r p hp)
  exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- If each ratio `F r / F 0` with `2r ≤ d` equals `Q(r) (1 + ζ)` with `|ζ| ≤ E r`, and the ratio
vanishes for `2r > d`, then a single error function `η` with `|η r| ≤ E r` satisfies the hypothesis
of the shift identity for every `r ≤ δ`, and the shifted sum identity holds. -/
theorem mckayWormaldLemma35_weightedFiber_sum_eq_shiftedS_sum_of_capacity_relativeError
    {n d δ : ℕ} (hn : 0 < n) (hd : 3 ≤ d)
    (F E : ℕ → ℝ)
    (hrel : ∀ r ≤ δ, 2 * r ≤ d →
      ∃ ζ : ℝ,
        F r / F 0 =
          mckayWormaldLemma35Q n d δ r * (1 + ζ) ∧
        |ζ| ≤ E r)
    (hzero : ∀ r ≤ δ, ¬ 2 * r ≤ d → F r / F 0 = 0)
    (hEnonneg : ∀ r ≤ δ, 0 ≤ E r) :
    ∃ η : ℕ → ℝ,
      (∀ r ≤ δ, |η r| ≤ E r) ∧
      (∀ r ≤ δ,
        F r / F 0 =
          mckayWormaldLemma35Q n d δ r * (1 + η r)) ∧
      (∑ r ∈ Finset.range (δ + 1),
        ((r : ℕ) : ℝ) * ((d - 2 * r : ℕ) : ℝ) * (F r / F 0)) =
        (2 * (δ : ℝ) / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((d.descFactorial 3 : ℕ) : ℝ) *
            (∑ i ∈ Finset.range δ,
              mckayWormaldLemma35S n d δ i * (1 + η (i + 1))) := by
  let η : ℕ → ℝ := fun r =>
    if hr : r ≤ δ then
      if hcap : 2 * r ≤ d then Classical.choose (hrel r hr hcap) else 0
    else 0
  have hηbound : ∀ r ≤ δ, |η r| ≤ E r := by
    intro r hr
    dsimp [η]
    rw [dite_eq_left hr]
    by_cases hcap : 2 * r ≤ d
    · rw [dite_eq_left hcap]
      exact (Classical.choose_spec (hrel r hr hcap)).2
    · rw [dite_eq_right hcap]
      simpa using hEnonneg r hr
  have hQ : ∀ r ≤ δ,
      F r / F 0 =
        mckayWormaldLemma35Q n d δ r * (1 + η r) := by
    intro r hr
    dsimp [η]
    rw [dite_eq_left hr]
    by_cases hcap : 2 * r ≤ d
    · rw [dite_eq_left hcap]
      exact (Classical.choose_spec (hrel r hr hcap)).1
    · rw [dite_eq_right hcap, hzero r hr hcap]
      rw [mckayWormaldLemma35Q_eq_zero_of_not_capacity hcap]
      ring
  refine ⟨η, hηbound, hQ, ?_⟩
  exact mckayWormaldLemma35_weightedFiber_sum_eq_shiftedS_sum hn hd F η hQ

/-- The `Q_v`/`S_v` shift at one vertex: for `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually, for every
loop-free, triple-free class with `δ ≤ N₂` double links and every vertex `v`, the ratios of the
numbers of pairings with `r` and `0` double links at `v` equal `Q(r) (1 + η r)` with `η` bounded
by the Lemma 3.5 error, and their `r (d - 2r)`-weighted sum is
`(2δ / (n d (d - 1))) d^{(3)} ∑_{j < δ} S(j) (1 + η (j + 1))`. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_weighted_sum_eq_shiftedS_sum_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∀ v : Fin n,
          ∃ η : ℕ → ℝ,
            (∀ r ≤ i.2.1.1,
              |η r| ≤ mckayWormaldLemma35SelectorError n (d n) r) ∧
            (∀ r ≤ i.2.1.1,
              ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
                mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + η r)) ∧
            (∑ r ∈ Finset.range (i.2.1.1 + 1),
              ((r : ℕ) : ℝ) * ((d n - 2 * r : ℕ) : ℝ) *
                (((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
                  (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)) =
              (2 * (i.2.1.1 : ℝ) /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) *
                ((d n).descFactorial 3 : ℕ) *
                ∑ j ∈ Finset.range i.2.1.1,
                  mckayWormaldLemma35S n (d n) i.2.1.1 j *
                    (1 + η (j + 1)) := by
  have hQ :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph
      d hd hpar hdegree
  have hendpoint :=
    mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
       let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
       let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
       3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hQ, hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n hQ hsmall hdn hn
  intro i hi hiell hit v
  let F : ℕ → ℝ := fun r =>
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  let ε' : ℝ := ε / (1 - ε)
  have hεhalf : ε < (1 / 2 : ℝ) := by
    simpa [ε, A, B, S] using hsmall
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 ≤ ε := by
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n (d n) + d n + 2))
    have hdn0 : (0 : ℝ) ≤ d n := by exact_mod_cast (Nat.zero_le (d n))
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnreal.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      exact div_nonneg
        (mul_nonneg (by norm_num) (add_nonneg hdn0 hS0)) hnreal.le
    dsimp [ε]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
      (mul_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
  have hEnonneg : ∀ r ≤ i.2.1.1, 0 ≤ E r := by
    intro r hr
    have herror :=
      mckayWormaldLemma35SelectorError_nonneg_of_base hε0 hεhalf r
    simpa [E, mckayWormaldLemma35SelectorError,
      mckayWormaldLemma35SelectorBaseError, ε', ε, S, A, B] using herror
  have hrel : ∀ r ≤ i.2.1.1, 2 * r ≤ d n →
      ∃ ζ : ℝ,
        F r / F 0 =
          mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + ζ) ∧
        |ζ| ≤ E r := by
    intro r hr hcap
    have hresult := hQ i hi v r hr hiell hit hcap
    change ∃ ζ : ℝ,
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
        mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + ζ) ∧
          |ζ| ≤ mckayWormaldLemma35SelectorError n (d n) r
    exact hresult
  have hzero : ∀ r ≤ i.2.1.1, ¬ 2 * r ≤ d n → F r / F 0 = 0 := by
    intro r hr hcap
    have hcard :=
      mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_card_eq_zero_of_not_capacity
        i hiell hit v r hcap
    change
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card = 0
    rw [hcard]
    norm_num
  obtain ⟨η, hηbound, hQfiber, haggregate⟩ :=
    mckayWormaldLemma35_weightedFiber_sum_eq_shiftedS_sum_of_capacity_relativeError
      (n := n) (d := d n) (δ := i.2.1.1) hn (by omega) F E hrel hzero hEnonneg
  have hQ' : ∀ r ≤ i.2.1.1,
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
        mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + η r) := by
    simpa only [F] using hQfiber
  refine ⟨η, ?_, hQ', ?_⟩
  · simpa [E] using hηbound
  · dsimp [F] at haggregate
    exact haggregate

/-- Bound on `Q(r) - S(r)` (for `n > 0`, `d ≥ 3`, `δ ≥ 1`): it is at most
`(2^r / (r! M₂^r)) (r (δ - 1)^{(r-1)} d^{(2r)} + 3 · 2r (δ - 1)^{(r)} d^{(2r - 1)})`,
with `M₂ = n d (d - 1)`; the first term comes from the shift `δ → δ - 1` and the second from the
three shifts `d → d - 3`. -/
lemma mckayWormaldLemma35Q_sub_S_le
    {n d δ r : ℕ} (hn : 0 < n) (hd : 3 ≤ d) (hδ : 1 ≤ δ) :
    mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r ≤
      ((2 : ℝ) ^ r /
        ((r.factorial : ℝ) *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r)) *
        ((r : ℝ) *
            (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
            ((d.descFactorial (2 * r) : ℕ) : ℝ) +
          (3 : ℝ) * (2 * r : ℝ) *
            (((δ - 1).descFactorial r : ℕ) : ℝ) *
            ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) := by
  let Aδ : ℝ := (((δ.descFactorial r : ℕ) : ℝ))
  let Bδ : ℝ := (((δ - 1).descFactorial r : ℕ) : ℝ)
  let Bprev : ℝ := (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ)
  let Ad : ℝ := (((d.descFactorial (2 * r) : ℕ) : ℝ))
  let Bd : ℝ := (((d - 3).descFactorial (2 * r) : ℕ) : ℝ)
  let Dprev : ℝ := (((d.descFactorial (2 * r - 1) : ℕ) : ℝ))
  let den : ℝ :=
    (r.factorial : ℝ) * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r
  change
    (2 : ℝ) ^ r * Aδ * Ad / den -
          (2 : ℝ) ^ r * Bδ * Bd / den ≤
      ((2 : ℝ) ^ r / den) *
        ((r : ℝ) * Bprev * Ad +
          (3 : ℝ) * (2 * r : ℝ) * Bδ * Dprev)
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hdR : (1 : ℝ) < d := by
    exact_mod_cast (show 1 < d by omega)
  have hbase : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hdR.le
    have hdminus : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hdR
    exact mul_pos (mul_pos hnR hdpos) hdminus
  have hden : 0 < den := by
    dsimp [den]
    exact mul_pos (by positivity) (pow_pos hbase _)
  have hδdiff : Aδ - Bδ = (r : ℝ) * Bprev := by
    dsimp [Aδ, Bδ, Bprev]
    have h := mckayWormald_descFactorial_sub_one δ r hδ
    have hcast :
        (((δ.descFactorial r : ℕ) : ℝ)) =
          (((δ - 1).descFactorial r : ℕ) : ℝ) +
            (r : ℝ) * (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  have hdegree_diff : Ad - Bd ≤ (3 : ℝ) * (2 * r : ℝ) * Dprev := by
    dsimp [Ad, Bd, Dprev]
    simpa [Nat.cast_mul] using
      (mckayWormald_descFactorial_sub_three_le (d := d) (m := 2 * r) hd)
  have hterm :
      Bδ * (Ad - Bd) ≤
        Bδ * ((3 : ℝ) * (2 * r : ℝ) * Dprev) :=
    mul_le_mul_of_nonneg_left hdegree_diff (by positivity)
  have hterm2 :
      (2 : ℝ) ^ r * (Bδ * (Ad - Bd)) ≤
        (2 : ℝ) ^ r * (Bδ * ((3 : ℝ) * (2 * r : ℝ) * Dprev)) :=
    mul_le_mul_of_nonneg_left hterm (by positivity)
  have hnum :
      (2 : ℝ) ^ r * Aδ * Ad - (2 : ℝ) ^ r * Bδ * Bd ≤
        (2 : ℝ) ^ r *
          ((r : ℝ) * Bprev * Ad +
            (3 : ℝ) * (2 * r : ℝ) * Bδ * Dprev) := by
    calc
      (2 : ℝ) ^ r * Aδ * Ad - (2 : ℝ) ^ r * Bδ * Bd =
          (2 : ℝ) ^ r *
            ((Aδ - Bδ) * Ad + Bδ * (Ad - Bd)) := by ring
      _ = (2 : ℝ) ^ r * ((Aδ - Bδ) * Ad) +
          (2 : ℝ) ^ r * (Bδ * (Ad - Bd)) := by ring
      _ ≤ (2 : ℝ) ^ r * ((Aδ - Bδ) * Ad) +
          (2 : ℝ) ^ r * (Bδ * ((3 : ℝ) * (2 * r : ℝ) * Dprev)) :=
        add_le_add_right hterm2 _
      _ = (2 : ℝ) ^ r *
          ((r : ℝ) * Bprev * Ad +
            (3 : ℝ) * (2 * r : ℝ) * Bδ * Dprev) := by
        rw [hδdiff]
        ring
  have hrewrite :
      (2 : ℝ) ^ r * Aδ * Ad / den -
          (2 : ℝ) ^ r * Bδ * Bd / den =
        ((2 : ℝ) ^ r * Aδ * Ad -
          (2 : ℝ) ^ r * Bδ * Bd) / den := by
    field_simp [ne_of_gt hden]
  calc
    (2 : ℝ) ^ r * Aδ * Ad / den -
          (2 : ℝ) ^ r * Bδ * Bd / den =
        ((2 : ℝ) ^ r * Aδ * Ad -
          (2 : ℝ) ^ r * Bδ * Bd) / den := hrewrite
    _ ≤
        ((2 : ℝ) ^ r *
          ((r : ℝ) * Bprev * Ad +
            (3 : ℝ) * (2 * r : ℝ) * Bδ * Dprev)) / den :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = ((2 : ℝ) ^ r / den) *
        ((r : ℝ) * Bprev * Ad +
          (3 : ℝ) * (2 * r : ℝ) * Bδ * Dprev) := by
      field_simp [ne_of_gt hden]

/-- Geometric form of the previous bound: with `a = 2δd² / M₂ ≤ 1/2` and `r ≥ 1`,
`Q(r) - S(r) ≤ (2d² / M₂) a^{r-1} + (12 δ d / M₂) a^{r-1}`.  The signed difference is bounded
directly, not through an absolute-value majorant. -/
lemma mckayWormaldLemma35Q_sub_S_le_geometric_term
    {n d δ r : ℕ} (hn : 0 < n) (hd : 3 ≤ d) (hδ : 1 ≤ δ) (hr : 1 ≤ r)
    (ha :
      (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤ (1 / 2 : ℝ)) :
    mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r ≤
      ((2 : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ^ (r - 1) +
      ((12 : ℝ) * (δ : ℝ) * (d : ℝ) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
          ((2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ^ (r - 1) := by
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let a : ℝ := (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 / M2
  let c1 : ℝ := (2 : ℝ) * (d : ℝ) ^ 2 / M2
  let c2 : ℝ := (12 : ℝ) * (δ : ℝ) * (d : ℝ) / M2
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hdR : (3 : ℝ) ≤ d := by
    exact_mod_cast hd
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hdpos : (0 : ℝ) < d := by linarith
    have hdminus : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    exact mul_pos (mul_pos hnR hdpos) hdminus
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ (1 / 2 : ℝ) := by
    dsimp [a, M2]
    exact ha
  have hc1 : 0 ≤ c1 := by
    dsimp [c1]
    positivity
  have hc2 : 0 ≤ c2 := by
    dsimp [c2]
    positivity
  have hdiff := mckayWormaldLemma35Q_sub_S_le
    (n := n) (d := d) (δ := δ) (r := r) hn hd hδ
  have hdiff' :
      mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r ≤
        ((2 : ℝ) ^ r /
          ((r.factorial : ℝ) * M2 ^ r)) *
          ((r : ℝ) *
              (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
              ((d.descFactorial (2 * r) : ℕ) : ℝ) +
            (3 : ℝ) * (2 * r : ℝ) *
              (((δ - 1).descFactorial r : ℕ) : ℝ) *
              ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) := by
    simpa [M2] using hdiff
  have hδprevN :
      (δ - 1).descFactorial (r - 1) ≤ δ ^ (r - 1) :=
    (Nat.descFactorial_le (r - 1) (Nat.sub_le δ 1)).trans
      (Nat.descFactorial_le_pow δ (r - 1))
  have hδrN :
      (δ - 1).descFactorial r ≤ δ ^ r :=
    (Nat.descFactorial_le r (Nat.sub_le δ 1)).trans
      (Nat.descFactorial_le_pow δ r)
  have hd2rN :
      d.descFactorial (2 * r) ≤ d ^ (2 * r) :=
    Nat.descFactorial_le_pow d (2 * r)
  have hd2rm1N :
      d.descFactorial (2 * r - 1) ≤ d ^ (2 * r - 1) :=
    Nat.descFactorial_le_pow d (2 * r - 1)
  have hδprev :
      (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) ≤
        (δ : ℝ) ^ (r - 1) := by
    exact_mod_cast hδprevN
  have hδr :
      (((δ - 1).descFactorial r : ℕ) : ℝ) ≤
        (δ : ℝ) ^ r := by
    exact_mod_cast hδrN
  have hd2r :
      ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
        (d : ℝ) ^ (2 * r) := by
    exact_mod_cast hd2rN
  have hd2rm1 :
      ((d.descFactorial (2 * r - 1) : ℕ) : ℝ) ≤
        (d : ℝ) ^ (2 * r - 1) := by
    exact_mod_cast hd2rm1N
  have hprod1 :
      (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
        (δ : ℝ) ^ (r - 1) * (d : ℝ) ^ (2 * r) :=
    mul_le_mul hδprev hd2r (by positivity) (by positivity)
  have hprod2 :
      (((δ - 1).descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r - 1) : ℕ) : ℝ) ≤
        (δ : ℝ) ^ r * (d : ℝ) ^ (2 * r - 1) :=
    mul_le_mul hδr hd2rm1 (by positivity) (by positivity)
  have hrfac : (r : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial r
  have hnum1 :
      (r : ℝ) *
          (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) ≤
        (r.factorial : ℝ) * (δ : ℝ) ^ (r - 1) * (d : ℝ) ^ (2 * r) := by
    calc
      (r : ℝ) *
            (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
            ((d.descFactorial (2 * r) : ℕ) : ℝ) =
          (r : ℝ) *
            ((((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
              ((d.descFactorial (2 * r) : ℕ) : ℝ)) := by ring
      _ ≤ (r : ℝ) * ((δ : ℝ) ^ (r - 1) * (d : ℝ) ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ ≤ (r.factorial : ℝ) *
            ((δ : ℝ) ^ (r - 1) * (d : ℝ) ^ (2 * r)) :=
        mul_le_mul_of_nonneg_right hrfac (by positivity)
      _ = (r.factorial : ℝ) * (δ : ℝ) ^ (r - 1) *
            (d : ℝ) ^ (2 * r) := by ring
  have hnum2 :
      (3 : ℝ) * (2 * r : ℝ) *
          (((δ - 1).descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r - 1) : ℕ) : ℝ) ≤
        (6 : ℝ) * (r.factorial : ℝ) * (δ : ℝ) ^ r *
          (d : ℝ) ^ (2 * r - 1) := by
    have h6r : (6 : ℝ) * (r : ℝ) ≤
        (6 : ℝ) * (r.factorial : ℝ) := by linarith
    calc
      (3 : ℝ) * (2 * r : ℝ) *
            (((δ - 1).descFactorial r : ℕ) : ℝ) *
            ((d.descFactorial (2 * r - 1) : ℕ) : ℝ) =
          (6 : ℝ) * (r : ℝ) *
            ((((δ - 1).descFactorial r : ℕ) : ℝ) *
              ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) := by ring
      _ ≤ (6 : ℝ) * (r : ℝ) *
            ((δ : ℝ) ^ r * (d : ℝ) ^ (2 * r - 1)) :=
        mul_le_mul_of_nonneg_left hprod2 (by positivity)
      _ ≤ (6 : ℝ) * (r.factorial : ℝ) *
            ((δ : ℝ) ^ r * (d : ℝ) ^ (2 * r - 1)) :=
        mul_le_mul_of_nonneg_right h6r (by positivity)
      _ = (6 : ℝ) * (r.factorial : ℝ) * (δ : ℝ) ^ r *
            (d : ℝ) ^ (2 * r - 1) := by ring
  have hden : 0 < (r.factorial : ℝ) * M2 ^ r :=
    mul_pos (by positivity) (pow_pos hM2 _)
  have hcoef0 : 0 ≤
      (2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r) :=
    div_nonneg (by positivity) hden.le
  have hterm1eq :
      ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((r.factorial : ℝ) * (δ : ℝ) ^ (r - 1) *
            (d : ℝ) ^ (2 * r)) =
        c1 * a ^ (r - 1) := by
    dsimp [c1, a]
    have hpow2 :
        (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
      calc
        (2 : ℝ) ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = 2 ^ (r - 1) * 2 := by rw [pow_add]; norm_num
    have hpowM : M2 ^ r = M2 ^ (r - 1) * M2 := by
      calc
        M2 ^ r = M2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = M2 ^ (r - 1) * M2 := by rw [pow_add]; simp
    have hpowd :
        (d : ℝ) ^ (2 * r) =
          ((d : ℝ) ^ 2) ^ (r - 1) * (d : ℝ) ^ 2 := by
      calc
        (d : ℝ) ^ (2 * r) =
            (d : ℝ) ^ (2 * (r - 1) + 2) := by congr 1; omega
        _ = (d : ℝ) ^ (2 * (r - 1)) * (d : ℝ) ^ 2 := by rw [pow_add]
        _ = ((d : ℝ) ^ 2) ^ (r - 1) * (d : ℝ) ^ 2 := by rw [pow_mul]
    have hbasepow :
        ((2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 / M2) ^ (r - 1) =
          (2 ^ (r - 1) * (δ : ℝ) ^ (r - 1) *
            ((d : ℝ) ^ 2) ^ (r - 1)) / M2 ^ (r - 1) := by
      rw [div_pow, mul_pow, mul_pow]
    rw [hpow2, hpowM, hpowd, hbasepow]
    field_simp [ne_of_gt hM2, ne_of_gt (show (0 : ℝ) < r.factorial by positivity)]
  have hterm1 :
      ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((r : ℝ) *
              (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
              ((d.descFactorial (2 * r) : ℕ) : ℝ)) ≤
        c1 * a ^ (r - 1) := by
    calc
      _ ≤ ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((r.factorial : ℝ) * (δ : ℝ) ^ (r - 1) *
            (d : ℝ) ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left hnum1 hcoef0
      _ = c1 * a ^ (r - 1) := hterm1eq
  have hterm2eq :
      ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((6 : ℝ) * (r.factorial : ℝ) * (δ : ℝ) ^ r *
            (d : ℝ) ^ (2 * r - 1)) =
        c2 * a ^ (r - 1) := by
    dsimp [c2, a]
    have hpow2 :
        (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
      calc
        (2 : ℝ) ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = 2 ^ (r - 1) * 2 := by rw [pow_add]; norm_num
    have hpowM : M2 ^ r = M2 ^ (r - 1) * M2 := by
      calc
        M2 ^ r = M2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = M2 ^ (r - 1) * M2 := by rw [pow_add]; simp
    have hpowδ :
        (δ : ℝ) ^ r = (δ : ℝ) ^ (r - 1) * (δ : ℝ) := by
      calc
        (δ : ℝ) ^ r = (δ : ℝ) ^ ((r - 1) + 1) := by congr 1; omega
        _ = (δ : ℝ) ^ (r - 1) * (δ : ℝ) := by rw [pow_add]; simp
    have hpowd :
        (d : ℝ) ^ (2 * r - 1) =
          ((d : ℝ) ^ 2) ^ (r - 1) * (d : ℝ) := by
      calc
        (d : ℝ) ^ (2 * r - 1) =
            (d : ℝ) ^ (2 * (r - 1) + 1) := by congr 1; omega
        _ = (d : ℝ) ^ (2 * (r - 1)) * (d : ℝ) := by
          rw [pow_add]
          simp
        _ = ((d : ℝ) ^ 2) ^ (r - 1) * (d : ℝ) := by rw [pow_mul]
    have hbasepow :
        ((2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 / M2) ^ (r - 1) =
          (2 ^ (r - 1) * (δ : ℝ) ^ (r - 1) *
            ((d : ℝ) ^ 2) ^ (r - 1)) / M2 ^ (r - 1) := by
      rw [div_pow, mul_pow, mul_pow]
    rw [hpow2, hpowM, hpowδ, hpowd, hbasepow]
    field_simp [ne_of_gt hM2, ne_of_gt (show (0 : ℝ) < r.factorial by positivity)]
    ring
  have hterm2 :
      ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((3 : ℝ) * (2 * r : ℝ) *
              (((δ - 1).descFactorial r : ℕ) : ℝ) *
              ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) ≤
        c2 * a ^ (r - 1) := by
    calc
      _ ≤ ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((6 : ℝ) * (r.factorial : ℝ) * (δ : ℝ) ^ r *
            (d : ℝ) ^ (2 * r - 1)) :=
        mul_le_mul_of_nonneg_left hnum2 hcoef0
      _ = c2 * a ^ (r - 1) := hterm2eq
  calc
    mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r ≤
        ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((r : ℝ) *
              (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
              ((d.descFactorial (2 * r) : ℕ) : ℝ) +
            (3 : ℝ) * (2 * r : ℝ) *
              (((δ - 1).descFactorial r : ℕ) : ℝ) *
              ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) := hdiff'
    _ = ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((r : ℝ) *
              (((δ - 1).descFactorial (r - 1) : ℕ) : ℝ) *
              ((d.descFactorial (2 * r) : ℕ) : ℝ)) +
        ((2 : ℝ) ^ r / ((r.factorial : ℝ) * M2 ^ r)) *
          ((3 : ℝ) * (2 * r : ℝ) *
              (((δ - 1).descFactorial r : ℕ) : ℝ) *
              ((d.descFactorial (2 * r - 1) : ℕ) : ℝ)) := by ring
    _ ≤ c1 * a ^ (r - 1) + c2 * a ^ (r - 1) :=
      add_le_add hterm1 hterm2

/-- Summing the geometric bound: if `2δd² / M₂ ≤ 1/2`, then
`∑_{r ≤ δ} (Q(r) - S(r)) ≤ (4d² + 24δd) / M₂`, an explicit form of the paper's
`O(k_max (k_max + d) / M₂)` estimate.  The `r = 0` term vanishes since `S(0) = Q(0)`. -/
lemma mckayWormaldLemma35Q_sub_S_sum_le_geometric
    {n d δ : ℕ} (hn : 0 < n) (hd : 3 ≤ d) (hδ : 1 ≤ δ)
    (ha :
      (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤ (1 / 2 : ℝ)) :
    (∑ r ∈ Finset.range (δ + 1),
      (mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r)) ≤
      (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let a : ℝ := (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 / M2
  let c1 : ℝ := (2 : ℝ) * (d : ℝ) ^ 2 / M2
  let c2 : ℝ := (12 : ℝ) * (δ : ℝ) * (d : ℝ) / M2
  change (∑ r ∈ Finset.range (δ + 1),
      (mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r)) ≤
    (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) / M2
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hdR : (3 : ℝ) ≤ d := by
    exact_mod_cast hd
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hdpos : (0 : ℝ) < d := by linarith
    have hdminus : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    exact mul_pos (mul_pos hnR hdpos) hdminus
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ (1 / 2 : ℝ) := by
    dsimp [a, M2]
    exact ha
  have hc1 : 0 ≤ c1 := by
    dsimp [c1]
    positivity
  have hc2 : 0 ≤ c2 := by
    dsimp [c2]
    positivity
  have hpoint :
      ∀ r : ℕ, 1 ≤ r →
        mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r ≤
          c1 * a ^ (r - 1) + c2 * a ^ (r - 1) := by
    intro r hr
    simpa [M2, a, c1, c2] using
      (mckayWormaldLemma35Q_sub_S_le_geometric_term
        (n := n) (d := d) (δ := δ) (r := r) hn hd hδ hr ha)
  have hzero :
      mckayWormaldLemma35Q n d δ 0 - mckayWormaldLemma35S n d δ 0 = 0 := by
    simp [mckayWormaldLemma35Q, mckayWormaldLemma35S]
  have hsum_split :
      (∑ r ∈ Finset.range (δ + 1),
        (mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r)) =
      (mckayWormaldLemma35Q n d δ 0 - mckayWormaldLemma35S n d δ 0) +
        ∑ j ∈ Finset.range δ,
          (mckayWormaldLemma35Q n d δ (j + 1) -
            mckayWormaldLemma35S n d δ (j + 1)) := by
    rw [show δ + 1 = 1 + δ by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  have hgeo :
      (∑ j ∈ Finset.range δ, a ^ j) ≤ 2 := by
    simpa [show δ - 1 + 1 = δ by omega] using
      (mckayWormald_finite_geometric_sum_le_two ha0 ha1 (δ - 1))
  calc
    (∑ r ∈ Finset.range (δ + 1),
        (mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r)) =
      ∑ j ∈ Finset.range δ,
        (mckayWormaldLemma35Q n d δ (j + 1) -
          mckayWormaldLemma35S n d δ (j + 1)) := by
      rw [hsum_split, hzero, zero_add]
    _ ≤ ∑ j ∈ Finset.range δ, (c1 * a ^ j + c2 * a ^ j) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hpoint (j + 1) (by omega)
      simpa [show j + 1 - 1 = j by omega] using h
    _ = (c1 + c2) * (∑ j ∈ Finset.range δ, a ^ j) := by
      calc
        (∑ j ∈ Finset.range δ, (c1 * a ^ j + c2 * a ^ j)) =
            (∑ j ∈ Finset.range δ, c1 * a ^ j) +
              ∑ j ∈ Finset.range δ, c2 * a ^ j := by
          rw [Finset.sum_add_distrib]
        _ = c1 * (∑ j ∈ Finset.range δ, a ^ j) +
              c2 * (∑ j ∈ Finset.range δ, a ^ j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
        _ = (c1 + c2) * (∑ j ∈ Finset.range δ, a ^ j) := by ring
    _ ≤ (c1 + c2) * 2 :=
      mul_le_mul_of_nonneg_left hgeo (add_nonneg hc1 hc2)
    _ = (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) / M2 := by
      dsimp [c1, c2]
      field_simp [ne_of_gt hM2]
      ring

/-- Linearization of the two exponential error factors: for `a, b ≥ 0` and `|x|, |y| ≤ 1`,
`|a eˣ - b eʸ| ≤ |a - b| + 2a|x| + 2b|y|`, using `|eˣ - 1| ≤ 2|x|` on `[-1, 1]`. -/
lemma mckayWormaldLemma35_exponential_difference_le
    {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ (1 : ℝ)) (hy : |y| ≤ (1 : ℝ)) :
    |a * Real.exp x - b * Real.exp y| ≤
      |a - b| + 2 * a * |x| + 2 * b * |y| := by
  have hxexp : |Real.exp x - 1| ≤ 2 * |x| :=
    Real.abs_exp_sub_one_le hx
  have hyexp : |Real.exp y - 1| ≤ 2 * |y| :=
    Real.abs_exp_sub_one_le hy
  have hxa : |a * (Real.exp x - 1)| ≤ 2 * a * |x| := by
    rw [abs_mul, abs_of_nonneg ha]
    calc
      a * |Real.exp x - 1| ≤ a * (2 * |x|) :=
        mul_le_mul_of_nonneg_left hxexp ha
      _ = 2 * a * |x| := by ring
  have hya : |b * (Real.exp y - 1)| ≤ 2 * b * |y| := by
    rw [abs_mul, abs_of_nonneg hb]
    calc
      b * |Real.exp y - 1| ≤ b * (2 * |y|) :=
        mul_le_mul_of_nonneg_left hyexp hb
      _ = 2 * b * |y| := by ring
  have hinner :
      |a * (Real.exp x - 1) - b * (Real.exp y - 1)| ≤
        |a * (Real.exp x - 1)| + |b * (Real.exp y - 1)| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      (abs_sub_le (a * (Real.exp x - 1)) 0
        (b * (Real.exp y - 1)))
  calc
    |a * Real.exp x - b * Real.exp y| =
        |(a - b) + (a * (Real.exp x - 1) -
          b * (Real.exp y - 1))| := by
          congr 1
          ring
    _ ≤ |a - b| +
        |a * (Real.exp x - 1) - b * (Real.exp y - 1)| :=
      abs_add_le _ _
    _ ≤ |a - b| +
        (|a * (Real.exp x - 1)| + |b * (Real.exp y - 1)|) :=
      add_le_add (le_refl _) hinner
    _ ≤ |a - b| +
        (2 * a * |x| + 2 * b * |y|) := by
      exact add_le_add (le_refl _) (add_le_add hxa hya)
    _ = |a - b| + 2 * a * |x| + 2 * b * |y| := by ring

/-- For `d ≥ 1`, `Q(r) ≥ 0`. -/
lemma mckayWormaldLemma35Q_nonneg
    {n d δ r : ℕ} (hd : 1 ≤ d) :
    0 ≤ mckayWormaldLemma35Q n d δ r := by
  dsimp [mckayWormaldLemma35Q]
  exact div_nonneg (by positivity)
    (mckayWormaldLemma35_common_denominator_nonneg (n := n) (d := d) (r := r) hd)

/-- For `d ≥ 1`, `S(r) ≥ 0`. -/
lemma mckayWormaldLemma35S_nonneg
    {n d δ r : ℕ} (hd : 1 ≤ d) :
    0 ≤ mckayWormaldLemma35S n d δ r := by
  dsimp [mckayWormaldLemma35S]
  exact div_nonneg (by positivity)
    (mckayWormaldLemma35_common_denominator_nonneg (n := n) (d := d) (r := r) hd)

/-- For `d ≥ 1`, the ratio `∑_{r ≤ δ} S(r) / ∑_{r ≤ δ} Q(r)` lies in `[0, 1]`. -/
theorem mckayWormaldLemma35S_sum_div_Q_sum_nonneg_le_one
    {n d δ : ℕ} (hd : 1 ≤ d) :
    0 ≤
        (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ∧
      (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ≤ 1 := by
  have hS : ∀ r, 0 ≤ mckayWormaldLemma35S n d δ r := by
    intro r
    exact mckayWormaldLemma35S_nonneg hd
  have hQ : ∀ r, 0 ≤ mckayWormaldLemma35Q n d δ r := by
    intro r
    exact mckayWormaldLemma35Q_nonneg hd
  have hsumS :
      0 ≤ ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r :=
    Finset.sum_nonneg (by
      intro r hr
      exact hS r)
  have hsumQ :
      0 < ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r :=
    Finset.sum_pos' (by
      intro r hr
      exact hQ r) ⟨0, by simp, by simp [mckayWormaldLemma35Q]⟩
  constructor
  · exact div_nonneg hsumS hsumQ.le
  · apply (div_le_iff₀ hsumQ).2
    calc
      ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r ≤
          ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r := by
        apply Finset.sum_le_sum
        intro r hr
        exact mckayWormaldLemma35S_le_Q (n := n) (d := d) (δ := δ) (r := r) hd
      _ = 1 * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r) := by ring

/-- For `d ≥ 1`, the deficit `1 - ∑ S / ∑ Q` lies between `0` and `∑_{r ≤ δ} (Q(r) - S(r))`:
the `r = 0` term makes `∑ Q ≥ 1`. -/
theorem mckayWormaldLemma35S_sum_div_Q_sum_deficit_le_difference
    {n d δ : ℕ} (hd : 1 ≤ d) :
    0 ≤
        1 -
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
            (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ∧
      1 -
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
            (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ≤
        ∑ r ∈ Finset.range (δ + 1),
          (mckayWormaldLemma35Q n d δ r -
            mckayWormaldLemma35S n d δ r) := by
  let Ssum : ℝ :=
    ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r
  let Qsum : ℝ :=
    ∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r
  have hS : ∀ r, 0 ≤ mckayWormaldLemma35S n d δ r :=
    fun r => mckayWormaldLemma35S_nonneg hd
  have hQ : ∀ r, 0 ≤ mckayWormaldLemma35Q n d δ r :=
    fun r => mckayWormaldLemma35Q_nonneg hd
  have hsumQ : 0 < Qsum := by
    dsimp [Qsum]
    exact Finset.sum_pos' (fun r hr => hQ r)
      ⟨0, by simp, by simp [mckayWormaldLemma35Q]⟩
  have hQone : 1 ≤ Qsum := by
    have hQzero : mckayWormaldLemma35Q n d δ 0 = 1 := by
      simp [mckayWormaldLemma35Q]
    have hsumQ0 :
        mckayWormaldLemma35Q n d δ 0 ≤ Qsum := by
      dsimp [Qsum]
      exact Finset.single_le_sum (fun r hr => hQ r) (by simp)
    rw [hQzero] at hsumQ0
    exact hsumQ0
  have hSleQ : Ssum ≤ Qsum := by
    dsimp [Ssum, Qsum]
    exact Finset.sum_le_sum (fun r hr =>
      mckayWormaldLemma35S_le_Q hd)
  have hdiff : 0 ≤ Qsum - Ssum := sub_nonneg.mpr hSleQ
  have hdef :
      1 - Ssum / Qsum = (Qsum - Ssum) / Qsum := by
    field_simp [ne_of_gt hsumQ]
  have hnonneg : 0 ≤ 1 - Ssum / Qsum := by
    rw [hdef]
    exact div_nonneg hdiff hsumQ.le
  have hupper : (Qsum - Ssum) / Qsum ≤ Qsum - Ssum := by
    apply (div_le_iff₀ hsumQ).2
    nlinarith
  have hsumdiff :
      (∑ r ∈ Finset.range (δ + 1),
        (mckayWormaldLemma35Q n d δ r -
          mckayWormaldLemma35S n d δ r)) = Qsum - Ssum := by
    dsimp [Qsum, Ssum]
    rw [Finset.sum_sub_distrib]
  constructor
  · simpa [Ssum, Qsum] using hnonneg
  · rw [hdef, hsumdiff]
    exact hupper

/-- If `2δd² / M₂ ≤ 1/2`, then `1 - (4d² + 24δd)/M₂ ≤ ∑ S / ∑ Q ≤ 1`. -/
theorem mckayWormaldLemma35S_sum_div_Q_sum_geometric
    {n d δ : ℕ} (hn : 0 < n) (hd : 3 ≤ d) (hδ : 1 ≤ δ)
    (ha :
      (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤ (1 / 2 : ℝ)) :
    1 -
          (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤
        (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ∧
      (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ≤ 1 := by
  have hd1 : 1 ≤ d := by omega
  have hdef :=
    mckayWormaldLemma35S_sum_div_Q_sum_deficit_le_difference
      (n := n) (d := d) (δ := δ) hd1
  have hdiff :=
    mckayWormaldLemma35Q_sub_S_sum_le_geometric
      (n := n) (d := d) (δ := δ) hn hd hδ ha
  have hbound :
      1 -
          (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
            (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r) ≤
        (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :=
    hdef.2.trans hdiff
  constructor
  · linarith
  · exact
      (mckayWormaldLemma35S_sum_div_Q_sum_nonneg_le_one
        (n := n) (d := d) (δ := δ) hd1).2

/-- The principal `P₁` term for constant degree `d`:
`(nd (d - 1)(d - 2) / (nd)²) · (∑_{r ≤ δ} S(r) / ∑_{r ≤ δ} Q(r))`. -/
noncomputable def mckayWormaldRegularP1PrincipalTerm (n d δ : ℕ) : ℝ :=
  (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
      (((n * d : ℕ) : ℝ) ^ 2)) *
    ((∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35S n d δ r) /
      (∑ r ∈ Finset.range (δ + 1), mckayWormaldLemma35Q n d δ r))

/-- If `2δd² / M₂ ≤ 1/2`, the principal `P₁` term lies between
`(nd (d - 1)(d - 2) / (nd)²) (1 - (4d² + 24δd)/M₂)` and `nd (d - 1)(d - 2) / (nd)²`.  This theorem
does not relate the principal term to the cross-degree sum of `P1.UniformWeightedError`. -/
theorem mckayWormaldRegularP1PrincipalTerm_geometric
    {n d δ : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hδ : 1 ≤ δ)
    (ha :
      (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤ (1 / 2 : ℝ)) :
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
        (((n * d : ℕ) : ℝ) ^ 2)) *
        (1 -
          (4 * (d : ℝ) ^ 2 + 24 * (δ : ℝ) * (d : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) ≤
      mckayWormaldRegularP1PrincipalTerm n d δ ∧
    mckayWormaldRegularP1PrincipalTerm n d δ ≤
      (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
        (((n * d : ℕ) : ℝ) ^ 2)) := by
  have hprincipal :=
    mckayWormaldLemma35S_sum_div_Q_sum_geometric
      (n := n) (d := d) (δ := δ) hn (by omega) hδ ha
  have hscale :
      0 ≤ (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
        (((n * d : ℕ) : ℝ) ^ 2)) := by
    positivity
  constructor
  · exact mul_le_mul_of_nonneg_left hprincipal.1 hscale
  · calc
      mckayWormaldRegularP1PrincipalTerm n d δ ≤
          (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
            (((n * d : ℕ) : ℝ) ^ 2)) * (1 : ℝ) := by
        simpa [mckayWormaldRegularP1PrincipalTerm] using
          (mul_le_mul_of_nonneg_left hprincipal.2 hscale)
      _ = (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) /
          (((n * d : ℕ) : ℝ) ^ 2)) := by ring

/-- If `2δd² / M₂ ≤ 1/2`, then `∑_{r < δ} S(r) ≤ 1 + 2 (2δd² / M₂)`: the estimate
`∑ S_v = 1 + O(δ d² / M₂)` used in the paper's expansion of `P₁`. -/
lemma mckayWormaldLemma35S_sum_range_le_one_add_geometric_scale
    {n d δ : ℕ} (hn : 0 < n) (hd : 4 ≤ d) (hδ : 1 ≤ δ)
    (ha :
      (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤ (1 / 2 : ℝ)) :
    (∑ r ∈ Finset.range δ, mckayWormaldLemma35S n d δ r) ≤
      1 + 2 * ((2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 /
        ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) := by
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let a : ℝ := (2 : ℝ) * (δ : ℝ) * (d : ℝ) ^ 2 / M2
  change (∑ r ∈ Finset.range δ, mckayWormaldLemma35S n d δ r) ≤ 1 + 2 * a
  have hM2 : 0 < M2 := by
    dsimp [M2]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have hterm : ∀ r : ℕ, 1 ≤ r → r < δ →
      mckayWormaldLemma35S n d δ r ≤ a ^ r := by
    intro r hr hrd
    have hdeltaNat :
        (δ - 1).descFactorial r ≤ δ ^ r := by
      calc
        (δ - 1).descFactorial r ≤ (δ - 1) ^ r :=
          Nat.descFactorial_le_pow (δ - 1) r
        _ ≤ δ ^ r :=
          Nat.pow_le_pow_left (Nat.sub_le _ _) r
    have hdegreeNat :
        (d - 3).descFactorial (2 * r) ≤ d ^ (2 * r) := by
      calc
        (d - 3).descFactorial (2 * r) ≤ (d - 3) ^ (2 * r) :=
          Nat.descFactorial_le_pow (d - 3) (2 * r)
        _ ≤ d ^ (2 * r) :=
          Nat.pow_le_pow_left (Nat.sub_le _ _) (2 * r)
    have hdelta :
        (((δ - 1).descFactorial r : ℕ) : ℝ) ≤ (δ : ℝ) ^ r := by
      exact_mod_cast hdeltaNat
    have hdegree :
        (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * r) := by
      exact_mod_cast hdegreeNat
    have hnum :
        (2 : ℝ) ^ r *
            (((δ - 1).descFactorial r : ℕ) : ℝ) *
            (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤
          (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r := by
      calc
        _ ≤ (2 : ℝ) ^ r * (δ : ℝ) ^ r * (d : ℝ) ^ (2 * r) := by
          gcongr
        _ = (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r := by
          rw [mul_pow, mul_pow, pow_mul]
    have hfac : (1 : ℝ) ≤ (r.factorial : ℕ) := by
      have hfacnat : 1 ≤ r.factorial := by
        exact Nat.succ_le_iff.mpr (Nat.factorial_pos r)
      exact_mod_cast hfacnat
    have hden : 0 < (r.factorial : ℕ) * M2 ^ r := by
      positivity
    have hcancel :
        a ^ r * ((r.factorial : ℕ) : ℝ) * M2 ^ r =
          (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r * (r.factorial : ℕ) := by
      dsimp [a]
      rw [div_pow]
      field_simp [ne_of_gt hM2]
    dsimp [mckayWormaldLemma35S]
    apply (div_le_iff₀ hden).2
    calc
      (2 : ℝ) ^ r *
          (((δ - 1).descFactorial r : ℕ) : ℝ) *
          (((d - 3).descFactorial (2 * r) : ℕ) : ℝ) ≤
          (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r := hnum
      _ ≤ (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r *
          ((r.factorial : ℕ) : ℝ) := by
        have hpow : 0 ≤ (2 * (δ : ℝ) * (d : ℝ) ^ 2) ^ r := by
          positivity
        nlinarith
      _ = a ^ r * (((r.factorial : ℕ) : ℝ) * M2 ^ r) := by
        rw [← hcancel]
        ring
  have hsplit :
      (∑ r ∈ Finset.range δ, mckayWormaldLemma35S n d δ r) =
        mckayWormaldLemma35S n d δ 0 +
          ∑ r ∈ Finset.range (δ - 1),
            mckayWormaldLemma35S n d δ (1 + r) := by
    have h := Finset.sum_range_add
      (fun r : ℕ => mckayWormaldLemma35S n d δ r) 1 (δ - 1)
    rw [show 1 + (δ - 1) = δ by omega] at h
    simpa [Finset.sum_range_succ] using h
  have htail :
      (∑ r ∈ Finset.range (δ - 1),
          mckayWormaldLemma35S n d δ (1 + r)) ≤
        ∑ r ∈ Finset.range (δ - 1), a ^ (1 + r) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrl : 1 ≤ 1 + r := by omega
    have hrd : 1 + r < δ := by
      have hr' := Finset.mem_range.mp hr
      exact (Nat.lt_sub_iff_add_lt').mp hr'
    exact hterm (1 + r) hrl hrd
  have hgeom :
      (∑ r ∈ Finset.range (δ - 1), a ^ r) ≤ 2 := by
    have hsubset : Finset.range (δ - 1) ⊆ Finset.range ((δ - 1) + 1) := by
      intro r hr
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
    have hnonneg : ∀ r ∈ Finset.range ((δ - 1) + 1), 0 ≤ a ^ r := by
      intro r hr
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun r hr hnot => hnonneg r hr)).trans
      (mckayWormald_finite_geometric_sum_le_two ha0 ha (δ - 1))
  have hpowfactor :
      (∑ r ∈ Finset.range (δ - 1), a ^ (1 + r)) =
        a * (∑ r ∈ Finset.range (δ - 1), a ^ r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simpa [Nat.add_comm] using (pow_succ' a r)
  have hzero : mckayWormaldLemma35S n d δ 0 = 1 := by
    simp [mckayWormaldLemma35S]
  have htail' :
      mckayWormaldLemma35S n d δ 0 +
          ∑ r ∈ Finset.range (δ - 1),
            mckayWormaldLemma35S n d δ (1 + r) ≤
        1 + ∑ r ∈ Finset.range (δ - 1), a ^ (1 + r) := by
    rw [hzero]
    simpa [add_comm] using add_le_add_left htail 1
  rw [hsplit]
  calc
    mckayWormaldLemma35S n d δ 0 +
          ∑ r ∈ Finset.range (δ - 1),
            mckayWormaldLemma35S n d δ (1 + r) ≤
        1 + ∑ r ∈ Finset.range (δ - 1), a ^ (1 + r) := htail'
    _ = 1 + a * (∑ r ∈ Finset.range (δ - 1), a ^ r) := by rw [hpowfactor]
    _ ≤ 1 + 2 * a := by
      nlinarith [hgeom]

/-- For `4 ≤ d = o(√n)`, eventually every `1 ≤ δ ≤ N₂` satisfies
`1 - (4d² + 24δd)/M₂ ≤ ∑ S / ∑ Q ≤ 1`.  This concerns the principal terms only; the paper's
exponential error factors are not included. -/
theorem mckayWormaldN2_eventually_principalRatio_geometric
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℕ, 1 ≤ δ → δ ≤ mckayWormaldN2 n (d n) →
        1 -
              (4 * (d n : ℝ) ^ 2 + 24 * (δ : ℝ) * (d n : ℝ)) /
                ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤
            (∑ r ∈ Finset.range (δ + 1),
              mckayWormaldLemma35S n (d n) δ r) /
              (∑ r ∈ Finset.range (δ + 1),
                mckayWormaldLemma35Q n (d n) δ r) ∧
          (∑ r ∈ Finset.range (δ + 1),
              mckayWormaldLemma35S n (d n) δ r) /
              (∑ r ∈ Finset.range (δ + 1),
                mckayWormaldLemma35Q n (d n) δ r) ≤ 1 := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) <
        (1 / 2 : ℝ) := by
    filter_upwards [(tendsto_order.1 hN2).2 (1 / 8 : ℝ) (by norm_num)] with n hn
    calc
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) =
          4 * (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
      _ < 4 * (1 / 8 : ℝ) := by nlinarith
      _ = (1 / 2 : ℝ) := by norm_num
  filter_upwards [hsmall, hd, eventually_gt_atTop (0 : ℕ)] with n hsmall hdn hn
  intro δ hδ hδN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hN2num :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.le_succ (mckayWormaldN2 n (d n))
    · norm_num
  have hN2quot :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hN2num hnR.le
  have hN2ha :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        (1 / 2 : ℝ) :=
    hN2quot.trans hsmall.le
  have hδnum :
      (4 : ℝ) * (δ : ℝ) ≤ 4 * (mckayWormaldN2 n (d n) : ℝ) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hδN) (by norm_num)
  have hδha :
      (4 : ℝ) * (δ : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) :=
    (div_le_div_of_nonneg_right hδnum hnR.le).trans hN2ha
  have hδlarge : (8 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by
    have h := (div_le_iff₀ hnR).mp hδha
    nlinarith
  have hdm1 : 0 < (d n : ℝ) - 1 := by linarith
  have hden : 0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    positivity
  have hdshift : (d n : ℝ) ≤ 2 * ((d n : ℝ) - 1) := by linarith
  have hleft :
      2 * (δ : ℝ) * (d n : ℝ) ^ 2 ≤
        4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hdshift
      (by positivity : (0 : ℝ) ≤ 2 * (δ : ℝ) * (d n : ℝ))
    calc
      2 * (δ : ℝ) * (d n : ℝ) ^ 2 =
          (2 * (δ : ℝ) * (d n : ℝ)) * (d n : ℝ) := by ring
      _ ≤ (2 * (δ : ℝ) * (d n : ℝ)) * (2 * ((d n : ℝ) - 1)) := h
      _ = 4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by ring
  have hright :
      4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) ≤
        (1 / 2 : ℝ) * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) := by
    have hfactor : 0 ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hδlarge hfactor
    nlinarith
  have ha :
      (2 : ℝ) * (δ : ℝ) * (d n : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    exact hleft.trans hright
  exact mckayWormaldLemma35S_sum_div_Q_sum_geometric
    (n := n) (d := d n) (δ := δ) hn (by omega) (by omega) ha

/-- For `4 ≤ d = o(√n)`, eventually every `1 ≤ δ ≤ N₂` satisfies
`∑_{r < δ} S(r) ≤ 1 + 2 (2δd² / M₂)`, with the bound depending on `δ`. -/
theorem mckayWormaldSelectors_eventually_S_sum_range_le_one_add_geometric_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℕ, 1 ≤ δ → δ ≤ mckayWormaldN2 n (d n) →
        (∑ r ∈ Finset.range δ,
          mckayWormaldLemma35S n (d n) δ r) ≤
          1 + 2 * ((2 : ℝ) * (δ : ℝ) * (d n : ℝ) ^ 2 /
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) <
        (1 / 2 : ℝ) := by
    filter_upwards [(tendsto_order.1 hN2).2 (1 / 8 : ℝ) (by norm_num)] with n hn
    calc
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) =
          4 * (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
      _ < 4 * (1 / 8 : ℝ) := by nlinarith
      _ = (1 / 2 : ℝ) := by norm_num
  filter_upwards [hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n hsmall hdn hn
  intro δ hδ hδN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hN2num :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.le_succ (mckayWormaldN2 n (d n))
    · norm_num
  have hN2quot :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hN2num hnR.le
  have hN2ha :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        (1 / 2 : ℝ) :=
    hN2quot.trans hsmall.le
  have hδnum :
      (4 : ℝ) * (δ : ℝ) ≤ 4 * (mckayWormaldN2 n (d n) : ℝ) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hδN) (by norm_num)
  have hδha :
      (4 : ℝ) * (δ : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) :=
    (div_le_div_of_nonneg_right hδnum hnR.le).trans hN2ha
  have hδlarge : (8 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by
    have h := (div_le_iff₀ hnR).mp hδha
    nlinarith
  have hdm1 : 0 < (d n : ℝ) - 1 := by linarith
  have hden : 0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    positivity
  have hdshift : (d n : ℝ) ≤ 2 * ((d n : ℝ) - 1) := by linarith
  have hleft :
      2 * (δ : ℝ) * (d n : ℝ) ^ 2 ≤
        4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hdshift
      (by positivity : (0 : ℝ) ≤ 2 * (δ : ℝ) * (d n : ℝ))
    calc
      2 * (δ : ℝ) * (d n : ℝ) ^ 2 =
          (2 * (δ : ℝ) * (d n : ℝ)) * (d n : ℝ) := by ring
      _ ≤ (2 * (δ : ℝ) * (d n : ℝ)) * (2 * ((d n : ℝ) - 1)) := h
      _ = 4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by ring
  have hright :
      4 * (δ : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) ≤
        (1 / 2 : ℝ) * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) := by
    have hfactor : 0 ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hδlarge hfactor
    nlinarith
  have ha :
      (2 : ℝ) * (δ : ℝ) * (d n : ℝ) ^ 2 /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    exact hleft.trans hright
  exact mckayWormaldLemma35S_sum_range_le_one_add_geometric_scale
    (n := n) (d := d n) (δ := δ) hn hdn hδ ha

/-- The linearization with a common bound: for `a, b ≥ 0`, `z ≤ 1` and `|x|, |y| ≤ z`,
`|a eˣ - b eʸ| ≤ |a - b| + 2az + 2bz`. -/
lemma mckayWormaldLemma35_exponential_difference_le_of_common_bound
    {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz1 : z ≤ 1) (hx : |x| ≤ z) (hy : |y| ≤ z) :
    |a * Real.exp x - b * Real.exp y| ≤
      |a - b| + 2 * a * z + 2 * b * z := by
  have hx1 : |x| ≤ 1 := le_trans hx hz1
  have hy1 : |y| ≤ 1 := le_trans hy hz1
  have hbase := mckayWormaldLemma35_exponential_difference_le ha hb hx1 hy1
  have hxa : 2 * a * |x| ≤ 2 * a * z := by
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hyb : 2 * b * |y| ≤ 2 * b * z := by
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- Summed linearization: if `|x r|, |y r| ≤ z ≤ 1` for all `r ≤ δ`, then
`|∑_{r ≤ δ} (Q(r) e^{x r} - S(r) e^{y r})| ≤ ∑ |Q(r) - S(r)| + 2z ∑ Q(r) + 2z ∑ S(r)`. -/
lemma mckayWormaldLemma35_exponential_sum_difference_le_of_common_bound
    {n d δ : ℕ} {x y : ℕ → ℝ} {z : ℝ}
    (hd : 1 ≤ d) (hz1 : z ≤ 1)
    (hx : ∀ r ≤ δ, |x r| ≤ z)
    (hy : ∀ r ≤ δ, |y r| ≤ z) :
    |∑ r ∈ Finset.range (δ + 1),
        (mckayWormaldLemma35Q n d δ r * Real.exp (x r) -
          mckayWormaldLemma35S n d δ r * Real.exp (y r))| ≤
      (∑ r ∈ Finset.range (δ + 1),
          |mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r|) +
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r) +
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35S n d δ r) := by
  have hpoint :
      ∀ r ∈ Finset.range (δ + 1),
        |mckayWormaldLemma35Q n d δ r * Real.exp (x r) -
            mckayWormaldLemma35S n d δ r * Real.exp (y r)| ≤
          |mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r| +
            2 * mckayWormaldLemma35Q n d δ r * z +
            2 * mckayWormaldLemma35S n d δ r * z := by
    intro r hr
    have hrl : r ≤ δ := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    exact
      mckayWormaldLemma35_exponential_difference_le_of_common_bound
        (ha := mckayWormaldLemma35Q_nonneg hd)
        (hb := mckayWormaldLemma35S_nonneg hd)
        hz1 (hx r hrl) (hy r hrl)
  have hQfactor :
      (∑ r ∈ Finset.range (δ + 1),
          2 * mckayWormaldLemma35Q n d δ r * z) =
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r) := by
    calc
      (∑ r ∈ Finset.range (δ + 1),
          2 * mckayWormaldLemma35Q n d δ r * z) =
          ∑ r ∈ Finset.range (δ + 1),
            (2 * z) * mckayWormaldLemma35Q n d δ r := by
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = 2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r) := by
        rw [Finset.mul_sum]
  have hSfactor :
      (∑ r ∈ Finset.range (δ + 1),
          2 * mckayWormaldLemma35S n d δ r * z) =
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35S n d δ r) := by
    calc
      (∑ r ∈ Finset.range (δ + 1),
          2 * mckayWormaldLemma35S n d δ r * z) =
          ∑ r ∈ Finset.range (δ + 1),
            (2 * z) * mckayWormaldLemma35S n d δ r := by
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = 2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35S n d δ r) := by
        rw [Finset.mul_sum]
  calc
    |∑ r ∈ Finset.range (δ + 1),
        (mckayWormaldLemma35Q n d δ r * Real.exp (x r) -
          mckayWormaldLemma35S n d δ r * Real.exp (y r))| ≤
        ∑ r ∈ Finset.range (δ + 1),
          |mckayWormaldLemma35Q n d δ r * Real.exp (x r) -
            mckayWormaldLemma35S n d δ r * Real.exp (y r)| :=
      Finset.abs_sum_le_sum_abs
        (fun r =>
          mckayWormaldLemma35Q n d δ r * Real.exp (x r) -
            mckayWormaldLemma35S n d δ r * Real.exp (y r))
        (Finset.range (δ + 1))
    _ ≤ ∑ r ∈ Finset.range (δ + 1),
        (|mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r| +
          2 * mckayWormaldLemma35Q n d δ r * z +
          2 * mckayWormaldLemma35S n d δ r * z) := by
      exact Finset.sum_le_sum (fun r hr => hpoint r hr)
    _ = (∑ r ∈ Finset.range (δ + 1),
          |mckayWormaldLemma35Q n d δ r - mckayWormaldLemma35S n d δ r|) +
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35Q n d δ r) +
        2 * z * (∑ r ∈ Finset.range (δ + 1),
          mckayWormaldLemma35S n d δ r) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hQfactor, hSfactor]

end
end
end Games.FeigeKilian
