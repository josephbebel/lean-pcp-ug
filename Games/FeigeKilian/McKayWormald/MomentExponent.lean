import Games.FeigeKilian.McKayWormald.GraphClass

/-!
# McKay–Wormald: degree-sequence moment exponent

This file proves the algebraic part of the second display in McKay–Wormald Theorem 5.2. For a
degree sequence `k` with `M = ∑ k_v`, `M₂ = ∑ k_v (k_v - 1)` and `M₃ = ∑ k_v (k_v - 1) (k_v - 2)`,
the exponent of Lemma 5.1 (written in `M, M₂, M₃`) and the exponent of Theorem 5.2 (written in the
average degree `k̄` and the normalized moments `ν₂, ν₃`) are not literally equal. Their difference
is part of the paper's `O(k_max³ / M)` remainder. We give the difference exactly
(`mckayWormaldMomentRewriteError`) and bound it by `2 k_max³ / M`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter Asymptotics
open scoped BigOperators

/-- The first moment `M = ∑_v k_v` of a degree sequence (twice the number of edges). -/
def mckayWormaldFirstMoment {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  ∑ v, (k v : ℝ)

/-- The second falling-factorial moment `M₂ = ∑_v k_v (k_v - 1)`. -/
def mckayWormaldSecondMoment {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  ∑ v, (k v : ℝ) * ((k v : ℝ) - 1)

/-- The third falling-factorial moment `M₃ = ∑_v k_v (k_v - 1) (k_v - 2)`. -/
def mckayWormaldThirdMoment {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  ∑ v, (k v : ℝ) * ((k v : ℝ) - 1) * ((k v : ℝ) - 2)

/-- The average degree `k̄ = M / n`. -/
def mckayWormaldAverageDegree {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  mckayWormaldFirstMoment k / (n : ℝ)

/-- The normalized second moment `ν₂ = (∑_v k_v²) / (k̄² n)`. -/
def mckayWormaldNuTwo {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  (∑ v, (k v : ℝ) ^ 2) /
    (mckayWormaldAverageDegree k ^ 2 * (n : ℝ))

/-- The normalized third moment `ν₃ = (∑_v k_v³) / (k̄³ n)`. -/
def mckayWormaldNuThree {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  (∑ v, (k v : ℝ) ^ 3) /
    (mckayWormaldAverageDegree k ^ 3 * (n : ℝ))

/-- The exponent of McKay–Wormald Lemma 5.1:
`-M₂/(2M) - M₂²/(4M²) - M₂² M₃/(2M⁴) + M₂⁴/(4M⁵) + M₃²/(6M³)`. -/
def mckayWormaldMomentExponent {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  let M := mckayWormaldFirstMoment k
  let M2 := mckayWormaldSecondMoment k
  let M3 := mckayWormaldThirdMoment k
  (-M2 / (2 * M) - M2 ^ 2 / (4 * M ^ 2) -
      M2 ^ 2 * M3 / (2 * M ^ 4) + M2 ^ 4 / (4 * M ^ 5) +
      M3 ^ 2 / (6 * M ^ 3))

/-- The second exponent display of McKay–Wormald Theorem 5.2, without its error term:
`-(k̄² ν₂² - 1)/4 - k̄³ (6 ν₂² ν₃ - 3 ν₂⁴ - 2 ν₃²)/(12 n)`. -/
def mckayWormaldTargetExponent {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  let b := mckayWormaldAverageDegree k
  let nu2 := mckayWormaldNuTwo k
  let nu3 := mckayWormaldNuThree k
  (-(b ^ 2 * nu2 ^ 2 - 1) / 4 -
    b ^ 3 * (6 * nu2 ^ 2 * nu3 - 3 * nu2 ^ 4 - 2 * nu3 ^ 2) /
      (12 * (n : ℝ)))

/-- The exact difference between the two exponents: with `a = M₂/M` and `b = M₃/M`, it is
`(6a³ + 6a² + 6a + 1 + 2b)/(12M)`. -/
def mckayWormaldMomentRewriteError {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  let M := mckayWormaldFirstMoment k
  let M2 := mckayWormaldSecondMoment k
  let M3 := mckayWormaldThirdMoment k
  let a := M2 / M
  let b := M3 / M
  (6 * a ^ 3 + 6 * a ^ 2 + 6 * a + 1 + 2 * b) / (12 * M)

/-- The raw power sums in terms of falling-factorial moments: `∑ k_v² = M₂ + M` and
`∑ k_v³ = M₃ + 3M₂ + M`. -/
theorem mckayWormaldRawMomentIdentities {n : ℕ} (k : Fin n → ℕ) :
    (∑ v, (k v : ℝ) ^ 2) =
        mckayWormaldSecondMoment k + mckayWormaldFirstMoment k ∧
      (∑ v, (k v : ℝ) ^ 3) =
        mckayWormaldThirdMoment k + 3 * mckayWormaldSecondMoment k +
          mckayWormaldFirstMoment k := by
  constructor
  · calc
      (∑ v, (k v : ℝ) ^ 2) =
          ∑ v, ((k v : ℝ) * ((k v : ℝ) - 1) + (k v : ℝ)) := by
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ = mckayWormaldSecondMoment k + mckayWormaldFirstMoment k := by
        rw [Finset.sum_add_distrib]
        rfl
  · calc
      (∑ v, (k v : ℝ) ^ 3) =
          ∑ v, ((k v : ℝ) * ((k v : ℝ) - 1) * ((k v : ℝ) - 2) +
            3 * ((k v : ℝ) * ((k v : ℝ) - 1)) + (k v : ℝ)) := by
              apply Finset.sum_congr rfl
              intro v hv
              ring
      _ = mckayWormaldThirdMoment k + 3 * mckayWormaldSecondMoment k +
          mckayWormaldFirstMoment k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [mckayWormaldThirdMoment, mckayWormaldSecondMoment,
          mckayWormaldFirstMoment, Finset.mul_sum]

/-- The falling-factorial moment `M₂` is nonnegative. -/
lemma mckayWormaldSecondMoment_nonneg {n : ℕ} (k : Fin n → ℕ) :
    0 ≤ mckayWormaldSecondMoment k := by
  unfold mckayWormaldSecondMoment
  apply Finset.sum_nonneg
  intro v hv
  by_cases hzero : k v = 0
  · simp [hzero]
  · have hone : (1 : ℝ) ≤ (k v : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
    have hsub : 0 ≤ (k v : ℝ) - 1 := by linarith
    exact mul_nonneg (by positivity) hsub

/-- The falling-factorial moment `M₃` is nonnegative. -/
lemma mckayWormaldThirdMoment_nonneg {n : ℕ} (k : Fin n → ℕ) :
    0 ≤ mckayWormaldThirdMoment k := by
  unfold mckayWormaldThirdMoment
  apply Finset.sum_nonneg
  intro v hv
  by_cases hzero : k v = 0
  · simp [hzero]
  by_cases hone : k v = 1
  · simp [hone]
  have htwo : (2 : ℝ) ≤ (k v : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ k v)
  have hsub₁ : 0 ≤ (k v : ℝ) - 1 := by linarith
  have hsub₂ : 0 ≤ (k v : ℝ) - 2 := by linarith
  exact mul_nonneg (mul_nonneg (by positivity) hsub₁) hsub₂

/-- `M₂ ≤ k_max · M`. -/
lemma mckayWormaldSecondMoment_le_max_mul_first {n : ℕ} (k : Fin n → ℕ) :
    mckayWormaldSecondMoment k ≤
      (mckayWormaldDegreeMaximum k : ℝ) * mckayWormaldFirstMoment k := by
  have hterm : ∀ v : Fin n,
      (k v : ℝ) * ((k v : ℝ) - 1) ≤
        (mckayWormaldDegreeMaximum k : ℝ) * (k v : ℝ) := by
    intro v
    by_cases hzero : k v = 0
    · simp [hzero]
    · have hone : (1 : ℝ) ≤ (k v : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
      have hk : k v ≤ mckayWormaldDegreeMaximum k :=
        Finset.le_sup (Finset.mem_univ v)
      have hkR : (k v : ℝ) ≤ (mckayWormaldDegreeMaximum k : ℝ) := by
        exact_mod_cast hk
      have hsub : (k v : ℝ) - 1 ≤
          (mckayWormaldDegreeMaximum k : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ k v)
      simpa [mul_comm] using hmul
  unfold mckayWormaldSecondMoment mckayWormaldFirstMoment
  calc
    ∑ v, (k v : ℝ) * ((k v : ℝ) - 1) ≤
        ∑ v, (mckayWormaldDegreeMaximum k : ℝ) * (k v : ℝ) :=
      Finset.sum_le_sum (fun v hv => hterm v)
    _ = (mckayWormaldDegreeMaximum k : ℝ) * ∑ v, (k v : ℝ) := by
      rw [Finset.mul_sum]

/-- `M₃ ≤ k_max² · M`. -/
lemma mckayWormaldThirdMoment_le_max_sq_mul_first {n : ℕ} (k : Fin n → ℕ) :
    mckayWormaldThirdMoment k ≤
      (mckayWormaldDegreeMaximum k : ℝ) ^ 2 * mckayWormaldFirstMoment k := by
  have hterm : ∀ v : Fin n,
      (k v : ℝ) * ((k v : ℝ) - 1) * ((k v : ℝ) - 2) ≤
        (mckayWormaldDegreeMaximum k : ℝ) ^ 2 * (k v : ℝ) := by
    intro v
    by_cases hzero : k v = 0
    · simp [hzero]
    by_cases hone : k v = 1
    · simp [hone]
    have htwo : (2 : ℝ) ≤ (k v : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ k v)
    have hk : k v ≤ mckayWormaldDegreeMaximum k :=
      Finset.le_sup (Finset.mem_univ v)
    have hkR : (k v : ℝ) ≤ (mckayWormaldDegreeMaximum k : ℝ) := by
      exact_mod_cast hk
    have hsub₁ : (k v : ℝ) - 1 ≤
        (mckayWormaldDegreeMaximum k : ℝ) := by linarith
    have hsub₂ : (k v : ℝ) - 2 ≤
        (mckayWormaldDegreeMaximum k : ℝ) := by linarith
    have hprod : ((k v : ℝ) - 1) * ((k v : ℝ) - 2) ≤
        (mckayWormaldDegreeMaximum k : ℝ) *
          (mckayWormaldDegreeMaximum k : ℝ) := by
      exact mul_le_mul hsub₁ hsub₂ (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ k v)
    nlinarith
  unfold mckayWormaldThirdMoment mckayWormaldFirstMoment
  calc
    ∑ v, (k v : ℝ) * ((k v : ℝ) - 1) * ((k v : ℝ) - 2) ≤
        ∑ v, (mckayWormaldDegreeMaximum k : ℝ) ^ 2 * (k v : ℝ) :=
      Finset.sum_le_sum (fun v hv => hterm v)
    _ = (mckayWormaldDegreeMaximum k : ℝ) ^ 2 * ∑ v, (k v : ℝ) := by
      rw [Finset.mul_sum]

/-- The rewriting in McKay–Wormald Theorem 5.2: when `M > 0`, the exponent of Lemma 5.1 equals
the exponent of Theorem 5.2 plus `mckayWormaldMomentRewriteError k`. -/
theorem mckayWormaldMomentExponent_eq_target_add_error
    {n : ℕ} (k : Fin n → ℕ) (hn : 0 < n)
    (hM : 0 < mckayWormaldFirstMoment k) :
    mckayWormaldMomentExponent k =
      mckayWormaldTargetExponent k + mckayWormaldMomentRewriteError k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn
  have hMR : 0 < mckayWormaldFirstMoment k := hM
  have hbarpos : 0 < mckayWormaldAverageDegree k := by
    dsimp [mckayWormaldAverageDegree]
    exact div_pos hMR hnR
  have hids := mckayWormaldRawMomentIdentities k
  dsimp [mckayWormaldMomentExponent, mckayWormaldTargetExponent,
    mckayWormaldNuTwo, mckayWormaldNuThree,
    mckayWormaldMomentRewriteError]
  rw [hids.1, hids.2]
  rw [show mckayWormaldAverageDegree k =
      mckayWormaldFirstMoment k / (n : ℝ) by rfl]
  field_simp [ne_of_gt hMR, ne_of_gt hnR, ne_of_gt hbarpos]
  ring

/-- An explicit form of the paper's `O(k_max³ / M)` remainder: when `M > 0`, the rewrite error
is at most `2 k_max³ / M` in absolute value. -/
theorem mckayWormaldMomentRewriteError_le_two_degree_scale
    {n : ℕ} (k : Fin n → ℕ)
    (hM : 0 < mckayWormaldFirstMoment k) :
    |mckayWormaldMomentRewriteError k| ≤
      2 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3 /
        mckayWormaldFirstMoment k := by
  have hKnat : 1 ≤ mckayWormaldDegreeMaximum k := by
    by_contra hK
    have hKzero : mckayWormaldDegreeMaximum k = 0 := by omega
    have hfirstzero : mckayWormaldFirstMoment k = 0 := by
      unfold mckayWormaldFirstMoment
      apply Finset.sum_eq_zero
      intro v hv
      have hk : k v ≤ mckayWormaldDegreeMaximum k :=
        Finset.le_sup (Finset.mem_univ v)
      have hvzero : k v = 0 := by simpa [hKzero] using hk
      simp [hvzero]
    linarith
  have hKR : (1 : ℝ) ≤ (mckayWormaldDegreeMaximum k : ℝ) := by
    exact_mod_cast hKnat
  have hMpos : 0 < mckayWormaldFirstMoment k := hM
  have h2nonneg := mckayWormaldSecondMoment_nonneg k
  have h3nonneg := mckayWormaldThirdMoment_nonneg k
  have h2le := mckayWormaldSecondMoment_le_max_mul_first k
  have h3le := mckayWormaldThirdMoment_le_max_sq_mul_first k
  let A : ℝ := mckayWormaldSecondMoment k / mckayWormaldFirstMoment k
  let B : ℝ := mckayWormaldThirdMoment k / mckayWormaldFirstMoment k
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg h2nonneg (le_of_lt hMpos)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg h3nonneg (le_of_lt hMpos)
  have hAK : A ≤ (mckayWormaldDegreeMaximum k : ℝ) := by
    dsimp [A]
    exact (div_le_iff₀ hMpos).2 h2le
  have hBK : B ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 2 := by
    dsimp [B]
    exact (div_le_iff₀ hMpos).2 h3le
  have hKleK2 : (mckayWormaldDegreeMaximum k : ℝ) ≤
      (mckayWormaldDegreeMaximum k : ℝ) ^ 2 := by
    calc
      (mckayWormaldDegreeMaximum k : ℝ) =
          (mckayWormaldDegreeMaximum k : ℝ) * 1 := by ring
      _ ≤ (mckayWormaldDegreeMaximum k : ℝ) *
          (mckayWormaldDegreeMaximum k : ℝ) :=
        mul_le_mul_of_nonneg_left hKR (by positivity)
      _ = (mckayWormaldDegreeMaximum k : ℝ) ^ 2 := by ring
  have hK2leK3 : (mckayWormaldDegreeMaximum k : ℝ) ^ 2 ≤
      (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := by
    calc
      (mckayWormaldDegreeMaximum k : ℝ) ^ 2 =
          (mckayWormaldDegreeMaximum k : ℝ) ^ 2 * 1 := by ring
      _ ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 2 *
          (mckayWormaldDegreeMaximum k : ℝ) :=
        mul_le_mul_of_nonneg_left hKR (by positivity)
      _ = (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := by ring
  have hKleK3 : (mckayWormaldDegreeMaximum k : ℝ) ≤
      (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := hKleK2.trans hK2leK3
  have hA2 : A ^ 2 ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 2 := by
    gcongr
  have hA3 : A ^ 3 ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := by
    gcongr
  have hA1 : A ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := hAK.trans hKleK3
  have hK3one : (1 : ℝ) ≤ (mckayWormaldDegreeMaximum k : ℝ) ^ 3 :=
    hKR.trans hKleK3
  have hnum :
      6 * A ^ 3 + 6 * A ^ 2 + 6 * A + 1 + 2 * B ≤
        24 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3 := by
    nlinarith
  have herror_nonneg : 0 ≤ mckayWormaldMomentRewriteError k := by
    dsimp [mckayWormaldMomentRewriteError]
    exact div_nonneg (by positivity) (by positivity)
  have herror_upper : mckayWormaldMomentRewriteError k ≤
      2 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3 /
        mckayWormaldFirstMoment k := by
    dsimp [mckayWormaldMomentRewriteError]
    change (6 * A ^ 3 + 6 * A ^ 2 + 6 * A + 1 + 2 * B) /
        (12 * mckayWormaldFirstMoment k) ≤
      2 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3 /
        mckayWormaldFirstMoment k
    rw [show 2 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3 /
        mckayWormaldFirstMoment k =
      (24 * (mckayWormaldDegreeMaximum k : ℝ) ^ 3) /
        (12 * mckayWormaldFirstMoment k) by
        field_simp [ne_of_gt hMpos]
        ring]
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hnum
  rw [abs_of_nonneg herror_nonneg]
  exact herror_upper

/-- Asymptotic form of `mckayWormaldMomentRewriteError_le_two_degree_scale`: along any filter on
which `M > 0` eventually, the rewrite error is `O(k_max³ / M)`. -/
theorem mckayWormaldMomentRewriteError_isBigO
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (hpos : ∀ᶠ i in l, 0 < mckayWormaldFirstMoment (k i)) :
    (fun i => mckayWormaldMomentRewriteError (k i)) =O[l]
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) ^ 3 /
          mckayWormaldFirstMoment (k i)) := by
  apply IsBigO.of_bound 2
  filter_upwards [hpos] with i hi
  change |mckayWormaldMomentRewriteError (k i)| ≤
    2 * |(mckayWormaldDegreeMaximum (k i) : ℝ) ^ 3 /
      mckayWormaldFirstMoment (k i)|
  have hratio : 0 ≤ (mckayWormaldDegreeMaximum (k i) : ℝ) ^ 3 /
      mckayWormaldFirstMoment (k i) := by positivity
  rw [abs_of_nonneg hratio]
  simpa [mul_div_assoc] using
    (mckayWormaldMomentRewriteError_le_two_degree_scale (k i) hi)

end
end
end Games.FeigeKilian
