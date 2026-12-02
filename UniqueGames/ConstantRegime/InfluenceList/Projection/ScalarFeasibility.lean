import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scalar feasibility lemmas for the projection/Mossel front end

This file contains the real-analysis bookkeeping for the projection/Mossel
front end: once the ordinary-to-list or fractional scalar budget tends to zero,
one can choose a repetition parameter meeting any requested soundness target.
The exponential-envelope lemmas give concrete sufficient conditions.
-/

namespace UniqueGames.ConstantRegime

open Filter
open scoped Topology

noncomputable section

/-- Scalar product budget used by the ordinary-to-list reduction. -/
def scalarListSoundnessBudget (NU NV : ℕ → ℕ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (NU k : ℝ) * (NV k : ℝ) * s k

/--
Scalar product budget when natural list sizes are chosen by ceiling from real
compiler budgets.
-/
def scalarCeilListSoundnessBudget (X Y s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Nat.ceil (X k) : ℝ) * (Nat.ceil (Y k) : ℝ) * s k

/--
Ceiling conversion for real compiler budgets: if `X_k,Y_k` are nonnegative,
the ceiling-selected list product is bounded by `(X_k + 1)(Y_k + 1)s_k`.
-/
theorem scalarCeilListSoundnessBudget_le_add_one
    {X Y s : ℕ → ℝ}
    (hX : ∀ k : ℕ, 0 ≤ X k)
    (hY : ∀ k : ℕ, 0 ≤ Y k)
    (hs : ∀ k : ℕ, 0 ≤ s k)
    (k : ℕ) :
    scalarCeilListSoundnessBudget X Y s k
      ≤
    (X k + 1) * (Y k + 1) * s k := by
  have hceilX : (Nat.ceil (X k) : ℝ) ≤ X k + 1 :=
    (Nat.ceil_lt_add_one (hX k)).le
  have hceilY : (Nat.ceil (Y k) : ℝ) ≤ Y k + 1 :=
    (Nat.ceil_lt_add_one (hY k)).le
  have hceilY_nonneg : 0 ≤ (Nat.ceil (Y k) : ℝ) := by positivity
  have hXadd_nonneg : 0 ≤ X k + 1 := by linarith [hX k]
  have hYadd_nonneg : 0 ≤ Y k + 1 := by linarith [hY k]
  calc
    scalarCeilListSoundnessBudget X Y s k
        =
      ((Nat.ceil (X k) : ℝ) * (Nat.ceil (Y k) : ℝ)) * s k := by
        simp [scalarCeilListSoundnessBudget, mul_assoc]
    _ ≤
      ((X k + 1) * (Y k + 1)) * s k := by
        exact mul_le_mul
          (mul_le_mul hceilX hceilY hceilY_nonneg hXadd_nonneg)
          le_rfl (hs k) (mul_nonneg (by linarith [hX k]) hYadd_nonneg)
    _ =
      (X k + 1) * (Y k + 1) * s k := by
        ring

/--
If the real compiler envelope `(X_k+1)(Y_k+1)s_k` tends to zero, then the
actual ceiling-selected ordinary-to-list budget also tends to zero.
-/
theorem scalarCeilListSoundnessBudget_tendsto_zero_of_real_envelope
    {X Y s : ℕ → ℝ}
    (hX : ∀ k : ℕ, 0 ≤ X k)
    (hY : ∀ k : ℕ, 0 ≤ Y k)
    (hs : ∀ k : ℕ, 0 ≤ s k)
    (hlim :
      Tendsto (fun k : ℕ => (X k + 1) * (Y k + 1) * s k)
        atTop (nhds (0 : ℝ))) :
    Tendsto (scalarCeilListSoundnessBudget X Y s) atTop (nhds (0 : ℝ)) := by
  refine squeeze_zero ?hnonneg ?hupper hlim
  · intro k
    exact mul_nonneg
      (mul_nonneg (by positivity) (by positivity)) (hs k)
  · intro k
    exact scalarCeilListSoundnessBudget_le_add_one hX hY hs k

/--
Existence form for ceiling-selected compiler budgets.  This is the scalar
front-end lemma needed once a quantitative Mossel growth theorem provides a
real envelope for `X_k` and `Y_k`.
-/
theorem exists_scalarCeilListSoundnessBudget_le_of_real_envelope_tendsto_zero
    {X Y s : ℕ → ℝ}
    (hX : ∀ k : ℕ, 0 ≤ X k)
    (hY : ∀ k : ℕ, 0 ≤ Y k)
    (hs : ∀ k : ℕ, 0 ≤ s k)
    (hlim :
      Tendsto (fun k : ℕ => (X k + 1) * (Y k + 1) * s k)
        atTop (nhds (0 : ℝ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∃ k : ℕ, scalarCeilListSoundnessBudget X Y s k ≤ ν := by
  have hbudget :
      Tendsto (scalarCeilListSoundnessBudget X Y s)
        atTop (nhds (0 : ℝ)) :=
    scalarCeilListSoundnessBudget_tendsto_zero_of_real_envelope
      hX hY hs hlim
  have hlt :
      ∀ᶠ k : ℕ in atTop,
        scalarCeilListSoundnessBudget X Y s k < ν :=
    hbudget.eventually_lt_const hν
  rcases eventually_atTop.mp hlt with ⟨K, hK⟩
  exact ⟨K, le_of_lt (hK K le_rfl)⟩

/--
Real-budget exponential envelope for ceiling-selected list sizes.  If the
post-ceiling real envelope `(X_k+1)(Y_k+1)` grows at most like `A^k` and
ordinary soundness decays like `lam^k` with `A*lam < 1`, then the actual
ceiling-selected budget tends to zero.
-/
theorem scalarCeilListSoundnessBudget_tendsto_zero_of_real_exponential_envelope
    {X Y s : ℕ → ℝ} {A lam : ℝ}
    (hX : ∀ k : ℕ, 0 ≤ X k)
    (hY : ∀ k : ℕ, 0 ≤ Y k)
    (hs_nonneg : ∀ k : ℕ, 0 ≤ s k)
    (hA : 0 < A) (hlam : 0 < lam) (hAlam : A * lam < 1)
    (hXY : ∀ k : ℕ, (X k + 1) * (Y k + 1) ≤ A ^ k)
    (hs : ∀ k : ℕ, s k ≤ lam ^ k) :
    Tendsto (scalarCeilListSoundnessBudget X Y s) atTop (nhds (0 : ℝ)) := by
  have hAlam_nonneg : 0 ≤ A * lam := mul_nonneg hA.le hlam.le
  have hpow :
      Tendsto (fun k : ℕ => (A * lam) ^ k) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hAlam_nonneg hAlam
  refine squeeze_zero ?hnonneg ?hupper hpow
  · intro k
    exact mul_nonneg
      (mul_nonneg (by positivity) (by positivity)) (hs_nonneg k)
  · intro k
    have hApow_nonneg : 0 ≤ A ^ k := pow_nonneg hA.le k
    calc
      scalarCeilListSoundnessBudget X Y s k
          ≤ (X k + 1) * (Y k + 1) * s k :=
              scalarCeilListSoundnessBudget_le_add_one hX hY hs_nonneg k
      _ ≤ A ^ k * lam ^ k :=
              mul_le_mul (hXY k) (hs k) (hs_nonneg k) hApow_nonneg
      _ = (A * lam) ^ k := by
              rw [mul_pow]

/--
Existence form of the real-budget exponential envelope for ceiling-selected
list sizes.
-/
theorem exists_scalarCeilListSoundnessBudget_le_of_real_exponential_envelope
    {X Y s : ℕ → ℝ} {A lam ν : ℝ}
    (hX : ∀ k : ℕ, 0 ≤ X k)
    (hY : ∀ k : ℕ, 0 ≤ Y k)
    (hs_nonneg : ∀ k : ℕ, 0 ≤ s k)
    (hA : 0 < A) (hlam : 0 < lam) (hAlam : A * lam < 1)
    (hXY : ∀ k : ℕ, (X k + 1) * (Y k + 1) ≤ A ^ k)
    (hs : ∀ k : ℕ, s k ≤ lam ^ k)
    (hν : 0 < ν) :
    ∃ k : ℕ, scalarCeilListSoundnessBudget X Y s k ≤ ν := by
  have hbudget :
      Tendsto (scalarCeilListSoundnessBudget X Y s) atTop (nhds (0 : ℝ)) :=
    scalarCeilListSoundnessBudget_tendsto_zero_of_real_exponential_envelope
      hX hY hs_nonneg hA hlam hAlam hXY hs
  have hlt :
      ∀ᶠ k : ℕ in atTop,
        scalarCeilListSoundnessBudget X Y s k < ν :=
    hbudget.eventually_lt_const hν
  rcases eventually_atTop.mp hlt with ⟨K, hK⟩
  exact ⟨K, le_of_lt (hK K le_rfl)⟩

/--
Feasibility from convergence, in eventual form: if
`N_U(k) N_V(k) s_k → 0`, then every positive target is eventually met.
-/
theorem eventually_scalarListSoundnessBudget_le_of_tendsto_zero
    {NU NV : ℕ → ℕ} {s : ℕ → ℝ}
    (hlim :
      Tendsto (scalarListSoundnessBudget NU NV s) atTop (nhds (0 : ℝ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ k : ℕ in atTop,
      scalarListSoundnessBudget NU NV s k ≤ ν := by
  have hlt :
      ∀ᶠ k : ℕ in atTop,
        scalarListSoundnessBudget NU NV s k < ν :=
    hlim.eventually_lt_const hν
  filter_upwards [hlt] with k hk
  exact le_of_lt hk

/--
Feasibility from convergence: if `N_U(k) N_V(k) s_k → 0`, then some
parameter `k` has `N_U(k) N_V(k) s_k ≤ ν`.
-/
theorem exists_scalarListSoundnessBudget_le_of_tendsto_zero
    {NU NV : ℕ → ℕ} {s : ℕ → ℝ}
    (hlim :
      Tendsto (scalarListSoundnessBudget NU NV s) atTop (nhds (0 : ℝ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∃ k : ℕ, scalarListSoundnessBudget NU NV s k ≤ ν := by
  have hev :
      ∀ᶠ k : ℕ in atTop,
        scalarListSoundnessBudget NU NV s k ≤ ν :=
    eventually_scalarListSoundnessBudget_le_of_tendsto_zero hlim hν
  rcases eventually_atTop.mp hev with ⟨K, hK⟩
  exact ⟨K, hK K le_rfl⟩

/--
Exponential envelope feasibility: an exponential list-size envelope beaten by
exponential ordinary-soundness decay forces the ordinary-to-list scalar budget
to tend to zero.
-/
theorem scalarListSoundnessBudget_tendsto_zero_of_exponential_envelope
    (NU NV : ℕ → ℕ) (s : ℕ → ℝ) {A lam : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hAlam : A * lam < 1)
    (hNUV : ∀ k : ℕ, (NU k : ℝ) * (NV k : ℝ) ≤ A ^ k)
    (hs : ∀ k : ℕ, s k ≤ lam ^ k)
    (hs_nonneg : ∀ k : ℕ, 0 ≤ s k) :
    Tendsto (scalarListSoundnessBudget NU NV s) atTop (nhds (0 : ℝ)) := by
  have hAlam_nonneg : 0 ≤ A * lam := mul_nonneg hA.le hlam.le
  have hpow :
      Tendsto (fun k : ℕ => (A * lam) ^ k) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hAlam_nonneg hAlam
  refine squeeze_zero ?hnonneg ?hupper hpow
  · intro k
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hs_nonneg k)
  · intro k
    have hlist_nonneg : 0 ≤ (NU k : ℝ) * (NV k : ℝ) := by positivity
    have hApow_nonneg : 0 ≤ A ^ k := pow_nonneg hA.le k
    calc
      scalarListSoundnessBudget NU NV s k
          = ((NU k : ℝ) * (NV k : ℝ)) * s k := by
              simp [scalarListSoundnessBudget, mul_assoc]
      _ ≤ A ^ k * lam ^ k :=
              mul_le_mul (hNUV k) (hs k) (hs_nonneg k) hApow_nonneg
      _ = (A * lam) ^ k := by
              rw [mul_pow]

/-- Concrete existence form of exponential-envelope feasibility. -/
theorem exists_scalarListSoundnessBudget_le_of_exponential_envelope
    (NU NV : ℕ → ℕ) (s : ℕ → ℝ) {A lam ν : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hAlam : A * lam < 1)
    (hNUV : ∀ k : ℕ, (NU k : ℝ) * (NV k : ℝ) ≤ A ^ k)
    (hs : ∀ k : ℕ, s k ≤ lam ^ k)
    (hs_nonneg : ∀ k : ℕ, 0 ≤ s k)
    (hν : 0 < ν) :
    ∃ k : ℕ, scalarListSoundnessBudget NU NV s k ≤ ν := by
  exact exists_scalarListSoundnessBudget_le_of_tendsto_zero
    (NU := NU) (NV := NV) (s := s)
    (scalarListSoundnessBudget_tendsto_zero_of_exponential_envelope
      NU NV s hA hlam hAlam hNUV hs hs_nonneg)
    hν

/--
Fractional projection compiler scalar budget:
`((X_k Y_k) / κ_k) * s_k`.

In the application, `X_k = Δ_U(k) D(k) B_L(k)` and
`Y_k = Δ_V(k) B_R(k)`.
-/
def scalarFractionalSoundnessBudget
    (X Y κ s : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((X k * Y k) / κ k) * s k

/--
Eventual fractional feasibility from convergence to zero.  This is the scalar
front-end theorem for the ordinary-soundness fractional projection route.
-/
theorem eventually_scalarFractionalSoundnessBudget_le_of_tendsto_zero
    {X Y κ s : ℕ → ℝ}
    (hlim :
      Tendsto (scalarFractionalSoundnessBudget X Y κ s) atTop (nhds (0 : ℝ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ k : ℕ in atTop,
      scalarFractionalSoundnessBudget X Y κ s k ≤ ν := by
  have hlt :
      ∀ᶠ k : ℕ in atTop,
        scalarFractionalSoundnessBudget X Y κ s k < ν :=
    hlim.eventually_lt_const hν
  filter_upwards [hlt] with k hk
  exact le_of_lt hk

/--
Existence form of fractional feasibility from convergence to zero.
-/
theorem exists_scalarFractionalSoundnessBudget_le_of_tendsto_zero
    {X Y κ s : ℕ → ℝ}
    (hlim :
      Tendsto (scalarFractionalSoundnessBudget X Y κ s) atTop (nhds (0 : ℝ)))
    {ν : ℝ} (hν : 0 < ν) :
    ∃ k : ℕ, scalarFractionalSoundnessBudget X Y κ s k ≤ ν := by
  have hev :
      ∀ᶠ k : ℕ in atTop,
        scalarFractionalSoundnessBudget X Y κ s k ≤ ν :=
    eventually_scalarFractionalSoundnessBudget_le_of_tendsto_zero hlim hν
  rcases eventually_atTop.mp hev with ⟨K, hK⟩
  exact ⟨K, hK K le_rfl⟩

end

end UniqueGames.ConstantRegime
