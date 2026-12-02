import UniqueGames.AKKSTV.Basic
import UniqueGames.AKKSTV.Section2.Matching

/-!
# Lemma 2.2: the low-distortion embedding of `ρ` (the tensoring trick)

Reference: Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, §2.4.

For a vector labeling `{uᵢ}` and an even `t ≥ 2`, the paper forms

`V_u = k^{-1/2} ∑ᵢ ‖uᵢ‖ ūᵢ^{⊗t}`

and shows `(1/2t)‖V_u − V_v‖² ≤ ρ(u,v) ≤ ‖V_u − V_v‖² + O(2^{−t/2})`.

Here the SDP vectors are first written in coordinates (`UniqueGames.AKKSTV.exists_coords`), so
that the tensor power is the explicit function `φ ↦ ∏ₛ a (φ s)` of `UniqueGames.AKKSTV.tpow`; the
normalization is `∑ᵢ ‖uᵢ‖² = 1`, so the factor `k^{-1/2}` disappears and `V_u` is a unit vector.

Two constants differ from the paper's, in the sharper direction:

* `bigV_sqd_le` (Claim 2.8) gives `‖V_u − V_v‖² ≤ 2t·ρ(u,v)`;
* `rho_le_bigV_sqd` (Claim 2.9) gives `ρ(u,v) ≤ ½‖V_u − V_v‖² + 2·2^{−t/2}`, with the *explicit*
  constant `2` in place of the paper's `O(·)`.

The proof of Claim 2.9 replaces the paper's sorting argument (bound the `j`-th largest entry of a
row by `j^{−t/2}` and sum the tail of a `p`-series) by the one-line estimate
`c^{t/2} ≤ c · (1/2)^{t/2−1}` valid for `c ≤ 1/2`; combined with Bessel's inequality
`∑ⱼ ⟪ūᵢ, v̄ⱼ⟫² ≤ 1` this bounds a row sum by `2·2^{−t/2}` directly.
-/

namespace UniqueGames.AKKSTV

open SDP

open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : VectorLabeling V Lab H) {d : ℕ} (c : V → Lab → (Fin d → ℝ))

/-! ## The normalized coordinate vectors `ūᵢ` and their pairwise cosines -/

/-- The coordinate vector of `ūᵢ = uᵢ/‖uᵢ‖` (which is `0` when `uᵢ = 0`). -/
def ncoord (u : V) (i : Lab) : Fin d → ℝ := fun x => (‖L.vec u i‖)⁻¹ * c u i x

/-- The cosine `⟪ūᵢ, v̄ⱼ⟫` between the normalized coordinate vectors of `uᵢ` and `vⱼ`. -/
def cosine (u : V) (i : Lab) (v : V) (j : Lab) : ℝ := ip (ncoord L c u i) (ncoord L c v j)

variable (hc : ∀ u i v j, ip (c u i) (c v j) = ⟪L.vec u i, L.vec v j⟫_ℝ)

include hc in
theorem cosine_eq (u : V) (i : Lab) (v : V) (j : Lab) :
    cosine L c u i v j = (‖L.vec u i‖)⁻¹ * (‖L.vec v j‖)⁻¹ * ⟪L.vec u i, L.vec v j⟫_ℝ := by
  unfold cosine ncoord
  rw [ip_smul_smul, hc]

theorem cosine_comm (u : V) (i : Lab) (v : V) (j : Lab) :
    cosine L c u i v j = cosine L c v j u i :=
  ip_comm _ _

include hc in
/-- `‖uᵢ‖·‖vⱼ‖·⟪ūᵢ, v̄ⱼ⟫ = ⟪uᵢ, vⱼ⟫`, including when either vector vanishes. -/
theorem norm_mul_norm_mul_cosine (u : V) (i : Lab) (v : V) (j : Lab) :
    ‖L.vec u i‖ * ‖L.vec v j‖ * cosine L c u i v j = ⟪L.vec u i, L.vec v j⟫_ℝ := by
  rcases eq_or_ne (L.vec u i) 0 with h | h
  · simp [cosine_eq L c hc, h]
  rcases eq_or_ne (L.vec v j) 0 with h' | h'
  · simp [cosine_eq L c hc, h']
  have hu : ‖L.vec u i‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hv : ‖L.vec v j‖ ≠ 0 := norm_ne_zero_iff.mpr h'
  rw [cosine_eq L c hc]
  field_simp

include hc in
theorem cosine_nonneg (u : V) (i : Lab) (v : V) (j : Lab) : 0 ≤ cosine L c u i v j := by
  rw [cosine_eq L c hc]
  have := L.nonneg u v i j
  positivity

include hc in
/-- The normalized coordinate vectors have norm `1` (or `0`, for a vanishing SDP vector). -/
theorem ip_ncoord_self_le_one (u : V) (i : Lab) :
    ip (ncoord L c u i) (ncoord L c u i) ≤ 1 := by
  unfold ncoord
  rw [ip_smul_smul, hc, real_inner_self_eq_norm_sq]
  rcases eq_or_ne (‖L.vec u i‖) 0 with h | h
  · simp [h]
  · have hx : ‖L.vec u i‖⁻¹ * ‖L.vec u i‖⁻¹ * ‖L.vec u i‖ ^ 2 = 1 := by field_simp
    exact le_of_eq hx

include hc in
/-- Distinct labels at a vertex have orthogonal normalized coordinate vectors. -/
theorem ip_ncoord_orth (u : V) (i j : Lab) (hij : i ≠ j) :
    ip (ncoord L c u i) (ncoord L c u j) = 0 := by
  unfold ncoord
  rw [ip_smul_smul, hc, L.orthogonal u i j hij, mul_zero]

include hc in
/-- **Bessel's inequality along a row**: `∑ⱼ ⟪ūᵢ, v̄ⱼ⟫² ≤ 1`. -/
theorem sum_cosine_sq_le_one_row (u : V) (i : Lab) (v : V) :
    ∑ j, (cosine L c u i v j) ^ 2 ≤ 1 := by
  refine le_trans ?_ (ip_ncoord_self_le_one L c hc u i)
  exact bessel (ncoord L c u i) (fun j => ncoord L c v j)
    (fun j j' hjj' => ip_ncoord_orth L c hc v j j' hjj')
    (fun j => ip_ncoord_self_le_one L c hc v j)

include hc in
/-- **Bessel's inequality along a column**: `∑ᵢ ⟪ūᵢ, v̄ⱼ⟫² ≤ 1`. -/
theorem sum_cosine_sq_le_one_col (u : V) (v : V) (j : Lab) :
    ∑ i, (cosine L c u i v j) ^ 2 ≤ 1 := by
  have h : ∀ i, cosine L c u i v j = cosine L c v j u i := fun i => cosine_comm L c u i v j
  rw [Finset.sum_congr rfl fun i _ => by rw [h i]]
  exact sum_cosine_sq_le_one_row L c hc v j u

include hc in
/-- `⟪ūᵢ, v̄ⱼ⟫ ≤ 1`. -/
theorem cosine_le_one (u : V) (i : Lab) (v : V) (j : Lab) : cosine L c u i v j ≤ 1 := by
  have hsq : (cosine L c u i v j) ^ 2 ≤ 1 := by
    refine le_trans ?_ (sum_cosine_sq_le_one_row L c hc u i v)
    exact Finset.single_le_sum (f := fun j => (cosine L c u i v j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [cosine_nonneg L c hc u i v j]

/-! ## The tensored vectors `V_u` -/

/-- **`V_u = ∑ᵢ ‖uᵢ‖ ūᵢ^{⊗t}`**, in coordinates.  (The paper's `k^{-1/2}` is absent because the
normalization here is `∑ᵢ ‖uᵢ‖² = 1` rather than `= k`.) -/
def bigV (t : ℕ) (u : V) : (Fin t → Fin d) → ℝ :=
  lc (fun i => ‖L.vec u i‖) (fun i => tpow t (ncoord L c u i))

/-- `⟪V_u, V_v⟫ = ∑_{i,j} ‖uᵢ‖‖vⱼ‖⟪ūᵢ, v̄ⱼ⟫^t` — AKKSTV equation (8). -/
theorem ip_bigV_bigV (t : ℕ) (u v : V) :
    ip (bigV L c t u) (bigV L c t v)
      = ∑ i, ∑ j, ‖L.vec u i‖ * ‖L.vec v j‖ * (cosine L c u i v j) ^ t := by
  unfold bigV
  rw [ip_lc_lc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [ip_tpow_tpow]
    rfl

include hc in
/-- `⟪ūᵢ, ūᵢ⟫ = 1` for a nonzero SDP vector. -/
theorem cosine_self (u : V) (i : Lab) (h : ‖L.vec u i‖ ≠ 0) : cosine L c u i u i = 1 := by
  have h1 := norm_mul_norm_mul_cosine L c hc u i u i
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ‖L.vec u i‖ * ‖L.vec u i‖ * cosine L c u i u i
      = ‖L.vec u i‖ * ‖L.vec u i‖ * 1 := by rw [h1]; ring
  exact mul_left_cancel₀ (mul_ne_zero h h) h2

include hc in
/-- **The vectors `V_u` are unit vectors** (AKKSTV §2.4). -/
theorem ip_bigV_self (t : ℕ) (ht : 0 < t) (u : V) : ip (bigV L c t u) (bigV L c t u) = 1 := by
  rw [ip_bigV_bigV L c]
  have hdiag : ∀ i : Lab,
      (∑ j, ‖L.vec u i‖ * ‖L.vec u j‖ * (cosine L c u i u j) ^ t) = ‖L.vec u i‖ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rcases eq_or_ne (‖L.vec u i‖) 0 with h | h
      · rw [h]; ring
      · rw [cosine_self L c hc u i h, one_pow, mul_one]; ring
    · intro j _ hji
      have h0 : cosine L c u i u j = 0 := ip_ncoord_orth L c hc u i j (Ne.symm hji)
      rw [h0, zero_pow ht.ne', mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl fun i _ => hdiag i, L.unit u]

include hc in
/-- `‖V_u − V_v‖² = 2 − 2⟪V_u, V_v⟫`. -/
theorem sqd_bigV (t : ℕ) (ht : 0 < t) (u v : V) :
    sqd (bigV L c t u) (bigV L c t v) = 2 - 2 * ip (bigV L c t u) (bigV L c t v) := by
  rw [sqd_eq, ip_bigV_self L c hc t ht u, ip_bigV_self L c hc t ht v]
  ring

/-! ## Claim 2.8: `‖V_u − V_v‖² ≤ 2t·ρ(u,v)` -/

/-- The weights `‖uᵢ‖‖v_{σ(i)}‖` sum to at most `1` (the paper uses Cauchy–Schwarz; the
arithmetic-geometric mean inequality is enough). -/
theorem sum_norm_mul_norm_le_one (u v : V) (σ : Equiv.Perm Lab) :
    ∑ i, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ ≤ 1 := by
  have h1 : ∀ i : Lab, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ ≤
      (‖L.vec u i‖ ^ 2 + ‖L.vec v (σ i)‖ ^ 2) / 2 := by
    intro i
    nlinarith [sq_nonneg (‖L.vec u i‖ - ‖L.vec v (σ i)‖)]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, L.unit u, L.sum_norm_sq_perm v σ]
  norm_num

include hc in
/-- The weighted cosines along `σ` sum to the correlation `corr(u, v, σ)`. -/
theorem sum_weighted_cosine (u v : V) (σ : Equiv.Perm Lab) :
    ∑ i, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ * cosine L c u i v (σ i) = L.corr u v σ :=
  Finset.sum_congr rfl fun i _ => norm_mul_norm_mul_cosine L c hc u i v (σ i)

/-- **A weighted Bernoulli inequality**: for weights `w ≥ 0` and `x ∈ [0,1]`,
`(∑ w)(1 − t) + t·∑ w x ≤ ∑ w xᵗ`. -/
theorem bernoulli_weighted {J : Type*} [Fintype J] (w x : J → ℝ) (t : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) :
    (∑ i, w i) * (1 - t) + t * (∑ i, w i * x i) ≤ ∑ i, w i * (x i) ^ t := by
  have hterm : ∀ i : J, w i * (1 - t) + t * (w i * x i) ≤ w i * (x i) ^ t := by
    intro i
    have hb : 1 + (t : ℝ) * (x i - 1) ≤ (x i) ^ t := by
      have h := one_add_mul_le_pow (a := x i - 1) (by linarith [hx0 i]) t
      simpa using h
    nlinarith [hw i]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

include hc in
/-- Dropping the off-diagonal (nonnegative) terms of `⟪V_u, V_v⟫`. -/
theorem sum_diag_le_ip_bigV (t : ℕ) (u v : V) (σ : Equiv.Perm Lab) :
    ∑ i, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ * (cosine L c u i v (σ i)) ^ t ≤
      ip (bigV L c t u) (bigV L c t v) := by
  rw [ip_bigV_bigV L c]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.single_le_sum
    (f := fun j => ‖L.vec u i‖ * ‖L.vec v j‖ * (cosine L c u i v j) ^ t) ?_ (Finset.mem_univ (σ i))
  intro j _
  have := cosine_nonneg L c hc u i v j
  positivity

include hc in
/-- **AKKSTV Claim 2.8**: `‖V_u − V_v‖² ≤ 2t·ρ(u,v)`.

This is the lower bound `(1/2t)‖V_u − V_v‖² ≤ ρ(u,v)` of Lemma 2.2. -/
theorem claim_2_8 [DecidableEq Lab] [Nonempty Lab] (t : ℕ) (ht : 0 < t) (u v : V) :
    sqd (bigV L c t u) (bigV L c t v) ≤ 2 * t * L.rho u v := by
  set σ := L.bestPerm u v with hσ
  set w : Lab → ℝ := fun i => ‖L.vec u i‖ * ‖L.vec v (σ i)‖ with hw
  set x : Lab → ℝ := fun i => cosine L c u i v (σ i) with hx
  have hW : ∑ i, w i ≤ 1 := sum_norm_mul_norm_le_one L u v σ
  have hS : ∑ i, w i * x i = 1 - L.rho u v := by
    have h1 : ∑ i, w i * x i = L.corr u v σ := sum_weighted_cosine L c hc u v σ
    rw [h1, hσ, L.corr_bestPerm u v]
    unfold VectorLabeling.rho
    ring
  have hbern := bernoulli_weighted w x t (fun i => by positivity)
    (fun i => cosine_nonneg L c hc u i v (σ i))
  have hdiag : ∑ i, w i * (x i) ^ t ≤ ip (bigV L c t u) (bigV L c t v) :=
    sum_diag_le_ip_bigV L c hc t u v σ
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hkey : 1 - t * L.rho u v ≤ ip (bigV L c t u) (bigV L c t v) := by
    have hprod : (1 - ∑ i, w i) * ((t : ℝ) - 1) ≥ 0 := by
      have h1 : 0 ≤ 1 - ∑ i, w i := by linarith
      have h2 : 0 ≤ (t : ℝ) - 1 := by linarith
      positivity
    rw [hS] at hbern
    nlinarith [hbern, hdiag]
  rw [sqd_bigV L c hc t ht u v]
  linarith

/-! ## Three elementary ingredients of Claim 2.9 -/

/-- Removing one term from a finite sum. -/
theorem sum_ite_ne {J : Type*} [Fintype J] [DecidableEq J] (f : J → ℝ) (a : J) :
    ∑ j, (if j = a then (0 : ℝ) else f j) = (∑ j, f j) - f a := by
  have h1 : ∀ j : J, (if j = a then (0 : ℝ) else f j) = f j - (if j = a then f j else 0) := by
    intro j
    by_cases h : j = a <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib]
  simp

/-- **Schur's test** for a nonnegative matrix: `⟨p, A q⟩` is at most the largest row or column
sum, for unit `p` and `q`.  (The paper phrases this as a bound on the largest singular value.) -/
theorem schur_test {J : Type*} [Fintype J] (p q : J → ℝ) (A : J → J → ℝ) (r : ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hp1 : ∑ i, (p i) ^ 2 = 1) (hq1 : ∑ j, (q j) ^ 2 = 1)
    (hrow : ∀ i, ∑ j, A i j ≤ r) (hcol : ∀ j, ∑ i, A i j ≤ r) :
    ∑ i, ∑ j, p i * q j * A i j ≤ r := by
  have hstep : ∀ i j : J,
      p i * q j * A i j ≤ (A i j * (p i) ^ 2) / 2 + (A i j * (q j) ^ 2) / 2 := by
    intro i j
    nlinarith [sq_nonneg (p i - q j), hA i j]
  have e1 : (∑ i, ∑ j, ((A i j * (p i) ^ 2) / 2 + (A i j * (q j) ^ 2) / 2))
      = (∑ i, ∑ j, (A i j * (p i) ^ 2) / 2) + (∑ i, ∑ j, (A i j * (q j) ^ 2) / 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have e2 : (∑ i, ∑ j, (A i j * (p i) ^ 2) / 2) = ∑ i, (p i) ^ 2 / 2 * (∑ j, A i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : (∑ i, ∑ j, (A i j * (q j) ^ 2) / 2) = ∑ j, (q j) ^ 2 / 2 * (∑ i, A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have b1 : (∑ i, (p i) ^ 2 / 2 * (∑ j, A i j)) ≤ r / 2 := by
    refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hrow i) (by positivity)) ?_
    have hs : (∑ i, (p i) ^ 2 / 2) = 1 / 2 := by rw [← Finset.sum_div, hp1]
    rw [← Finset.sum_mul, hs]
    linarith
  have b2 : (∑ j, (q j) ^ 2 / 2 * (∑ i, A i j)) ≤ r / 2 := by
    refine le_trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hcol j) (by positivity)) ?_
    have hs : (∑ j, (q j) ^ 2 / 2) = 1 / 2 := by rw [← Finset.sum_div, hq1]
    rw [← Finset.sum_mul, hs]
    linarith
  calc ∑ i, ∑ j, p i * q j * A i j
      ≤ ∑ i, ∑ j, ((A i j * (p i) ^ 2) / 2 + (A i j * (q j) ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
    _ = (∑ i, (p i) ^ 2 / 2 * (∑ j, A i j)) + (∑ j, (q j) ^ 2 / 2 * (∑ i, A i j)) := by
        rw [e1, e2, e3]
    _ ≤ r / 2 + r / 2 := add_le_add b1 b2
    _ = r := by ring

/-- **The decay estimate replacing the paper's sorting argument.**  If the squares `(f j)²` sum to
at most `1` and each *unexcluded* one is at most `1/2`, then the sum of the `(m+1)`-st powers of
the squares is at most `2·2^{−(m+1)}`. -/
theorem sum_pow_le_of_bessel {J : Type*} [Fintype J] (f : J → ℝ) (excl : J → Prop)
    [DecidablePred excl] (m : ℕ)
    (hsmall : ∀ j, ¬ excl j → (f j) ^ 2 ≤ 1 / 2) (hbes : ∑ j, (f j) ^ 2 ≤ 1) :
    ∑ j, (if excl j then (0 : ℝ) else (f j) ^ (2 * (m + 1))) ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  have hterm : ∀ j : J,
      (if excl j then (0 : ℝ) else (f j) ^ (2 * (m + 1))) ≤ (1 / 2 : ℝ) ^ m * (f j) ^ 2 := by
    intro j
    by_cases h : excl j
    · rw [ite_eq_left h]
      positivity
    · rw [ite_eq_right h, pow_mul, pow_succ]
      have h1 : ((f j) ^ 2) ^ m ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) (hsmall j h) m
      nlinarith [sq_nonneg (f j), pow_nonneg (sq_nonneg (f j)) m]
  calc ∑ j, (if excl j then (0 : ℝ) else (f j) ^ (2 * (m + 1)))
      ≤ ∑ j, (1 / 2 : ℝ) ^ m * (f j) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
    _ = (1 / 2 : ℝ) ^ m * ∑ j, (f j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ m * 1 := by
        exact mul_le_mul_of_nonneg_left hbes (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-! ## Claim 2.9: `ρ(u,v) ≤ ½‖V_u − V_v‖² + 2·2^{−t/2}` -/

include hc in
/-- **The matching of AKKSTV §2.4 extends to a permutation.**  `M = {(i,j) | ⟪ūᵢ,v̄ⱼ⟫² > 1/2}`
is a partial matching because the normalized vectors at each vertex are orthonormal: two entries
larger than `1/2` in one row (or column) would violate Bessel's inequality. -/
theorem exists_matching_perm [DecidableEq Lab] (u v : V) :
    ∃ σ : Equiv.Perm Lab, ∀ i j, 1 / 2 < (cosine L c u i v j) ^ 2 → σ i = j := by
  classical
  refine exists_perm_of_partial_matching (fun i j => 1 / 2 < (cosine L c u i v j) ^ 2) ?_ ?_
  · intro i j j' h1 h2
    by_contra hne
    have hb := sum_cosine_sq_le_one_row L c hc u i v
    have hsub : ∑ x ∈ ({j, j'} : Finset Lab), (cosine L c u i v x) ^ 2 ≤
        ∑ x, (cosine L c u i v x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg _
    rw [Finset.sum_pair hne] at hsub
    linarith
  · intro i i' j h1 h2
    by_contra hne
    have hb := sum_cosine_sq_le_one_col L c hc u v j
    have hsub : ∑ x ∈ ({i, i'} : Finset Lab), (cosine L c u x v j) ^ 2 ≤
        ∑ x, (cosine L c u x v j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg _
    rw [Finset.sum_pair hne] at hsub
    linarith

include hc in
/-- Each row of the off-matching matrix `A` sums to at most `2·2^{−t/2}`. -/
theorem sum_offMatching_row [DecidableEq Lab] (u v : V) (σ : Equiv.Perm Lab)
    (hσ : ∀ i j, 1 / 2 < (cosine L c u i v j) ^ 2 → σ i = j) (m : ℕ) (i : Lab) :
    ∑ j, (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ (2 * (m + 1))) ≤
      2 * (1 / 2 : ℝ) ^ (m + 1) := by
  refine sum_pow_le_of_bessel (fun j => cosine L c u i v j) (fun j => j = σ i) m ?_
    (sum_cosine_sq_le_one_row L c hc u i v)
  intro j hj
  by_contra hlt
  exact hj (hσ i j (not_le.mp hlt)).symm

include hc in
/-- Each column of the off-matching matrix `A` sums to at most `2·2^{−t/2}`. -/
theorem sum_offMatching_col [DecidableEq Lab] (u v : V) (σ : Equiv.Perm Lab)
    (hσ : ∀ i j, 1 / 2 < (cosine L c u i v j) ^ 2 → σ i = j) (m : ℕ) (j : Lab) :
    ∑ i, (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ (2 * (m + 1))) ≤
      2 * (1 / 2 : ℝ) ^ (m + 1) := by
  refine sum_pow_le_of_bessel (fun i => cosine L c u i v j) (fun i => j = σ i) m ?_
    (sum_cosine_sq_le_one_col L c hc u v j)
  intro i hi
  by_contra hlt
  exact hi (hσ i j (not_le.mp hlt)).symm

include hc in
/-- The off-matching mass is at most `2·2^{−t/2}` (Schur's test). -/
theorem offMatching_le [DecidableEq Lab] (u v : V) (σ : Equiv.Perm Lab)
    (hσ : ∀ i j, 1 / 2 < (cosine L c u i v j) ^ 2 → σ i = j) (m : ℕ) :
    ∑ i, ∑ j, ‖L.vec u i‖ * ‖L.vec v j‖ *
        (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ (2 * (m + 1))) ≤
      2 * (1 / 2 : ℝ) ^ (m + 1) := by
  refine schur_test (fun i => ‖L.vec u i‖) (fun j => ‖L.vec v j‖) _ _ ?_ (L.unit u) (L.unit v)
    (fun i => sum_offMatching_row L c hc u v σ hσ m i)
    (fun j => sum_offMatching_col L c hc u v σ hσ m j)
  intro i j
  by_cases h : j = σ i
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact pow_nonneg (cosine_nonneg L c hc u i v j) _

/-- `⟪V_u, V_v⟫` splits as the mass along `σ` plus the off-matching mass. -/
theorem ip_bigV_split [DecidableEq Lab] (t : ℕ) (u v : V) (σ : Equiv.Perm Lab) :
    ip (bigV L c t u) (bigV L c t v)
      = (∑ i, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ * (cosine L c u i v (σ i)) ^ t)
        + ∑ i, ∑ j, ‖L.vec u i‖ * ‖L.vec v j‖ *
            (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ t) := by
  classical
  rw [ip_bigV_bigV L c]
  have hrow : ∀ i : Lab,
      (∑ j, ‖L.vec u i‖ * ‖L.vec v j‖ *
          (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ t))
        = (∑ j, ‖L.vec u i‖ * ‖L.vec v j‖ * (cosine L c u i v j) ^ t)
          - ‖L.vec u i‖ * ‖L.vec v (σ i)‖ * (cosine L c u i v (σ i)) ^ t := by
    intro i
    have hpull : ∀ j : Lab, ‖L.vec u i‖ * ‖L.vec v j‖ *
        (if j = σ i then (0 : ℝ) else (cosine L c u i v j) ^ t)
          = if j = σ i then (0 : ℝ)
            else ‖L.vec u i‖ * ‖L.vec v j‖ * (cosine L c u i v j) ^ t := by
      intro j
      by_cases h : j = σ i <;> simp [h]
    rw [Finset.sum_congr rfl fun j _ => hpull j,
      sum_ite_ne (fun j => ‖L.vec u i‖ * ‖L.vec v j‖ * (cosine L c u i v j) ^ t) (σ i)]
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_sub_distrib]
  ring

include hc in
/-- **AKKSTV Claim 2.9**: `ρ(u,v) ≤ ½‖V_u − V_v‖² + 2·2^{−t/2}` for `t = 2(m+1)`.

This is the upper bound of Lemma 2.2, with the explicit constant `2` in place of `O(·)`. -/
theorem claim_2_9 [DecidableEq Lab] [Nonempty Lab] (m t : ℕ) (ht : t = 2 * (m + 1)) (u v : V) :
    L.rho u v ≤ sqd (bigV L c t u) (bigV L c t v) / 2 + 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_matching_perm L c hc u v
  have htpos : 0 < t := by omega
  -- the mass along `σ` underestimates the correlation, since `cos^t ≤ cos`
  have h1 : (∑ i, ‖L.vec u i‖ * ‖L.vec v (σ i)‖ * (cosine L c u i v (σ i)) ^ t) ≤
      L.corr u v σ := by
    rw [← sum_weighted_cosine L c hc u v σ]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcos0 := cosine_nonneg L c hc u i v (σ i)
    have hcos1 := cosine_le_one L c hc u i v (σ i)
    have hpow : (cosine L c u i v (σ i)) ^ t ≤ cosine L c u i v (σ i) := by
      calc (cosine L c u i v (σ i)) ^ t ≤ (cosine L c u i v (σ i)) ^ 1 :=
            pow_le_pow_of_le_one hcos0 hcos1 (by omega)
        _ = cosine L c u i v (σ i) := pow_one _
    have hw : 0 ≤ ‖L.vec u i‖ * ‖L.vec v (σ i)‖ := by positivity
    nlinarith
  have h2 := ip_bigV_split L c t u v σ
  have h3 := offMatching_le L c hc u v σ hσ m
  have h4 := sqd_bigV L c hc t htpos u v
  have h5 : L.rho u v ≤ 1 - L.corr u v σ := L.rho_le_defect u v σ
  rw [← ht] at h3
  rw [h4]
  linarith

/-! ## Lemma 2.2 -/

/-- **AKKSTV Lemma 2.2 (low-distortion embedding of `ρ`).**

For every positive even `t = 2(m+1)` and every vector labeling there is a profile `W : V → Φ`
(with `Φ` a finite coordinate space) such that

`½‖W_u − W_v‖² · (1/t) ≤ ρ(u,v) ≤ ½‖W_u − W_v‖² + 2·2^{−t/2}`,

the first inequality in the form `‖W_u − W_v‖² ≤ 2t·ρ(u,v)`.  Both constants are at least as
good as the paper's. -/
theorem lemma_2_2 [DecidableEq Lab] [Nonempty Lab] (m t : ℕ) (ht : t = 2 * (m + 1)) :
    ∃ (D : ℕ) (W : V → (Fin t → Fin D) → ℝ), ∀ u v : V,
      sqd (W u) (W v) ≤ 2 * t * L.rho u v ∧
        L.rho u v ≤ sqd (W u) (W v) / 2 + 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  obtain ⟨D, cc, hcc⟩ := exists_coords (fun p : V × Lab => L.vec p.1 p.2)
  refine ⟨D, fun u => bigV L (fun w i => cc (w, i)) t u, fun u v => ⟨?_, ?_⟩⟩
  · exact claim_2_8 L (fun w i => cc (w, i)) (fun w i w' i' => hcc (w, i) (w', i')) t
      (by omega) u v
  · exact claim_2_9 L (fun w i => cc (w, i)) (fun w i w' i' => hcc (w, i) (w', i')) m t ht u v

end

end UniqueGames.AKKSTV
