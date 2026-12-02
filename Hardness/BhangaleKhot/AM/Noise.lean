import Hardness.BhangaleKhot.AM.PairwiseIndependent

/-!
# Austrin–Mossel soundness: exact smoothing by un-noising the tuple law

The noisy tuple law `ν = (1-ε) 𝒟 + ε · uniform` of `PairwiseIndependent.noisyWeight` is the image
of the weight `μ = ν · (N_γ⁻¹)^{⊗k}` (`muWeight`) under independent per-entry rerandomisation
`N_γ = (1-γ) I + γ J/q`, for every `γ ≠ 1`.  Hence the exact smoothing identity
(`smoothing_identity`)

  `E_{z ~ ν^L} ∏ⱼ Gⱼ(z_{·j}) = E_{s ~ μ^L} ∏ⱼ (T_γ Gⱼ)(s_{·j})`

with `T_γ` the Bonami–Beckner operator `(T_γ G)(y) = ∑ₓ ∏ₗ N_γ(yₗ, xₗ) G(x)`.  In the soundness
proof this identity takes the place of the smoothing lemma of Mossel's argument.  The un-noised
law `μ` is balanced and pairwise independent (because `ν` is, and the rows and columns of
`N_γ⁻¹` sum to one), and for `γ = amGamma k q ε = ε / (2^{k+1} q^k)` every atom has mass at least
`ε / (2 q^k)` (`muWeight_ge`), so `μ` is a probability law.

Everything here is finite linear algebra.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open BhangaleKhot.PairwiseIndependent

variable {q : ℕ} [NeZero q]

/-! ## The one-coordinate kernels -/

/-- The one-coordinate noise kernel `N_γ(a, b) = (1-γ)[a = b] + γ/q`. -/
def noiseKer (γ : ℝ) (a b : Fin q) : ℝ := (1 - γ) * (if a = b then 1 else 0) + γ / q

/-- Its inverse `N_γ⁻¹(a, b) = ([a = b] - γ/q) / (1-γ)`. -/
def invKer (γ : ℝ) (a b : Fin q) : ℝ := ((if a = b then 1 else 0) - γ / q) / (1 - γ)

theorem q_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)

theorem sum_const_div_q (c : ℝ) : ∑ _b : Fin q, c / (q : ℝ) = c := by
  have hq : (q : ℝ) ≠ 0 := q_pos.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sum_noiseKer_right (γ : ℝ) (a : Fin q) : ∑ b, noiseKer γ a b = 1 := by
  unfold noiseKer
  rw [Finset.sum_add_distrib, sum_const_div_q, ← Finset.mul_sum]
  simp

theorem sum_noiseKer_left (γ : ℝ) (b : Fin q) : ∑ a, noiseKer γ a b = 1 := by
  unfold noiseKer
  rw [Finset.sum_add_distrib, sum_const_div_q, ← Finset.mul_sum]
  simp

theorem noiseKer_comm (γ : ℝ) (a b : Fin q) : noiseKer γ a b = noiseKer γ b a := by
  unfold noiseKer; simp [eq_comm]

theorem noiseKer_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (a b : Fin q) : 0 ≤ noiseKer γ a b := by
  unfold noiseKer
  have := q_pos (q := q)
  have : 0 ≤ γ / q := div_nonneg h0 this.le
  have : 0 ≤ 1 - γ := by linarith
  split_ifs <;> nlinarith

theorem sum_invKer_right {γ : ℝ} (hγ : γ ≠ 1) (a : Fin q) : ∑ b, invKer γ a b = 1 := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold invKer
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_const_div_q]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp

theorem sum_invKer_left {γ : ℝ} (hγ : γ ≠ 1) (b : Fin q) : ∑ a, invKer γ a b = 1 := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold invKer
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_const_div_q]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp

theorem sum_invKer_mul_noiseKer {γ : ℝ} (hγ : γ ≠ 1) (a c : Fin q) :
    ∑ b, invKer γ a b * noiseKer γ b c = if a = c then 1 else 0 := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hq : (q : ℝ) ≠ 0 := q_pos.ne'
  have hexp : ∀ b, invKer γ a b * noiseKer γ b c =
      ((1 - γ) * ((if a = b then (1 : ℝ) else 0) * (if b = c then 1 else 0))
        + (γ / q) * (if a = b then 1 else 0)
        - (γ / q) * (1 - γ) * (if b = c then 1 else 0)
        - (γ / q) * (γ / q)) / (1 - γ) := by
    intro b
    unfold invKer noiseKer
    field_simp
    ring
  rw [Finset.sum_congr rfl fun b _ => hexp b, ← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  split_ifs with hac
  · field_simp; ring
  · field_simp; ring

/-! ## Tuple kernels -/

variable {k : ℕ}

/-- The tuple noise kernel `N_γ^{⊗k}`. -/
def tupNoise (γ : ℝ) (s t : Fin k → Fin q) : ℝ := ∏ j, noiseKer γ (s j) (t j)

/-- The tuple inverse kernel `(N_γ⁻¹)^{⊗k}`. -/
def tupInv (γ : ℝ) (s t : Fin k → Fin q) : ℝ := ∏ j, invKer γ (s j) (t j)

theorem sum_tupInv_mul_tupNoise {γ : ℝ} (hγ : γ ≠ 1) (r t : Fin k → Fin q) :
    ∑ s, tupInv γ r s * tupNoise γ s t = if r = t then 1 else 0 := by
  classical
  unfold tupInv tupNoise
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => invKer γ (r j) b * noiseKer γ b (t j))]
  simp_rw [sum_invKer_mul_noiseKer hγ]
  rw [Finset.prod_boole]
  simp [funext_iff]

/-- `∑ₜ ∏ⱼ hⱼ(tⱼ) [tᵢ = a] = hᵢ(a)` when every row sums to one. -/
theorem sum_ind_prod (h : Fin k → Fin q → ℝ) (hrow : ∀ j, ∑ c, h j c = 1)
    (i : Fin k) (a : Fin q) :
    ∑ t : Fin k → Fin q, (if t i = a then (1 : ℝ) else 0) * ∏ l, h l (t l) = h i a := by
  classical
  let h' : Fin k → Fin q → ℝ := fun l c =>
    h l c * (if l = i then (if c = a then 1 else 0) else 1)
  have hpt : ∀ t : Fin k → Fin q,
      (if t i = a then (1 : ℝ) else 0) * ∏ l, h l (t l) = ∏ l, h' l (t l) := by
    intro t
    simp only [h', Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ i (fun l => if t l = a then (1 : ℝ) else 0)]
    simp
  rw [Finset.sum_congr rfl fun t _ => hpt t, ← Fintype.prod_sum]
  have hl : ∀ l, ∑ c, h' l c = if l = i then h i a else 1 := by
    intro l
    by_cases hli : l = i
    · subst hli; simp [h']
    · simp [h', hli, hrow l]
  simp_rw [hl]
  rw [Finset.prod_ite_eq' Finset.univ i (fun _ => h i a)]
  simp

/-- `∑ₜ ∏ⱼ hⱼ(tⱼ) [tᵢ = a ∧ tⱼ = b] = hᵢ(a) hⱼ(b)` (for `i ≠ j`) when every row sums to one. -/
theorem sum_ind2_prod (h : Fin k → Fin q → ℝ) (hrow : ∀ j, ∑ c, h j c = 1)
    {i j : Fin k} (hij : i ≠ j) (a b : Fin q) :
    ∑ t : Fin k → Fin q, (if t i = a ∧ t j = b then (1 : ℝ) else 0) * ∏ l, h l (t l)
      = h i a * h j b := by
  classical
  let h' : Fin k → Fin q → ℝ := fun l c =>
    h l c * (if l = i then (if c = a then 1 else 0) else 1)
      * (if l = j then (if c = b then 1 else 0) else 1)
  have hpt : ∀ t : Fin k → Fin q,
      (if t i = a ∧ t j = b then (1 : ℝ) else 0) * ∏ l, h l (t l) = ∏ l, h' l (t l) := by
    intro t
    simp only [h', Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' Finset.univ i (fun l => if t l = a then (1 : ℝ) else 0),
      Finset.prod_ite_eq' Finset.univ j (fun l => if t l = b then (1 : ℝ) else 0)]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases ha : t i = a <;> by_cases hb : t j = b <;> simp [ha, hb]
  rw [Finset.sum_congr rfl fun t _ => hpt t, ← Fintype.prod_sum]
  have hl : ∀ l, ∑ c, h' l c =
      if l = i then h i a else if l = j then h j b else 1 := by
    intro l
    by_cases hli : l = i
    · subst hli; simp [h', hij]
    · by_cases hlj : l = j
      · subst hlj; simp [h', hli]
      · simp [h', hli, hlj, hrow l]
  simp_rw [hl]
  rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_eq_single j]
  · simp [hij, Ne.symm hij]
  · intro l _ hlj
    have hli : l ≠ i := by
      intro h; subst h; simp at *
    simp [hli, hlj]
  · intro hj
    exact absurd (Finset.mem_compl.2 (by simpa using Ne.symm hij)) hj

end Hardness.BhangaleKhot.AMSoundness

namespace Hardness.BhangaleKhot.AMSoundness

open BhangaleKhot.PairwiseIndependent

variable {q : ℕ} [NeZero q] {k : ℕ}

/-! ## The Bonami–Beckner operator and the exact smoothing identity -/

/-- `(T_γ G)(y) = ∑ₓ ∏ₗ N_γ(yₗ, xₗ) G(x)`. -/
def noiseOp {L : ℕ} (γ : ℝ) (G : (Fin L → Fin q) → ℝ) (y : Fin L → Fin q) : ℝ :=
  ∑ x, (∏ l, noiseKer γ (y l) (x l)) * G x

theorem sum_prod_noiseKer {L : ℕ} (γ : ℝ) (y : Fin L → Fin q) :
    ∑ x : Fin L → Fin q, ∏ l, noiseKer γ (y l) (x l) = 1 := by
  rw [← Fintype.prod_sum (fun l b => noiseKer γ (y l) b)]
  simp [sum_noiseKer_right]

theorem noiseOp_mem_Icc {L : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {G : (Fin L → Fin q) → ℝ} (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (y : Fin L → Fin q) :
    0 ≤ noiseOp γ G y ∧ noiseOp γ G y ≤ 1 := by
  have hw : ∀ x : Fin L → Fin q, 0 ≤ ∏ l, noiseKer γ (y l) (x l) :=
    fun x => Finset.prod_nonneg fun l _ => noiseKer_nonneg h0 h1 _ _
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hG x).1, ?_⟩
  calc noiseOp γ G y ≤ ∑ x : Fin L → Fin q, ∏ l, noiseKer γ (y l) (x l) :=
        Finset.sum_le_sum fun x _ => by
          have := mul_le_mul_of_nonneg_left (hG x).2 (hw x); simpa using this
    _ = 1 := sum_prod_noiseKer γ y

theorem sum_noiseOp {L : ℕ} (γ : ℝ) (G : (Fin L → Fin q) → ℝ) :
    ∑ y, noiseOp γ G y = ∑ x, G x := by
  unfold noiseOp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ y : Fin L → Fin q, ∏ l, noiseKer γ (y l) (x l) = 1 := by
    rw [← Fintype.prod_sum (fun l b => noiseKer γ b (x l))]
    simp [sum_noiseKer_left]
  rw [this, one_mul]

/-- **Exact smoothing identity** (generic form): if `w = w' · N_γ^{⊗k}`, the `w^L`-expectation of
a product of column functions is the `w'^L`-expectation of the product of their `T_γ`-images. -/
theorem smoothing_identity_of {L : ℕ} (γ : ℝ) (w w' : (Fin k → Fin q) → ℝ)
    (hw : ∀ t, w t = ∑ s, w' s * tupNoise γ s t) (G : Fin k → (Fin L → Fin q) → ℝ) :
    ∑ z : Fin L → Fin k → Fin q, (∏ l, w (z l)) * ∏ j, G j (fun l => z l j)
      = ∑ s : Fin L → Fin k → Fin q,
          (∏ l, w' (s l)) * ∏ j, noiseOp γ (G j) (fun l => s l j) := by
  classical
  simp_rw [hw]
  simp_rw [Fintype.prod_sum (fun (l : Fin L) (s : Fin k → Fin q) => w' s * tupNoise γ s _)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [Finset.prod_mul_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  -- the inner sum factorises over the columns
  have hinner : ∀ z : Fin L → Fin k → Fin q,
      (∏ l, tupNoise γ (S l) (z l)) * ∏ j, G j (fun l => z l j)
        = ∏ j, ((∏ l, noiseKer γ (S l j) (z l j)) * G j (fun l => z l j)) := by
    intro z
    unfold tupNoise
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  simp_rw [hinner]
  rw [← (Equiv.piComm (fun (_ : Fin L) (_ : Fin k) => Fin q)).symm.sum_comp]
  change ∑ x : Fin k → Fin L → Fin q, ∏ j, ((∏ l, noiseKer γ (S l j) (x j l)) * G j (x j)) = _
  rw [← Fintype.prod_sum (fun (j : Fin k) (x : Fin L → Fin q) =>
    (∏ l, noiseKer γ (S l j) (x l)) * G j x)]
  rfl

end Hardness.BhangaleKhot.AMSoundness

namespace Hardness.BhangaleKhot.AMSoundness

open BhangaleKhot.PairwiseIndependent

variable {q : ℕ} [NeZero q] {k : ℕ} {P : (Fin k → Fin q) → Bool}

/-! ## The un-noised law `μ = ν · (N_γ⁻¹)^{⊗k}` -/

/-- The smoothing parameter `γ = ε / (2^{k+1} q^k)`. -/
def amGamma (k q : ℕ) (ε : ℝ) : ℝ := ε / (2 ^ (k + 1) * (q : ℝ) ^ k)

/-- The un-noised weight `μ(t) = ∑ₛ ν(s) (N_γ⁻¹)^{⊗k}(s, t)`. -/
def muWeight (D : PairwiseDist k q P) (ε γ : ℝ) (t : Fin k → Fin q) : ℝ :=
  ∑ s, noisyWeight D ε s * tupInv γ s t

theorem sum_tupInv_right {γ : ℝ} (hγ : γ ≠ 1) (s : Fin k → Fin q) :
    ∑ t, tupInv γ s t = 1 := by
  unfold tupInv
  rw [← Fintype.prod_sum (fun j b => invKer γ (s j) b)]
  simp [sum_invKer_right hγ]

theorem noisyWeight_eq_sum_muWeight (D : PairwiseDist k q P) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 1)
    (t : Fin k → Fin q) :
    noisyWeight D ε t = ∑ s, muWeight D ε γ s * tupNoise γ s t := by
  classical
  unfold muWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_tupInv_mul_tupNoise hγ]
  simp

theorem sum_muWeight (D : PairwiseDist k q P) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 1) :
    ∑ t, muWeight D ε γ t = 1 := by
  unfold muWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_tupInv_right hγ, mul_one]
  exact sum_noisyWeight D ε

/-- **Exact smoothing identity.**  For `γ ≠ 1`, the `ν^L`-expectation of `∏ⱼ Gⱼ(z_{·j})` equals
the `μ^L`-expectation of `∏ⱼ (T_γ Gⱼ)(s_{·j})`, with `μ = muWeight D ε γ`. -/
theorem smoothing_identity (D : PairwiseDist k q P) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 1) {L : ℕ}
    (G : Fin k → (Fin L → Fin q) → ℝ) :
    ∑ z : Fin L → Fin k → Fin q, (∏ l, noisyWeight D ε (z l)) * ∏ j, G j (fun l => z l j)
      = ∑ s : Fin L → Fin k → Fin q,
          (∏ l, muWeight D ε γ (s l)) * ∏ j, noiseOp γ (G j) (fun l => s l j) :=
  smoothing_identity_of γ _ _ (noisyWeight_eq_sum_muWeight D ε hγ) G

/-! ### Marginals -/

omit [NeZero q] in
/-- Regroup a sum by the value of one coordinate. -/
theorem sum_mul_comp_eval (w : (Fin k → Fin q) → ℝ) (φ : Fin q → ℝ) (i : Fin k) :
    ∑ s, w s * φ (s i) = ∑ a', φ a' * ∑ s, (if s i = a' then (1 : ℝ) else 0) * w s := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]
  ring

omit [NeZero q] in
/-- Regroup a sum by the values of two coordinates. -/
theorem sum_mul_comp_eval2 (w : (Fin k → Fin q) → ℝ) (φ : Fin q → Fin q → ℝ) (i j : Fin k) :
    ∑ s, w s * φ (s i) (s j)
      = ∑ a', ∑ b', φ a' b' * ∑ s, (if s i = a' ∧ s j = b' then (1 : ℝ) else 0) * w s := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a' _ => Finset.sum_comm).trans ?_ |>.symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]
  ring

omit [NeZero q] in
theorem uniform_eq_prod (ε : ℝ) :
    ε / (q : ℝ) ^ k = ε * ∏ _l : Fin k, (1 / (q : ℝ)) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  ring

theorem noisy_marg (D : PairwiseDist k q P) (ε : ℝ) (i : Fin k) (a : Fin q) :
    ∑ t, (if t i = a then (1 : ℝ) else 0) * noisyWeight D ε t = 1 / q := by
  have hU : ∑ t : Fin k → Fin q, (if t i = a then (1 : ℝ) else 0) * (ε / (q : ℝ) ^ k)
      = ε * (1 / q) := by
    simp_rw [uniform_eq_prod ε, mul_left_comm _ ε, ← Finset.mul_sum]
    rw [sum_ind_prod (fun _ _ => 1 / (q : ℝ)) (fun _ => sum_const_div_q 1) i a]
  unfold noisyWeight
  simp_rw [mul_add, Finset.sum_add_distrib, hU]
  have hD := D.balanced i a
  have : ∑ t, (if t i = a then (1 : ℝ) else 0) * ((1 - ε) * D.weight t)
      = (1 - ε) * ∑ t, (if t i = a then D.weight t else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
  rw [this, hD]; ring

theorem noisy_pair (D : PairwiseDist k q P) (ε : ℝ) {i j : Fin k} (hij : i ≠ j) (a b : Fin q) :
    ∑ t, (if t i = a ∧ t j = b then (1 : ℝ) else 0) * noisyWeight D ε t = 1 / (q : ℝ) ^ 2 := by
  have hU : ∑ t : Fin k → Fin q,
      (if t i = a ∧ t j = b then (1 : ℝ) else 0) * (ε / (q : ℝ) ^ k)
      = ε * (1 / q * (1 / q)) := by
    simp_rw [uniform_eq_prod ε, mul_left_comm _ ε, ← Finset.mul_sum]
    rw [sum_ind2_prod (fun _ _ => 1 / (q : ℝ)) (fun _ => sum_const_div_q 1) hij a b]
  unfold noisyWeight
  simp_rw [mul_add, Finset.sum_add_distrib, hU]
  have hD := D.pairwise i j hij a b
  have : ∑ t, (if t i = a ∧ t j = b then (1 : ℝ) else 0) * ((1 - ε) * D.weight t)
      = (1 - ε) * ∑ t, (if t i = a ∧ t j = b then D.weight t else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> ring
  rw [this, hD]; ring

theorem mu_marg (D : PairwiseDist k q P) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (i : Fin k) (a : Fin q) :
    ∑ t, (if t i = a then (1 : ℝ) else 0) * muWeight D ε γ t = 1 / q := by
  unfold muWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ s : Fin k → Fin q,
      ∑ t, (if t i = a then (1 : ℝ) else 0) * (noisyWeight D ε s * tupInv γ s t)
        = noisyWeight D ε s * invKer γ (s i) a := by
    intro s
    simp_rw [mul_left_comm _ (noisyWeight D ε s), ← Finset.mul_sum]
    congr 1
    exact sum_ind_prod (fun l c => invKer γ (s l) c) (fun l => sum_invKer_right hγ _) i a
  simp_rw [h1]
  rw [sum_mul_comp_eval (noisyWeight D ε) (fun a' => invKer γ a' a) i]
  simp_rw [noisy_marg D ε i, ← Finset.sum_mul, sum_invKer_left hγ, one_mul]

theorem mu_pair (D : PairwiseDist k q P) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 1) {i j : Fin k} (hij : i ≠ j)
    (a b : Fin q) :
    ∑ t, (if t i = a ∧ t j = b then (1 : ℝ) else 0) * muWeight D ε γ t = 1 / (q : ℝ) ^ 2 := by
  unfold muWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ s : Fin k → Fin q,
      ∑ t, (if t i = a ∧ t j = b then (1 : ℝ) else 0) * (noisyWeight D ε s * tupInv γ s t)
        = noisyWeight D ε s * (invKer γ (s i) a * invKer γ (s j) b) := by
    intro s
    simp_rw [mul_left_comm _ (noisyWeight D ε s), ← Finset.mul_sum]
    congr 1
    exact sum_ind2_prod (fun l c => invKer γ (s l) c) (fun l => sum_invKer_right hγ _) hij a b
  simp_rw [h1]
  rw [sum_mul_comp_eval2 (noisyWeight D ε) (fun a' b' => invKer γ a' a * invKer γ b' b) i j]
  simp_rw [noisy_pair D ε hij, ← Finset.sum_mul]
  have : ∀ a' : Fin q, ∑ b', invKer γ a' a * invKer γ b' b = invKer γ a' a := by
    intro a'; rw [← Finset.mul_sum, sum_invKer_left hγ, mul_one]
  simp_rw [this, sum_invKer_left hγ, one_mul]

/-! ### The atom lower bound -/

theorem amGamma_pos {ε : ℝ} (hε : 0 < ε) : 0 < amGamma k q ε := by
  unfold amGamma
  have := q_pos (q := q)
  positivity

theorem amGamma_le_half {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : amGamma k q ε ≤ 1 / 2 := by
  unfold amGamma
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem one_le_invKer_self {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (a : Fin q) : 1 ≤ invKer γ a a := by
  unfold invKer
  rw [if_pos rfl, le_div_iff₀ (by linarith)]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have : γ / q ≤ γ := div_le_self h0 hq
  linarith

theorem abs_invKer_le_two {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2) (a b : Fin q) :
    |invKer γ a b| ≤ 2 := by
  unfold invKer
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hγq : γ / q ≤ γ := div_le_self h0 hq
  have hγq0 : 0 ≤ γ / q := div_nonneg h0 (by linarith)
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - γ), div_le_iff₀ (by linarith)]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_invKer_offdiag {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2) {a b : Fin q} (hab : a ≠ b) :
    |invKer γ a b| ≤ 2 * γ := by
  unfold invKer
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hγq : γ / q ≤ γ := div_le_self h0 hq
  have hγq0 : 0 ≤ γ / q := div_nonneg h0 (by linarith)
  rw [if_neg hab, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - γ), div_le_iff₀ (by linarith),
    zero_sub, abs_neg, abs_of_nonneg hγq0]
  nlinarith

theorem one_le_tupInv_self {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (t : Fin k → Fin q) :
    1 ≤ tupInv γ t t := by
  unfold tupInv
  calc (1 : ℝ) = ∏ _j : Fin k, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun j _ => one_le_invKer_self h0 h1 (t j))

theorem abs_tupInv_offdiag {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2) {s t : Fin k → Fin q}
    (hst : s ≠ t) : |tupInv γ s t| ≤ 2 ^ k * γ := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j0, s j0 ≠ t j0 := by
    by_contra h; push_neg at h; exact hst (funext h)
  unfold tupInv
  rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  have hrest : ∏ j ∈ Finset.univ.erase j0, |invKer γ (s j) (t j)| ≤ 2 ^ (k - 1) := by
    calc ∏ j ∈ Finset.univ.erase j0, |invKer γ (s j) (t j)|
        ≤ ∏ _j ∈ Finset.univ.erase j0, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_invKer_le_two h0 h1 _ _)
      _ = 2 ^ (k - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact j0.elim0)
  have h2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc |invKer γ (s j0) (t j0)| * ∏ j ∈ Finset.univ.erase j0, |invKer γ (s j) (t j)|
      ≤ (2 * γ) * 2 ^ (k - 1) :=
        mul_le_mul (abs_invKer_offdiag h0 h1 hj0) hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (by linarith)
    _ = 2 ^ k * γ := by rw [h2]; ring

theorem noisyWeight_ge (D : PairwiseDist k q P) {ε : ℝ} (hε1 : ε ≤ 1) (t : Fin k → Fin q) :
    ε / (q : ℝ) ^ k ≤ noisyWeight D ε t := by
  unfold noisyWeight
  have := D.nonneg t
  have : 0 ≤ 1 - ε := by linarith
  nlinarith

/-- **Atom lower bound.**  With `γ = amGamma k q ε`, every atom of `μ` has mass at least
`ε / (2 q^k)`. -/
theorem muWeight_ge (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin k → Fin q) :
    ε / (2 * (q : ℝ) ^ k) ≤ muWeight D ε (amGamma k q ε) t := by
  classical
  set γ := amGamma k q ε with hγdef
  have hγ0 : 0 ≤ γ := (amGamma_pos hε0).le
  have hγh : γ ≤ 1 / 2 := amGamma_le_half hε0.le hε1
  have hνnn : ∀ s, 0 ≤ noisyWeight D ε s := noisyWeight_nonneg D hε0.le hε1
  have hterm : ∀ s, (if s = t then noisyWeight D ε s else 0) - 2 ^ k * γ * noisyWeight D ε s
      ≤ noisyWeight D ε s * tupInv γ s t := by
    intro s
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl]
      have := one_le_tupInv_self hγ0 (by linarith) s
      have hp : 0 ≤ 2 ^ k * γ * noisyWeight D ε s := by
        have := hνnn s; positivity
      nlinarith [hνnn s]
    · rw [if_neg hst, zero_sub]
      have habs := abs_tupInv_offdiag hγ0 hγh hst
      have hlow : -(2 ^ k * γ) ≤ tupInv γ s t := by
        have := neg_abs_le (tupInv γ s t); linarith
      nlinarith [hνnn s]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ t, if_pos (Finset.mem_univ _),
    ← Finset.mul_sum, sum_noisyWeight] at hsum
  have hν := noisyWeight_ge D hε1 t
  have hγeq : 2 ^ k * γ = ε / (2 * (q : ℝ) ^ k) := by
    rw [hγdef, amGamma, pow_succ]; field_simp
  unfold muWeight
  have hhalf : ε / (2 * (q : ℝ) ^ k) = ε / (q : ℝ) ^ k - ε / (2 * (q : ℝ) ^ k) := by
    field_simp; ring
  linarith

end Hardness.BhangaleKhot.AMSoundness
