import Slice.Fourier
import Slice.Fourier.AnnihilatingPoly
import Slice.Fourier.Parseval
import Slice.Fourier.Noise.HeatRegularization
import Slice.Johnson.Spectrum
import Slice.Harmonic.DegreeProjectionEigenspace
open Finset

/-!
# Spectral lemmas for the Johnson walk

Lemmas complementing the spectral analysis of the Johnson walk in `Slice.Fourier` and
`Slice.Johnson.Spectrum`: algebraic rules for `l2Inner` and `l2NormSq`; vanishing of the degree
projections above `maxDeg`; the mean of the degree projections, of the heat operator `heatOp`, of
`regularize` and of the Markov operator; the contraction `‖T_ρ f‖ ≤ ‖f‖` for `0 ≤ ρ ≤ 1`; the energy
of a degree projection, `(1 - λ_s) ‖f^{=s}‖²`; bounds and monotonicity for the spectral formula
for `sliceNoiseStability`; and two real inequalities (a power inequality and a geometric tail
bound).

## References

The spectral theory of Johnson schemes follows Brouwer–Haemers, *Spectra of Graphs*, 12.3.2.
-/

noncomputable section

namespace Slice.SpectralUtils
open Probability

open scoped BigOperators
open Slice Slice.Fourier

variable {n r : ℕ}

/-! ### Basic properties of `l2Inner` and `l2NormSq` -/

section BasicInnerProductLemmas
variable {n r : ℕ}

/-- Inner product with zero function on the left is zero. -/
@[simp]
lemma l2Inner_zero_left (g : Slice n r → ℝ) :
    l2Inner (fun _ => 0) g = 0 := by
  unfold l2Inner avg
  simp

/-- Inner product with zero function on the right is zero. -/
@[simp]
lemma l2Inner_zero_right (f : Slice n r → ℝ) :
    l2Inner f (fun _ => 0) = 0 := by
  unfold l2Inner avg
  simp

/-- Inner product with negation on the left. -/
lemma l2Inner_neg_left (f g : Slice n r → ℝ) :
    l2Inner (fun S => -f S) g = -l2Inner f g := by
  unfold l2Inner avg
  simp only [neg_mul, Finset.sum_neg_distrib, neg_div]

/-- Inner product with negation on the right. -/
lemma l2Inner_neg_right (f g : Slice n r → ℝ) :
    l2Inner f (fun S => -g S) = -l2Inner f g := by
  unfold l2Inner avg
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

/-- Inner product with subtraction on the left. -/
lemma l2Inner_sub_left (f₁ f₂ g : Slice n r → ℝ) :
    l2Inner (fun S => f₁ S - f₂ S) g = l2Inner f₁ g - l2Inner f₂ g := by
  unfold l2Inner avg
  simp only [sub_mul, Finset.sum_sub_distrib, sub_div]

/-- Inner product with subtraction on the right. -/
lemma l2Inner_sub_right (f g₁ g₂ : Slice n r → ℝ) :
    l2Inner f (fun S => g₁ S - g₂ S) = l2Inner f g₁ - l2Inner f g₂ := by
  unfold l2Inner avg
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Inner product with addition on the left. -/
lemma l2Inner_add_left (f₁ f₂ g : Slice n r → ℝ) :
    l2Inner (fun S => f₁ S + f₂ S) g = l2Inner f₁ g + l2Inner f₂ g := by
  unfold l2Inner avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- Inner product with addition on the right. -/
lemma l2Inner_add_right (f g₁ g₂ : Slice n r → ℝ) :
    l2Inner f (fun S => g₁ S + g₂ S) = l2Inner f g₁ + l2Inner f g₂ := by
  unfold l2Inner avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- Symmetry (commutativity) of the inner product. -/
lemma l2Inner_comm (f g : Slice n r → ℝ) :
    l2Inner f g = l2Inner g f := by
  unfold l2Inner avg
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- The squared L2 norm of zero is zero. -/
@[simp]
lemma l2NormSq_zero : l2NormSq (fun _ : Slice n r => 0) = 0 := l2Inner_zero_left _

/-- The squared L2 norm of `-f` equals that of `f`. -/
@[simp]
lemma l2NormSq_neg (f : Slice n r → ℝ) :
    l2NormSq (fun S => -f S) = l2NormSq f := by
  unfold l2NormSq
  rw [l2Inner_neg_left, l2Inner_neg_right, neg_neg]

/-- `‖c f‖² = c² ‖f‖²`. -/
lemma l2NormSq_smul (c : ℝ) (f : Slice n r → ℝ) :
    l2NormSq (fun S => c * f S) = c^2 * l2NormSq f := by
  unfold l2NormSq l2Inner avg
  simp only [mul_mul_mul_comm, ← Finset.mul_sum, mul_div_assoc]
  ring

end BasicInnerProductLemmas

variable {n r : ℕ}
/-- The squared L2 norm is nonnegative. -/
lemma l2NormSq_nonneg (f : Slice n r → ℝ) :
    0 ≤ l2NormSq f := by
  unfold l2NormSq l2Inner avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro S _
    exact mul_self_nonneg (f S)
  · exact Nat.cast_nonneg _

/-- For `r ≤ n`, the squared L2 norm of `f` is zero iff `f` vanishes everywhere. -/
lemma l2NormSq_eq_zero_iff (hrn : r ≤ n) (f : Slice n r → ℝ) :
    l2NormSq f = 0 ↔ ∀ S, f S = 0 := by
  unfold l2NormSq l2Inner avg
  constructor
  · intro h
    -- If sum / card = 0 and card > 0 and each term nonneg, then each term = 0
    have hcard : (0 : ℝ) < Fintype.card (Slice n r) := by
      have := Nat.choose_pos hrn
      simp only [Slice.card]
      exact Nat.cast_pos.mpr this
    have hsum : (∑ S : Slice n r, f S * f S) = 0 := by
      have hdiv : (∑ S : Slice n r, f S * f S) / Fintype.card (Slice n r) = 0 := h
      rw [div_eq_zero_iff] at hdiv
      cases hdiv with
      | inl h => exact h
      | inr h => exact absurd h (ne_of_gt hcard)
    intro S
    have h_nonneg : ∀ S' ∈ Finset.univ, 0 ≤ f S' * f S' := fun S' _ => mul_self_nonneg (f S')
    have := Finset.sum_eq_zero_iff_of_nonneg h_nonneg
    rw [this] at hsum
    have hS : f S * f S = 0 := hsum S (Finset.mem_univ S)
    exact mul_self_eq_zero.mp hS
  · intro h
    simp only [h, mul_zero, Finset.sum_const_zero, zero_div]

/-! ### Degree projections -/

/-- `⟨f^{=s}, f^{=s}⟩ = ‖f^{=s}‖²`. -/
lemma l2Inner_degreeProj_self_eq (s : ℕ) (f : Slice n r → ℝ) :
    l2Inner (degreeProj s f) (degreeProj s f) = l2NormSq (degreeProj s f) := rfl

/-- Degree projection commutes with scalar multiplication. -/
lemma degreeProj_smul (c : ℝ) (s : ℕ) (f : Slice n r → ℝ) :
    degreeProj s (fun S => c * f S) = fun S => c * degreeProj s f S := by
  unfold degreeProj
  ext S
  show Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) (fun S => c * f S) S =
       c * Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) f S
  let p := lagrangeProj n r s
  let L := Polynomial.aeval (@markovOpLinear n r _) p
  have hL : L (fun S => c * f S) = fun S => c * L f S := by
    have : (fun S => c * f S) = c • f := rfl
    rw [this, LinearMap.map_smul]
    rfl
  exact congrFun hL S

/-- When `s > maxDeg n r`, the Lagrange polynomial `lagrangeProj n r s` vanishes at every eigenvalue
`λ_e` with `e ≤ maxDeg n r`: the index `s` lies outside the interpolation nodes and `e` inside. -/
lemma lagrangeProj_eval_of_gt_maxDeg (s e : ℕ)
    (hs : maxDeg n r < s) (he : e ≤ maxDeg n r) :
    Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = 0 := by
  unfold lagrangeProj
  have he_mem : e ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le he)
  have hse : s ≠ e := by omega
  exact Lagrange.eval_basis_of_ne hse he_mem

/-- When `s > maxDeg n r` and `f` lies in the eigenspace `Edeg n r e` with `e ≤ maxDeg n r`,
`degreeProj s f = 0`. -/
lemma degreeProj_eq_zero_of_mem_Edeg_of_gt (s e : ℕ)
    (hs : maxDeg n r < s) (he : e ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ Edeg n r e) :
    degreeProj (m := n) (k := r) s f = 0 := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; simp [degreeProj]
  · -- f is an eigenvector with eigenvalue λ_e
    have hf_mem : f ∈ Module.End.eigenspace (@markovOpLinear n r _) (lambdaDeg n r e) := by
      simpa [Edeg] using hf
    have hHas : Module.End.HasEigenvector (@markovOpLinear n r _) (lambdaDeg n r e) f :=
      ⟨hf_mem, hf0⟩
    -- aeval p f = p(λ_e) • f for eigenvector f
    have h := Module.End.aeval_apply_of_hasEigenvector
      (f := @markovOpLinear n r _) (p := lagrangeProj n r s) hHas
    -- p(λ_e) = 0 when s > maxDeg
    have h_eval : Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = 0 :=
      lagrangeProj_eval_of_gt_maxDeg s e hs he
    simp only [degreeProj, h, h_eval, zero_smul]

/-- For `0 < r < n` and `s ≤ maxDeg n r`, `degreeProj s f` lies in the `s`-th eigenspace
`Edeg n r s` of the Markov operator. -/
lemma degreeProj_mem_Edeg (hr : 0 < r) (hrn : r < n) (s : ℕ) (hs : s ≤ maxDeg n r)
    (f : Slice n r → ℝ) : degreeProj s f ∈ _root_.Slice.Fourier.Edeg n r s :=
  (degreeProj_as_projection hr hrn hs f).1

/-- For `0 < r < n` and `s > maxDeg n r`, `degreeProj s f = 0` for every `f`: write
`f = ∑_{t ≤ maxDeg} f^{=t}` (`degreeProj_complete`); each `f^{=t}` lies in `Edeg t`, where
`degreeProj s` vanishes. -/
lemma degreeProj_eq_zero_of_gt_maxDeg (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : maxDeg n r < s) (f : Slice n r → ℝ) :
    degreeProj (m := n) (k := r) s f = 0 := by
  -- f = ∑_{t ≤ maxDeg} degreeProj t f
  have h_complete := degreeProj_complete hr hrn f
  conv_lhs => rw [funext (congrFun h_complete)]
  -- degreeProj s (∑_t ...) = ∑_t degreeProj s (degreeProj t f)
  simp_rw [← Finset.sum_fn (Finset.range (maxDeg n r + 1)) (fun t => degreeProj t f)]
  rw [degreeProj_map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have ht_le : t ≤ maxDeg n r := by
    have := Finset.mem_range.mp ht; omega
  have h_mem := degreeProj_mem_Edeg hr hrn t ht_le f
  exact degreeProj_eq_zero_of_mem_Edeg_of_gt s t hs ht_le (degreeProj t f) h_mem

/-! ### The eigenvalue formula -/

/-- `eigenval n r s = 1 - (ns - s(s-1)) / (r(n-r))`. -/
lemma eigenval_explicit (n r s : ℕ) :
    eigenval n r s = 1 - (n * s - s * (s - 1)) / (r * (n - r)) := by
  unfold eigenval lambdaDeg
  ring_nf

/-! ### Means of degree projections, the heat operator and regularization -/

/-- For `0 < r < n`, the degree-0 projection of `f` is the constant function `avg f`. -/
lemma degreeProj_zero_eq_avg (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    degreeProj 0 f = fun _ => avg f := by
  have h := proj_onto_constant hr hrn f
  unfold avg
  convert h using 2

/-- For `0 < r < n` and `s ≠ 0`, `degreeProj s f` has mean zero, being orthogonal to constants. -/
lemma avg_degreeProj_zero (hr : 0 < r) (hrn : r < n) (s : ℕ) (hs : s ≠ 0)
    (f : Slice n r → ℝ) : avg (degreeProj s f) = 0 := by
  by_cases hs_bound : s ≤ maxDeg n r
  · -- Orthogonality: `⟨f^{=s}, (1)^{=0}⟩ = 0`, and `(1)^{=0} = 1`.
    have h_orthog : l2Inner (degreeProj s f) (degreeProj 0 (fun _ => (1 : ℝ))) = 0 :=
      l2Inner_degreeProj_orthog hr hrn s 0 hs hs_bound (by omega) f (fun _ => 1)
    have h_const : degreeProj 0 (fun _ : Slice n r => (1 : ℝ)) = fun _ => 1 := by
      have h := proj_onto_constant hr hrn (fun _ : Slice n r => (1 : ℝ))
      ext S
      rw [congrFun h S]
      simp only [Finset.sum_const, Finset.card_univ]
      have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
        simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
        exact Nat.choose_pos (le_of_lt hrn) |>.ne'
      rw [nsmul_eq_mul, mul_one, div_self hcard_ne]
    rw [h_const] at h_orthog
    unfold l2Inner avg at h_orthog
    simp only [mul_one] at h_orthog
    exact h_orthog
  · -- For s > maxDeg, degreeProj s f = 0 by spectral completeness
    have hs_gt : maxDeg n r < s := Nat.lt_of_not_le hs_bound
    have h_zero : degreeProj s f = fun _ => 0 :=
      degreeProj_eq_zero_of_gt_maxDeg hr hrn s hs_gt f
    simp only [h_zero]
    unfold avg
    simp only [Finset.sum_const_zero, zero_div]

/-- For `0 < r < n`, the heat operator preserves the mean: `avg (T_ρ f) = avg f`. -/
lemma avg_heatOp (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (f : Slice n r → ℝ) :
    avg (heatOp ρ f) = avg f := by
  -- `T_ρ f = ∑_s ρ^s f^{=s}`; for `s ≠ 0` the term has mean zero, and the `s = 0` term is
  -- `avg f`.
  have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
    exact Nat.choose_pos (le_of_lt hrn) |>.ne'
  unfold heatOp avg
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_div]
  rw [Finset.sum_eq_single (0 : ℕ)]
  · -- The s = 0 term
    simp only [pow_zero, one_mul]
    congr 1
    have h_eq := proj_onto_constant hr hrn f
    calc ∑ S : Slice n r, degreeProj 0 f S
        = ∑ S : Slice n r, (∑ T : Slice n r, f T) / Fintype.card (Slice n r) := by
          apply Finset.sum_congr rfl; intro S _; exact congrFun h_eq S
      _ = Fintype.card (Slice n r) * ((∑ T : Slice n r, f T) / Fintype.card (Slice n r)) := by
          rw [Finset.sum_const, Finset.card_univ]; ring
      _ = ∑ T : Slice n r, f T := by rw [mul_div_cancel₀ _ h_card_ne]
  · -- For s ≠ 0, the term is 0
    intro s _ hs_ne
    have h_avg_zero := avg_degreeProj_zero hr hrn s hs_ne f
    unfold avg at h_avg_zero
    rw [mul_div_assoc, h_avg_zero, mul_zero]
  · intro h_absurd
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h_absurd

/-- For `0 < r < n` and `0 ≤ ρ ≤ 1`, the heat operator contracts in L2: `‖T_ρ f‖² ≤ ‖f‖²`. -/
lemma l2NormSq_heatOp_le (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : Slice n r → ℝ) :
    l2NormSq (heatOp ρ f) ≤ l2NormSq f := by
  -- `‖T_ρ f‖² = ∑_s ρ^(2s) ‖f^{=s}‖² ≤ ∑_s ‖f^{=s}‖² = ‖f‖²`, by orthogonality of the degree
  -- projections and `ρ^(2s) ≤ 1`.
  have h_heatOp_norm : l2NormSq (heatOp ρ f) =
      ∑ s ∈ Finset.range (maxDeg n r + 1), ρ^(2*s) * l2NormSq (@degreeProj n r _ s f) := by
    unfold heatOp l2NormSq l2Inner avg
    have h_expand : ∀ S, (∑ s ∈ Finset.range (maxDeg n r + 1), ρ^s * @degreeProj n r _ s f S) *
        (∑ t ∈ Finset.range (maxDeg n r + 1), ρ^t * @degreeProj n r _ t f S) =
        ∑ s ∈ Finset.range (maxDeg n r + 1), ∑ t ∈ Finset.range (maxDeg n r + 1),
            ρ^s * @degreeProj n r _ s f S * (ρ^t * @degreeProj n r _ t f S) := by
      intro S
      rw [Finset.sum_mul_sum]
    simp_rw [h_expand]
    rw [show (∑ S : Slice n r, ∑ s ∈ Finset.range (maxDeg n r + 1),
          ∑ t ∈ Finset.range (maxDeg n r + 1), ρ^s * @degreeProj n r _ s f S * (ρ^t * @degreeProj n r _ t f S)) =
        ∑ s ∈ Finset.range (maxDeg n r + 1), ∑ t ∈ Finset.range (maxDeg n r + 1),
          ∑ S : Slice n r, ρ^s * @degreeProj n r _ s f S * (ρ^t * @degreeProj n r _ t f S) by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_eq_single s]
    · -- Diagonal term: s = t
      have h_reorder : ∀ S, ρ^s * degreeProj s f S * (ρ^s * degreeProj s f S) =
          ρ^(2*s) * (degreeProj s f S * degreeProj s f S) := by intro S; ring
      simp_rw [h_reorder]
      rw [← Finset.mul_sum, mul_div_assoc]
    · -- Off-diagonal: s ≠ t, use orthogonality
      intro t ht hst
      have hs' : s ≤ maxDeg n r := by have := Finset.mem_range.mp hs; omega
      have ht' : t ≤ maxDeg n r := by have := Finset.mem_range.mp ht; omega
      have h_orthog := l2Inner_degreeProj_orthog hr hrn s t (Ne.symm hst) hs' ht' f f
      unfold l2NormSq l2Inner avg at h_orthog
      have hcard : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
        simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
        exact Nat.choose_pos (le_of_lt hrn) |>.ne'
      have h_sum_zero : ∑ S : Slice n r, degreeProj s f S * degreeProj t f S = 0 := by
        have := (div_eq_zero_iff.mp h_orthog)
        rcases this with h | h
        · exact h
        · exact absurd h hcard
      have h_reorder : ∀ S, ρ^s * degreeProj s f S * (ρ^t * degreeProj t f S) =
          ρ^s * ρ^t * (degreeProj s f S * degreeProj t f S) := by intro S; ring
      simp only [h_reorder, ← Finset.mul_sum, h_sum_zero, mul_zero]
    · intro hs_out
      exact absurd hs hs_out
  rw [h_heatOp_norm, parseval_slice hr hrn f]
  apply Finset.sum_le_sum
  intro s hs
  have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := l2NormSq_nonneg _
  by_cases hs0 : s = 0
  · subst hs0; simp only [mul_zero, pow_zero, one_mul]; exact le_refl _
  · have ρ_2s_le_1 : ρ^(2*s) ≤ 1 := by
      calc ρ^(2*s) ≤ 1^(2*s) := pow_le_pow_left₀ hρ hρ1 _
        _ = 1 := one_pow _
    calc ρ^(2*s) * l2NormSq (degreeProj s f)
        ≤ 1 * l2NormSq (degreeProj s f) := mul_le_mul_of_nonneg_right ρ_2s_le_1 hnorm_nonneg
      _ = l2NormSq (degreeProj s f) := one_mul _

/-- For `0 < r < n`, `regularize ρ d` preserves the mean. -/
lemma avg_regularize (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (d : ℕ) (f : Slice n r → ℝ) :
    avg (regularize ρ d f) = avg f := by
  unfold regularize
  have h_lin : avg (fun S => ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^s * degreeProj s f S) =
      ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^s * avg (degreeProj s f) := by
    unfold avg
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [h_lin]
  have h_higher_zero : ∀ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), s ≠ 0 → avg (degreeProj s f) = 0 := by
    intro s _ hs
    exact avg_degreeProj_zero hr hrn s hs f
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul]
    have h := degreeProj_zero_eq_avg hr hrn f
    rw [h]
    unfold avg
    simp only [Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
      simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
      exact Nat.choose_pos (le_of_lt hrn) |>.ne'
    rw [nsmul_eq_mul]
    rw [mul_comm, mul_div_assoc, div_self hcard, mul_one]
  · intro s hs hs_ne
    rw [h_higher_zero s hs hs_ne, mul_zero]
  · intro h
    have hd_pos : 0 < min (d + 1) (maxDeg n r + 1) := by
      apply Nat.lt_min.mpr
      exact ⟨Nat.zero_lt_succ d, Nat.zero_lt_succ _⟩
    exact absurd (Finset.mem_range.mpr hd_pos) h

/-! ### Energy identities -/

/-- For `0 < r < n`, the Dirichlet identity `energy f = ⟨f, f - P f⟩`. -/
lemma energy_eq_l2Inner_diff (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    energy f = l2Inner f (fun S => f S - markovOp f S) :=
  dirichlet_identity hr hrn f

/-- For `0 < r < n`, `energy f = ‖f‖² - ⟨f, P f⟩`. -/
lemma energy_eq_normSq_diff (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    energy f = l2NormSq f - l2Inner f (markovOp f) := by
  rw [energy_eq_l2Inner_diff hr hrn]
  simp only [l2Inner, l2NormSq, avg, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- For `0 < r < n` and `s ≤ maxDeg n r`, the energy of `f^{=s}` is `(1 - λ_s) ‖f^{=s}‖²`. -/
lemma energy_degreeProj (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    energy (degreeProj s f) = (1 - eigenval n r s) * l2NormSq (degreeProj s f) := by
  -- Use markovOp_degreeProj: P(f^{=s}) = λ_s · f^{=s}
  have h_P := markovOp_degreeProj hr hrn s hs f
  rw [energy_eq_normSq_diff hr hrn]
  unfold l2NormSq l2Inner avg
  rw [show (∑ S, degreeProj s f S * markovOp (degreeProj s f) S) =
      ∑ S, degreeProj s f S * (eigenval n r s * degreeProj s f S) by
    congr 1; funext S; rw [congrFun h_P S]]
  rw [show ∑ S : Slice n r, degreeProj s f S * (eigenval n r s * degreeProj s f S) =
      eigenval n r s * ∑ S : Slice n r, degreeProj s f S * degreeProj s f S by
    conv_lhs =>
      arg 2
      ext S
      rw [show degreeProj s f S * (eigenval n r s * degreeProj s f S) =
          eigenval n r s * (degreeProj s f S * degreeProj s f S) by ring]
    rw [← Finset.mul_sum]]
  rw [mul_div_assoc]
  ring

/-! ### Mean of the Markov operator -/

/-- For `r < n`, the average of a constant function is that constant. -/
lemma avg_const (hrn : r < n) (c : ℝ) : avg (fun _ : Slice n r => c) = c := by
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
    exact Nat.choose_pos (le_of_lt hrn) |>.ne'
  field_simp

/-- For `0 < r < n`, the Markov operator preserves the mean: `avg (P f) = avg f`. By the spectral
decomposition `P f = ∑_s λ_s f^{=s}`, and only the `s = 0` term, with `λ_0 = 1`, has nonzero
mean. -/
lemma avg_markovOp (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    avg (markovOp f) = avg f := by

  have h_f_expand := degreeProj_complete hr hrn f

  -- `P(∑_s f^{=s}) = ∑_s P(f^{=s}) = ∑_s λ_s f^{=s}`
  have h_Pf : markovOp f = fun S => ∑ s ∈ Finset.range (maxDeg n r + 1),
              eigenval n r s * degreeProj s f S := by
    ext S
    simp only [markovOp]
    conv_lhs => rw [funext (congrFun h_f_expand)]
    have h_sum_fn : (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f S) =
        ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f := by
      ext T; simp only [Finset.sum_apply]
    rw [h_sum_fn, map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s hs
    have hs_le : s ≤ maxDeg n r := by
      have := Finset.mem_range.mp hs; omega
    have h_markov := markovOp_degreeProj hr hrn s hs_le f
    exact congrFun h_markov S

  rw [h_Pf]
  unfold avg
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_div]
  -- Only the s = 0 term survives
  rw [Finset.sum_eq_single (0 : ℕ)]
  · -- s = 0 term: eigenval 0 = 1, avg(degreeProj 0 f) = avg f
    rw [eigenval_zero_eq_one, one_mul]
    have h_deg0 := degreeProj_zero_eq_avg hr hrn f
    have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
      simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
      exact Nat.choose_pos (le_of_lt hrn) |>.ne'
    calc (∑ S : Slice n r, degreeProj 0 f S) / Fintype.card (Slice n r)
        = (∑ S : Slice n r, avg f) / Fintype.card (Slice n r) := by
            congr 1; apply Finset.sum_congr rfl; intro S _; exact congrFun h_deg0 S
      _ = (Fintype.card (Slice n r) * avg f) / Fintype.card (Slice n r) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = avg f := by rw [mul_div_cancel_left₀ _ hcard_ne]
  · -- s ≠ 0: avg(degreeProj s f) = 0
    intro s _ hs_ne
    have h_avg_zero := avg_degreeProj_zero hr hrn s hs_ne f
    unfold avg at h_avg_zero
    have h_sum_zero : ∑ i : Slice n r, degreeProj s f i = 0 := by
      have hcard_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
        simp only [Slice.card, ne_eq, Nat.cast_eq_zero]
        exact Nat.choose_pos (le_of_lt hrn) |>.ne'
      have := div_eq_zero_iff.mp h_avg_zero
      cases this with
      | inl h => exact h
      | inr h => exact absurd h hcard_ne
    simp only [h_sum_zero, mul_zero, zero_div]
  · intro h_absurd
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h_absurd

/-! ### Noise stability -/

/-- The exponent `s (1 - (s-1)/n)` of `ρ` in the degree-`s` term of the slice noise stability. -/
noncomputable def noiseStabilityExp (n s : ℕ) : ℝ :=
  (s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))

/-- The spectral formula for noise stability:
`sliceNoiseStability ρ f = ∑_{s ≤ maxDeg} ρ^(s(1 - (s-1)/n)) ‖f^{=s}‖²`. This is the definition of
`sliceNoiseStability` with `l2NormSq` in place of `l2Inner f f`. -/
lemma noiseStability_spectral (ρ : ℝ) (f : Slice n r → ℝ) :
    sliceNoiseStability ρ f =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        ρ^(noiseStabilityExp n s) * l2NormSq (degreeProj s f) := by
  unfold sliceNoiseStability noiseStabilityExp l2NormSq
  rfl

/-- For `0 < n` and `s ≤ n`, the noise stability exponent is nonnegative. -/
lemma noiseStabilityExp_nonneg_of_le (hn : 0 < n) (s : ℕ) (hs : s ≤ n) :
    0 ≤ noiseStabilityExp n s := by
  unfold noiseStabilityExp
  by_cases hs0 : s = 0
  · simp [hs0]
  · apply mul_nonneg (Nat.cast_nonneg s)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_frac_le_1 : ((s : ℝ) - 1) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : (s : ℝ) ≤ n := Nat.cast_le.mpr hs
      linarith
    linarith

/-- For `0 < r < n` and `0 ≤ ρ ≤ 1`, the noise stability is at most `‖f‖²`. -/
lemma noiseStability_le_l2NormSq (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : Slice n r → ℝ) :
    sliceNoiseStability ρ f ≤ l2NormSq f := by
  rw [noiseStability_spectral ρ f, parseval_slice hr hrn f]
  apply Finset.sum_le_sum
  intro s hs
  have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := l2NormSq_nonneg _
  by_cases hs0 : s = 0
  · subst hs0
    simp only [noiseStabilityExp, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, le_refl]
  · -- ρ^(exp) ≤ 1 for 0 ≤ ρ ≤ 1 and exp ≥ 0
    have hs_le : s ≤ maxDeg n r := by have := Finset.mem_range.mp hs; omega
    have hs_le_n : s ≤ n := by
      calc s ≤ maxDeg n r := hs_le
        _ ≤ n - r := min_le_right r (n - r)
        _ ≤ n := Nat.sub_le n r
    have hexp_nonneg : 0 ≤ noiseStabilityExp n s :=
      noiseStabilityExp_nonneg_of_le (Nat.lt_of_lt_of_le hr (le_of_lt hrn)) s hs_le_n
    have ρ_exp_le_1 : ρ^(noiseStabilityExp n s) ≤ 1 := by
      by_cases hρ0 : ρ = 0
      · subst hρ0
        by_cases hexp0 : noiseStabilityExp n s = 0
        · simp [hexp0]
        · rw [Real.zero_rpow hexp0]; exact zero_le_one
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        exact Real.rpow_le_one hρ hρ1 hexp_nonneg
    exact mul_le_of_le_one_left hnorm_nonneg ρ_exp_le_1

/-- For `0 < r < n`, the noise stability is monotone in `ρ` on `[0, 1]`: for
`0 ≤ ρ₁ ≤ ρ₂ ≤ 1`, `Stab_{ρ₁} f ≤ Stab_{ρ₂} f`. -/
lemma noiseStability_mono (hr : 0 < r) (hrn : r < n)
    (ρ₁ ρ₂ : ℝ) (h : ρ₁ ≤ ρ₂) (hρ₁ : 0 ≤ ρ₁) (_hρ₂ : ρ₂ ≤ 1) (f : Slice n r → ℝ) :
    sliceNoiseStability ρ₁ f ≤ sliceNoiseStability ρ₂ f := by
  rw [noiseStability_spectral ρ₁ f, noiseStability_spectral ρ₂ f]
  apply Finset.sum_le_sum
  intro s hs
  have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := l2NormSq_nonneg _
  apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
  by_cases hs0 : s = 0
  · subst hs0
    simp only [noiseStabilityExp, Nat.cast_zero, zero_mul, Real.rpow_zero, le_refl]
  · -- ρ₁^exp ≤ ρ₂^exp for 0 ≤ ρ₁ ≤ ρ₂ and exp ≥ 0
    have hs_le : s ≤ maxDeg n r := by have := Finset.mem_range.mp hs; omega
    have hs_le_n : s ≤ n := by
      calc s ≤ maxDeg n r := hs_le
        _ ≤ n - r := min_le_right r (n - r)
        _ ≤ n := Nat.sub_le n r
    have hexp_nonneg : 0 ≤ noiseStabilityExp n s :=
      noiseStabilityExp_nonneg_of_le (Nat.lt_of_lt_of_le hr (le_of_lt hrn)) s hs_le_n
    exact Real.rpow_le_rpow hρ₁ h hexp_nonneg

/-! ### Two real inequalities -/

/-- For `0 < ρ < 1` and `s ≥ 1`, `(1 - ρ^s)² ≤ 1 - ρ^(2s)`. -/
lemma one_sub_pow_sq_le (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (s : ℕ) (hs : 1 ≤ s) :
    (1 - ρ^s)^2 ≤ 1 - ρ^(2*s) := by
  -- 1 - ρ^(2s) - (1 - ρ^s)² = 2ρ^s - 2ρ^(2s) = 2ρ^s(1 - ρ^s) ≥ 0
  have expand : (1 - ρ^s)^2 = 1 - 2*ρ^s + ρ^(2*s) := by ring
  rw [expand]
  suffices 2*ρ^(2*s) ≤ 2*ρ^s by linarith
  suffices ρ^(2*s) ≤ ρ^s by linarith
  have ρs_lt_1 : ρ^s < 1 := pow_lt_one₀ (le_of_lt hρ) hρ1 (Nat.pos_iff_ne_zero.mp hs)
  have ρs_nonneg : 0 ≤ ρ^s := pow_nonneg (le_of_lt hρ) s
  calc ρ^(2*s) = ρ^s * ρ^s := by ring
    _ ≤ ρ^s * 1 := mul_le_mul_of_nonneg_left (le_of_lt ρs_lt_1) ρs_nonneg
    _ = ρ^s := mul_one _

/-- Finite geometric tail bound: for `0 < ρ < 1` and `d < M`,
`∑_{s=d+1}^{M-1} ρ^(2s) ≤ ρ^(2(d+1)) / (1 - ρ²)`. -/
lemma geom_sum_tail_bound_finite (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (d M : ℕ) (hdM : d < M) :
    ∑ s ∈ Finset.Ico (d + 1) M, ρ^(2*s) ≤ ρ^(2*(d+1)) / (1 - ρ^2) := by
  have hρ2 : ρ^2 < 1 := by
    calc ρ^2 < 1^2 := sq_lt_sq' (by linarith) hρ1
      _ = 1 := one_pow 2
  have h1_sub_ρ2_pos : 0 < 1 - ρ^2 := sub_pos.mpr hρ2
  have hρ2_nonneg : 0 ≤ ρ^2 := sq_nonneg ρ
  -- Rewrite sum as geometric series: ∑_{s=d+1}^{M-1} ρ^(2s) = ρ^(2(d+1)) * ∑_{k=0}^{M-d-2} (ρ^2)^k
  have h_rewrite : ∑ s ∈ Finset.Ico (d + 1) M, ρ^(2*s) =
      ρ^(2*(d+1)) * ∑ k ∈ Finset.range (M - d - 1), (ρ^2)^k := by
    have h_factor : ∀ s ∈ Finset.Ico (d + 1) M, ρ^(2*s) = ρ^(2*(d+1)) * (ρ^2)^(s - (d+1)) := by
      intro s hs
      have hs' := Finset.mem_Ico.mp hs
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl h_factor, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun s => s - (d + 1)) ?_ ?_ ?_ ?_
    · -- Maps into range
      intro s hs
      simp only [Finset.mem_range]
      have hs' := Finset.mem_Ico.mp hs
      omega
    · -- Injective
      intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hs₁ hs₂
      have h1 : s₁ - (d + 1) = s₂ - (d + 1) := heq
      omega
    · -- Surjective
      intro k hk
      rw [Set.mem_image]
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      use k + d + 1
      constructor
      · simp only [Finset.coe_Ico, Set.mem_Ico]; omega
      · omega
    · intro s hs
      rfl
  rw [h_rewrite]
  -- `∑_{k<N} q^k = (1 - q^N) / (1 - q) ≤ 1 / (1 - q)` with `q = ρ²`
  have h_geom_bound : ∑ k ∈ Finset.range (M - d - 1), (ρ^2)^k ≤ 1 / (1 - ρ^2) := by
    by_cases hM_eq : M = d + 1
    · subst hM_eq
      have : d + 1 - d - 1 = 0 := by omega
      rw [this, Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (by norm_num : (0:ℝ) ≤ 1) (le_of_lt h1_sub_ρ2_pos)
    · have hM_gt : M > d + 1 := Nat.lt_of_le_of_ne hdM (fun h => hM_eq (h.symm ▸ rfl))
      have h_nonempty : 0 < M - d - 1 := by omega
      rw [geom_sum_eq (ne_of_lt hρ2)]
      have h_neg : ρ^2 - 1 = -(1 - ρ^2) := by ring
      rw [h_neg, div_neg_eq_neg_div]
      have h_eq : -(((ρ^2)^(M - d - 1) - 1) / (1 - ρ^2)) =
          (1 - (ρ^2)^(M - d - 1)) / (1 - ρ^2) := by ring
      rw [h_eq]
      apply div_le_div_of_nonneg_right _ (le_of_lt h1_sub_ρ2_pos)
      have : 0 ≤ (ρ^2)^(M - d - 1) := pow_nonneg hρ2_nonneg _
      linarith
  calc ρ^(2*(d+1)) * ∑ k ∈ Finset.range (M - d - 1), (ρ^2)^k
      ≤ ρ^(2*(d+1)) * (1 / (1 - ρ^2)) := by
        apply mul_le_mul_of_nonneg_left h_geom_bound
        exact pow_nonneg (le_of_lt hρ) _
    _ = ρ^(2*(d+1)) / (1 - ρ^2) := by ring

end Slice.SpectralUtils
