import Slice.Fourier.DegreeOne.EigenspaceDim

/-!
# Binomial monotonicity, inner-product linearity and orthogonality lemmas

Lemmas used for the degree-one eigenspace: strict monotonicity of binomial coefficients below
`m/2`, linearity of `l2Inner` over finite sums and scalars, invariance of the orthogonal
complement of a subspace under the self-adjoint Markov operator, the vanishing of coordinate
sums for a mean-zero function orthogonal to all centered indicators, and eigenspaces of a
scaled operator.
-/

namespace Slice
noncomputable section

section
namespace Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-- For `r < m / 2`, `C(m, r) < C(m, r + 1)`: binomial coefficients increase strictly below the
middle. -/
lemma choose_strictMono_of_lt_half (m r : ℕ) (hr : r < m / 2) :
    Nat.choose m r < Nat.choose m (r + 1) := by
  -- From r < m/2 we get r + 1 < m - r, which gives C(m,r) < C(m,r+1)
  have hr_le : r ≤ m := by omega
  have h2 : r + 1 < m - r := by omega
  have hchoose_pos : 0 < Nat.choose m r := Nat.choose_pos hr_le
  have hr1_pos : 0 < r + 1 := Nat.succ_pos r
  -- Use the identity: C(m, r+1) * (r+1) = C(m, r) * (m - r)
  have heq := Nat.choose_succ_right_eq m r
  -- Since r+1 < m-r and C(m,r) > 0, comparing C(m,r)*(r+1) vs C(m,r)*(m-r) gives the result
  have h_lt : Nat.choose m r * (r + 1) < Nat.choose m r * (m - r) :=
    Nat.mul_lt_mul_of_pos_left h2 hchoose_pos
  -- From heq: C(m, r+1) * (r+1) = C(m, r) * (m - r) > C(m, r) * (r+1)
  -- Hence C(m, r+1) > C(m, r)
  have h_rhs : Nat.choose m r * (r + 1) < Nat.choose m (r + 1) * (r + 1) := by
    rw [heq]; exact h_lt
  exact (Nat.mul_lt_mul_right hr1_pos).mp h_rhs

omit [DecidableEq (Fin n)] in
/-- `l2Inner` is additive over finite sums in its first argument. -/
lemma l2Inner_sum_left (g : Slice n r → ℝ) (fs : Finset ℕ) (f : ℕ → Slice n r → ℝ) :
    l2Inner (fun S => ∑ s ∈ fs, f s S) g = ∑ s ∈ fs, l2Inner (f s) g := by
  unfold l2Inner avg
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

omit [DecidableEq (Fin n)] in
/-- `l2Inner` is additive over finite sums in its second argument. -/
lemma l2Inner_sum_right (f : Slice n r → ℝ) (gs : Finset ℕ) (g : ℕ → Slice n r → ℝ) :
    l2Inner f (fun S => ∑ s ∈ gs, g s S) = ∑ s ∈ gs, l2Inner f (g s) := by
  unfold l2Inner avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

omit [DecidableEq (Fin n)] in
/-- `l2Inner` is homogeneous in its first argument. -/
lemma l2Inner_smul_left (f g : Slice n r → ℝ) (c : ℝ) :
    l2Inner (fun S => c * f S) g = c * l2Inner f g := by
  unfold l2Inner avg
  simp only []
  rw [show (∑ S, (c * f S) * g S) = c * (∑ S, f S * g S) by
    rw [Finset.mul_sum]
    congr 1
    funext S
    ring]
  rw [mul_div_assoc]

omit [DecidableEq (Fin n)] in
/-- `l2Inner` is homogeneous in its second argument. -/
lemma l2Inner_smul_right (f g : Slice n r → ℝ) (c : ℝ) :
    l2Inner f (fun S => c * g S) = c * l2Inner f g := by
  unfold l2Inner avg
  simp only []
  rw [show (∑ S, f S * (c * g S)) = c * (∑ S, f S * g S) by
    rw [Finset.mul_sum]
    congr 1
    funext S
    ring]
  rw [mul_div_assoc]

/-- If the Markov operator is self-adjoint for `l2Inner` and preserves a subspace `V`, then it
preserves the orthogonal complement of `V`: `g ⊥ V` implies `P g ⊥ V`. -/
lemma selfAdjoint_preserves_orthogonal_complement
    (m k : ℕ) (V : Submodule ℝ (Slice m k → ℝ))
    (h_inv : ∀ g ∈ V, markovOpLinear g ∈ V)
    (h_sa : ∀ g h : Slice m k → ℝ, l2Inner g (markovOp h) = l2Inner (markovOp g) h) :
    ∀ g : Slice m k → ℝ,
      (∀ h ∈ V, l2Inner g h = 0) →
      (∀ h ∈ V, l2Inner (markovOp g) h = 0) := by
  intro g hg_perp h hh
  calc l2Inner (markovOp g) h
      = l2Inner g (markovOp h) := (h_sa g h).symm
    _ = 0 := hg_perp (markovOp h) (h_inv h hh)

/-- For `0 < k < m`: if `f` has mean zero and is orthogonal to every centered indicator
`ψ_i = 1_{i ∈ S} - k/m`, then for each coordinate `i` the sum of `f` over the slices containing
`i` is zero. -/
lemma ortho_centered_implies_coord_sum_zero
    (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ)
    (hf_avg : avg f = 0)
    (h_ortho : ∀ i : Fin m,
        l2Inner f (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) = 0) :
    ∀ i : Fin m, ∑ S ∈ (Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1), f S = 0 := by
  intro i
  -- From f ⊥ ψ_i and avg f = 0, we get Σ_{S: i∈S} f(S) = 0
  have h_ortho_i := h_ortho i
  unfold l2Inner avg at h_ortho_i
  have h_expand : ∑ S : Slice m k, f S * ((if i ∈ S.1 then 1 else 0) - k / m) =
      ∑ S : Slice m k, f S * (if i ∈ S.1 then 1 else 0) -
      (k : ℝ) / m * ∑ S : Slice m k, f S := by
    have h1 : ∑ S : Slice m k, f S * ((if i ∈ S.1 then 1 else 0) - k / m) =
        ∑ S : Slice m k, (f S * (if i ∈ S.1 then 1 else 0) - f S * (k / m)) := by
      apply Finset.sum_congr rfl; intro S _; ring
    have h2 : ∑ S : Slice m k, (f S * (if i ∈ S.1 then 1 else 0) - f S * (k / m)) =
        ∑ S : Slice m k, f S * (if i ∈ S.1 then 1 else 0) -
        ∑ S : Slice m k, f S * (k / m) := by
      rw [Finset.sum_sub_distrib]
    have h3 : ∑ S : Slice m k, f S * (k / m) = (k : ℝ) / m * ∑ S : Slice m k, f S := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
    rw [h1, h2, h3]
  have h_sum_f : ∑ S : Slice m k, f S = 0 := by
    unfold avg at hf_avg
    have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := slice_card_ne_zero (le_of_lt hkm)
    exact div_eq_zero_iff.mp hf_avg |>.resolve_right h_card_ne
  rw [h_sum_f, mul_zero, sub_zero] at h_expand
  have h_sum_chi : ∑ S : Slice m k, f S * (if i ∈ S.1 then 1 else 0) =
      ∑ S ∈ (Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1), f S := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases h : i ∈ S.1 <;> simp [h]
  rw [h_sum_chi] at h_expand
  have h_div_zero : (∑ S : Slice m k, f S * ((if i ∈ S.1 then 1 else 0) - k / m)) /
      Fintype.card (Slice m k) = 0 := h_ortho_i
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice m k) := by
    have h_card_pos_nat : 0 < Fintype.card (Slice m k) := by
      refine (Fintype.card_pos_iff).2 ?_
      exact ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
    exact_mod_cast h_card_pos_nat
  have h_numer_zero := div_eq_zero_iff.mp h_div_zero |>.resolve_right (ne_of_gt h_card_pos)
  linarith [h_expand, h_numer_zero]

end Fourier
end

/-!
## Eigenspaces under scalar multiplication

For a real linear endomorphism `T` and a nonzero scalar `c`, the eigenspace
of `c • T` at eigenvalue `c * μ` equals the eigenspace of `T` at `μ`.
-/

/-- For a nonzero scalar `c`, the eigenspace of `c • T` at `c * μ` equals the eigenspace of `T`
at `μ`. -/
lemma eigenspace_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (c : ℝ) (hc : c ≠ 0) (μ : ℝ) :
    Module.End.eigenspace (c • T) (c * μ) = Module.End.eigenspace T μ := by
  ext v
  simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
  constructor
  · intro h
    have h1 : c • T v = c • (μ • v) := by
      rw [h]
      rw [mul_smul]
    have h2 : c • (T v - μ • v) = 0 := by
      rw [smul_sub, h1, sub_self]
    rw [smul_eq_zero] at h2
    cases h2 with
    | inl hc0 => exact absurd hc0 hc
    | inr hdiff =>
      have := sub_eq_zero.mp hdiff
      exact this
  · intro h
    rw [h]
    rw [smul_smul, mul_comm]
end
end Slice
