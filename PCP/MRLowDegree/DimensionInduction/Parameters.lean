import PCP.Composition.Soundness

/-!
# Arithmetic of the dimension induction

Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
proves Claim 1 and Claim 2 by induction on the ambient dimension. This file proves the two real
inequalities that the induction uses for a general scale `θ`:

* the Claim 1 `→` Claim 2 list-decoding gap `f(Δ - ε₀) - ε₀ ≥ θ`;
* the Claim 2 `→` Claim 1 loss: the Claim 2 loss in dimension `k` plus the consolidation loss
  `2θ_{k+1}` is at most the Claim 1 loss in dimension `k + 1`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

/--
MR Lemma 9.1, Claim 1 `→` Claim 2 arithmetic.  With
`Δ = (8k - 14)θ` and Claim 1 loss `(8k - 16)θ`, the residual gap is at least
`θ` once `θ ≥ 2ε₀`.
-/
theorem claimOne_to_claimTwo_gap_lower_bound
    (k : ℕ) {θ ε₀ : ℝ} (hε : 2 * ε₀ ≤ θ) :
    θ ≤ (((8 * (k : ℝ) - 14) * θ - ε₀) -
        (8 * (k : ℝ) - 16) * θ) - ε₀ := by
  nlinarith

/--
Equivalent expanded form of the same Claim 1 `→` Claim 2 calculation, using
MR's notation `f(ρ) = ρ - (8k - 16)θ` and
`Δ = (8k - 14)θ`.
-/
theorem claimOne_to_claimTwo_f_delta_gap_lower_bound
    (k : ℕ) {θ ε₀ Δ : ℝ}
    (hΔ : Δ = (8 * (k : ℝ) - 14) * θ)
    (hε : 2 * ε₀ ≤ θ) :
    θ ≤ ((Δ - ε₀) - (8 * (k : ℝ) - 16) * θ) - ε₀ := by
  rw [hΔ]
  exact claimOne_to_claimTwo_gap_lower_bound k hε

/--
MR Lemma 9.1, Claim 2 `→` Claim 1 arithmetic. If `k ≥ 2` and `θ_k ≤ θ_{k+1}`, then the Claim 2
loss `(8k − 10)θ_k` plus the consolidation loss `2θ_{k+1}` is at most the Claim 1 loss
`(8(k + 1) − 16)θ_{k+1}` of dimension `k + 1`.
-/
theorem claimTwo_to_next_claimOne_loss_bound
    {k : ℕ} {θk θnext : ℝ} (hk : 2 ≤ k) (hmono : θk ≤ θnext) :
    (8 * (k : ℝ) - 10) * θk + 2 * θnext ≤
      (8 * ((k + 1 : ℕ) : ℝ) - 16) * θnext := by
  have hk_real : (2 : ℝ) ≤ k := by
    exact_mod_cast hk
  have hcoef_nonneg : 0 ≤ 8 * (k : ℝ) - 10 := by
    nlinarith
  have hmul :
      (8 * (k : ℝ) - 10) * θk ≤
        (8 * (k : ℝ) - 10) * θnext :=
    mul_le_mul_of_nonneg_left hmono hcoef_nonneg
  calc
    (8 * (k : ℝ) - 10) * θk + 2 * θnext
        ≤ (8 * (k : ℝ) - 10) * θnext + 2 * θnext := by
          exact add_le_add hmul (le_refl (2 * θnext))
    _ = (8 * ((k + 1 : ℕ) : ℝ) - 16) * θnext := by
          norm_num [Nat.cast_add]
          ring_nf

end

end
end PCP.MRLowDegree
