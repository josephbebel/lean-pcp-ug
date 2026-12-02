import ForMathlib.Analysis.SqrtSumBound
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RetainedAcceptance

/-!
# A phase-independent bound for two-proof acceptance

The real part of each product of Fourier coefficients is bounded by the geometric mean of the
two normalized masses. Its nonconstant sum is at most the nonconstant mass of either profile.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Geometric mean of two joint masses at a pair of frequencies aligned by the edge. -/
def filteredDiagCrossMass {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :
    ℝ :=
  Real.sqrt (filteredDiagFullJointMass Fu α (filteredDiagPermuteQueryFrequency σ β) *
    filteredDiagFullJointMass Fv α β)

theorem sum_filteredDiagFullJointMass_nonzero_answer
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    (∑ α ∈ Finset.univ.erase 0, ∑ β, filteredDiagFullJointMass F α β) =
      1 - 1 / filteredDiagAnswerSize q ℓ := by
  have hz : (∑ β, filteredDiagFullJointMass F 0 β) = 1 / filteredDiagAnswerSize q ℓ := by
    rw [Finset.sum_eq_single 0]
    · exact filteredDiagFullJointMass_zero_zero F
    · intro β _ hβ
      exact filteredDiagFullJointMass_zero_of_zero_answer_ne_zero_freq F hβ
    · simp
  apply eq_sub_of_add_eq
  rw [← hz, Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  exact sum_filteredDiagFullJointMass_eq_one F

theorem sum_filteredDiagCrossMass_nonzero_answer_le
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    (∑ α ∈ Finset.univ.erase 0, ∑ β, filteredDiagCrossMass Fu Fv σ α β) ≤
      1 - 1 / filteredDiagAnswerSize q ℓ := by
  classical
  let A := (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0
  let e := filteredDiagPermuteQueryFrequencyEquiv (q := q) (r := r) (ℓ := ℓ) σ
  have hu (α : FilteredDiagAnswer q ℓ) :
      (∑ β, filteredDiagFullJointMass Fu α (filteredDiagPermuteQueryFrequency σ β)) =
        ∑ β, filteredDiagFullJointMass Fu α β := e.sum_comp _
  have hc := ForMathlib.sum_sum_sqrt_product_le A (fun _ => Finset.univ)
    (fun α β => filteredDiagFullJointMass Fu α (filteredDiagPermuteQueryFrequency σ β))
    (filteredDiagFullJointMass Fv) (fun α β => filteredDiagFullJointMass_nonneg Fu α _)
    (filteredDiagFullJointMass_nonneg Fv)
  have hm : 0 ≤ 1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ) := by
    rw [← sum_filteredDiagFullJointMass_nonzero_answer Fv]
    exact Finset.sum_nonneg fun α _ =>
      Finset.sum_nonneg fun β _ => filteredDiagFullJointMass_nonneg Fv α β
  simp_rw [hu, A, sum_filteredDiagFullJointMass_nonzero_answer Fu,
    sum_filteredDiagFullJointMass_nonzero_answer Fv, Real.sqrt_mul_self hm] at hc
  exact hc

theorem filteredDiagFullEdgeCoeff_zero_permuted
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (σ : Equiv.Perm (Fin m))
    (hμ : ∑ b, (μ b : ℝ) = 1) :
    filteredDiagFullEdgeCoeff μ σ (0 : FilteredDiagQueryFrequency q m r ℓ) = 1 := by
  have hp (τ : Equiv.Perm (Fin m)) :
      filteredDiagPermuteQueryFrequency τ (0 : FilteredDiagQueryFrequency q m r ℓ) = 0 := by
    funext p
    rfl
  calc
    filteredDiagFullEdgeCoeff μ σ (0 : FilteredDiagQueryFrequency q m r ℓ) =
      filteredDiagFullEdgeCoeff μ (Equiv.refl (Fin m)) (0 : FilteredDiagQueryFrequency q m r ℓ) := by
        unfold filteredDiagFullEdgeCoeff
        simp only [hp]
    _ = 1 := filteredDiagFullEdgeCoeff_zero μ hμ

/-- Remove the constant Fourier atom, and bound the remaining phases by their magnitudes. -/
theorem filteredDiagEdgeAcceptance_le_crossMass
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    filteredDiagEdgeAcceptance μ Fu Fv σ ≤ 1 / filteredDiagAnswerSize q ℓ +
      ∑ α ∈ Finset.univ.erase 0, ∑ β,
        filteredDiagFullEdgeCoeff μ σ β * filteredDiagCrossMass Fu Fv σ α β := by
  classical
  let Q : ℝ := filteredDiagAnswerSize q ℓ
  have hQ : 0 < Q := by
    unfold Q filteredDiagAnswerSize
    exact_mod_cast (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) ℓ)
  let K (β : FilteredDiagQueryFrequency q m r ℓ) := filteredDiagFullEdgeCoeff μ σ β
  let U (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    filteredDiagFullProofCoeff Fu α (filteredDiagPermuteQueryFrequency σ β)
  let V := filteredDiagFullProofCoeff Fv
  let f (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    (U α β * (K β : ℂ) * Complex.conj (V α β)).re / Q
  have hreal : filteredDiagEdgeAcceptance μ Fu Fv σ = ∑ α, ∑ β, f α β := by
    have h := congrArg Complex.re (ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffExpansion μ Fu Fv σ)
    unfold filteredDiagCavg at h
    have hcard : (Fintype.card (FilteredDiagAnswer q ℓ) : ℂ) = (Q : ℂ) := by
      simp [Q, FilteredDiagAnswer]
    rw [hcard, Complex.div_ofReal_re] at h
    simp only [Complex.ofReal_re, Complex.re_sum] at h
    rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_div _ _ _
  have hz : (∑ β, f 0 β) = 1 / Q := by
    rw [Finset.sum_eq_single 0]
    · have hp : filteredDiagPermuteQueryFrequency σ (0 : FilteredDiagQueryFrequency q m r ℓ) = 0 := by
        funext p
        rfl
      simp [f, U, V, K, hp, filteredDiagFullProofCoeff_zero_answer_eq_ite,
        filteredDiagFullEdgeCoeff_zero_permuted μ σ hμ]
    · intro β _ hβ
      simp [f, V, filteredDiagFullProofCoeff_zero_answer_eq_ite, hβ]
    · simp
  rw [hreal, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : FilteredDiagAnswer q ℓ)), hz, add_comm]
  refine add_le_add_right (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_) _
  have hk : 0 ≤ K β := filteredDiagFullEdgeCoeff_nonneg μ σ β
  have hm : filteredDiagCrossMass Fu Fv σ α β = ‖U α β‖ * ‖V α β‖ / Q := by
    change Real.sqrt (Complex.normSq (U α β) / Q * (Complex.normSq (V α β) / Q)) = _
    rw [Real.sqrt_mul (div_nonneg (Complex.normSq_nonneg _) hQ.le),
      Real.sqrt_div (Complex.normSq_nonneg _), Real.sqrt_div (Complex.normSq_nonneg _),
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), div_mul_div_comm, Real.mul_self_sqrt hQ.le]
  rw [hm]
  calc
    f α β ≤ ‖U α β * (K β : ℂ) * Complex.conj (V α β)‖ / Q :=
      div_le_div_of_nonneg_right (Complex.re_le_norm _) hQ.le
    _ = K β * (‖U α β‖ * ‖V α β‖ / Q) := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hk, Complex.norm_conj]
      ring

end

end UniqueGames.ConstantRegime
