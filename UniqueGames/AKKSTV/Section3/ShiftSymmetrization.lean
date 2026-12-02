import UniqueGames.AKKSTV.Section3.ShiftInvariantRounding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shift symmetrization for AKKSTV Section 3

Averaging a vector solution over simultaneous label shifts, realized in the Hilbert direct sum of
`k` copies of `H`, gives a shift-invariant vector solution (`shiftSymmetrized`) with the same
defect on translation games.  So the rounding guarantee `shiftInvariant_rounding` holds for every
vector solution after symmetrization (`gammaMax2Lin_rounding`).
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V H : Type*} {k : ℕ} [Fintype V] [NeZero k]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normalized shift orbit of `uᵢ`: `k^{-1/2} (u_{i+s})_{s ∈ ZMod k}`. -/
def shiftSymmetrizedVec (L : VectorLabeling V (ZMod k) H) (u : V) (i : ZMod k) :
    PiLp 2 (fun _ : ZMod k => H) :=
  (Real.sqrt (k : ℝ))⁻¹ • WithLp.toLp 2 (fun s => L.vec u (i + s))

/-- The Gram matrix is the uniform average of the shifted Gram matrices. -/
theorem shiftSymmetrizedVec_inner (L : VectorLabeling V (ZMod k) H)
    (u v : V) (i j : ZMod k) :
    ⟪shiftSymmetrizedVec L u i, shiftSymmetrizedVec L v j⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ s : ZMod k, ⟪L.vec u (i + s), L.vec v (j + s)⟫_ℝ := by
  unfold shiftSymmetrizedVec
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  rfl

/-- The shift-symmetrized vector solution, with vectors `shiftSymmetrizedVec L u i`.  Averaging
preserves unit total norm, orthogonality of labels and nonnegativity of Gram entries. -/
def shiftSymmetrized (L : VectorLabeling V (ZMod k) H) :
    VectorLabeling V (ZMod k) (PiLp 2 (fun _ : ZMod k => H)) where
  vec := shiftSymmetrizedVec L
  unit u := by
    simp only [← real_inner_self_eq_norm_sq, shiftSymmetrizedVec_inner]
    simp only [real_inner_self_eq_norm_sq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum (s : ZMod k) : (∑ i : ZMod k, ‖L.vec u (i + s)‖ ^ 2) = 1 := by
      exact L.sum_norm_sq_perm u (Equiv.addRight s)
    simp only [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  orthogonal u i j hij := by
    rw [shiftSymmetrizedVec_inner]
    have heq (s : ZMod k) : ⟪L.vec u (i + s), L.vec u (j + s)⟫_ℝ = 0 :=
      L.orthogonal u _ _ (fun h => hij (add_right_cancel h))
    simp [heq]
  nonneg u v i j := by
    rw [shiftSymmetrizedVec_inner]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun s _ => L.nonneg u v (i + s) (j + s))

/-- The symmetrized solution is shift invariant: a simultaneous shift reindexes the orbit. -/
theorem shiftSymmetrized_isShiftInvariant (L : VectorLabeling V (ZMod k) H) :
    IsShiftInvariant (shiftSymmetrized L) := by
  intro u v i j t
  change ⟪shiftSymmetrizedVec L u (i + t), shiftSymmetrizedVec L v (j + t)⟫_ℝ =
    ⟪shiftSymmetrizedVec L u i, shiftSymmetrizedVec L v j⟫_ℝ
  rw [shiftSymmetrizedVec_inner, shiftSymmetrizedVec_inner]
  congr 1
  simp only [add_assoc]
  exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)

/-- On a translation game, symmetrization does not change the defect.  Edges of weight zero
contribute nothing, so `IsTranslationGame` is needed only on edges of positive weight. -/
theorem shiftSymmetrized_sdpDefect (U : UGInstance V (ZMod k))
    (L : VectorLabeling V (ZMod k) H) (hgame : IsTranslationGame U) :
    U.sdpDefect (shiftSymmetrized L) = U.sdpDefect L := by
  classical
  unfold UGInstance.sdpDefect
  apply Finset.sum_congr rfl
  intro e _
  by_cases hp : 0 < U.edges.p e
  · have hcorr : (shiftSymmetrized L).corr e.1 e.2 (U.perm e.1 e.2) =
        L.corr e.1 e.2 (U.perm e.1 e.2) := by
      unfold VectorLabeling.corr
      change (∑ i : ZMod k, ⟪shiftSymmetrizedVec L e.1 i,
        shiftSymmetrizedVec L e.2 (U.perm e.1 e.2 i)⟫_ℝ) = _
      simp only [shiftSymmetrizedVec_inner]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum (s : ZMod k) :
          (∑ i : ZMod k, ⟪L.vec e.1 (i + s), L.vec e.2 (U.perm e.1 e.2 i + s)⟫_ℝ) =
          ∑ i : ZMod k, ⟪L.vec e.1 i, L.vec e.2 (U.perm e.1 e.2 i)⟫_ℝ := by
        simp only [← hgame e.1 e.2 hp]
        exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
      simp only [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)), one_mul]
    simp only [UGInstance.edgeDefect, hcorr]
  · have hz : U.edges.p e = 0 := le_antisymm (le_of_not_gt hp) zero_le
    simp [hz]

/-- **Γ-Max-2-Lin rounding** (AKKSTV Section 3): for a regular translation game with scalar
spectral gap `0 < λ ≤ 2`, a labeling of value `1 − ε`, and any vector solution with defect at
most `ε`, the rounding of the symmetrized solution has expected value at least `1 − 24ε/λ`, and
some labeling has value at least `1 − 24ε/λ`. -/
theorem gammaMax2Lin_rounding [Nonempty V] (U : UGInstance V (ZMod k))
    (L : VectorLabeling V (ZMod k) H)
    (hgame : IsTranslationGame U) (hreg : HasUniformVertexMarginals U)
    {lam ε : ℝ} (hlam : 0 < lam) (hlamUpper : lam ≤ 2)
    (hgap : HasScalarSpectralGap U lam) (Λ : V → ZMod k)
    (hvalue : U.value Λ = 1 - ε) (hdefect : U.sdpDefect L ≤ ε) :
    (1 - 24 * ε / lam ≤ U.roundedValue (shiftSymmetrized L)) ∧
      ∃ Λout : V → ZMod k, 1 - 24 * ε / lam ≤ U.value Λout := by
  have hquality : U.sdpDefect (shiftSymmetrized L) ≤ ε := by
    rw [shiftSymmetrized_sdpDefect U L hgame]
    exact hdefect
  exact shiftInvariant_rounding U (shiftSymmetrized L)
    (shiftSymmetrized_isShiftInvariant L) hgame hreg hlam hlamUpper hgap Λ hvalue hquality

end
end UniqueGames.AKKSTV
